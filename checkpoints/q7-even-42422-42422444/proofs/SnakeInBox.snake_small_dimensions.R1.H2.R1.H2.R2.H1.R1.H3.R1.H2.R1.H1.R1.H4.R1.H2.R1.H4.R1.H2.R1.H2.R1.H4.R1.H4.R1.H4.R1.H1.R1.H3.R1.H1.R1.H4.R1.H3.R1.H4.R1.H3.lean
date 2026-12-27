import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s31828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131948911722503) (lf 57349) (lf 57349)) (node (lf 125355869642884) (lf 1117004865827602456) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745223) (lf 8634103149472806371386) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161873) (lf 7453277316283856453644) (lf 7584161873) (lf 7584161873))) (node (node (lf 109960827576454) (lf 128649974415371) (lf 109960827576454) (lf 109960827576454)) (node (lf 95119232770189) (lf 8412670146501176623132) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1035944469373599828) (lf 5302214727) (lf 5302214727)) (node (lf 3227913) (lf 7969849205141493235732) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 1053954470104891403) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 9150611975841031946284) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564368585) (lf 666607518621007880) (lf 14564368585) (lf 14564368585)) (node (lf 3408183) (lf 7305649328194964455450) (lf 3408183) (lf 3408183))) (node (node (lf 102264984453258) (lf 85765396856856) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819243169) (lf 8633913996089433210934) (lf 12819243169) (lf 12819243169)) (node (lf 62129454243941) (lf 828737105206640648) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457381) (lf 7969822193439333613606) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335429) (lf 85771235803164) (lf 1335429) (lf 1335429)) (node (lf 7046750245) (lf 128649974726680) (lf 7046750245) (lf 7046750245)) (node (lf 114912455614661) (lf 954873078205808712) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023651) (lf 6493929535256949604372) (lf 2023651) (lf 2023651))) (node (node (lf 112710479126669) (lf 1035927979182309430) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 9150638988642703196188) (lf 4228243495) (lf 4228243495)) (node (lf 16174948497) (lf 1053967664244621398) (lf 16174948497) (lf 16174948497)) (node (lf 3227925) (lf 6789095455934860443670) (lf 3227925) (lf 3227925))) (node (node (lf 85771907383428) (lf 1117009264881107028) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 102260621656116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 5903651732698609958920) (lf 6913040483) (lf 6913040483)) (node (lf 3260741) (lf 828747000811290650) (lf 3260741) (lf 3260741))) (node (node (lf 87971467575436) (lf 94563771711512) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161600707) (lf 954863182332723254) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 936823496263729160) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408241) (lf 909820590197129258) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630585349) (lf 900814488306286603) (lf 4630585349) (lf 4630585349)) (node (lf 7046897673) (lf 8412490002516081475612) (lf 7046897673) (lf 7046897673)) (node (lf 1663051) (lf 1117002666804461640) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 7969687075554907602964) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 1026922978950807610) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 8855256905078282829868) (lf 7583703085) (lf 7583703085)) (node (lf 12544182333624451366932) (lf 1117024657037197402) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3440925) (lf 6789149499130388987926) (lf 3440925) (lf 3440925))) (node (node (lf 18143619768341) (lf 128649974726667) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 1080976068271767604) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603336999258325028) (lf 6125057697579801018376) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490125) (lf 891800694129475616) (lf 3490125) (lf 3490125))) (node (node (lf 10805813393) (lf 128649974415384) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182403) (lf 8634103147273783115830) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071985919098699946) (lf 7969660049559096819724) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3539321) (lf 7674737348549831868472) (lf 3539321) (lf 3539321)))) (node (node (node (lf 73735) (lf 100064886702132) (lf 73735) (lf 73735)) (node (lf 8633913991695816810634) (lf 7379535384781250838556) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920104516) (lf 1035940071327055948) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023615) (lf 738671709728833556) (lf 2023615) (lf 2023615))) (node (node (lf 11879456905) (lf 1026930675263766600) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 8855337969871575646252) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 6789032397843495747592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162411) (lf 882787997316579350) (lf 3162411) (lf 3162411))) (node (node (lf 31338296188937) (lf 1117018061242564708) (lf 31338296188937) (lf 31338296188937)) (node (lf 11732412989545260630046) (lf 126450683035700) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563847118798918) (lf 7969741112153366380552) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473751) (lf 7305793448880598712356) (lf 3473751) (lf 3473751))) (node (node (lf 15235113123) (lf 1035930175722176536) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 8855337977568157040698) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503521126143398363182) (lf 7231844329804901122060) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 112159514787864) (lf 7969885260326791331908) (lf 112159514787864) (lf 112159514787864))))) (node (node (node (node (lf 548869) (lf 136348502523928) (lf 548869) (lf 548869)) (node (lf 3691372583) (lf 1035944469373550616) (lf 3691372583) (lf 3691372583)) (node (lf 57729796874309) (lf 8855491099955487916090) (lf 57729796874309) (lf 57729796874309)) (node (lf 13577312605488242360368) (lf 7305793435686459179020) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 352267) (lf 131948911951883) (lf 352267) (lf 352267)) (node (lf 11879686309) (lf 85767947468828) (lf 11879686309) (lf 11879686309)) (node (lf 62127843418185) (lf 8855464092651374805076) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195149) (lf 882786897804951572) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 1117004865827602439) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 9150638997438796218412) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006204616) (lf 6124994647185017716744) (lf 136354006204616) (lf 136354006204616)) (node (lf 3440955) (lf 7010510430214329516058) (lf 3440955) (lf 3440955))) (node (node (lf 15944730714125) (lf 85767678558232) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752126112) (lf 7822320307239519846454) (lf 12752126112) (lf 12752126112)) (node (lf 66528037642343) (lf 855758702970912776) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408231) (lf 882796793409601574) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335431) (lf 1035913685531148316) (lf 1335431) (lf 1335431)) (node (lf 3825524745) (lf 1080989262411497496) (lf 3825524745) (lf 3825524745)) (node (lf 114912455614601) (lf 8855392028460266979400) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859763) (lf 7305586274501646270484) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 1053942377691824182) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 900814488306352172) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1080990361923141718) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 7969687076654419230742) (lf 3227927) (lf 3227927))) (node (node (lf 954848892909928580) (lf 9328869462) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136309) (lf 918844280247222324) (lf 66524279136309) (lf 66524279136309)) (node (lf 15369789635) (lf 7305604282303086018568) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 882790196339834906) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 1053936877918584856) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 9150539923744552026166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1925227) (lf 5682263784414951669772) (lf 1925227) (lf 1925227)) (node (lf 3391859) (lf 7305793455477668479024) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630683653) (lf 954857688331354156) (lf 4630683653) (lf 4630683653)) (node (lf 25841543503907) (lf 85767678754844) (lf 25841543503907) (lf 25841543503907)) (node (lf 58829979623499) (lf 9150611991234194735176) (lf 58829979623499) (lf 58829979623499)) (node (lf 2039929) (lf 6493974571253223391252) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 1080966174479351866) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 837764094731173932) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 9150639028225121796196) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178785) (lf 6789167513528898502678) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768329) (lf 131950724382810) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414162721943142426) (lf 1026937269984591924) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 125909316706469) (lf 7305649318299359805448) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 6789149506826970382372) (lf 3244369) (lf 3244369))) (node (node (lf 1335331) (lf 900819985864507416) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 8855473083357955145782) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925293) (lf 7969669056758351577100) (lf 1925293) (lf 1925293)) (node (lf 3383707) (lf 7969903268128231079992) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 109960491499572) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 9150422815860589019164) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 8855464088253328293964) (lf 114912724082885) (lf 114912724082885)) (node (lf 3162371) (lf 6494019607249497178132) (lf 3162371) (lf 3162371))) (node (node (lf 14027202705) (lf 1035937874786959432) (lf 14027202705) (lf 14027202705)) (node (lf 1387139475112869908) (lf 954857684774584364) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106603593) (lf 5682263782215928414216) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440941) (lf 7969903249436533407766) (lf 3440941) (lf 3440941))) (node (node (lf 84626873552489231146975240) (lf 1080990363735162982) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819325111) (lf 1035953265466703924) (lf 12819325111) (lf 12819325111)) (node (lf 131407143526567) (lf 7305676339897124077576) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277145) (lf 891802893152731172) (lf 3277145) (lf 3277145))) (node (node (lf 55528894275619) (lf 918844280247222296) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035937878814244998) (lf 954865381355978810) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175194287) (lf 6125057699778824273932) (lf 16175194287) (lf 16175194287)) (node (lf 9060401176) (lf 8781560013969997512772) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 548875) (lf 85771235524636) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 6040502296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 918844280918343752) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507124760752) (lf 891789699013197836) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1400971) (lf 136348770959412) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 1116978477548617756) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540187664) (lf 8855491114249139077204) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3326221) (lf 891794097059708948) (lf 3326221) (lf 3326221))) (node (node (lf 46731190542357) (lf 116557292945492) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 100061598367796) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 7010438362724686807048) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244351) (lf 6494019610548032061466) (lf 3244351) (lf 3244351))) (node (node (lf 1279038238836817932) (lf 1053928081825431576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 8486403093894271664182) (lf 4765294659) (lf 4765294659)) (node (lf 8121032807) (lf 882780300735184904) (lf 8121032807) (lf 8121032807)) (node (lf 3441003) (lf 972868785957175334) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 1080949681804935196) (lf 1597579) (lf 1597579)) (node (lf 3288637449) (lf 1117019159478976536) (lf 3288637449) (lf 3288637449)) (node (lf 119310502109321) (lf 1035937872303800392) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147495) (lf 6125012668180596998164) (lf 8121147495) (lf 8121147495))) (node (node (lf 647199) (lf 1116992772475125814) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 94564040212524) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1117024657037197398) (lf 14295916739) (lf 14295916739)) (node (lf 3408153) (lf 7231844335302459260950) (lf 3408153) (lf 3408153))) (node (node (lf 47832447000599) (lf 126453166162006) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 1026930672914726964) (lf 3825639449) (lf 3825639449)) (node (lf 15772442787) (lf 693629116385280008) (lf 15772442787) (lf 15772442787)) (node (lf 3408201) (lf 7305658338692754096160) (lf 3408201) (lf 3408201))) (node (node (lf 4228112407) (lf 102258474123288) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1080963973643943990) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545428901930) (lf 6272559594774731063308) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539315) (lf 7674737344151785357360) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221568645) (lf 1026915279751708683) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 1053928081825628188) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128656552321162) (lf 8855491107652069310536) (lf 128656552321162) (lf 128656552321162)) (node (lf 13872496543862660726840) (lf 7305631310497920057364) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3288604689) (lf 918844284475113544) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 9150422824656682041388) (lf 1466419) (lf 1466419)) (node (lf 118761551708308) (lf 9150666050922397696102) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293473) (lf 7231952421693516349462) (lf 3293473) (lf 3293473))) (node (node (lf 48929945346057) (lf 1035953265466703883) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911211163) (lf 1117009263874179124) (lf 105015911211163) (lf 105015911211163)) (node (lf 65428391796839) (lf 738665112659066888) (lf 65428391796839) (lf 65428391796839)) (node (lf 3391829) (lf 7969759141945038684196) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 1053942375476805656) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 9150666024534118629430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876173) (lf 7010456379322219577356) (lf 1876173) (lf 1876173)) (node (lf 94567328481304) (lf 972878681561825336) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1122313) (lf 116557561364532) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458404) (lf 900805693421453340) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027432133) (lf 9150666036628746534988) (lf 14027432133) (lf 14027432133)) (node (lf 3260675) (lf 7969759133148945661972) (lf 3260675) (lf 3260675))) (node (node (lf 1812111379) (lf 1080973870792310856) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 94564040491052) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 6493920521460625080328) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326257) (lf 6125039693076896153626) (lf 3326257) (lf 3326257))) (node (node (lf 1269787) (lf 1080992560946429963) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 1080990361923141684) (lf 1564855) (lf 1564855)) (node (lf 131407143297191) (lf 7305703361494888349704) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 6789194543922755797030) (lf 3473755) (lf 3473755))) (node (node (lf 55528894341157) (lf 1026930672914726936) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1026922976333447226) (lf 1646665) (lf 1646665)) (node (lf 1080995317913796782) (lf 6494001588452941152268) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 125351036649479) (lf 1071964470836527172) (lf 125351036649479) (lf 125351036649479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696709787676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 131948912230424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 8633995070778330677320) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 5682272796012252938260) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 954863185889493046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 9150611967044938924060) (lf 7449485359) (lf 7449485359)) (node (lf 14027432081) (lf 126450683035734) (lf 14027432081) (lf 14027432081)) (node (lf 3260687) (lf 972858890352525332) (lf 3260687) (lf 3260687))) (node (node (lf 83418980732527781374738436) (lf 1035944471588290644) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 1116992771199516724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1712289) (lf 7674521149379438624776) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 7305703371390492999706) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 837764092583575576) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 918834385582129206) (lf 13624713411) (lf 13624713411)) (node (lf 7584161893) (lf 891787499989942280) (lf 7584161893) (lf 7584161893)) (node (lf 3244399) (lf 792726999885283370) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7158066364012550996100) (lf 94561490010123) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 774704901304713244) (lf 7046733833) (lf 7046733833)) (node (lf 936859236700815496) (lf 1026930672914874440) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986798647) (lf 7231817312605183361044) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 918836587893719098) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1116987273641361452) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 1080990361923141722) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244315) (lf 6125057705276382412822) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279781031942) (lf 136348770959446) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 1117002666804314164) (lf 16711622839) (lf 16711622839)) (node (lf 55531981545509) (lf 7305631303900850290696) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 855771897110446112) (lf 3244363) (lf 3244363))) (node (node (lf 10625473221738958618640) (lf 5771788312) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926681115943860034904068) (lf 1053942375477100598) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772246187) (lf 7231790286609372577804) (lf 15772246187) (lf 15772246187)) (node (lf 3424633) (lf 7969849224932702535736) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074183301) (lf 1080958476085461003) (lf 11074183301) (lf 11074183301)) (node (lf 129205167055019) (lf 819740899860201500) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 8855392030659290234956) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905708208312) (lf 720657311219318804) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10805715085) (lf 954873081494143048) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 900814489514475564) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 5682227753418909384712) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 7969849206241004863510) (lf 3309863) (lf 3309863))) (node (node (lf 48930482233365) (lf 1080989264223535204) (lf 48930482233365) (lf 48930482233365)) (node (lf 104466155389082) (lf 128649974693940) (lf 104466155389082) (lf 104466155389082)) (node (lf 61029808365639) (lf 7010510420318724866056) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539285) (lf 7969786163542802956324) (lf 3539285) (lf 3539285))) (node (node (lf 11476983971) (lf 954865381221548056) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 900822186095870010) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1957999) (lf 7674539165976971395084) (lf 1957999) (lf 1957999)) (node (lf 102263909990424) (lf 7674737351848366751806) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 79174032212100) (lf 125351036878859) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351106279510409228) (lf 8855337961075482624028) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 936861435992506508) (lf 1053958868151484500) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3514795) (lf 7010591491709087449108) (lf 3514795) (lf 3514795))) (node (node (lf 10134659219) (lf 1117002668079775816) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1116987273641639980) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 7305577260705321746440) (lf 66526426865689) (lf 66526426865689)) (node (lf 3473717) (lf 7231844337501482516506) (lf 3473717) (lf 3473717))) (node (node (lf 102814874558611) (lf 1117021359777448042) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 1117024657037197364) (lf 12819325103) (lf 12819325103)) (node (lf 1071983720075411622) (lf 7305739390291907379208) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3514795) (lf 7231952430489609371686) (lf 3514795) (lf 3514795))) (node (node (lf 125355869642914) (lf 1117002666804314136) (lf 125355869642914) (lf 125355869642914)) (node (lf 40136939708425) (lf 1026922976333479994) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913457) (lf 6789167508031340363788) (lf 62129856913457) (lf 62129856913457)) (node (lf 126452897726488) (lf 972891875701358672) (lf 126452897726488) (lf 126452897726488)))))) (node (node (node (node (node (lf 90117) (lf 131950455947288) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 116554004594712) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 8855464078357723643962) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161841) (lf 7969786150348663422988) (lf 7584161841) (lf 7584161841))) (node (node (lf 109960827576452) (lf 128652189450292) (lf 109960827576452) (lf 109960827576452)) (node (lf 11611234469) (lf 8486457122796149047324) (lf 11611234469) (lf 11611234469)) (node (lf 7449731147) (lf 1053958868151517268) (lf 7449731147) (lf 7449731147)) (node (lf 3260681) (lf 855765300040679444) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 1053954472319729740) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 8634112148975479734316) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 5682272789415183171592) (lf 16711885013) (lf 16711885013)) (node (lf 3424567) (lf 738675008263716890) (lf 3424567) (lf 3424567))) (node (node (lf 1286173) (lf 819740897712504856) (lf 1286173) (lf 1286173)) (node (lf 12416589985) (lf 8855274924974350483510) (lf 12416589985) (lf 12416589985)) (node (lf 66527500755045) (lf 7305766411889671651336) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 828753597881057318) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597573) (lf 85767946993675) (lf 1597573) (lf 1597573)) (node (lf 3825606695) (lf 131948912263192) (lf 3825606695) (lf 3825606695)) (node (lf 119310502125765) (lf 8412670170690432434248) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023635) (lf 6789077440436839301140) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 1053942375476805639) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 9150666010240467468316) (lf 7449468967) (lf 7449468967)) (node (lf 1080978823225868432) (lf 1080989262411497558) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3277077) (lf 7010456384819777716246) (lf 3277077) (lf 3277077))) (node (node (lf 954848892909928580) (lf 1117009263874179083) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1515577) (lf 1026922976333217844) (lf 1515577) (lf 1515577)) (node (lf 7181475939) (lf 6125012661583527231496) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 7453340374375221149722) (lf 3342661) (lf 3342661))) (node (node (lf 86321998758028) (lf 94564040146968) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 954863182601158710) (lf 15235342531) (lf 15235342531)) (node (lf 8121098345) (lf 972852293282758664) (lf 8121098345) (lf 8121098345)) (node (lf 3457393) (lf 972870984980430890) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 900814492802809900) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786848202788) (lf 8855211860285916020764) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 50033081294923) (lf 8486529204579442917448) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023655) (lf 693635713455046676) (lf 2023655) (lf 2023655))) (node (node (lf 1140957193) (lf 1035930175722176523) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 9150404810258172526636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531270608053633044) (lf 8855473108646722584676) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3473693) (lf 7305658333195195957270) (lf 3473693) (lf 3473693))) (node (node (lf 13745439023113) (lf 128652189450330) (lf 13745439023113) (lf 13745439023113)) (node (lf 32439015923739) (lf 1117004865827602484) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603338648727093284) (lf 6493992579054663139336) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3539277) (lf 936836690403262496) (lf 3539277) (lf 3539277))) (node (node (lf 10805813393) (lf 131948911951896) (lf 10805813393) (lf 10805813393)) (node (lf 117111747322053) (lf 8855464076158700388406) (lf 117111747322053) (lf 117111747322053)) (node (lf 1974507) (lf 666609717644263436) (lf 1974507) (lf 1974507)) (node (lf 3187075) (lf 7969885253729721565240) (lf 3187075) (lf 3187075)))) (node (node (node (lf 188423) (lf 102263909990452) (lf 188423) (lf 188423)) (node (lf 8633913990596238000266) (lf 837755298369716252) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104460) (lf 1080976068271849548) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1958079) (lf 6789149498030877360148) (lf 1958079) (lf 1958079))) (node (node (lf 14026940553) (lf 1026930672914726923) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 9150485875051465343020) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713690646) (lf 7305541231908302716936) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3195179) (lf 7674737329858134196246) (lf 3195179) (lf 3195179))) (node (node (lf 48930482233353) (lf 1053968763756265483) (lf 48930482233353) (lf 48930482233353)) (node (lf 1432179320012783646) (lf 128649974726708) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 108203214782563847118798886) (lf 747672311913824264) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 7674728330355460833316) (lf 3490135) (lf 3490135))) (node (node (lf 8338730055520019054755) (lf 1053944574500093976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 9150485882748046737466) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503516619794991923246) (lf 7305631306099873546252) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 116557292929048) (lf 891820485338775620) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 155655) (lf 136348770959384) (lf 155655) (lf 155655)) (node (lf 6912663591) (lf 1053958868151468056) (lf 6912663591) (lf 6912663591)) (node (lf 44535120437257) (lf 9150639005135377612858) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194289) (lf 7674728317161321299980) (lf 16175194289) (lf 16175194289))) (node (node (lf 614411) (lf 131950724382772) (lf 614411) (lf 614411)) (node (lf 11879686285) (lf 1026906483659030556) (lf 11879686285) (lf 11879686285)) (node (lf 12396576851988690042896) (lf 9150611997831264501844) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3244301) (lf 7453376399873705295892) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 1117004866834595916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 9150666019036560490540) (lf 135802102669463) (lf 135802102669463)) (node (lf 190221619183690) (lf 6272568599774962565128) (lf 190221619183690) (lf 190221619183690)) (node (lf 3506491) (lf 7305658335394219212826) (lf 3506491) (lf 3506491))) (node (node (lf 18143888187405) (lf 85767946993688) (lf 18143888187405) (lf 18143888187405)) (node (lf 104465954111648) (lf 900819986804178998) (lf 104465954111648) (lf 104465954111648)) (node (lf 62129454243913) (lf 7305793433487435923464) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457383) (lf 7674737338654227218470) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597575) (lf 1053928081825431563) (lf 1597575) (lf 1597575)) (node (lf 7046897703) (lf 1117018059967332376) (lf 7046897703) (lf 7046897703)) (node (lf 119310502125705) (lf 9150539933640156676168) (lf 119310502125705) (lf 119310502125705)) (node (lf 1728691) (lf 7674521155976508391444) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 1080963975187660854) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 918828887084269612) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1117019159478976598) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 693636812966674454) (lf 3277079) (lf 3277079))) (node (node (lf 116558702747780) (lf 125353654517846) (lf 116558702747780) (lf 116558702747780)) (node (lf 3825655833) (lf 954873077803057204) (lf 3825655833) (lf 3825655833)) (node (lf 15369789603) (lf 7453178234893030866952) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 972862188887408666) (lf 3260743) (lf 3260743))) (node (node (lf 4228128799) (lf 1080958476085461016) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 100061598629942) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 5903624713299868942348) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 7453367408067613327408) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9463472261) (lf 94567328825388) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 85767947190300) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 8634112164368642523208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032793) (lf 6789122476433113088020) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214731785) (lf 1116994971229945914) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 8412553061706957799468) (lf 16174686381) (lf 16174686381)) (node (lf 117112149942421) (lf 9150666049822886068324) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211553) (lf 7969759134248457289750) (lf 3211553) (lf 3211553))) (node (node (lf 31338296188951) (lf 136348502523994) (lf 31338296188951) (lf 31338296188951)) (node (lf 11584834533905444192282) (lf 1035944469373550644) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15369543845) (lf 7453223270889304653832) (lf 15369543845) (lf 15369543845)) (node (lf 3293521) (lf 7453232293481722200100) (lf 3293521) (lf 3293521))) (node (node (lf 2617548835) (lf 954863182198259736) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 9150620988537844842550) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974501) (lf 6125012663782550487052) (lf 1974501) (lf 1974501)) (node (lf 85771235328007) (lf 909828286778523704) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 1237127) (lf 112155286732811) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 7527172387765978988572) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980293) (lf 9150611993433217990732) (lf 13758980293) (lf 13758980293)) (node (lf 3187075) (lf 6789167512429386874900) (lf 3187075) (lf 3187075))) (node (node (lf 7674638256168252833928) (lf 1053952273028038728) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11363446580124630417428) (lf 8412670155297269645356) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526426882133) (lf 5903624711100845686792) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457325) (lf 7969930271034297679894) (lf 3457325) (lf 3457325))) (node (node (lf 84628054252200188107210772) (lf 1117019160485757030) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325103) (lf 1080989262411497524) (lf 12819325103) (lf 12819325103)) (node (lf 127008828350631) (lf 7453250292487068925960) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 936838889426518052) (lf 3359067) (lf 3359067))) (node (node (lf 3557138469) (lf 954873077803057176) (lf 3557138469) (lf 3557138469)) (node (lf 1035937878814244998) (lf 8412670162993851039802) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943847) (lf 7453223273088327909388) (lf 16040943847) (lf 16040943847)) (node (lf 9328836632) (lf 7969930296323065118788) (lf 9328836632) (lf 9328836632))))) (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 125351037157400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 918844281186779208) (lf 57730333810761) (lf 57730333810761)) (node (lf 974947) (lf 909804097522712588) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 837769595577647158) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 1116978477548650524) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226405969936) (lf 9150639019429028773972) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3162383) (lf 7674755343157132083220) (lf 3162383) (lf 3162383))) (node (node (lf 46732801155093) (lf 116554273030155) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322647) (lf 1026920777309929524) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 7231799291609604079624) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277119) (lf 6789167515727921758234) (lf 3277119) (lf 3277119))) (node (node (lf 1279039888305586188) (lf 1080949679992307736) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 8633977046484216512566) (lf 5033730115) (lf 5033730115)) (node (lf 7047274569) (lf 7453376393276635529224) (lf 7047274569) (lf 7047274569)) (node (lf 3457387) (lf 7453277332776530870314) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 1116978478555529244) (lf 1335443) (lf 1335443)) (node (lf 7046832165) (lf 1080992560946429976) (lf 7046832165) (lf 7046832165)) (node (lf 119311039013001) (lf 1053952271081717832) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121147479) (lf 6272586620770541846548) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 900822189115768890) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1026915279751774252) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1080989262411497562) (lf 14295916691) (lf 14295916691)) (node (lf 3490073) (lf 7674566193072293806102) (lf 3490073) (lf 3490073))) (node (node (lf 84022336846697872777953286) (lf 131950455947350) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120639541) (lf 1035937872303685684) (lf 8120639541) (lf 8120639541)) (node (lf 8634112179769926238370) (lf 6125039683181291503624) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457353) (lf 7674593220167616217120) (lf 3457353) (lf 3457353))) (node (node (lf 1318945) (lf 109955995041816) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1116992771199778870) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630361895557480490) (lf 6493920523659648335884) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3252619) (lf 891809490222497840) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 1026915282369413164) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 1080949679992504348) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053954476615417994) (lf 9150639012831959007304) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905775325369) (lf 7453205263087864905748) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5436088337) (lf 954873077803057159) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 7527172396562072010796) (lf 3691421747) (lf 3691421747)) (node (lf 972894631594852500) (lf 9150666053121420951658) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326241) (lf 7674674279463350894614) (lf 3326241) (lf 3326241))) (node (node (lf 48932092846103) (lf 1035953267949748324) (lf 48932092846103) (lf 48932092846103)) (node (lf 102816351084699) (lf 6040502324) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029942616135) (lf 6272640657369000624136) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 765702103586127908) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 1080963973643681816) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 7527172404258653405242) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876141) (lf 7231817308207136849932) (lf 1876141) (lf 1876141)) (node (lf 9328558104) (lf 8781623057767711047736) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 4899086345) (lf 9328836660) (lf 4899086345) (lf 4899086345)) (node (lf 11068262641749675245580) (lf 8412616103305648078876) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 116554273046612) (lf 114912724033677) (lf 114912724033677)) (node (lf 3318163) (lf 6789194534027151147028) (lf 3318163) (lf 3318163))) (node (node (lf 3422724115) (lf 1080973871060746312) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930791) (lf 1026915279752052780) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882073) (lf 6789068426640514777096) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375413) (lf 6272613645666841002010) (lf 3375413) (lf 3375413))) (node (node (lf 32437673631771) (lf 1080992562758418538) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564847) (lf 1117019159478976564) (lf 1564847) (lf 1564847)) (node (lf 135805189808295) (lf 7453277314084833198088) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 7453277330577507614758) (lf 3490139) (lf 3490139))) (node (node (lf 55528357404677) (lf 1035937872303685656) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120453701) (lf 1053944574500323386) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 6789149493632830849036) (lf 1974385) (lf 1974385)) (node (lf 125353386082328) (lf 7969930297422576746566) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 1106053) (lf 918820095219302428) (lf 1106053) (lf 1106053)) (node (lf 3288653861) (lf 136347495612440) (lf 3288653861) (lf 3288653861)) (node (lf 99135754527527676485877828) (lf 8855355999663247949896) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 811059) (lf 5903633724897170210836) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 100064886964278) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 8634112140179386712092) (lf 3154468903) (lf 3154468903)) (node (lf 16174948553) (lf 131948912263254) (lf 16174948553) (lf 16174948553)) (node (lf 3293455) (lf 5903651740395191353366) (lf 3293455) (lf 3293455))) (node (node (lf 83418980840616371656237060) (lf 1053958868151468043) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9076653869361651925142) (lf 900822184887795764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564335777) (lf 7969669054559328321544) (lf 14564335777) (lf 14564335777)) (node (lf 3178821) (lf 7010591495007622332442) (lf 3178821) (lf 3178821))) (node (node (lf 88521223348365) (lf 900814488306286616) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 8633995060882726027318) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 8781541966586139164680) (lf 66527500738633) (lf 66527500738633)) (node (lf 3285391) (lf 7453313361573549899818) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 819749699509993516) (lf 872488965) (lf 872488965)) (node (lf 3825606665) (lf 7379472334386467536924) (lf 3825606665) (lf 3825606665)) (node (lf 972888033719779464) (lf 1035937872303833160) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986667575) (lf 7305604288900155785236) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433739) (lf 954865384912748602) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 7379517379178834346028) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1117019159478976602) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277083) (lf 6789140491931134230550) (lf 3277083) (lf 3277083))) (node (node (lf 100065692762246) (lf 125351037190155) (lf 100065692762246) (lf 100065692762246)) (node (lf 16644513974) (lf 112156226453556) (lf 16644513974) (lf 16644513974)) (node (lf 57731139018789) (lf 7674566185375712411656) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375437) (lf 882793494874718240) (lf 3375437) (lf 3375437))) (node (node (lf 1297054836638056464) (lf 6040223768) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 117111478853827) (lf 1080963973643976758) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407411962059) (lf 7305577262904345001996) (lf 131407411962059) (lf 131407411962059)) (node (lf 3449251) (lf 855785091249979448) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 1080958477897957420) (lf 13221666949) (lf 13221666949)) (node (lf 129205167022243) (lf 8633895967397272535068) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905708208312) (lf 7453223277486374420500) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 11879456909) (lf 109960223178824) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 8412616112101741101100) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 5903588682303826657288) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408169) (lf 855766399552307222) (lf 3408169) (lf 3408169))) (node (node (lf 31337759285257) (lf 1117018059967332359) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816283967642) (lf 131948912230452) (lf 102816283967642) (lf 102816283967642)) (node (lf 56631493189671) (lf 7305658325498614562824) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 792723701350400036) (lf 3359063) (lf 3359063))) (node (node (lf 12013854883) (lf 102260353220632) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8412616119798322495546) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 6272613637970259607564) (lf 62129856929895) (lf 62129856929895)) (node (lf 109960223064088) (lf 891817186803892286) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 900799099506311300) (lf 125353654517812) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 9150485866255372320796) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1080980466318360660) (lf 5436465227) (lf 5436465227)) (node (lf 3383707) (lf 7453313349478921994260) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 112159514902604) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 1080958476085837868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426767385) (lf 7453151213295266594824) (lf 66526426767385) (lf 66526426767385)) (node (lf 3506485) (lf 7305631313796454940698) (lf 3506485) (lf 3506485))) (node (node (lf 85772310036618) (lf 1117024658043895920) (lf 85772310036618) (lf 85772310036618)) (node (lf 12819292335) (lf 7379535399074901999670) (lf 12819292335) (lf 12819292335)) (node (lf 1108012517094375590) (lf 7453313342881852227592) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375461) (lf 7305739406784581795878) (lf 3375461) (lf 3375461))) (node (node (lf 1026915284114751620) (lf 112156226453528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 1080966172667232314) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584211025) (lf 7453250294686092181516) (lf 7584211025) (lf 7584211025)) (lf 126453166161944))))) (node (node (node (node (node (lf 155653) (lf 131950724382744) (lf 155653) (lf 155653)) (node (lf 3154436131) (lf 116554273030168) (lf 3154436131) (lf 3154436131)) (node (lf 57729259986953) (lf 9150611983537613340730) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454063665) (lf 792710507210866700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 106507) (lf 131948911951879) (lf 106507) (lf 106507)) (node (lf 11611234445) (lf 8855392004271011168284) (lf 11611234445) (lf 11611234445)) (node (lf 7449731143) (lf 1080980466318393428) (lf 7449731143) (lf 7449731143)) (node (lf 3326217) (lf 7453367392674450538516) (lf 3326217) (lf 3326217))) (node (node (lf 14161207443) (lf 1080976068271767563) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 9150620983040286703660) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026697) (lf 5903633718300100444168) (lf 136903762026697) (lf 136903762026697)) (node (lf 3359035) (lf 6272640667264605274138) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236565) (lf 837755296490422296) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752191664) (lf 9150422830154240180278) (lf 12752191664) (lf 12752191664)) (node (lf 57731273498697) (lf 7453340364479616499720) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539301) (lf 8781478932684030279718) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1138823) (lf 85771235835932) (lf 1138823) (lf 1138823)) (node (lf 3288653833) (lf 136347495645208) (lf 3288653833) (lf 3288653833)) (node (lf 110514274869385) (lf 8486457146985404858440) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023603) (lf 7010438369321756573716) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 1053942377423388726) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 819749693805723692) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1117018059967332438) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 7305604289999667413014) (lf 3162391) (lf 3162391))) (node (node (lf 116558702747794) (lf 1117009265149542484) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825655861) (lf 1080966172666970164) (lf 3825655861) (lf 3825655861)) (node (lf 7181492323) (lf 6789095448238279049224) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 855768598575562778) (lf 3162439) (lf 3162439))) (node (node (lf 87971467526284) (lf 1026915279751708696) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161633475) (lf 8634031089679745056822) (lf 14161633475) (lf 14161633475)) (node (lf 7584161865) (lf 8781623031379431981064) (lf 7584161865) (lf 7584161865)) (node (lf 3482023) (lf 1071950177185366058) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 918828887084204043) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786848186376) (lf 9150359765465805717532) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 58829174317131) (lf 8634103157169387765832) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023607) (lf 6125039689778361270292) (lf 2023607) (lf 2023607))) (node (node (lf 2214731789) (lf 1053944576715079738) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 7379535393577343860780) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522401300) (lf 9150621013826612281444) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3490077) (lf 7969741119849947774998) (lf 3490077) (lf 3490077))) (node (node (lf 31337759301653) (lf 131950455947354) (lf 31337759301653) (lf 31337759301653)) (node (lf 1414164371814629418) (lf 116554004594740) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789637) (lf 6789140484234552836104) (lf 15369789637) (lf 15369789637)) (node (lf 3178833) (lf 972865487422292000) (lf 3178833) (lf 3178833))) (node (node (lf 1319069) (lf 136347495333912) (lf 1319069) (lf 1319069)) (node (lf 125908377215173) (lf 9150611981338590085174) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 8781316788803793485836) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 891813888269008952) (lf 3219847) (lf 3219847)))) (node (node (node (lf 319495) (lf 109960223064116) (lf 319495) (lf 319495)) (node (lf 8633913991695749628042) (lf 8412553052910864777244) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495237412451287052) (lf 1117004865827684428) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16510730430) (lf 7969741118750436147220) (lf 16510730430) (lf 16510730430))) (node (node (lf 11879587985) (lf 1026930675532202056) (lf 11879587985) (lf 11879587985)) (node (lf 837769598262853778) (lf 8855355984270085161004) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12618104419007622332438) (lf 630578721601978376) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3309867) (lf 7969885235038023893014) (lf 3309867) (lf 3309867))) (node (node (lf 48932092911641) (lf 1053968765970890854) (lf 48932092911641) (lf 48932092911641)) (node (lf 1432179319744348190) (lf 131948912263220) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 108203214755541699262988326) (lf 8781397851398063046664) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178841) (lf 882795693897973796) (lf 3178841) (lf 3178841))) (node (node (lf 1351717) (lf 1080966172666970136) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 8412634134196832010298) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175194347) (lf 7453205258689818394636) (lf 16175194347) (lf 16175194347)) (node (lf 116553869885451) (lf 7674755369545411149892) (lf 116553869885451) (lf 116553869885451))))) (node (node (node (node (lf 155659) (lf 774704906874748956) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 1080980466318344216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 9150666026733141884986) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507191877809) (lf 882782499758440460) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1155211) (lf 136348502523956) (lf 1155211) (lf 1155211)) (node (lf 11611185293) (lf 1053928081825906716) (lf 11611185293) (lf 11611185293)) (node (lf 101553901283135817486237712) (lf 8855473099850629562452) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260685) (lf 7674737328758622568468) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 1117004865827602443) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 900819985864507444) (lf 105015642841255) (lf 105015642841255)) (node (lf 190221619183642) (lf 6493929528659879837704) (lf 190221619183642) (lf 190221619183642)) (node (lf 3522875) (lf 7453232287984164061210) (lf 3522875) (lf 3522875))) (node (node (lf 1279039888305635348) (lf 1026906483658555416) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12349472928) (lf 900819987072614454) (lf 12349472928) (lf 12349472928)) (node (lf 7584161895) (lf 7674728314962298044424) (lf 7584161895) (lf 7584161895)) (node (lf 3359083) (lf 7969885243834116915238) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 1053928084040663068) (lf 1204363) (lf 1204363)) (node (lf 7046750217) (lf 1053968763756265496) (lf 7046750217) (lf 7046750217)) (node (lf 119311039013061) (lf 109957203279944) (lf 119311039013061) (lf 119311039013061)) (node (lf 135255098540210) (lf 7969669061156398088212) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 253969) (lf 1080963975456096310) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 954857684640104492) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 1080992560946430038) (lf 5839151171) (lf 5839151171)) (node (lf 3293463) (lf 6125039690877872898070) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 126452897726550) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 109956934729780) (lf 8120639543) (lf 8120639543)) (node (lf 15772475619) (lf 7674539163777948139528) (lf 15772475619) (lf 15772475619)) (node (lf 3293511) (lf 738678306798600224) (lf 3293511) (lf 3293511))) (node (node (lf 2080595991) (lf 1116987273641295896) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1026920777310191670) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098570) (lf 6051198665889813790732) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473779) (lf 7674728336952530599984) (lf 3473779) (lf 3473779)))) (node (node (node (lf 10000343173) (lf 94564040146955) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 1026906483658752028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 8855473093253559795784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032761) (lf 7010483405318030360596) (lf 8121032761) (lf 8121032761))) (node (node (lf 3288473609) (lf 1116994971498381370) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 8633913990591875072044) (lf 16174686353) (lf 16174686353)) (node (lf 119311307415701) (lf 8855491124144743727206) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244321) (lf 7305703369191469744150) (lf 3244321) (lf 3244321))) (node (node (lf 48930482233367) (lf 136348770959450) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276715) (lf 1053958868151468084) (lf 105015911276715) (lf 105015911276715)) (node (lf 125909249589412) (lf 7674584199774221926408) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342673) (lf 747687705076613156) (lf 3342673) (lf 3342673))) (node (node (lf 2885984291) (lf 100061329932312) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 8855491097756464660534) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974477) (lf 6272586616372495335436) (lf 1974477) (lf 1974477)) (node (lf 85770966892568) (lf 7969930289725995352120) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1368199) (lf 112159514787892) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 7822320292945868685340) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 9150621000632472748108) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195139) (lf 7305676346494193844244) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 1053952271081603083) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 8855392013067104190508) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603545) (lf 6124985639985762959368) (lf 48934106603545) (lf 48934106603545)) (node (lf 3506477) (lf 936831192845123606) (lf 3506477) (lf 3506477))) (node (node (lf 84628054252196339615170568) (lf 1117019159478976523) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564859) (lf 1117018059967332404) (lf 1564859) (lf 1564859)) (node (lf 135805726941383) (lf 7969759126551875895304) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 972867686445547556) (lf 3391835) (lf 3391835))) (node (node (lf 6778363941) (lf 109956934729752) (lf 6778363941) (lf 6778363941)) (node (lf 126457260597382) (lf 8855392020763685584954) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040943791) (lf 7969732107153134878732) (lf 16040943791) (lf 16040943791)) (node (lf 9060433944) (lf 936856481612562500) (lf 9060433944) (lf 9060433944))))) (node (node (node (node (lf 548883) (lf 837755301926486044) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 126450683002904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 8412634141893413404744) (lf 48933703852041) (lf 48933703852041)) (node (lf 974931) (lf 936825695286984716) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 900819990092513334) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8486529180390187106332) (lf 3288719399) (lf 3288719399)) (node (lf 14027432137) (lf 9150666041026793046100) (lf 14027432137) (lf 14027432137)) (node (lf 3211535) (lf 7969930269934786052116) (lf 3211535) (lf 3211535))) (node (node (lf 46732801187861) (lf 116557561413716) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 1053942375476805684) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777873) (lf 7305586267904576503816) (lf 1777873) (lf 1777873)) (node (lf 3309887) (lf 7453250302382673575962) (lf 3309887) (lf 3309887))) (node (node (lf 88521223397525) (lf 1116978477548142616) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 8855337975369133785142) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642341) (lf 7674737322161552801800) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506539) (lf 7674638261661448142890) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597587) (lf 1116978477548142603) (lf 1597587) (lf 1597587)) (node (lf 3825508361) (lf 1117021358502264856) (lf 3825508361) (lf 3825508361)) (node (lf 972891882211819716) (lf 1080973869248593992) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121147447) (lf 6789095454835348815892) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 900822189384204346) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1053936877918650412) (lf 12819226791) (lf 12819226791)) (node (lf 116562394103954) (lf 1117018059967332442) (lf 116562394103954) (lf 116562394103954)) (node (lf 3522841) (lf 7969714098252183502870) (lf 3522841) (lf 3522841))) (node (node (lf 84023517438318590189256710) (lf 131950724382806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 66524279119897) (lf 1053952271081603124) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876069) (lf 6789122469836043321352) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 792721502327144480) (lf 3162443) (lf 3162443))) (node (node (lf 18144022470681) (lf 112155286732824) (lf 18144022470681) (lf 18144022470681)) (node (lf 97926090784102505085681668) (lf 1026920777310224438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040943819) (lf 6789068428839538032652) (lf 16040943819) (lf 16040943819)) (node (lf 3375481) (lf 936845486496284720) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 1035922479140667403) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 1116978477548339228) (lf 129205167038635) (lf 129205167038635)) (node (lf 128656485138570) (lf 9150666034429723279432) (lf 128656485138570) (lf 128656485138570)) (node (lf 16712122584) (lf 7674566191972782178324) (lf 16712122584) (lf 16712122584))) (node (node (lf 5436219409) (lf 954873081225707592) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 7822320301741961707564) (lf 3959857203) (lf 3959857203)) (node (lf 117112082825364) (lf 5460866824533992112136) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227943) (lf 7969822184643240591382) (lf 3227943) (lf 3227943))) (node (node (lf 18143619751945) (lf 1053967664244621323) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454634) (lf 125351037157428) (lf 104466155454634) (lf 104466155454634)) (node (lf 61029942616103) (lf 6494001586253917896712) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 6789194542823244169252) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 1116992771199516696) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 7822320309438543102010) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1679533) (lf 7305604284502109274124) (lf 1679533) (lf 1679533)) (node (lf 100064618266648) (lf 1071957873766760504) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 4899151881) (lf 6040223755) (lf 4899151881) (lf 4899151881)) (node (lf 1351106279510458380) (lf 8486403079600620503068) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027432077) (lf 1026937269984608340) (lf 14027432077) (lf 14027432077)) (node (lf 3350935) (lf 7453277320681902964756) (lf 3350935) (lf 3350935))) (node (node (lf 5570207763) (lf 1117002667811340360) (lf 5570207763) (lf 5570207763)) (node (lf 34638441930775) (lf 1035922479141011500) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426865737) (lf 7010429355525432049672) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391797) (lf 6789122479731647971354) (lf 3391797) (lf 3391797))) (node (node (lf 50031738724379) (lf 1117021359509012586) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309487) (lf 1080992560946430004) (lf 105015911309487) (lf 105015911309487)) (node (lf 1108016365720846534) (lf 7969786148149640167432) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539291) (lf 792724800862027814) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565637) (lf 1053952271081603096) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 1080966172667199546) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211049) (lf 7453232280287582666764) (lf 7584211049) (lf 7584211049)) (node (lf 125351036649483) (lf 936857581124190278) (lf 125351036649483) (lf 125351036649483))))) (node (node (node (node (lf 1138821) (lf 954848888546885643) (lf 1138821) (lf 1138821)) (node (lf 3825524773) (lf 125351037190168) (lf 3825524773) (lf 3825524773)) (node (lf 99135754527527676485877768) (lf 9150503904843137646664) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 679987) (lf 6124994653782087483412) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 100064886997046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 8855473069064303984668) (lf 4228243499) (lf 4228243499)) (node (lf 14027399313) (lf 136347495645270) (lf 14027399313) (lf 14027399313)) (node (lf 3326223) (lf 6125012669280108625942) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670547) (lf 1080980467862077524) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 918836583665713204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14497218720) (lf 675614717875765256) (lf 14497218720) (lf 14497218720)) (node (lf 3195205) (lf 7453313352777456877594) (lf 3195205) (lf 3195205))) (node (node (lf 720662262378037388) (lf 918828887084204056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 8855355989767643299894) (lf 15235326147) (lf 15235326147)) (node (lf 8121032805) (lf 7969903241739952013320) (lf 8121032805) (lf 8121032805)) (node (lf 3309935) (lf 828755796904312874) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409359877) (lf 837764098019508268) (lf 1409359877) (lf 1409359877)) (node (lf 7046897713) (lf 7527046286976412385308) (lf 7046897713) (lf 7046897713)) (node (lf 972891882211819656) (lf 1053952271081750600) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2040055) (lf 7453178241490100633620) (lf 2040055) (lf 2040055))) (node (node (lf 1433735) (lf 102263910219834) (lf 1433735) (lf 1433735)) (node (lf 3288719405) (lf 819749696221659180) (lf 3288719405) (lf 3288719405)) (node (lf 1531272257522516036) (lf 1080992560946430042) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293467) (lf 7969732112650693017622) (lf 3293467) (lf 3293467))) (node (node (lf 10134634630) (lf 125353654517850) (lf 10134634630) (lf 10134634630)) (node (lf 1531963) (lf 1026932871938015284) (lf 1531963) (lf 1531963)) (node (lf 1603338648727339076) (lf 7969714090555602108424) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440973) (lf 7674737335355692335136) (lf 3440973) (lf 3440973))) (node (node (lf 1297054836638023696) (lf 125351036878872) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125907571876035) (lf 1116992771199811638) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411962027) (lf 7453151215494289850380) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473785) (lf 7305793459875714990136) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221798021) (lf 1116987273641295883) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 8855256896282189807644) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 112156226535500) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711876792) (lf 7674584206371291693076) (lf 16711876792) (lf 16711876792))) (node (node (lf 14026940557) (lf 109960491614280) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 8486403088396713525292) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419557713788998) (lf 6124949611188743929864) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3457321) (lf 7305793441184017317910) (lf 3457321) (lf 3457321))) (node (node (lf 48929945329673) (lf 1117018060974129252) (lf 48929945329673) (lf 48929945329673)) (node (lf 855786745484361882) (lf 136347495612468) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 65428391780423) (lf 7453232278088559411208) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408215) (lf 7305739405685070168100) (lf 3408215) (lf 3408215))) (node (node (lf 15235080355) (lf 102260621656088) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 8486403096093294919738) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 6789122472035066576908) (lf 61030076833871) (lf 61030076833871)) (node (lf 109960491499544) (lf 972881980096708670) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 900799099506311300) (lf 126453166161972) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 9150503880653881835548) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1117009263874195540) (lf 5436465223) (lf 5436465223)) (node (lf 3178761) (lf 7969822183543728963604) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 1026932871938015243) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1116987273641672748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 7674512142180183867400) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522869) (lf 7453205266386399789082) (lf 3522869) (lf 3522869))) (node (node (lf 102265051635850) (lf 1117024658312331376) (lf 102265051635850) (lf 102265051635850)) (node (lf 12819308721) (lf 7527109351664846848054) (lf 12819308721) (lf 12819308721)) (node (lf 1108016365720617126) (lf 7674674271766769500168) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391845) (lf 7453313359374526644262) (lf 3391845) (lf 3391845))) (node (node (lf 125355399856260) (lf 1026932871938015256) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874311) (lf 1116994970223067194) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584210993) (lf 7969759128750899150860) (lf 7584210993) (lf 7584210993)) (lf 128649974185995))))) (node (node (node (node (node (lf 286725) (lf 136347495104519) (lf 286725) (lf 286725)) (node (lf 3691307043) (lf 1026937269984591896) (lf 3691307043) (lf 3691307043)) (node (lf 48933703852101) (lf 9150620990736868098106) (lf 48933703852101) (lf 48933703852101)) (node (lf 7583965233) (lf 828739304229896204) (lf 7583965233) (lf 7583965233))) (node (node (lf 221195) (lf 131950455947316) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 9150539909450900865052) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1117009263874228308) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 7674728321559367811092) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 1080976070084001868) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 8855491092258906521644) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 6051207670890045292552) (lf 16711885001) (lf 16711885001)) (node (lf 3391803) (lf 6789149501329412243482) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236557) (lf 900805692213133336) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752191648) (lf 7527172402059630149686) (lf 12752191648) (lf 12752191648)) (node (lf 7047274597) (lf 7674701293364533772296) (lf 7047274597) (lf 7047274597)) (node (lf 3359079) (lf 855775195645329446) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204359) (lf 1026906486276390940) (lf 1204359) (lf 1204359)) (node (lf 7046832167) (lf 1053967664244621336) (lf 7046832167) (lf 7046832167)) (node (lf 119311039013063) (lf 8634031099575349706824) (lf 119311039013063) (lf 119311039013063)) (node (lf 1859795) (lf 7231799298206673846292) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 1053942375476805643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 837764092583641132) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1053968763756265558) (lf 5839167571) (lf 5839167571)) (node (lf 3211543) (lf 7453178242589612261398) (lf 3211543) (lf 3211543))) (node (node (lf 116558232961156) (lf 9060434006) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772813337) (lf 1116994970222805044) (lf 31339772813337) (lf 31339772813337)) (node (lf 15504023779) (lf 7010456377123196321800) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 7305793443383040573466) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 1035922479140667416) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 8855392018564662329398) (lf 15235375299) (lf 15235375299)) (node (lf 8121032777) (lf 5534689831825006821388) (lf 8121032777) (lf 8121032777)) (node (lf 3359091) (lf 828759095439196208) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 954857684640038923) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 900805692213329948) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 8855464086054305038408) (lf 50032947060803) (lf 50032947060803)) (node (lf 16577781943) (lf 6272613642368306118676) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 1080966174210916410) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 7527109346167288709164) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 8855491123045232099428) (lf 119311307530437) (lf 119311307530437)) (node (lf 3522845) (lf 747680008495218710) (lf 3522845) (lf 3522845))) (node (node (lf 48929945346069) (lf 131948912263179) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414164371814629402) (lf 116554273030196) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789605) (lf 7231862342004387381256) (lf 15369789605) (lf 15369789605)) (node (lf 3211601) (lf 6494001601647080685604) (lf 3211601) (lf 3211601))) (node (node (lf 1319057) (lf 837769590141796376) (lf 1319057) (lf 1319057)) (node (lf 117111478853765) (lf 8634112154473037873206) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925325) (lf 5682272791614206427148) (lf 1925325) (lf 1925325)) (node (lf 3416479) (lf 8781541992974418231352) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 109955995041803) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8855274910680699322396) (lf 1417261) (lf 1417261)) (node (lf 1495239061920055308) (lf 1117004865827717196) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 991345) (lf 747678908983590932) (lf 991345) (lf 991345))) (node (node (lf 14027071633) (lf 1035937874518523976) (lf 14027071633) (lf 14027071633)) (node (lf 1387139475112869924) (lf 9150503889449974857772) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1777753) (lf 5534689829625983565832) (lf 1777753) (lf 1777753)) (node (lf 3375405) (lf 891795196571336726) (lf 3375405) (lf 3375405))) (node (node (lf 48932092846089) (lf 1080990361923141643) (lf 48932092846089) (lf 48932092846089)) (node (lf 11732412989545260630046) (lf 136347495645236) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407143526599) (lf 6494019600652427411464) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227993) (lf 7674737337554715590692) (lf 3227993) (lf 3227993))) (node (node (lf 55528357404707) (lf 1116994970222805016) (lf 55528357404707) (lf 55528357404707)) (node (lf 109964519030918) (lf 9150503897146556252218) (lf 109964519030918) (lf 109964519030918)) (node (lf 16175194343) (lf 7674566187574735667212) (lf 16175194343) (lf 16175194343)) (node (lf 116557561364504) (lf 909834883848290372) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 286731) (lf 774704907143184412) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 1117009263874179096) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 7822338331533634011208) (lf 48933166948361) (lf 48933166948361)) (node (lf 16174948529) (lf 7674737324360576057356) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269899) (lf 136347495333899) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 1080949679992782876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226540220432) (lf 9150621005030519259220) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3293453) (lf 7969885233938512265236) (lf 3293453) (lf 3293453))) (node (node (lf 29139004497941) (lf 1117004867103031372) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 100061329932340) (lf 105015642841239) (lf 105015642841239)) (node (lf 190221619118106) (lf 6789077433839769534472) (lf 190221619118106) (lf 190221619118106)) (node (lf 3211583) (lf 7969741122048971030554) (lf 3211583) (lf 3211583))) (node (node (lf 1279039888305635340) (lf 1035913683047514136) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 8412616117599299239990) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 7969876220142187741192) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391851) (lf 891803992664358950) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 1080949681536499740) (lf 1335435) (lf 1335435)) (node (lf 3825606693) (lf 1080990361923141656) (lf 3825606693) (lf 3825606693)) (node (lf 114912455598217) (lf 1026930672914841672) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023543) (lf 675621314945531924) (lf 2023543) (lf 2023543))) (node (node (lf 385055) (lf 1116992772206690358) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 94563771777068) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 1117021358502264918) (lf 5839151123) (lf 5839151123)) (node (lf 3326231) (lf 6789122477532624715798) (lf 3326231) (lf 3326231))) (node (node (lf 47830836387863) (lf 126450683002891) (lf 47830836387863) (lf 47830836387863)) (node (lf 66524279136281) (lf 109957203165236) (lf 66524279136281) (lf 66524279136281)) (node (lf 15772442819) (lf 7969687068957837836296) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 6789149504627947126816) (lf 3342663) (lf 3342663))) (node (node (lf 4228112411) (lf 100059182432280) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1053942375477067830) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098538) (lf 6124985642184786214924) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506547) (lf 882802290967740464) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074084997) (lf 94567328858156) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 1035913683047710748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112163810721930) (lf 9150620998433449492552) (lf 112163810721930) (lf 112163810721930)) (node (lf 66527500640313) (lf 7231844334202947633172) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5435957257) (lf 918844284206678088) (lf 5435957257) (lf 5435957257)) (node (lf 1080961229026328720) (lf 8855274919476792344620) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761551708356) (lf 9150639029324633423974) (lf 118761551708356) (lf 118761551708356)) (node (lf 3277089) (lf 7969786155846221561878) (lf 3277089) (lf 3277089))) (node (node (lf 31337759301641) (lf 1035953267681312868) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911276699) (lf 1080980466318344244) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 7969732104954111623176) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7453250307880231714852) (lf 3375445) (lf 3375445))) (node (node (lf 2886000675) (lf 100061598367768) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 9150639002936354357302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974445) (lf 6789095450437302304780) (lf 1974445) (lf 1974445)) (node (lf 85771235328024) (lf 936849884542795832) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1630343) (lf 116553870114827) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 900805693153017884) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 9150639015030982262860) (lf 13758980237) (lf 13758980237)) (node (lf 3227907) (lf 7453250299084138692628) (lf 3227907) (lf 3227907))) (node (node (lf 1543675923) (lf 1053952273296474184) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112755220) (lf 9150539918246993887276) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426882121) (lf 6272559592575707807752) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522861) (lf 972859989864153110) (lf 3522861) (lf 3522861))) (node (node (lf 84628054252200188107194376) (lf 1117019160754192486) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 1053968763756265524) (lf 12819292335) (lf 12819292335)) (node (lf 135805726941351) (lf 6789194527430081380360) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 6789167522324991524902) (lf 3440987) (lf 3440987))) (node (node (lf 6778429477) (lf 109957203165208) (lf 6778429477) (lf 6778429477)) (node (lf 126457193447558) (lf 9150539925943575281722) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911023) (lf 738667311682322444) (lf 16040911023) (lf 16040911023)) (node (lf 9328869400) (lf 972885278631592004) (lf 9328869400) (lf 9328869400))))) (node (node (node (node (lf 548899) (lf 900805696441352220) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 128649974693912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 8486421118188385828936) (lf 57729796874249) (lf 57729796874249)) (node (lf 974899) (lf 972854492306014220) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 918834388870463542) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 8855464061865049227292) (lf 4228259887) (lf 4228259887)) (node (lf 16174948557) (lf 125351037190230) (lf 16174948557) (lf 16174948557)) (node (lf 3244303) (lf 936830093333495828) (lf 3244303) (lf 3244303))) (node (node (lf 83417800140907063963435012) (lf 1026937272333533268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 1080963973643681844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777825) (lf 7453160220494521352200) (lf 1777825) (lf 1777825)) (node (lf 3350935) (lf 765696606027989018) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 94561490010136) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 9150485880549023481910) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 7969885227341442498568) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539307) (lf 7969786166841337839658) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 1597603) (lf 1597603)) (node (lf 7046897701) (lf 1117024657037197336) (lf 7046897701) (lf 7046897701)) (node (lf 7969930299079227113608) (lf 1117002666804428872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986798679) (lf 7010456383720266088468) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 918836583665713163) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1080958476085526572) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1053968763756265562) (lf 1744981) (lf 1744981)) (node (lf 3195163) (lf 720658410730946582) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546404981246148614) (lf 136348502523990) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120639513) (lf 1080973869248479284) (lf 8120639513) (lf 8120639513)) (node (lf 57731139264581) (lf 7231844327605877866504) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195211) (lf 828750299346173984) (lf 3195211) (lf 3195211))) (node (node (lf 10625473221738958618640) (lf 116553870114840) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926681079912863791333380) (lf 1035927976699183158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 7010429357724455305228) (lf 16040943787) (lf 16040943787)) (node (lf 3408249) (lf 972874283515314224) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221601413) (lf 1053936877918584843) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 7379517370382741323804) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 954875277229064268) (lf 1679437) (lf 1679437)) (node (lf 16712122552) (lf 7969714097152671875092) (lf 16712122552) (lf 16712122552))) (node (node (lf 9731940489) (lf 954873077803057163) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 900814489246040108) (lf 3557187619) (lf 3557187619)) (node (lf 118761551593620) (lf 5534653800828964536328) (lf 118761551593620) (lf 118761551593620)) (node (lf 3260711) (lf 828744801788035094) (lf 3260711) (lf 3260711))) (node (node (lf 31338296188949) (lf 1080989262411497483) (lf 31338296188949) (lf 31338296188949)) (node (lf 104466155454618) (lf 126450683002932) (lf 104466155454618) (lf 104466155454618)) (node (lf 57731273252903) (lf 6789149491433807593480) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 7453277329477995986980) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 900822184887795736) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 900822185827434554) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080992568731861164) (lf 7453178237092054122508) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 100064886702104) (lf 882809987549134910) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 79791760533807327459983364) (lf 9328869428) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351104630041640972) (lf 8633977032190565351452) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13758931085) (lf 1035944469373567060) (lf 13758931085) (lf 13758931085)) (node (lf 3482023) (lf 7969786154746709934100) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 1117002666804314123) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 1080958476085805100) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972287513) (lf 7231790284410349322248) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424565) (lf 7010483408616565243930) (lf 3424565) (lf 3424565))) (node (node (lf 85231410240267290920763402) (lf 1117021358502264843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 1117021358502264884) (lf 12819325111) (lf 12819325111)) (node (lf 1108016365720846502) (lf 792708308187611144) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 7010591501604692099110) (lf 3318163) (lf 3318163))) (node (node (lf 94569074278532) (lf 1080973869248479256) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259987013) (lf 1116994970223034426) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913489) (lf 747674510937079820) (lf 62129856913489) (lf 62129856913489)) (node (lf 125353654517784) (lf 972886378143219782) (lf 125353654517784) (lf 125353654517784))))) (node (node (node (node (lf 1204357) (lf 954848892238331932) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 126450683035672) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527527676485861384) (lf 954873077937373256) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1666396739890462770) (lf 6272568606372032331796) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 95118293082253) (lf 1035927976698888203) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 9150620974244193681436) (lf 7449468971) (lf 7449468971)) (node (lf 132505178546321) (lf 1035953265466703958) (lf 132505178546321) (lf 132505178546321)) (node (lf 3195157) (lf 6272586621870053474326) (lf 3195157) (lf 3195157))) (node (node (lf 117108525670533) (lf 1080980468130512980) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 102260353220660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 8781325793804024987656) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 7969822186842263846938) (lf 3227973) (lf 3227973))) (node (node (lf 87971467575444) (lf 954857684640038936) (lf 87971467575444) (lf 87971467575444)) (node (lf 13624729795) (lf 9150503894947532996662) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 7969930263337716285448) (lf 7047258185) (lf 7047258185)) (node (lf 3342703) (lf 882798992432857130) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483101701) (lf 900814492534374444) (lf 2483101701) (lf 2483101701)) (node (lf 7046832137) (lf 7822194192156302082076) (lf 7046832137) (lf 7046832137)) (node (lf 972891882211803272) (lf 1080973869248626760) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16712130791) (lf 7674539170375017906196) (lf 16712130791) (lf 16712130791))) (node (node (lf 95667176423558) (lf 102263910252602) (lf 95667176423558) (lf 95667176423558)) (node (lf 3288702993) (lf 8412535047308448284716) (lf 3288702993) (lf 3288702993)) (node (lf 1531272257522515988) (lf 1117021358502264922) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3375389) (lf 738672809240461334) (lf 3375389) (lf 3375389))) (node (node (lf 12215050374) (lf 126450683035659) (lf 12215050374) (lf 12215050374)) (node (lf 34638576115739) (lf 1053954470104891444) (lf 34638576115739) (lf 34638576115739)) (node (lf 1603338648727339044) (lf 720650714149552136) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457357) (lf 7969885240535582031904) (lf 3457357) (lf 3457357))) (node (node (lf 1297054836503805968) (lf 126450682724376) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 117111747289283) (lf 8486529194683838267446) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411765419) (lf 7674512144379207122956) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506553) (lf 882806689014251576) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1105927) (lf 1116987274916986924) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 9150404801462079504412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 1026932871938097228) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023663) (lf 7969732111551181389844) (lf 2023663) (lf 2023663))) (node (node (lf 10805715081) (lf 109960491647048) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 8633977040986658373676) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557713788950) (lf 6493884492663606050824) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3522857) (lf 7674728322658879438870) (lf 3522857) (lf 3522857))) (node (node (lf 48932092846101) (lf 1117018059967332363) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564735) (lf 125351037190196) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 7674593206973476683784) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 828752498369429540) (lf 3424599) (lf 3424599))) (node (node (lf 12013887651) (lf 1026922976333217816) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 8633977048683239768122) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 7010483400919983849484) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 112159246352408) (lf 7674737355146901635140) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 109960357789828) (lf 128651921014836) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879686315) (lf 954848888949997596) (lf 11879686315) (lf 11879686315)) (node (lf 7449747535) (lf 1026937269984641108) (lf 7449747535) (lf 7449747535)) (node (lf 3211529) (lf 828743702276407316) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 1026932874555457612) (lf 14161191059) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 8855464070661142249516) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691900403601361141784) (lf 7969660047360073564168) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3359031) (lf 7674566195271317061658) (lf 3359031) (lf 3359031))) (node (node (lf 837755303000948874) (lf 774704900767711256) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819308705) (lf 8412553067204515938358) (lf 12819308705) (lf 12819308705)) (node (lf 9076870067985174806694) (lf 7969822176946659196936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 7674674288259443916838) (lf 3424613) (lf 3424613))) (node (node (lf 1026915284114751620) (lf 1035940071326973976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 8486529196882861523002) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 765688909446594572) (lf 62129856716849) (lf 62129856716849)) (lf 128652189450264))))))
set_option maxRecDepth 524288 in
private def p31828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x410a055c08d0155029e04680a6842301b410844538126114a10cc06d043108560368214842701b4109421780da085a132c09104c90976048825c84bf024412f426181220982805c0912015098e0488262a01f0244807408180d20202052c08d0149028e04680a281530234054407d80d201f27ffc08f1ffd05ee047817a82ff023c0bf43eb80de0faa1f6c06f07d9449631f8654a2470e7c1f35017809e405a80ec0512039444e0cd9112a2430ae405f511f82c606e288ec08701e206140bb511b8a5e00e288cc0f90275445e13b91158df21bae3d286ea827f01ac09f511381b2394e04680a50baa028a09dc06b027537966f28187030a36f26f2cde50312394a354c06b0d511c56388836687df01bc1f747118eee1c5236ac6d50f661c42888c085018e09bc0228098a21f03bc0a08132a01b00dc1eb4ac98122403234cc069009e01f2059c69901652b1e5648449158d1b5e02580690dad43ee0279020a06f013c81b508d81d202fa354c6a9027504f6035813d0d53007c846408380a2020a351c79b0d451a5e03080b300c21a5c3d986a921f604ca886c5190711442e04490c4a1ff1c9433e467580c2022c33a90fe8e6f1f1439b50ad81220a9c05f445181261142394c0b3215a04d2349c0b30d261a5c3e187b30cfa1ca403b800907bd44262ff8490a20f01b415480bea20b102c24551038076027287fc47b00c20e5487f510180c243fe1ff83e0a1fb1d14246469d8d3a02ca87dc2f1042143e63408748a1bf052486f47c78d2602ca3d4c7c70f52187a87bc6c9037943d63cd86cf037143ce0308041082201da389c79b0e251b963bb86e4a1e301ac09e471f8f661c7a84dc0f921351cbe38b872ea1df420c867428180aa0a04876c1d303ed1a5634a80b2a1430d0405990a102ed40560598491202a1a4a875d0cb036d42a60e890a8a1d301640e881f6a1cf192419d50e580c2030c04c807721c71a04345424d868209323d1c06d0f454386044824c8e0f1f1c38350df80c2032c0d481b7026642bc36650dd80d2013484650d380d2434a86dc74d0e2e1a42347c6e50eee1a3a85fc08d01b60a1c85f50d98552084236ec6f90f4a1b7233cc6790ead1e8e15487a28edb1f1c3b647b98f761ee234dc69b01651d463e38750a1af0b5417450d585aa0d1a869c0e100f143460e28388a19f0b54173509381b2424a85bc0d7216d426e035909aa1870b5486146e18f861b82866c7b30da9432e36686818f661a02335c0b30d2619ac864c6c90375431e0a481b6a18b018c05990ad0271430e17381dd068d1c163e487048d131f1434450c18a7e400e30f90030ef542fe02a80a28dc71f1437150bd838a0e3285dc1a7030e42e6059809b0d261f0c34350b7811a012c05146758e5e02cc33a869ca16b1a5c05950b38f661ca203cc04d00f101ee026807aa163024c05f50aba15602ca857c7b30d5142b635487b30d2d42ae34c90290265424e046819b21251a963e186a4a12b02cc84a867ca1530ad4853c06d060a084235dc79b0d75429621083d2a14706b409946b78f8a1ada392c7c30e49428635b87c50d2905f6047817ca13f02cc349866b0d9206e236bc0d700f11aae355879b0dad427635287c30cf9416e365869f8f8a1a7a801c7c90f4d1b66801905b0f210806048820088ab024c22a46738ce61b623c7c7c70f1d426e183813aa1331b6405986730d350806158826083f307e40108200a12f10c403f4181811e04040c050958f861a4a849c0530145424603682b50f470744108407f80d201fa33bc6770f45423e011803703ed404e0289012a11b037c03c508b811e0602844c5e70cc941ee1e184ce83bb41ec38241db83b6077431650878a0a195233cc6790f7d42160ba818ca1071edc37ac7c70de9420632083390cb141fe0eb8038a0fb01540fd46ff8f921bfa83dc7c90de541e625484bea0ef04c417e47ab8f56187a3a9c7bb0ea51dae3b587c90d7d41d631e8664a0e718f432b46b38cf21aca838c63d0ca941be03a84f11a3519ee33d876b0a1541b631f865706fa1842835c50d068e1c2e3b987790e1541a625e850b20cf1d3c832c7c90ed5418e0ba8348a0c3071428e505f8a1a417630f876f20b71eec3d5505989ba415e3a7875b8f921d6a82ac35706b20b8412f505385d2414636086f78f761bda827c389059b0b3416380bea09b12ac286504b806600d4299504983c20acc12f5047838202840d050458262137a821c2b104b94106157825ea07f13a481ec4a7097940ee00f803507a140e61b68356a06f01a40708078a06b0e7c227503381260e7c22a503181f20482817d02f1b3e0ff46cb502fa05636842008d94a05b048401981fca057104c1fd8d9880f701a406f807a80030024002800108fa0fec26c83df026a1cac814c79b0d55075e0ea81d70c590f9e03783e6a04f01bc32a863f07dd409615680bea04703fc25a465b8c7e196a810c0df203f01a403c501d81be01a4218807aa03703e4091465d8a0e197280cc63d0cb1405e03480e100f940563e18744889f024c227501181260e6480843e980de10841cb83e8a02701a4071842f00f54046234844ea01f16dc806c2b304c1402e0ec825ca01311242d8477d8f8e1df2803c4490a21401607f8109033d400e291861ea003127405f4fff821205ea7fec4b1096600e27fdc4ab0a15) (ReplayFast.packedGroup 6 0x5d43798e191c621c1417c8346a42b129c27684bea42705d44a650578c7604c4276811109be415c25f5211811a023c0e281a0a41f148c125920d889216ca905c4bf24130ba4903c6fd0eb14816046808f0341480e2559006a4033bc417c8e191d36062c6e34ef1811a023c7788e310316372a8ffc7810a7947f60f691ba9de7092c0ba8f169c670234048808f1b9a3bcc0c58e32a3f702ec05a82cea3eb05d44a14ddf811a023c6e8cddf1ba13bde196833310c1377e8fa8e4d0312377a6e8cdd11ded47e6046808f1dea373c0c58e34a1c700ec03b90e30f3947de31a82d906520ba481582fc9bb3062c0c28dd89c6f199c4644dd19c6e062c6e851f5830a061c6db51f3855e0764109509da13a04ca8f6c2a923d947c602b80a683c3077c0f0862ca3df0224149869aa3db074410951eb847e478c7c151e981b609f405351e786a205fa8f2c0e5017d478e8f18d7704523dd28f1c23d044608ec6b151e18b36165462651df8b12163c2c18c46a3bb148c2a051db88b611646dc50ffa1fe0f7a8eccdc102a2369a8ebc5c10b8e113a073c0e701b236fa8eac03b08b6026a347c26b0d1d438602c81268d1f026434790e0a3a706b407b8176a25f012489751d181220ac405f51cf820e422a394c0630e5147360e6826d21c11b5614e81cf05f2083436a8364a3970a4c0e68269049d4726242855307c1471e080813aa38b0a2c8e1c0db014d47061b482db06a946fe8df85a30b322db28dfcb790b3a2daa8dec38d229a14728ddc5210a7d46e63c3877aa1831484860412b81f605fa092c12b003e04924b1c53d0ef21e421ecc96308c90f3e1e7802307b146de06e80a6a36b1bf417351b38ee21cfc23251b18ea21df429e8619097946be1e284d6a35b126c28e51a98f1a1b9a4b3c1c5070d258e3c6873a92a30f14267493f8ede1d4c25f4855823e13521a5c85512a20d2c4b34855927e1dc43c985d92352258c4a88967235a172442a51ad927e1dc43758085011246ae1608274a353022c04485b092a324fc4a887708387070c05f493fa34624fa8d3c1b3031d46963778276a347021c045850e85970b2c1c451a184aa0d524b6c73f0ee124be16a83489187074c12f489f811602248cd434b869618f4333896c8697021c04580890cca0d7c1b8836d127e24bc44f88c309560b641a5919f8e16144a4a8c79312a1467625080be92a3022c04485cb0b8625444b1919b8a4616ca8ccc4a90a21465e04584830e69465604680d9017d464e82380bf011a06828c8c39708460f9a8c7c057014946360e18ffea317039c05f51898086018c06291890f561a9434351898316026238ac2970e2a1a6a87fd0ff00ed461e02580a4a30b0ab430685f0a307023c05f9181804e05ea8bfc5f70aa6177a8bec1b105f204ca8bdc0fb032a05fa8bcc0c9008e117c04e511b8a62446a8bbc03501fa03fc1f785678ace15b431647138e260d8a8bac5330c5945ce24a807c87470e8c1d0862ca143022414e90a0a2e3014c09051038516440a8b7c77f22db1dbc285516b855a19928b4c42b00f9459e88a8270a2cb00d41f75163805a04ea8b0c0330241457e01d840b08be01dc8aed0e30135456e3a684909e3b0bdc78e5159803e407a8abc01d203d455603580bea2a743ac03b5151853e42d28a7c47f0e694536155908ca2971734053514987220f7a38bc7170bc5451e02e83d0a28b153c1f551438372026c34486caa2831a84345513f830e06e289ec2d5068944ee22f809aa27317441ea513787a600dc0fe4019826a40a400c51358bd202fa899c39707cd07ee0eb81faa263430c08b50fd8e6a43f2897c4bb023144b61cb83eea25700cc00f81f6a253153c1f75113872e0faa887c6710de544161c883e0a20711d405351018ec61eb287ac09921ea1a32872c39707a542ee06e8473014d0e761cb83d487370e741cd862ca05b01541468477014d40ae37f86f28f93013480f47c78d9e06ea3e2c14921451f0e02991128e1f1b8c387431f81f243c218bc3170c4a0c7a34bc06d0d2d1eee06290ba8ceb120433a424d811209323d9c0cf22091ec604290e48f5f016481647ab8352443a3d2c06f21191e7e23e91008f3b0214881479b882a40aa03bc06100ed05de0438176813b021404e424f8112093a1f0c06707c102660428098889b022c22643df80ce0f7a1f1c06707c50836032820c8273018c09c413580c604d209bc063026d04ce03181328897022c225409b810a026a128c08904a101e603580788eff1eec3d5475f8f761d7a381c7bb0e051de63dd877e8cdf1ecc33747678f661d9a350c7b30d411cd63e187c68cd31f0c33447198f861cd2386c7190e191bf638c86fc8ddf1c6437746df8e321b7a363c7190d8d1ad638c86b48ee71de43b947638ef21d8a3abc7790ead1d063bc87408d8b1de436247938f4a1e4a3c5c7a50f151cfe3d2873e8e671e9439947818f4a1e02338c7c90ce11e363e4878c8f0f1f243c347178e2e1e7a3a6c7170e991c8e38b87228eef1ddc3ce47698f361da2367c79b0d9d19b63e2866c8e3b1f1438e461f8f62187a3d6c7af0c3d1e9e3d6861e8ce31e9c30f40198ce20062337c66f003119b633680188cd319a400c4361868206bc14e8360a14703dc03190a2a23b069c88e50d980da4362893c63f210d41260489048a083024482050438122)) (q (ReplayFast.packedGroup 6 0x5a441e88ad12d221244be483d8cce20f2424c32d04163e0a41ec81f017600bc108816912de22c41058f830656202a416c58d12dd207e40f87d10b9e05a441689690b22164c4be865d11e520b62d1881f02d216942c6896f0cba23a240fc6430fa2173c0b48657103e25f42ce85d312b1207e33381690cae1f442cc85d312c12056291853f0faf46d43c247d18fa21f5c4668e370fa21f5c4668893065a05a441e808d2422173440a88b9012e381c2ce85cb11811f5e3e887d690371d3c3ad84de8faf224c9088815117a1f5c28188bb10421f623ebc16920311f460b487d72422206c40f884b2032203c28188490fa220862539056903f05a49089163109e208440f882d0496406405a802d003a0244281850702461f3c03e81311c3e3b240ad8d0a903f208405a8031005a00742e2863d104e19642818507103e048c3e7881900fa0f5409883b11c4e344c0ad8ed0909f05a4427921122c621c40ba9019005a007428181230a2e226247dc093011a00c400e913908f121c60b4921122c621c4712824b128618f432c85030b8e458c046802d003a048c494891511f61fbc04b81110262369a438c35f109e484431e88710a2e1962712c2d9068a1c243a9863d0cb224a428189150fde371e0889214903748443eb881b02d2458c42f88371b8e253442f9211106e02ec048802f011e05d42e3897904963c4c74f82f704223c126e3d1630176024c0468091005e023c48780971c4a092c4bc894d02ea371c10c8e458a5a17ac2e04e25811a024404792131b9937e61af8dcb8c86422244ec1ed0a85226e08684be9133023c0468dc71de247e417b8e451c31225e31f865690e300b400e81211135213e05d883b805e08423ebc81b116205a48b1889d0fae204e28190188faf2264908881302ea20ec05a802d003a023c438863d0cb2141c3eb812300fa0444674814f1c31206e42792111036204c44e8175011a02440478667115a170c454824b1b9a025c2e6889690e30234048808f1e26373c12580971152171c44b481b909e484440d816922c621c43338091011e17342e3894912e605d41258df890e3199c05d808d00620244017808f10e2241c4a4809702ea37346e3824b043225cc2f589038a5a475a438c5c31206455c438824b1b95240e048808f1c4a0cb4481824b1e25455e05d808d005e023c04b82111b8d209624a851c903705a433388310b9a206c41291570b8620b28abc0930122092c224832d1f3537e61968f129b9702340488097065a37e26e3cdcf1b8e0bdc6e550c38f5a391e3ab84bc9bbf392c71a81871b69213e41d816922c6213c04787d1065e484440781751d4204c4425489b9136377c1a08e46a04f14042674f0f8a7e3ae63c086f89d3b0b4c08782e89d370b4c1744e818bc21ddc34d4e4d816a455a724c5910b3a254a723c08d011e48046ef4e4583163a6a719c35f0711389640d817511f5376e0f68cf58a4614fa0b4c1690675226e0488e331136061c0c48e46913738cc04680911b6206146ed487d8cce2562438d1f5105905a6908816890d311242d648638b3214fa430c523049616ba414c4490a1505a605d802f0422458c0b488711052218c3eb810f10c1218e00e80b5203e218c3e987d90fde05d43f5887d0a0621a243ec0b5003a407c0478e9d1a0608b47554869816a007480f83230062023c434887d1e1e13648138f0a90fb0be410f90c290d302340478d2319b20be40c58d2706fe3482431c10f10c621dc0ba8869026221ca434c08f1d3a340c105807510fa449c4344829805a007409080bb005e084405a901f10261f3c4088503104204c48378819235e449c41381fd105207bc1058eb890e300b400e81210646458c048808f10e2204c40a87cf10220b6417486f30dfe208416c8cf490e300b400e8121017600bc108832322c621c444d92170fb1226e438802d003a048405d802f042202d480f9163011a023c44d88bd02623874673921f044a0e0c710489ba44221c60b4802d003a048405a901f0646458c0468091011e224c3eb886110e20b5417486fb0d8a226c71281490a0633fa44dc14d1c4905a619187e702d2224c3eb886111320b5417486fb0eae485444d4e25831a05d444e4871a43a487c1bf8e248fcf391443887d3022a1f9a438c111021e21c2722c7cf1022044c40f416982d200b400e81211176486440f4cf58c7604c490e82fc82d300b400e8121017600bc10880b5203e0c8c8b18091011e3a0440a87cf10220b6417486f30df61bfc3ab816919ea391467381311041391616c814902c6487417e8615097d33d67228ceb1c360be41128e4d06fa39220b4c2d90646204417486fb0d661f3c016801d024202d480f8091011e06cc1bf816900ea20642838cf524353a06016801d024202ec0178211016a407c191916324421f6443182d305d21bec359922303660e0c1bf816900ea22d42838cf51c3a08947104cf59d02054417c8e6482d305a467a82f919d9488e046808f243e04c445e5221805a00740909218a43f38646d381871c3548668b18323017600bc1089219242d486e90e8e249d0333d40a88e80a4330b64048808f24360ba43799219243a04c417c892902ea38c290ece1f0682386290dc08f10ee21cc0ba81311c31486616c86ff0e0a0d1c0ba892920ef18ec83b521785b2023c3e987ef05d2) (ReplayFast.packedGroup 6 0x1f7c1e883ad1b151fe603780691b32163c2d087f92452200a941c06900de365c27784e910121f8c32a862309a1378e02180c51bc54a0669b8d3b07e634e2934c06f00d249fc9348d8aa4ff48b46c883f31b4149a66ca84091b3111d605b847524d2128a93ec3f31a3148b61fe922c813b09bc04e5265a4ca3f7a93dc1491dc149e63338802a4ef0ff4680525da4ba3a3293ac7590dfa0bba92fc6150ca1496692c8cfe9f2310142018e989aef01bc034926b1aed3e367c68fe108323f8a7c6c40f24bd35c61fc840508063fba3f6c7ed1ae23e341ff84031f2249cc7e683830a3949ce1f883f9080610149368fee9f231fb46b88f8d080610140368f91044a3eda938c1f105de49be75c8542a4d7100c20283ff1ff13e363f68d7100de496c3f68d7100de01b49358f8d045a3fda935cd710832103c1f8806f24d63f8a7edc2f91fb549b605b847124dd49ae037806d1f1e02dc1128fb30c1e11c42514d718fda01bc0348d71205e366403780691aef40bc6d1806f00d240bc1fd8da09ae31fb428c83f1016e01bc036806b00d235dc251926b24da100468a8d5b1a7205346b8860d0af2366c2aa87f89ae301a4037806d1ab6089c6b8526da4d649b41f880b724df493c251526d80de01a46cc83f51b2149ae05b83f1094601a40378d9707e2368c92783f71b1d49a600d85cf236d35de3f6847100de01a46bb9267a4c2365a6bbc06f00d235dc6c5840d1b3135de03483f5080236426b8c06f00d235dc6b884011ae9498e0a68eaf835206f240dc5eb0cc91fb628a881b0fda3abc933926907e601a49318d90a4d3206c3f68eaf24ce01a46d0526780d20ff41fb92631b193abe3f6881b00de01a46ca8eaf0812498c6c552198c8a4862757c7ed00d201bc6cc47ed89ce206c037806b24ce102c20883f91d5e140c28a8ee30a2e3cf40a488090fd218cc32887b50eb6137425587eca4cf206c28a8eaf099a01bc9338fdf080a3fb2933c06f07fe499620b8fe287ab00ac00d83d50ba20f42931c4cd1d5d49866c783f71b45497e2088ff69fb30be47ec525ba4b6105420b8ff6a4b73fcc20c8ff49037206c037925b1d1a01bc034925d99f2105c748525b903601a40378cf91d22106428a8e8e9037206c1ff840508063a6428a8e96903701a440d92598802340240dc06919fe145440d8cfca4af194433887b4a4ab0534929c4d90fd119e633c8650a45b0fdc6c65141a45a358a3ddc0870f7515f637a82ee8af315f431085789f7b3ef420c84031f893ef67e184051fa13bee77d841107f23f1277dcfbd080a3efa6f1c18b228137566ea8efb0312378a6eac18b030a3752927c02b003617342e583d2a453190c9144d218056493a66dcceb19aa061c6744cd999b2336c0c48d2099b3062c0c28cd8a4a307c42a151418136450408c524f8b9a170c229524d80de01a46bc83fd1b01206e03780691a020ff467c44c18c76129c40d84c0a49701bc03580691a3a0ff468a524980de01a469f83fd1a71491e0208077076e1c7433f52458a4214f2921c3ff08163ef2920ccf907e633da919c06b00d248ca91fc6410672195a91ec11309893ab6036806b02a2058c7564e1da21e0b9a3ebc7d7237533b6036806b00d233b4684815d1c3933b6036806902a2051c676523b85a607bc29091bb0c72400a91bc6410cb148ce7259233246e33cc91cc14b19cd48de035806902ae48d60a08d0ea46701ac72580691a0a33ac0a28d349d5f009c00d81269c97392c0b0814902aa388a725ceaf1c96053c70d4eaf8286056c7575231841a1aac09c522f9a32050467e4ed382b6050c769522d843635da915c6f505d138ae0a481551c5548a6037806d0bce15f2913c4051dd9489690083d4a4471fe490087f29a87089c6a1522186da0e2290ec11321ae1bec3ab9214a437481c86b521980da01ac1bb82db0641485e3fc87db07ba1fa2905c225043e3d52900c06f00da47e6293857a9ebb01bc0348d79043e3d728fac06d00d60dc418b5157a0ea18f41be8656a12f189c31581e29c6f38dc132508987220fd41ef4eeb80963baa82bc051212d134e011802b006200dc7fe84d28dcb14b42e046bd88da1aee1cc844e8d1f1914332417783b60842003c34104d6001c0bb800500261a3a003c6bd0d761b94346824d000e0262347c2930d1d411e0d680f702713c4e1d3862c9e0b0a6c1064ef1836204e2775c0d700f93ba60d08ed1834a03ec84545bb8b760e9c2294ec9a0123a7e3c9877097eb1e343794b49a1e20c8230ac6310c6618d431786150c26199c5a487950ee62ec4499893519520dc43328c9b0bde17ac286850b017e32b40b8844918c6411c547817517ea38de16d835696932ec465483710cca326c2ec85eb195a16b42d78449048e318c2ea8af7049647045fa45378de61bf433887c10a6e1942540cb491c6e26340898a809c6f043c08a8a06969326f45268111169138960368213005e02fa6e4c4f302623724775845b1dd11dae3b5818e9c3f0fbc21d4963809a01fa4a1c3b1098a1d543ac87810dfa150430d82ea92530ec448ac5230a79230630a8617241522ee0d0819f00a6029a44cc46111271d043c148718a46258c2d6484f8a461dec3c685ac9097176c29285ac9093015c055481f82d2207c32b863d103d20f67b78f7d0b563e1240fc81f017600bc10887d10b9e))) (q (q (ReplayFast.packedGroup 6 0x2172433c2db0631218e0899214907307bc43143d986da22da139c273111e222441c886f10ce022c04285d30b92175443c888110d60ebc1ec889e90730b0441c48758c0e118a437c86f10d6022c04288750ee21cfc2318273111e181c4444875a34621d2437c8751e2221bc2808087011617442e3907b10f22204252889f0a271e543b985129e23021c04591990ee21e4c7888087011646643b887930e7e223c4448273010a02242328463076617fc43c90090b8a2202788c86b0ba2171c43c889f1101223e2e188810b9621e444f87950e82022c04285cd10d611942e7883901121e5c377888f0a7609da447c5cf1072172c43c85c31102227c3c887791bb509ce042808904e622242e785c30b9620e444088792286227a139c667111e3c4444085c90b8a171c139883910f221ac37481ed0b321de48dd854323be0d2a788d1870f2e1bbc8fe8f11069547f68c3878f0f421e543b987910ef2199c44780870116021404485250bb6163430482751072174c2ea887910d614f424483ab0766219c4378507099e129428888749e23461c3c887790cce223c78888390ba6175443c886b0a46166429e91df875e0ecc433912710dd3c46333888f1e2241ca8c3c667111e227c43c85d320e63c4441c4273810a02242e485c5107221e40f682729e233c44333888ea30317648abc3710d1d3c46133808501120ce478891438f2e1bbc13a4f118b52021c04580890b62212c2d985d90696147c31f91570cca15dc1b683730ff208447888033211543fe1af868ea1eb161c8fe50df8552085a820c77d0db540be019801f03f91a4e3498003002243fa80dc0dd0151405615985bf0be13c160e78f049fb70ecc8ee415f82be339a7ecc5970b1616846624fcb87fe1f327dec6470a4e15d27c5c5a30b1a313a7aecf5d205d1e6e7ae8da10f36368a7aed26b24b53cc62d285a318913c9e2c085970b2a313a77dcc4923be310a769c1092115394e03480d7224137d606b91869aef013480d47f983b241020cac1951ffd1fb615482128fbf0a5c06a860520291eae02b80a288eb33fc0a78e2c87ab1d24245407380fe008c1f3402b80d60f54015807308ea100c2028eee88eb01ac0348d1b08023472039c51500d601a4015807324963462039c3d5005601ac1ff922680570f5423a83f907fe10140158fed0a2a01ca353c197014911d6015807307aa01a428a927e80bf12a425e402b88ea01cc3f680690f5600ac0a185170a2a34ea015c0730d4e140c02f80730d4e194c1f883d50056006c3ef47ab8fda0504039805f07aa0fc4015801b0f56194c28187dfa44a485a3d5c7ed02821a9e40483d507e2485c914927888eb0fc43f6847502821a9c3ef8489249e200a353c7ed08ea050406981a907aa0ff41ff806908ae19b423b8ce48cdb010c8a1447587aa01cc1ff85172491082606290f4840f02140458df4840b0fe47f6407387aa35dc039927307a901ce3f6807307aa051c929407380d201cc1ea83f1040a1472039c07307a90816936926080e714646bb405f8fda01a402f8073040a050c0a38d7e840b01cc1ea806b00d2343c2018ed480e71fb4086805f246601a41ea806b00e6343c1ff851b1da501ce034805f0fda050c08692330a36081202fc06900be01cc102d24d1af901ce28c806900d6017c68783d51a6a495428a8d7e80bf01cc1ea840507fe3f3c0378efb07e20f5420280b700de01b47c182251f4e017c7e58469094618342bc921680bf0f5420287ed00da3e0c1128fa700d63b5c077806f1f7a00f402f808b09020e5410286a70a363cdc3d581a90ff2082485a420580d63b5c0368f8300be19b41038205215606a40d88f3707023eea1eace5308ea0f54037851924b5394e28b84748f9b499420584111fe911d61ea847500de01b4798822d1e8111d623a87cd07aa01bc0368e5307aa01bc03684171e4e08947c74f2780de3eca671c4b702311f361ea87ed00de043405b806d0f9a3c9c6718f7b248606948168f5c99c70df41ea8f27082e3f6c3f68fd901de338c7c54fdb80de01b47c74fd980de01ac7734f8b80de3f6c86f4f2799c611d41ea87ed00de01b40358fc11f163b8c077837d1fb2437a3e6cce307aa1fb40aa87cc99c711d41ea87ed00de01b40c1818b19c63e2c7078f27217e087c7b34f2780de01b4729cf8b044a3ec2671c7ed03060f542059181030a060c03780b700363754793847701491fe685780ef0f56081c337447588ea0f543f68155021a06943e68183004e01bc3f6847502f6375223ac3f108e90f5603780690fda0fc40358d1501de0f543fc8d39028206a409a90af0d9a394c6ca9269018a338a934c06900de01ac68a81a9028206e40c58ce388ea338a729c06900de01ac68a81a901de050409a90af0d9a02dc00d80d30372060c0c58e5319c5488e0c580c501351fe6034806f0ff2145c6cb47f980d201bc0358d15028e1fa21eac06900de1fe46ca83d50f36365a690c043031204621eac06900de1fb40358d1507aa050428b8d3887ab1fe41ea850300d201bc3fc8d9507e2488c3ef84891006493c6908d8b08b2364a911c8090b9a49e21eac3f107aa49a28a1c18b22851fe6034806f00d634543f6810d0a3234e40a0928300d201bc6cc8d790ff220243298503250a125c401858b0b2e488a942c7e307e201bc034802b0036) (ReplayFast.packedGroup 6 0xecc788520b894e327282ec63920b948263bb872ca3fb0ecc1d88c18a3d7044c25f51e1864a0b9a8efc10d05dd46ae019825ea353036405151a5848e466a8d1d20909893c4608a8f1123b9394e7298782a30f139c838517f85a618e433848d5805623528afc2d305cd450e75c82eea277044c4c3511f8ff2219a881d20910c54286326853e8a8311944498540a0930c8c839500b8a0e19527e5c6f705ce0c8c32b4fa185a60ca41734f13874a3c4a7c6c09708c93dce0f8809704ed3d7616d836906ad3d5e01588169e9f01540524f4b9d720bb2788c7830f0a1bf43ab82ed0c3a130a729c757098938ce0f791ba9c270ecc81e4e01886a014421e4d73874a1152103c0930072048410348558b2a165c62943cb879621526b8c7910ef224526b5c0fb0241352e38583489a4300d4011812692ef008c0fe4971874e11524afc1dd2279255e3ab878292ab190c2bf4947820205ea4a0c7b70dea1d44174893b8c3a12fa497c5271225248e93a84be9237148c41c49138c7e15d23cdcf5d0f352436254919920ce12f2482c92f03ba433a480c3dd0ac123f63bf87910b6523de1d8903e91db0ca474d48e38efe1e4246bc70d069122de93a84c4913f07641578264911f109c2bc488186760e1a43cc0fb025121d60d98e3290df16043eb4007852e001a435c07123d521760d790a08cdb0314336485981be020242bc0cb223d1b560d886d490a312148bf4675819e19d2426c4871f95211e0468e52908303c4690409d808a0272415c22924151ff6202922c8fcb35c47c647b18b0647823cec0c922751d0e15591e48e8303248af424d853a093239ec03b0f611bb602192228dcf040487845bd8b0246ea2d8c0dd22050f66061879c84e716f48244195855e402a0c7c1950b86063c2e2895704e6021404580890b9221640f882770dce419404386ec840f0e6426a4195831e09cc043808b010a02241038971032a172c4aa81f104ee1b9c83285b0840f09cc0c7873d0e82172c3a1820703f2022c04480851bf60f6422b8f4f0fca47147d0804b047235aa3f2c08901163d3c0428dfb07b21cf422b8f930ffa035c3f247fd810a02240458dfb014e012c3f2c2311ad5081e3a1818f0e7a022c04287f90ffa02e412f81d30fca036c7098207044237aa3f2c08b010a20ac06b87e48ffb09cc0c7873d0ff21d0c3a085cb0ffa211c0fc8840908f0a9c12f802921592106042808b105737ac103821b1c01207615980be8ffb1fe41ec8457014e0084025805504be0a9c3f2c08b0fca1ff46a582251ead1ff610d821f1ae51f967a58f73046235723a1c27307b2115c22847418e7a021c04588590e821dc43764741810a022437581eb04ed1cf6043808b0ba6173c4ab889f0f2a1dcc376c50f128d06564b885cf10ad063e1398195031d0d2e1af90d0831f0d2c043808b031e16c62878940831f0d2c1ec8087011602143b887750e7e1b1c23184870b6214740d981c5031d06562e285c904e60f64043808b010a02243a0850f0ee21bac39f846508c6065439e84870c0e071413a851d0dda211a3a0c5c50b9209cc04280890e821d0c377893b0fea21323a0c5c504e60f64045808508ca118c24381950e7a071428e86ed12251cf613983d90b8a0214045846508c6121c24481950b92115c09287410a3a071c054873d15020ecc40e810f0fc91d0637688510cce248a0cac08b010a0f64231848708ca0eac2e4808701121d0428e84d7099e424c0ca8dd70b7237322d8c34b07b21d042d8891a8ddb0ecc376418f831e20aa3fac1f104ed1cf60458085011236c42dc8dbc8b631cf447685070b611cf6273808b010a12241d684630e7a1d4c26281130ff91bb6273808b010a1bb44718489075a118c39e8753098a044c3fa46ed8a0e1bb23a0c34b07b2022c04285010a0616c42e286ed0b92210442e8489075e118c39e87790e81217633388f69083165c2ca88f68e83150c0f8886a8ddb199c4af45b18cce25da1a5c3d90dda021c045808501121d0444f85b1109616cc2ec834b0a3e186442085fb08c61cec49d90650a21210632186650ba621ac41ac6570caa15dc2ba82b5060a46442a6882383a208423a0c3d9011602143ca874108c6122424384650756199c3cb86c70dda021c420882311ee257c1d989230a02135c28e810d038a064441a4823811602143ca874108c6122424384650ee61e5c363808710a214740d9818f0a1e071441148518a0e140c47183b311ad21062e9884110ba211628390708ddb022c04280890dda16c43cb87950dde1d0443a82748ddb021404486ed0bfa09d2376c08b010a1bb43a085fb08c50f66043808b010a022442885c50ba6172c2e88901120a211443785b1109616cc2ec834b0c36190c33285fd04ea1b9c382834907b121be04280890f2e1bbc8d5485190de021404488fd0baa17342e3885112ae25548d580870116022437390650f1a16cc30c8511127521be042808910de21e444085cd0b8e25c442c889f03e246943cb488190f202140448905108a170c0f8890104ee46a444f48798b9e1754482486f90de22042e485d510f22402437c085011207c413b86e90dce1bdc3c6889f10de186c29082e70696199c1918897111d21be044808503e209dc43786e8911f25dc2e3890c910321142e3885710f3227c291879110df1de441c486b8cce)) (q (ReplayFast.packedGroup 6 0x2be427689ac9dbb49bc17344419dbe344c1ff8edc85c30b8492184410bad490e1e5924325110f2e0e2851d08e2133c315836d07954a2628184c0a333160c2ca8b70a2cf115423c483f805620fa82fc66716e9387631184ce99272c140f88b7287974a841aa8c9304ae0acc3328623099e0f2c1df928899273874996933687530ea49434b9d8a4616b2486c58519a11eb601588f485c311040bc82e0898307141b6888085c31eb417081c50982199c6568cbd179a226c51947ad8f5a11060e28c930c4a11020bcc2db02f11eb617086670a4649e430a924302e21eb4168890d208a417c8cc490d95da2e9c5a78c8518f607c499147ad838a0db41c4927902e2490c170866724220d54153825f005200dc8b390452332243494b87ad173a1154560932f03e20eac97e5297962e2d6c98789c2a3332d943d68bbaa2cf2bb45d38b4f05a607c48b350458952129c64d4e1d8052097a0bcc179038a47041b48389054e097c94b80212675324e90881c506da0d541c482c704be00a416647ad8a4614da260c66719210b86260862505c20714220460b87664cf2220c36d0712182c33242e189820b842eb82db0c4a0b443d68c932422071493c836d071219941c385d9055a0c8c2208caf268e32fa220c1710a46387499991990a1a11043b7875300be12fc1d5811310124cba70ecafd193a2ef40f884a70c763872649c2db05a231f45778c93175207c4291863b038a0db4643838726664c5a3d6cb5116ee2d7458c8523094e18ec3d68763208a2712170c2e12662175a9a1c11312850b862e682db05c60b843148625038a4d0c1a7838921b24d0483a82ad0be20b3c05081a5024e008c93249018bb624029a4cb0b03e22de26b8c2471ae14bf697e805ea68f2f3c51a889b894e18ec098930f09be05c43ae819f0ea2226a9a2c63f20154d0e0e292cca5ef148c0f882d325ed4d062838824a66307141b683890c1641d2260c1792542071493c836d24860e241aa82a704be00840148037096a4cc426091e92677049c0d244c182e2071405f845501424cbc0d283ab021a1304999850d0ede1d4c02f8c7d26762ea2260cc87193a2ef42608a24a67f400c2de533d8762307299dd30f141d4ce625e92c1a5821d3a44ec3af0b3e227299ac3b326694cc631e9330a66f070c28e53358762304a999c4a9095631f2998c2730cc949d61bc927506a94cbe9968479014202fa996c499017d4cae74f9006a6530ccc589832f13794bfe97f82e69e9707c47a591dca64f0b341c653258b5a3a7c287532389564c62990c33b070914de31a85368c3b18742865167848e0d441c3838906460aec8b382e6a63f160c80191baa63b436c2454d719ae24baa98dc595141914de16983290ce2430c29b87b505ce14ec328531985a60ca470e531786463872987c63b261d4c5690384c2a6274b043795311a21e0bb2987c13124a94c362f482cd261749cc05f530987660ec460d530785a60c9c881530592ae3f6a815d02b05d14c0e2559254a60341c43c184e70eae017a97fceb923b9495692a850ca5fb255c8ee446192da118297dc67b0ef54986174926109bd4be603a824482f300cc0bc52f78ce21dec67a52f5826213c41ee8ee4a5e70ec486144c182621302978c2d30c761dfa977c171033d1ce633784830e72112a976c2d106ad4bae29185aea5d307c440a52e7961a0cac4d952e581be0692971c5250c72176c2b1c20b0ac5495692a84dea3334664970ce9f0b594b7e03780bea5bb00dc25a44378f9210da96dc4c312ae245296cc44908c146960f8915e921b11241d9805f121a1d540b88793234a0d6a96bc3a307dd4b561d9805f25a7255c2a152d18766391a304c2c10c114b3e2448460a59b067c0d08053024d14ae01b852aa5970adc0bb52c98c6e129c86152c787ba3fda41ac52710694b163218664a58741940b892aaa583419428651e185a607ac8f052bfa55a015c0d152bd8892143a475c02b11d54aee3fc92b9860a0d5295bc3c90a99440e0899102a4f30db493c52b5875a40fa959c1d324fd4ac6293854ca55f1cfc3aa52ad833e068c06c80a6a55712a480352a9804200dc1e852a7858209c23edc02b0fb521960158864a54b023c012928c8a5700cc25a852aa5334a1c1aa5289a5324a22951c3e70af14a86047802f24654a7e8788316a53b14942ed85aea53718d43198b0ea53302f412f529786aa0e2494ac2a72527036c16752918b46169c59b528f8b4616445b8528d86ae0d640489286a517023c0488358a5134a1c01c817982f248ca921cf5d02f243c4921528785c20b8c01c5285811e02340d1527986b20d5c048862524f14a0e1b68386a4ff0a9c12f527986da41541ac927585661992921c2db06ee1914921832084e70d54139862ca0b7046482d81b88a570b84295862ca4e707041c4526d89ce135a935c1eb05cd49a6107926587ce15ea88fd1c106d2447a930c6f50eb9496e1cc8452a4ab1d7c3b75253a4a616542d08c44a4a7331c2cd8c50a49f014c05148ed821e23b2926ceb92375492e04b9052a49300d40118120a4871fe41aa523386b60d5c158825e9fbf104c20684011fbd414e169810f064e414c0c8522d821a3a6a913d14323b9489616d837506a9488e02e805909a941068208242a42f0b6c1ae4e479c8e2452494c3b11252391e72387829e23) (q (ReplayFast.packedGroup 6 0x4ee616c8346a76f0c8c94153b5956e435c5675239a76a48e43738e34a76b0c8c0b092390dce33a29d9d0ad2763470419d53af8ba617549d783d3006a05ea9d7c01f02f54eb6075836b071138860ab923899e338849b88cf0a75738640a48ce8a47306cc72592391a694e860d980512742038c28e850100fd4e9e07793a6a75300d41e953a5806e00d49d253a7835205040c5804320b54e96172839aa74705040a58db4a74306cc9cf4f1d9e3a3c329cfc051202601f4218851c8e471c8c348539d809e07f49cdc5d303ed4e2e06981b8a71307641578210a70f0134093439f873e0fba976c3fb09154a9690485dea4cf0adc10b522b822648aa8a9c1151d35432e16983292205403602e900d03fd3b7e23d848c95d32ba476f50ab80ba37f2385c70b0a19422623e84d9211140ae06f851c9eb312041ca83de9e7f10848994ee587220fd425d83b49d7b008c2274e2182aa052471047318ea21cc26d2c1491d792f360f792fe978f07bc4374bc182e243525dcc0ef095e137a5d7c0cb22a52e9686580769737191419d4b818286050469f49d185aa19c2454c2d320560bfa453c5711f91229600e92a4813b031c04e48a380c642aa38ac1ab0e2920d631f88348ec3102c02080768e67013c83f449785920b1405f412fa716125c5e7812f115222943338bcd06da413a097d38b025e2ee424b8bcf17021ccc5d2851d175e139c2808b930ec21dbc25586330a1a05c40ba8a5b033e043458a83330cce435c5e686fd17823d623b0c633115222943dc8667179a2f043288323264d1cce5dc8baf094e2744399886316291cce24b8bcf17024e2c45488a50e9e4194286817102ea296c3998389059a4e1a399d38b0342125c5e7812f11522294331937d01b6199c3088bcc892f125c2818ba5175e27449c58bb90e662e04824921d16291cce253928306da0c8c58a886302264bb226ec5e70c21125e097938b0a3910761b68389059249e2097c41d0c7a27440978b9b092a2e4c5d784f1093222a4452937d0cca145405f85ef178e0fb404083dd00ea365a20ec12f1736125c9c4412f9152229409784a1093644d420e441f809a01f2097c12f179a13745e68baf08ae121c4e88b93094613c433380b9179e17c43b08503174a0eb495a87550e66169403a841e8ec32f343339125179d13764229266883b04bc28a8b93271627445d784f10e2e2f3c5e08633090e04fc4518dcb178e0fb45dc83dd09563cfc77284dd02921d84399841c9147128445488a526f91c5e31e85150ca904be45488a5271241d4097849d26f904be4e8813f0a2a2ebc22b938b172613c4097854f175e2e4c25183ed07ba038c79f8d9702923b92097c63d0a2a274409f845708a22ee445488a520ea45345d788a71146402c5c984a30182038c03a906f1b4a35d46ce812f0532110c38b869ca733190c2f78664a72f12ac0ba850c9783166c2e58bc0a72b045486b538f80b60f42976c74f0eb2419437e850d21ae0ba40b892ed17014e2e9c78bcd24ce2ee428b938b036622a445286590646071c0e2837f017e274452d8b15021e4e4c5c09051a10a414486b53938cca0acc93a83592723041c0bd538fa71622a4452938f0cca071c89a538f915222949c6c1c726f94e2e31e8bcf038e22a445285190cbe02fc3338bcd058e18429c4cbcf270f199c5e65385a6fa4e0e332838727030e149bfc2ad23c94df61b980bea6f70dcc33282ad21a14de60e38388a4cf199c5e74e7d82b639f46bf81431da91f963f29266a6ef188c312810aa6eb035c0535373849644f2003c0c7000d4dc60aa81411a194dbe27984fb11b915be2b7862ca6db07140d2536b8952130a9b4c4b3211543860d281a101f643829b3c2df21154d96185862ca46b092c1384d359c9634d491a8cf2a6c7092c9a7935797ea16ba7cbc6fd1eb31f043284e03811e02441ad4dfd81264d5a6f6cded1f2e380c1368f589bdb37b4134826f1bf937b66f6826b1ea14d861538260a6bf092c1a2535d80a201fa3cec0470f394d6e1988b1888eb3d7419d415b88ea056c0a28d1aa6b3092c4825357873200e29aaceb51cae33fc0a48e2ca6a703bc09a4eb59a7a346c0aa8eb49a7b05040a18d3ca68f4d1c55c424f8b56093a1d2c3a5089d0ea6315862907514cce15a8212a4174ccc9058c869adf191c7e6862c905735bc6a2882b1e914d460f58242a69f07ac867534d863a4d2e082862ca68f2c9c1258b76a1770ff420b8d789f9b0b747e64fd380ae42ea6b7d3471add3f3616f80389f930adc1094fb99f9a3f247c08fb91f8635fc7e98f1f0546157c0d78674a68f08c410d8d56a67b36047d382251f054cee7fe8039023a13426b7cf71105635ba349c0670d254cc602d8126a3c7478c120823d04563552997c64106314c8e07e80ff0c590c6616f831887970f2c7b8822d1add4c5e04f81a0a5fb070c05f809f1dd10f2e113823f1aad0dae1b580be82f30b8427381c50796147424b817925f94c3e15382cea5fb0b84273907109814a265ad84ef166d282e50584eb09f2285a921c4f3141913de944924309ee13b461b4c79992a28dc2768cb089eb13d427d8a0295d32ba427584f913412ba657484f3133d282e63c84f314154a8695084f509d630ca950cc2709de31e294bc4e909ee26e2944cc7d141e13c4615524393f213a450d4edf95de) (ReplayFast.packedGroup 6 0x133428e93a1010a0fc41e284211c6212dc0df86cd0ece0fc432781b3235a42cc364851d0cd648443378803100228a480082910da2167427f466fa42212dc1f8864f0366147433787f30fe2400414886d10b4613fa368cd1b1b2e36740d484810e6919be2ca858109fe365c7578d9c8cd726342cc89928c9f34746d188f51b31138e0d9811b099a404428e448fa64604820dac31f0235055e0f0825c82374e840d981b5023605640ab851d114a4d520abc1b50236055c06293a1025a010c25b93a709c6021428a9191091e1b9c09f90f11eba00cc32781a703761b2c36886890e22026c04c845704ce1aec3358d7d08b635ea335c2f1060e0c24337866b1b0d19be22d8d850cd70d841b28291054209746a9464f9a523494696806708fa0c1c1848d271a4606ac150866a891f055c06280950366346468a8d3508fa193c0d581a71a22340c1be808f01d64dc42358d1708b61bb4348874d0916123c01585ff2242347a235c46b0d75193e02180c503761b2c344809b08ae116c35d8d16823703149d0812d012a4db40da8043096e4e9c271864f036626240df89950d9a1b2c35086890232210408d809901e619bc28084df130d19be28e8ea5114a340a327c4b70a064204752813f1a06346c0d380f102b2416a271c4b7018a06d49d38043274202549b6812d02aa26240df86cd0d961a0435086891c620464420811b01320fc407984df132a140c8408ea5226604fc32744df89de18cc2d383330ca2420c93541b583664e8409681b50a3a140428184df0cde02549b680750f7e06cc28e84e7131226542d386330eba1ed43ad84e307fe3a5a3dfc1b30a3a46440a489950b4e1d8e74b83ff1d211d762d3865106662602337d3a1025a06cc0da851d0a02140c26f91911ba1137e0d9851d2322139c04a936d018a261c5378a7b09be33f467c847d0cde339c0d481bb0da61d3424885a31a0119be8c88cf908fa03143738ce9034e06ec369874d0916115c22d86bb19f5137e31980c5007605240b0866f03761b3436590b30d12026c53884ab09be1d743b1876d0f7e3fec328845b0886111c2c883e11d1919be31981a7260629c20dad3a1012a4db409681b50cde00ec6958515114a3a947168e1902c6069c5d74d2b835205245d7466f8a2a229467f8e4319ce053467c8421130d06d604a936d1a5606d2124c1491c5d06d61f89133018a4e8404a936d025a02140da81a703761b3436586c90d6e1a246978cf90076026c04c826708ae01840d38515114a13447478e29074a058c8e980f71d16262c19e8447088619bc39a81c904920a4412e8e6c9a5f4e846974e4399fe339c0a684d9131134be28a8f9124b1229628a84d1096643c20dac3f12266390a096c183030e062c09683f1114a44cc0da8ea31d4a39042018e3a836b06d445293a10306061c0c58ce91a57145475248a59d420db40d984cd030604ac0da812d07e24e840c38ea1098e0e3489988a51a5634a2452cd2b1e32229411290a91e152e965d28d2f02923aa2752cfff09a13a8e28a81b49c8733a471d84051c853a860d981b5025a0fc426383889a5734ac20184011a6134ae69784051e5522966948f0104623c62327cd031d52100c75244c788e20d8e30780e9094504b60d984c7099a016c0c380c5274212dc09688a506c60e241c6909b0c9e340c7548e310d061da427f864b1d55193e263805b030635aa1b1c0c52742131c02d84cd114a04b40da8471030e060c30780e909460eec1e2842106c638c43418d6b0d9e06f40d5864f06fa3a8a327c769096e34ac7548eab1d42193c27f4d2b9e4a3c7c1208f2a86c70d8c6b58d28914b060c6b5923886c703a4251836305560df432e8d6b1a6234bc6818d251e4a4554327872b012625f44a6890f12c234ac22184470b020f821b1d27706c604ac8188d0286c70cf44528362a4ef349c688810102410d8e0749107035606f4368871106c60a44150908d00d63422096c1b5098e133402d8183274212dc6b5812ca4c70a8439a48f589b213f2096c1a9025a016c0c380c5247223d40de86cd0d021d9c71884fd09b23cfc6944f25896e1b3c3b481bd09fe06ac88c83711e4948e60c38183024203e45d288f49e4b3c6c3278f249d4740c47514eaf872a12041f04e31807601da5d2c163029a340a47ac0c51a5e3aa401d81a902922e940de44c7836a131c28a84d08ceb18d43198b8a898f06cc06293a10316061c0c18095098e12cc7ff8ce91c8200ec0b180770d061b3c93190f1243d14ce2248e3c836b062c0c393a1012a06cc28e85010a06131c26685330cea27e447a818303664eb40da4675a742061c0c581b30a3a464426693bb0a02140c2998183012a19d440493ac8ceb061c0c593bb0dce19d46e8ccf924ee33f24b8c097135919d60a48e2b07fe38a2299c1b30a3a1334263850109ce46440c5818703064e8404a93b71d5e06d40bd8027275906d691c81b5232206cc71d8e3f19d24eac878813f006600d408193bd06e21914184862d12e2374471885450a6638f4150854f0ce9495600f93a89d5f1f6c0c581870306031404a81b3275a33a49dd803b13da01dc4f786330d0612ac92a86cf1d5d4eb60be817b06da4ebc01982e306aa4ef4047927f27594ef601a801f0b8e17141e953bb9c7638fc1ff8ce8a76f062c0c38183036619349db817d1c85))))) (q (q (q (ReplayFast.packedGroup 6 0xdb440f470f81ee02ec01782110c8647e21adc0f72516174c3e840f79c9a03da126c091011e0ddc90b40f781ee34a41ad87fb0aa6155c17880bb011a0074048802f011e084c0fe8d411aa6348c66e8d65039a09b43318d5906c21c3c12647fb8c8a254c4b7859f201623a23cccd431a8103de694835b017600bc10c8093012203dc3fd8d531aba356c6b28481072a154c14f85e312a625943cc85c3216625a42cb83e08ff7024c01680910aae254c450885d0276167c3fd81311a16345c68f829b09020e542d585e32412472242ec557126103de07b855712a624c42ab88a101260234016813b0b3e1fec0988cd71a2e12041ca83e121661d242cc822712d234342e191851a32032422d848c81ef02ec0178219005a03dc45089310276342409887fa81ef02ec017821901ee458c68440f7817600bc10c80931aba12040468cdd011e348c0488d5300ce03dc3318d59125613646b085150a2e357c69980c9030e2172495c0911aa6023c6918d5906820a740d680931aba24ac1f88f590e261caa495c8dd0b0a24aa6adcd530b563592694cd5b1b9634a4048808f20e60ce41ac81689a5334a44b04d5b9ab641cc4b08d290b3e390c47c4d8390b625cc12588c89ab702ec01790a70cc615e2694c59912f9341e321852d1a0d0d6e6ad835b0c86364c331808f1a5202446b48025006200746c1928d068223326c9c0911ad2024c6c98d9b0aea16ac296897886b718fc32b923f0c7e02ec048802f011e08442bd862906b605a2721c031003a126c2e6843d07a610e26adc0bb003a00bc1098d5b044207f46a442e5806e00d41724e3b9c762d425b4d19916d216245b54e418cce0cdc4e14e3b87662d0a233c4671126150a71cc61b05cd38be0e2819e9c33125c9854df78a423786801853c9bbb199c4e14dd38d121bb26e8cc290cce30aa6e7c7250e353696239918e9b3b14848bf4d9783624d4a3b0c0cf0ec1361e08a8a7a9b0b27140f88a2a9af72a1c0898a54940713e450949899372262408a8a029aeb01247724d4f8c8e0c82289cd2f0892402430c85129a5f1124992434985aa092c1a445638c72158a696cf831dae0be47dd4d2b8dba4d42693c36d20ea4e049414d2583de0c9416988149a370ad40bb431d863a4d348784d1186da0e12683c5eb0ae9340e02980aa99f70ad4182817699f317ac8ab4835906a41d2674c6430bd615da480c58b12012a5654a91411aa12a5654a8225043e3d6a54acf4d04623dd21e9c3d70a020f4a014c037005e00a401092988b2b165454a4baf81de06a482d4ba580964dd255fc055236d26362548523076614f422492fa9303016c267483ba07a129c82c482b895620a212ac25506b2203e9c8835489c7203c27181891de9203e0c584e2901b32ac51884ed191d200604480871e2d1fce0d580d30d3908be1598264844708bc3f982231f4e086c7c147f38fe608cc1108f708fe73d541138f48845f08bc11e823704563d1a117c223043a08bc7ba47f1a3c620aa111cf5b1e9a088c7af4767875e14f2368c5030ca919be09f836f0d1d193e3278189030a3782327cdd303163be2298c5311b75183e6e08e41030e395a2a2ce39030e393a298ce51030e38ea271cddd030a373a0ddc1bf0375131e0f581ed16d911ae2358b1303d62afa235c1ef03da2a920dfc5910b3a168c66141bb8376332c2c68cc48377161c2cc8cd0836b167c665412d907602fa095c2251bed046e01f8076815f03149d0812d023613340da81bf0cde02bc08e812b0eba11ac1be876722221a3411882330d9e06ec0d48d1c88d703149d0811b099a06d40df812d015e04740d9846b02561d74022851d08e2484402d8389098e183c1dd83c50a62138c13380990d1a1b3c0dd81ab03523442271c0e90bae138c167453182921fc2271c0bd055a0a9c99d85310b8104ae0d980950342152c2718389051207e2057d3a1023613340da81bf025a151413385d3015e1ebc3ae40af818a011404c86870d1a1b8436781bb015e06ac0d381a9174a03ec095833d239a193c0b18ecb06a23b62327cd1123ce342a2a2d3a1023613340da81bf0a8a193c3ae466f8cde1b440a6814b1afd1b463378d0f02ca346a337c16302c2052476a45458a8a19bc0df81b50366046c266851d025a4e843f980450da207ac52347f3a74204b408d84cd036614740da81bf0a8a0114368826d01d246b43f98149029a4c3c6b647f38fe24c3c68547f182c608e477746d1818a20344078099229a1a3436781bb035606a468881631db115160df81b5023613349d087670a8a193c3ae823104663472327c64f0235151606293a1023613340da81bf00b604b40d481bb0d961a2488885450eb919be0d993a1023613340da81bf0a3a04b41f886d1226619ba3b3c76702c6052476747678ece3432368c3f1098d19be36883f10366147406284710cde1d74888868d0d9e06ec0d38ba50f7f03ec0bd475d8eba058c6d246d18da205243b3c14d1ae91d766a7814d1a0d193e02d8545a25604820dfc64f037e06cc2a2811a8da33b3c68684031d9919be02d854b226d1516266851d098e15141c4466b807602622a2c47100b619843358035264615141e9466b80b60482327c1bf0366046c266851d012a04740d084c721a2138e1b6908a826b03dc09a41bf89c604b406281bf0d9a1a040da81b30236) (ReplayFast.packedGroup 6 0xff411f823d044e08cc66a8db51b5e36b487d90a91b5636dc0d582c3239200443ef42c38de208cc6d6823f19aa08f46da90fb1b56089c6d790a91b6e06ac2ff80d505320b0c133847d00ce1cb48598777216a214404485a90ff236c2378c3fd0bfe035423e915b0de12a563318dc49507370c110c221206e36b2527c5cd1175138e2718dde947f05440ae81631c35263e06590c692ff25fc4c78a3f022628e24c7c10f02222ab24bfc99f12fe04544cb4969895604b24b2d1db1d0d254e4a98e9308ba36fa4a9c45f08b236f249fc3912391229e4538571006e0fba498c47d07f61242495c19b120d0f5e02e83d69247030c871490780a604a247fc45911fe16ac3a38737089923fe22c8ede918b033c20a849121f201da45fd0db091922b64568f5f1f06087c6c048ad915a08b41108d44915b3d2411c8d5690f721ec7a682411a8121ee11a82371ac521b61d2844f05ca18b2434c98f1506044c527412b825621a466f822719b921a6116823f1be104ae702812b19c90f2e8f183cb267920de254893f0a151e66083817e8e1f2a5441b870f0f31216e071841e90a7057466c4837952a08cc11c82211aa920460ba906a828b392c69a8e2119d6051468247fb87fe0fcc6c847e788123fca3f0c0e101011d7e29288688a67148c1e9c635263105a625384eb097d009601283d302d214ca307c85b1b06183c48344e58952044425f416982d2481427246d58496183a272c5cd07a605a4016801d0242170c272460f81260234048808f012e37ec6e6844902ea2312272c877102221b444184490fcd0f4e2728169005a007436a818302421f9c1e985cd0fc10f4e27283d3003a00b436a8183024205a43f387fb016a0234018808f021e183c2e6850107ce01f429888370ebe101466d475f8ebe1124468483787a6023c0b484e5003a00b436a818302421f9c3fd808d021e183c2808025106e166c2e188ee906f05a400e83d3011e139401686d5030604843f387fb011a043c3078501004a169c2e588e48ff705a401285cd0fc2139c8d6936e8fc31fbc3f084490b861ffa3f3c093011a023c6f287fb1dfa062c6eb46d587a605a4012808d011e1b543f3819d08ea169c40c47e782d20234016801d011e068409046d582d2023404781a10da91f3e28091ac8dab1b5401243d382d20094046802d003a023c093819d0f9e0f4c36ac59d104d0f4e012864b011e05a4046801d005a049c0ce87e70c1e1f3c2728169003a00b4093808d011e06743f387fb004a192401885cd07a6142424d883723b61b5241bc08d011e395471f81871b7d1fee049808d011e379471e47cf8b961396012866709c91d7e28088de89cb0094325816909ca0234047810d033a1d7a272c02502d21f3c046808f09ca1bec36287fb119206844a48805016a0234016801d011e0484418860f02ea421428090f100fa4eaa272c805066a13923e7c805066a247c27c8113129212a425f87590dfa139686b8e9b11920934456416982d2174427244dd8952044c491416989ba00940b485338b46222a0b4c025012600b400e8091011e071409084e50b8a20dc0b48ef7066a47043e787d90fde1f843ff81750a6520de00e802d0242137401287e708ea1d7c2d087dd021e20623afc805021e20c223ac501235d05a62e2801d005a071409084dd004a192405a8091011e407c3af8475070621740b48e69047e33ba3afc0b5003a407c01681c5024233cc3af8381047e39ca3afc0931cf60244735808f1c6a4a2c73c8341117e22e422488c489cb13743af84e512b11d7e33380248dab00942ce88fe83fb007401781fc8c27140426844dd8b96009426e85a7004a167447244dd8b961b54309849b09b91b5600e802d038a04842e785cb0b9a009404683830b3a21ec3fb882711fe214c19a810f012e36d2309ce49004913962ce802482d300942d18d82825b1124970850a81ef105c2088e86804b03dc018802507ce4d141f740259256153c07b83db012602440478025238248444668837025a217c2e4897922ae0dc42ea85d90ae2253449c890f126205d441584ab1e2a3c8c7868d2f0ede1b54309875f09c904b6012892b242220dc04891c1119a455c2ec85eb129a24e44bc81750956092c28685130ee2243c2e8879325d62582012c92b004a17ac37240258176009405a802d12f224e409d9211106e25344a9835f251604b43e8893102d1254e9088837095622c44a9836d119a1f440ba93b9233e24c6224893082d322c4049808f119a05a40ba8f1d1d4d254e05d8025016a023c945812d119a05a40ba8f1b04563c22498c5d5121d24ae07b803107dd1b9604980910dc923a631286290ae92286255917e8f9b10143e6482d8a2e41c207bc82d01ed2176046801d012200bc2e981fd051d20b691f87fb02d2225c40f470f845a08fc11c8f4681ef484407b87fb119903de41b80f7048208e444890cf0de641949098939209a25321add34f222a48d207bc35b247e0d6c42e870f10ba25bc07b85c512f200bc05d821306b602d400e8091011e3d742e788cd10be092c80f882c8e1f48fc387485d86b603dc05d80b51f7a217445085d3059d228607b835b0bce3ef242ec5e71c9a1714048824d0ba648fc4bc897d119a217c160824b1acd20b66b485571aa51fee1b6928a8e1f20b44be45319baa14c21adc35b0e1e)) (q (ReplayFast.packedGroup 6 0x370403183410e2a0d9e28b8daa86c336dc0b8803f1b760c44013802d02160adc1b0847d1a6602fa1b0c311007e05c408582b71ab6153c6d381ad010e36ec0318cdb004e00b434d869d0e221cbc6aa80bf1a660ff41f083951b7a0d841b38db1067a16fc44f410ba6ee23a42ba862702151aae08381090ae500fe3a18daf0622369c01f82f91b6e0bdc6da86ab0f3f0df46d946ab8d560c523a1c6ab19aa00fc178803321b20b0a355d1650a9e00fc17883111b4e00cc1108dab03521e7c6db82f91b5e1d0c10884290d5636fa3cfc027005a34a46e180bf05560ad46d982271b5d1d0e00f807e8d5f441c6d7442785f237320b2c3111b4e009c016914d01d236dc88382f91b5d04ce6b28dae807f00d41f3813319aa05946d782c3006600fc154879e82cb3884099c1330d5e1d341f88221085210942158dab1b7e36e46e08df102ca36cc01f8ddf19b904ce1888da7084e36dc09980b1035200fc6d58db30442335470d82b51c9104ce2138db70622369c0768027005a04cc3d28cd5029236ac6e18743047d109e1888da701da009c0d881330f4a33548ec8149084e36ac6df8dc30fbe00fc11fc23f1b651e96110842b1b0636aa01fc3111b4e018c66d80ed006a00fc15682a905560a9c6e28daf1b6e36c40d880891c8642d46b38dbf07ce109c6e185551e0a19cc21486ad19aa47648be403f8622369c66d80ed004e00b405f87a51a4603040728dbf19aa36ac0a481a90266228c81480030d0600fa724c02d004e02fc1888da7006606a40d68dab1b524634083857304251e7e3cf8dc50ae2084a6aac0331aa9390e86691291e09354e862821585e20852389c2251aa50c4618887131b8a0adc6d782ad1c7b1cb46d9471386221c4c6d982a91b5e2a0c710cd6519a91c4e0828103006a1cb46d787131b7615cc1f74713820236a4188872d1b5e0ad46db82af1b620d0471080cd010e336c71e8cd500c2121438980b29c7b0c4405c91589c430c440808da9004e00b40d381af1b5636dc1108743056a33546d98e1b844a36ba2b5c56b1b5d0c461888d939b5e00b42b5cdc3044e08b46d98d2319a90c561128cd4862304046d48087020a040c66d8e1b05e20c54188862d1b6e06bc2b58dbb00ce38d42b7852d1b8a364c44f84851b62356c34d871106c1356e013802d018202fa2b5ce1b0206041418a862d006615ac10945738ad615cc3164d339b7e03a40718d5b1b65336e7108dc519b617ac69982911c6b00cc1094e2199b634cc1488033054a0a7c6db8db1042217241b4825c9c3700cc1084cdb9a660a4401982111a66336c6e2829f1b62227c15283771b6d364e16f810106220d5a66dcd330522009c0168033017e364c1328db105260a746d98db71a46335466d8dc31b5a09043d14d93805a0a440138d33006a007c01992871b2637ee109856f8ad215ba6c9c035005a009c00f92870212198c1ab4d339b5e0a846db82a315291e7e23f8485090636fc6dd8dbd01261e92161cd331b6500160d880631ace05240028d930cfa1a0439286a50266003400a8dfb1b8a229c6dd847d0f3e342c2a782c29b27359c01fcd9300ed00160d880631ace000c0048005007e04cc6d686af215e47b4397854f0f3e36ec2b88dc51bf711fc15290b48b77157c1f041658e5e36e41f88d671bf636ec033847d12620e4484492ed0be617fc1f08da708ae37142a785bb202a198c6d88db7011206ac68686c9037a0594878813f1b6a0b7c08293649bf70fc46b38dc30c0a124c22b90349be3359c2438dbd12a6379623d848a9bbf0ab44288d229baf032c0b18076849f0a7c1274dd581c602026e6c6631b6d366e3398f049b27105c6e14d83829a37026b4c74d0915359e06780d31ab935961168dc29ac30fcc8a44d5f83c20992066c0d1019a35766d5822119a935166a28dac9ab708fc66a4d5984f60b3a6aac2f10421354e80f8cd484830c141208db499b30a5c6d980e9220d1aa607082a91b86009403680be846f11ec1c9844c844308dc6dd82211b86009403490fb1b5a08cc66c8db31b7e0aa48c542379b8608dc87d8dad04660e0c6d942378d5208846a98dc3004a037c0348db5046e08f46d68db3009e47b43d186990ae60c6c1f28fcc8d5308846e186a921f60c246d682371b6908866d78dc30e5a08846d94d53a0420ad403480df003a02fa40ec091103917862a782af1b620aa46d982b71b8a018c14891ef0eee17842fc8dc28d570abc6d88089055236cc15b8dc500c60a4406a847f0bfe3a02007c1b100c60be400790b5218a4334009820c801f00340079230839f0a4415482ab1b5e36dc0e782f9041a1aac8234cdb9b8602e405a8d4519aa348c66d4d458472370a6a1c103269535061788311208e369a69accd51a6708fc6e14d2981c236cc6e18227047a08cc6d78db5215236b2691c06901c202fa68fc2f1060a0c446d393a3214534660d289469a2f14546e0417f867a060c0bf4d0d83560a5c39a4d0b81120a7485a47df88fa11ec23f8dbb1b7a3714049839f26fe1f7c6d94cef8482370a66fc3051b69337623f8dc499b708cc6d94cd9847208cc66a8db319b201a4012937e99b337140088db3206e36b411b83831b69335e06a860509212ab6212808288d311a492d4851804a370a3efc5711b5e1cb61138dc28de3109403e42c3a3e636c2008c47d00ce) (ReplayFast.packedGroup 6 0x36ac0018221016a073c66a800f1b6e0a5c66c8db31b7e003408580b2801f073c0078cd4800b000c11081cf19aa03946d98295052e36bc6db8005046202b46d64003844202dc00180110fbe039a008c003039e03b411080eb002236f40668dbb093a448a008c1cf09060042076c003044202e405a80e91b7e15ac0668dbb039e335423f8dc50ae204e2066c1cf08fa12146df801180223712056c1d1039e33541828db5047603346d94003839e335400182a91b5e003e0568005839e33548488d448007073c66a8133000a36cc001800d839e33543d18d44800b000c0e78cd5046208940028dad03a236ba002c2210172073c66a8225042236ba001cdb7044202dc0e78cd5001e0aa46d780050112022c6d88dbd03b2000c6dc90ab1b5a00346df80e901d9003600780891b6207640458dbd044202dc8558dad039e335400680ed846236ca006c221039e335407281371b55000e002800d00060bc40768da70362088406081cf19aa08fc6d980e901ca36fc6d5840b0292427403b400585e203b46d381b1044203040e78cd500c21cd485a86c9215e05fc00282c282ff03b46d381b1044203040e78cd500c2003c6df80e701d236ac6d987c50e2a36a40bf898e800b08840e78cd501da369c17880e5000a36aa154c1cf1c4109061f891228443088411fc1cf1a6908866d982211b8508d62ea84a284670a9c6ac4227855a4b7a110c025039e335411686ae8433076c109421580a2407a106c2992169073e6e181cf1b66089c1198daf1b5a07449ce41cf9b8600940709107150636ba0e5c04f00fd059623e83f3220904e61f780311b8608fc88390df23da36b40728dab01d236fc09bc10b046a36d2085c2f106120c146d380051b6d03b600790f0819b0aa40568210816733bc6da40ad8482370a01fc4052391004666a803f002236cc306806d1b5e02f405b821f1b5a0a24167403f90a2042c00bc2ad211900460368e1a801f00b40138035007e36ec0078485090211f46e28dbd1b7e113c9968495056e0ab46d78db31baa0c52007c0b3002e00446d7803f1b760c446d38cdb015a04dc6e2855f001e36dc1558e3c815b005c0088daf007e36ec1888da701da02b46b380cd1b7e36cc0b282ad054e04e46e28db10d5a157c6cd4137802e00446d783111b4e336c07682b9056636dc6d881b105f2442a00bc03f1b760c446d384d91b82083401f8dbb0622369c26c8dc1042a0c446d380111b5e005c17b8db5026e36dc396879e826f0c446d380111b5e0be400bc017016700446c94017802e36cc05c80111b5e007c3894017802236bc01f8dbb0622369c0318cdb055a0a9c6e28db10abe022484c8f048023004400b82a91b6603341888da7056a36dc0d885e0802f00441578db10112336c1548db3019a0c446d38063056a36dc0d887350d921a6c38880ed0066005c6d58d53036206f40988364802f0c446d3803f1b76005c26c87a4802f00441548db3019a0c446d382b51b6e06c41578db10112336c07680331aa5004600b8da90212041c1888da719b603b40198d5b039e00446e2856f0166086417890c503623732008c1cf039600fc6dd83111b4e03b4019801119aa0ffc71a854f07c61cac814821105e23bc409b8db7029e337a0e7c1cb007e36ec1888da709b237040e782211b8a004466a814906cd088600b8da90212041c0198dfa839f072c6ad80171b52042408383111b4e336c0768033039e33541108dab035200446e2856f0166086417888a2802300fc6dd8dc30d5200446d941cf807e36ec1888da709b237040e58d5b19b603b401981cf0d2e08560d48366839f00fc6dd83ff006a022c0018dbd00ee113c34284571ad1072e6ad803f1b760c446d38027005a36fc8c58dab017e06a40718cd50292072c26c8d16839700fc6dd83111b4e336c07687290d26022c1fc8dbd202236e2059c0350112022c6d88dbd0b7e115200bc1cb002e37140598daf0622369c0d68087007e36ec66d80ed004e00b41568d5b017e348c07280e919aa36ac6df814908fa109c45141cb8622369c0598daf03960be40e741cb9b66072c0e7cdb7002e2a520e5c1cb019a02cc6d783111b4e06b4043806319b6073c34d871106c9073e01f8dbb004e00b423e80bf1b7e038c18a41cb819a005c6e280b31b5e0c446d3803f1b7600d415c82b31b6e36c417c8743090236f42f68454802f02cc6d78e3d039600fc6dd80b31b5e157c1888da7054e0aac6d88db7039e0be426c80171b8208366b385151b7d072e6ad80b31b5e38f41888da7016636bc00b82f71b6a0be41be8db6802f00fc6dd84850622369c0d68cdb010e018c34e872f0d3619cc0598daf0abe03b4451820d0e5a005c0e58db307c236b41f88075202e3352059c0330166085406687ed1b65085605983610066337415782b5055236c46db8db3042a1d0a66ec0b31c690d8601f8dbb004e00b4242847d1b8a36fc15b908d017e038c085c2c319a902ce01f8dbb00660d8415a8d5b016636cc10882f1060a042c2428a94821736d41888da7035a021c66d80ed114608ec9d18d5c816700cc86c80870622369c0d68cdb06c20ad46ad8063007e36ec0858dbf08fa02cc8148d411a3e13646d587a58a2e3702085c171007e0c44013802d01d24094085436186c2370a3a1c03f1b760c446d38087035a03b466d90c509b2))) (q (q (ReplayFast.packedGroup 6 0x353e22f804707e60e440b28dcf076d35160ad8355211535062728175258134f667a87810f7a497a69ac50109ad34ce23f91088997132c8114d298a4a176c0964d1f875e4b3a68bc4fb09de2862687c4cd024933ce275924299e343bc3284cef86da0d525d0c06300ca3b1a17bc2f71db527360e78993022a270a4e5c9cb1742275427589cc974313b427c8bb29397272c5d084f317510a4e044829321691b761c2938d0719091636e824499d30ecc729823e99cf189431485768e6312ac0ba8722883713a481f87310835337e0f785990d2533762c285210ecd2dde1bd93988aff0e8c2bf46578caa139c5bb865699b7044c5ba4cd99f2e435a66ac14d19cd330e046828e979b00b4090470b806a008c094461d8c3a1b3235fc70b2771001e0c480068c3b42bc09a417f82fe281408a89ba831b063436086bf0dee419430e82e896ef0c8c5bad21b20f12dbe5b78d7b0222043c5a84b6f941e265408a89c482bf057c51b4b639cb22e0475b420d85aa08325acc2d51029042e4f289c31326042c5064b4da4aa135214ec2a1053a3dba5a5c4c5240e1e9259fd20705d92cd6312862b1abd27b6081813a861b18a43128577061a1992498d28b20a91d0e0d389ec85bf14b43a1429585be0a523fdc0d3126113de1fe87fa82f314d40bc42e18a6a0b82003c1af000d089611284f6846f116411b4b1588fa358255ac27d25292a562968ce890b7030c71844338866216a541c0dd1b49226e276889a94a30de49c9473380d21cca435c63f0aed13de15d886a828f051c69e44f589ea13da353c3970742135206cc0d90d4d293e02c907e93db031489f4135835a04d2335c26b0cd516fe15985bf118524fe1fb893e842f0ad410b487b8a42160c275887a93830e5c8524951a1164b32451c5e722ad21ee43d903c91071bac13c487f887e44b421e41e3841e078a2b5c8a316ee2cfc441856b13da2c522b5cb59149e0fc443f8a5111462ddc4e0882102622d342818a9520de15ac9ae84d690ff228c5bb866f16ea18f443f85a51107402c59a487f96c62d644518b770c7a071443f888313824dec05f89511a4e0db419c8389162a03a428e84e70a062a0a4a8c87f1106228c5bb863d26f602fc4e08951149e07143378b7525fa422c55a80fb05824db436b80db19e23cd259fc8a30c7a2dda54acb3516de2d6452783ed25e925460e283670342228c5bb887f110618f45ac8b6312a24dec4e09193238a46dc1c4851d06e2139c2818b151507226c5a64a4f827e27b6451923f16ed263e8de896692a3125c0e283890342027c9be490d895241e428688ad821a4bba2b1c5210ac5228e337905e90f747fc3aa48698b2621461058f8e8cdf214428c866e90a321fc44182cd07120dcc331919d0c2119be28b8b590b9a114459f85cf10fe220c0e381c520e2270489a80bf01522ddc8ab866f1b922c523efc11509891f1629f8eb90f491e2e0f581ed16d51d0e2f585c10b92065227ac74309de13d23a1c74309e613e460f474393d613ac4f6421f95ae48fc55d863b0e862aa4169810d13364464193813121ae1bcc37d86ff0d660bfc83884e702da08b410f8ebe8e872b143e286f30dfe2aa491f8abb064a0b4c4cd87430caa44943178add15ae082c09882fe8e8748fc3a189630f16139c32987df0b962b6c2e182e08fbf1b44092478b8cae225c10e86252712085c15a83548e872b843e286fb0eae1be43c58781247e2aec554810d0e862b7c48d8adb0fbe2b743f6c58d25c51f7e31f8655256217443d847438b8a2b6c0f788390b7a186456e863f0caa139c25f87428faf0db42f590748f8b2aa491f8abb064a48b23d8c05b099a40ec09347a585aa0bb23d1d1430b791e7e0f7914310711d0e3688ad48e5f07bc2c3924d05dd1cb67978ec10292355a394cf6f06823dda391c449265616b238ac521047d1c4e1b693828e230b643d446af88fa1232356c047076a1c8c04d422b83e21df437a8e390a7d0876115821c8d534c2461483af18b11a761d986928d3706a40dc46978a4218dc30f469385aa3b72339c5830fad18369bf866487470e8c1f345e1806e44e4954458f96622ca41d98b2a8ad74d144b1448590d212140888115137d1216504810f1695118606c80a8884f17948ab43678342014c0cf436580b201540d1436184964a7218ac3b325b50c4602980a4860b0ab415391d6845722b4115887a801b00347ec82290b36163c66142299fb20c14665421d915a21ec114821d1aa10c1629a8fd912190be62e78a4e85870d4476942af83a21942154c3b317990a567ae91c106d204048f98320847f0ecc29e423b8a4e4ada0e8c1d10c6618d4317866506e22eaa110cfbb1f3a0d04790420d83de20520e8c1d10bce18520ecc7f91a9d074631986311931073e0e781110226294a0e7ca85021e2d3a0bfc17f14fe043c5a3417f8222044c525400f801e38146f782691bfd057e551810f16f1056e16d9366816739f4059815b1c460574687415b82a2051c67941538c4618ac18d41398b9e08d209bc44908c220aa099c2d503e20d2412587f503120bb2085c11524361312076c3c309ad039e3118950819b0b4c88140b382b6054c0b3815e815b03441064011809a45a2007c00f1f3209b47ad400f84de09ac7a9400d9df61ec47938c54800b015c6fe4003844202e405a856b000a) (ReplayFast.packedGroup 6 0x178c62a8c4d067e18c42908fd71bc20dc416c8b948bc715747948da50cce1e0c620875702ea130c53d810d1c5d111e5ed844717a9157e6148c23184a41cc191923f17122cac16c8bc6874f0ecc5ec8be117ba4c046d24343987218f42af4195832a0e9c1a145b9a0ba142a221c3b3095241c42739068874f113c1d3863d0b6a455c43643438fb6065481a8d07032a40d43ea8dd10b7200341e784a908862f8462a8c4d188e1aa431885211e523e7c1a18de0888712a42dc800d079e19e41d98f291fc63e7c2238343088615763338c4e888714846f0855d0b6a3fc20cac1951c8a110c2e485bb18262f4c60d8c0f15a6305460b85810a42178c4f4858f03e2044c3e245bb9c8a17242dd8c39184230fc61d93351b4a1e0c3ab89ef024630b22ddce450b761f8c5ea8c29184a2b542908c1f095618dc59582d503e24cfa3f1c3b30bc62b84626907109ce017c3aa878121e9178e83884e700be1d543c08da517ba2b744f98b3303e2044c5a545bb8c7a2f6c611855f966227c408986568a5f2cc427391eb13e1110e0ca87db1c8a0f3c3ea800d0cf237442d484a907663e7c7948fe70886111c1a083431fae198c2e08ff10a3e14bc14f8de107d63f8c2ae85e31d5d111e1d98be317ba21ec5eb41958fc6065431e907503c217b42e4825c832b1f6c3f185c90faa0654150c643103506561e7800d0cf237440ca85a907663f5c7f38f890886111c15085b71fe20fb47f1855f0b76178e90485e2867f2f8462a8c4d067e18c46fb48038cce2f8a3f4c66714f11f8e15885c90cc2055a3edcc1d0cce306a3eacc3f0f5b199c62046799892199c623460ba0ea16dc1ac44e59856182c62443bf948e07c4539437985c6048217ac01b22350bae6c38c2a84b30de42f6866482c3006c1b6928b0e263444941862523ca0964677414b822a29aa093c01b011a241c01c8ffd077e133a066cd4321e102f62928900816f34740b08eb680df053c0a58d3e80db0e441da406b85aa19ca034c2d305d5006e00d832320e647d4034806b115d01a600d832323ea0cb4034406b86562022034c3370fa900ae2839080804f025c13c401b816e009c00d802b019a02f4333806911b623c443287db09e601b403581210b9e170c2e581c5107e23ac47082f903e20b840b89359116501ae015806b102e02dc00d85cd0b9e233c0528d59107d01ae05b801b00d501b605b801b021a043c7ab806ba6da173c8a54069819a02f4333806f1266049c40184f30a0201b40358069004e006c44382f5038a20bc090810f09a202cc71686230c560dfc098832111550bd603780cd017a199c4438933024e200c27985010c2a01ac034802700364d5428e8eb5024212544a284ab026e22ac1b892190712422c8e281a0826f04c41699260824f033405e806f0cce24cc0138127038a04dc455921912a104de03780cd017a199c4018933123a432c443412790062474275882f128a129c27288210e9e22ac83292190a1a05d4463406f819a02f403792290b2216742e5894e80df033405e849b00d201bc21c83ab2452049c17a86330f9e04dc32887b70efa1d4481e8919248a172c48b42f58f9e04dc24d806f00d2244449689270c6210e41d5805f0b2219e209bcdaf0fd213ac3f14127893601bc034851708790336066865d0fb604dc066806b00d2009c00d81271b5a0bd2066c13700560ce442288db11aa225443280cd0fb504de3d6802b00da01ac03480270036236c41988e70a06420444a87db0262082c7628d0919da04dc75648338c7e1b423d6c50520e104de0e28120817b1eb405e8501026d10ee2c3923a826f24dc4048921026e1d6437e888d02260ba490e82d311964864457413790c6223205ec0bd126d048e276903c817b04dc3d6843b017a0714404892100d601a4013801b09da049c9aa40bd924202f405b918302463d7440488cb243a223221dc96b106610ec4044833929612ac05b8027038a46b428e897b092a242c69489750b8a17244ae88bb0a4205c4845850d243222343b792f1115d10ee036806b004e006c21d88af06e2191419081210c56134221dc0bd016e460c419806b00d2006c0988db3092a1464052843b243e214c9aa443b804e006c0904123906622bc490880909da01ac013801b026204440918e2c826f1eb403780691b6a10f43d68db51b561254485848712ea01bc034843b075604dc49b4db58a2a1eb4914897b0a02248449b84e71b5625d432184a700de01a4900843912ba0eac2cc8e46826f04dc4a54db380de01a421e4db18a3210f26d7c4f909e624426d6c51701650bd60358069028a1f6a179c2f505e63b1a17bc2f71f0d36ae037806d12ab14b42f589549b53043426b4da789d640f26d2c5210b0214f259ac1c1262d04ce3bd87850e0a1bbc37e813286a718b41a981568e270db49458712902312ac40844f789ee33142cf8c4e89ef164c2c38c48840b13dc6d082051fe923a631486250c5615ec96588e8909b0ac459a44f7909a13dc6cc4d9b8c7604c46c9c20305fd360e6c18189030e39526c1c003030a379a6bdcdf51acf175485b4855a4a6332442a8cd29acb023c05f4d619c0e062c79b4d5d816a01f26adc6ef246906d60da859d1e62169c62341b59ab606d462a4d5b8b323cc26acc0970005355659c8667166d1f9e1fb87e69aa73fbc7fb83f31ff1)) (q (ReplayFast.packedGroup 6 0xb7e2908637267d06563838bc1033d04ce0ca85cd02650ac60f8811520f21d543ac87810dfa0bb4177861b21410996132822f05621992099c19505be04cc5ea8c2313d62cac61085d515aa07c416a863d183e12ac1a58a6d02ea043c17686f30dfa1c1434b8349068e3094613844386be0a821a5c1f105aa171c613824b1f961ba43849235227a0d0e15d834a82670b7c0998c3f17c218f422141338a5e065416f8537068604cc5978ad913de0b5408981f105da1be43c0891b0b8e30f2099c2df20e6065416f852f0a6e0d0c28f83230b8e14e44cd89b3130e04cc4fa45398a72487456b8a6f186604ce099891a8a73291c554856b165a04442cc81ed19ea255c90a451f80360ce419184a90c7a07149bd85390a3e434416791930aa3028484580fb26d914e658689c9243a2e2a29bcbdb163614dc2e38bde8a6f275c291811320e60c8c3cf452f8baa0652221cb370cae044c4fb42fb8bf633d2175c78119e90b7e6e881b5032a19e43ea82df188231542548b3905aa175457181f108860bac17d44438c5e190c6278521267d0bee00d88f905f61992175c4a908862e5c0f8835f0a3e29ec17581750f4a07749dc451f80360dcc1af81c50d7e05c48c9444380360b5447c864506e2455c17dc2fb06464e0a17dc1f125d221bc62985eb189d0b7e00d86790faa199c61f88f3166e0b7c5ca864506e24e0c19189f709f2336a16fc4a90c6a0ca416f85370ca233c43db853923610b7e2758c34855307147744195832a0b7c2e182a91832304c5e98c0f182a0bec91f8b8685f7006c25488d105f6305c2f38dcb20da0dcc8ce42fb8a3e148c2dc863905f6176483a835f0ab90aa60ca85c3055230845ea8c23184e16ec22485f485530b7c0ca85c30a5e48fc2a88443187a2e3416c907306460aa459744438766110c2db923f172516de25482d90b6e312c89284e70b9e41cc02f8adf06461d640f691b50ad514be61c8bdb188a12a4224850b0ede1d4c29785250b7204b48c08b8e8a5f310c29791248b7314942dc45fb9ab61e122fac5cf15aa142c74f920e8b730b642dc45b78a420b6431c9187218515465ec844317bd0b7e0ca82df182630745e98c0f182a12a428f85510bce372c2e1915706be30645c385230c6a1dfc38485cf26be2b4a2aec5230efe1c242ae82fa8aa3147c2548c15183a305c29085830c62170c60c867105f61ed42ec91570aa22e1a2aec5ab0689154660884eb0ca20ca4594451f85aa2ca217dc77f0f224bac12585cf15a50b7e0ca82df05f6147c2f391570b86154461e8c2118824cd45c6852305b218d42ce8de1094e30b22a8c5e722ae15446138c2b1712112429182d90c6a16ec8b745518952154462984490a161dc42e787930ab915462ce85508abf0b6431a877e8aa3263495085cf25aa07b456f451f85f6147c6108c41266a30ec43d8c2c8a3f0bec2e1851f184e30ac61286310aa2455c5c482d90b76148c3bf8791241e173c56a4551984e148c2ec85bb0259147e254851f18a6313c291898d0abe17642a891570b9e2e5c57182d911c6483a2afc5230259147e2ce898d0766312c43d8c32867f160c1968650865f41947fd42fb9872308c62484a90b863114224855f1886190c2f38dcb22ae0cfc1af8b8f0a160b6431a876f0f721c0c3bf851f065e15dc101864d05f50cbe31a832e8abf11242548c490a4a18c409685d922ae2e3c16c87a70f2616cc12585cf15b50cbe328832f13e115769078ae2874f1124438433f989213ac61742df832a2f6c5ea8bd917c60ecc25485c317be11243e29068832b065419f82df182623445e98c1b1832303c60a85230abe27a45358111074e139c80c83230f3e2ca21d3c4a91a810b7e0ca833f0aba0b7c46f8c21187e30f429189ef0abe29c42cc8111230e33a216fc55d032a0cfc1d382df0a46110c46c855f14da05d42db85bb8956307a2dbc723200e17643ba907522ae1c341af93b91711110e224844285bf15740ca833f074e23bc61391fd095227d416f855f14ee044496084c28abf006c31e85d726f64bf216fc8ef02e205d416f8a768abb06541d38c39184631142ae92ab0ede1d4c4f88c2f10c62cc22aec8e502e205d453982df85be175a1d3cbdf17b62f545ec8be10b32263219fc7db1ba2065433c833f187e31440da898c867f1eb400d8195079e19e41d9833f004a215422484510c02180c2fa8fe51f56005c7f4433f87660cfc224891510e217ec44c433f8cce314a16fc01b038a2cd41b381a126fa47141c44195832a0b7c19f83a71826303c60a8c17095216ea1d3c3a7032a0b7c19f855f032a0b7c19f855d076616dc61f8c3b1b4a1e0c3ab907109ce384c61645b78aba0ecc0ca82df02e212a483884e72671157616f8343074f065416f833f074e2f4a19fc63d0a5a0cfa16fc19505be14b4321833f9da6473c31642df8fb637440ca800d02e219e419f83b3187e313416f9244867f15741d981711b4a1eb416fc77b20ca12a42864195832a189c19f83a50b6e17ac16f886a8b6f065419f84a50b6e305460b85bba47e2e1c21d8b288b6f065419f83a50b7617242db907520861f8e01992dc874f2f6c1d38bd4867f1aa419f47d590062f823e2cbd509d62f5a354cd07152a178e81a82de867f1f6c19f8dd0888f05d404b8190867f06540068447094a0f3c33c83b31e52) (q (ReplayFast.packedGroup 6 0x291c53783bf14ee12ac29948d78b86055a3dac675161a295c5c582d503e212ac4808b910a424c7a262c675155228ec56b8abb05aa12ac194890115ba14842c184c522fe139c3da461f8a46092c30f47b58f6a1942388c24b11f91b660ba84ab11ad157e0ba84ab200e148c2af876e8cdf055c09b88b50b9e170c48889188a23055c2e781370b9a170c48b89190cde0b542888ad913de30b45c681f1066a469433986f318761bfc388451185aa19d428881f10db20ca48d286730df21bcc3c986ff1236148c90783d30956304248dc9f51866312c388cdf920ed1b665c58b87172612ac36c920e8a230b5433a899b15ae2b4c56f8abb066a12ac291844925e21c4447e876f0e0214441a090768cdf2cb45548b29165e19bc58684ab241e148c2af879092332f5c5628bd916362f7c5bd84ab03e214ca48bd21112230dc40a5c2c722ad04de5988bdb026e29cc0ab85cf02962b6a486c5911885052e61782d502ae17342e18c15188a092c4864137826630bc3198bdb16620b540ab85cd0b9e305461c8adb13e215fc2e184ab066a3114125844911fa149462186430bce4dec8ab814b171e043409b490d9872242e22484ab02ea352c288490182ea372c1af906a898b18cc16a85210b0613123b5c76b0a2123c63db876d1055235e995920e8c3f235c30f41578266055c286c50320e1055e0ab850d18aa27dc53c8c3509e6355419a810f0ade2e5409b84ab187d15be4fb8a79021e30d42b78be1187e23ae86b88e5895619e60ba93128a1b19e40ab866714f627e461b8d550a1a2e5c19382d30c76239437986fd0dfe41dc1af8c41095619c434b8523189e0a84629450d93f229ec0878c37188212ac2b78be305aa23ac286876f0dee0cc4174456fa2ae0dc43228f5d05b60a543738fff0ade0c82475c1751881239e1d5810d24d9239659c810f03de0bba471c5f10cc91fa63bd878d25d516d6321871284b312ac6ce415784b241c40ab8259038a488494185b50a3a126442945b582ae09640e2922106da4a2c3f442598266140c12c43a9a4420bd61b6928b092d09660ab8259069619e212cc15706da4a2c09988e30bae09640e29283034a047408f84cd09920bd45cd836d2516199431685eb0b6a0fb41d44259838a096491048e382ae0a160e29283244209fc9d8419786da0a2c1429221032e0d6246ad399017d18361c0860c82af055c83881330a06055a467c0eb105d055e099815711aa047446748e186e21f4441748db8cca0ab41c448cf838a233c46cd211014202fc417937b1736259a0d1d08b034523560e2936d033e11dc76984d491970e241c6860b86e20cea0abc1330c16055c31188cb023a0714330908b21a2068406d88ba919f422c0d048cba6da13548f880b90295055e2eb81c51196047408f8157211613240d091b70a39055e90882f526f607140ab862d11aa0b948e78371119d235690882f5038a475c8e78663119f06848e290d091974dec0a548c786e61f52305c60b110f48441b8849721a1182e154828b0b6f0cec85e457f989227c42798c2e898b1a5c6f086fd075636a486b41378c7604da20ec5eb1591087e10f8b38867f0b941d142df8c4e18ac2bf414ba50a052c0e19369033d087e0f88ae28297134426a8517034a067c23b80572752422a099c13306da4a2c0a59075043e0b1e1669379102d087e0a5813306da4a2c44383390646087c6118b2b171230a42cc81ef05a621bc6928c250fae309a139c1112275087e099836d029641d431e928b043e294405f81c70712125c2c7860b0839087e099836d02964a2c4438339064641d431e81c526f6434443280bf0a3e07e406d84e726da06840868d21043e03ec1f384b504e60b4447485f10b8e0b1c17486f30df641943ab890d098a4cd461c42c796622cdc5968b3303da129c16f414b829630ac099836d0b6e372c6128631184614841638295183e13d46108b2b17120cfc255917f0f6916de6e8814b8266052c2db836d1b960b1c14a833a8b6f0db494582cd1a210a563228f5d052a05ea163c36d251607141c482c70b6d22ce3338b94829713d40a548af8cce30d23f4c51f0a3a02e4251414b8cf204cc0a5834b036a142409287e902223a62455c1c70a39163e7ff817b05c609ca0a5c679026606d445583cf0a1204947f78e990766052c2c748ab86da4a2c0e289671156488212ccab501b633bc167862504b122ae0e285090676147400b91568b6f142428fc5b70a3d1fa63f48a7a903b036c054401b8036207244cc01b1ac9225600d93848e27006c389488d8036293a306c01b0c191b7600d86dc910f006c693487b8036263a438c01b270521b600d904e90d7006c85840058036001200bc01b002d219600d8e1890ab006c6b7485380364eca41fc01b2531125e00d8496905f006c9be481b80364e3240bc01b2269202600d937e8753006c1d4436b80360daa401c01b26591f6e00d8fcc8fab006c97e47c580364c323d3c01b264d1dfe00d9286840f006c1034709803642b2381c01b23c9195e00d91d08c07006c8ca41c38036070a2fdc01b232517d600d919c8b77006c89045b9803645322dbc01b21190b3600d82cc817f006c05f455d8036400201cc01b007114e600d8ffc8a6f1e3c3c4452f8b9e170c1704111822a04444d9451f80364cda1a5c5d50b8e05e21a3c75702d1) (ReplayFast.packedGroup 6 0x199c36e810b004a19341a3888f251d193636e810b004a223c0fa434782161b7450a80250c9a406c5278347111e28221a3d153022a1bec3ab816915ee318c04b8346949f1b740858025111e27a251dc4eb151d28562e989ee9413164454e49e9820a27a24f7c10b0dba192401289ee940704142ce8bc293e32d6c27989c293df06ec447c49d105e4e642ae45ef804a15742f79399056a223c2bc86271e7e409a4f4c5911791261e2808e1f0962409a4c0c2d3170505de315862502ee339a447c579111e15dc79f8e1c92af0f1c02c84d6929f18d43188bbe91af00d400f883f04a602fa459c583142521ee08790509053149422485a28dbb0414324833b004a0b3436e42c78cc60b1a3e6c87110361e9a388c4a91051169e0b891a6893f0dcc24f86108b470b6438844cba55e11920d1c5cb0265065608a91a28217042c265890c821706542e9810a832b169c08281a30b46193433386430c9235543e689f7186a07145ca864917c206543fec35f0b1d1f3619d87128b47169c0d181330ba2168c3338c51183629e42b78c3512ae2f8461f82d9121518b616c824b20c5168e2d38105034622ca2c7c33b12cd15be321836d24f2163c33245478f9a1ff46c584091b2914e685d8d7d080a3f02294c171012a06821e4d3a507a10d1e4e68239824a000a107d0611fa64db20d1c5cb0215052e9ca8115068e1bea085c5a7026504160a585c50296174c0a581050346083c1b8810b0b960f14322912b211e151c11c862b11ad083e0a5810503460dc408580250792016423a410b8b960f1495883710215068e0a585d306e2052c32289810a72009443883230a52149c847926521d244ac3fc91c1041e07dc02a81a32522199c2d3856e8a53052c08283cd0997172c29c415b8dce056c19043038c6618c45ab42398c8a08e20fac591191904161b881050c8a052c0fa83030ba644ac84781f7096a075a181c9810a72008c02e804f1c3e0fbc28a843883eb04140a580250a4e2ddc05f81f5060612f624b9378860744ac84784b510a907d64c08105029607d42938645003e2ddc33285eb0042097c6a283651eba174401184b50c5a0b4401280bf03ca253c0e3832306060e2493282bb10f6139c25e8667138625745b28b4f039e20da25ec66705ce1be437d86eb0eae12f46488bed246a2bb225ec9cd208a12fa1e4c6450ba644ac84781f70fb6083c5a4437b80aa01640d2410586e2041211cc0cd12e904160a58981020a14e408583c90b8a19148ab88e3056e02e41568153a03e1c3a085c5c50c8a1534314852911c619944ba80b9055a43c400f901f0712042628b8e1e820b0dc40a58527004a08e411d92b1077a215425283ab0ba2174c2e28981096a132c0848105257e3d740a9832310f6139c085837b0ad612f42d18b4e897b12f43a7866720ca2d6c5a0882b16c90dee1bd8667039e3214542867917d90dee25e81130eb2199c45b86fd03d64ed2085c667021508e60a592b10ba2174c2e292a9130e0dec11c498f8a4e47e41cb9264930f052c2e892b12552174c2e293990473097c4c0814b0ba617148e089572562192428484f526ba35b411c8f509303172c0a549758c8a238c4ba866492f7168c5294975856e0c824b5c37b0bd21a3a4a2c3c1128925765a0856b08922d924abc5a30b4e31445f0824b15c125462a68627099d253e1c2838701ca0b3a4a5c333138514e62d386491f16164462643cd8a4e191c01292b1079a0f04934853891af009446b49458a4e0f3429c4937880a0ff467e4933873e11e21aec64523821fe41ae492d8a4a04b2493d04b264524865f884f313bd1b6636c8a0318e9247648e8c7709e6282248ec4f909d6285248dc7511b4d052e1b8814a89bb007c053414b89ba00940a5490d8b3a169c486491985b60da40eccf5d2382251c0ec4917866e0ccc4de45398a72215221fc3c7087e013426b449f893e02fa2b9c3e5096a15ca480c37b017d0dd61ba80be91fb10f4700901e91f3260426848d7911a1352455c8ab136e13cc5a248ab89d613e44dc44dd8b3a137243dcb770f6b157445580be89bb06fc3338ca309ba2a5c012864714522ddc1b8915716d617ac19a810f017e32cc0e384ab0cf2300c16d8cef06ba1fe424b83888cf319e486b435d85b60ddc19086e721e20d740198e368db313cc2758a0689bb19240dd8649004a199c6518b7706e22dac8688967145206d428f8497064613cc659850115fe32243c584dc8ceb1b9c190466f8bde02fa30fc4a7022a2cfc25f453381b642f2288c141175d0efe255906a84c705d425586be832b0b64098907723ee1c040868194843f0714908887a82af092c485413783c2098a099c1330a1a055c09983bf026e2f8c0ab88f912222e5c16c8c370c76173c6248c4113f2170c59c821f09560c9c62990cf0a46443a09bc13702ae04cc1dfc3bf0b9a0db494585c324f20b348688fff02f61efc5a643bf8b9e055a09bc13702ae19bc1df851111be2442288c1570a222e342e18b2f05b207c419482e70ce61bcc3828c3b1b960d7c9b98c3c8a23173c56c44c5821e33621dfc66f0a22055c2e78137077e109c48888190b9a210c46e88d10db223ba1dfc1370a2219bc09981570b9e19d426287b511ae0efc0ba853309562cb461981f106524d62299c17505b2240430f856b189607c41948672877f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c4768b31865a274e19b8333135d23b63338a130c922d2c40e87e10b96185419d88ed0dfa1f04560865091db23b459881eb23c20bbc52e810f13a52cc65298b41166e270c04b8b30963f2c6c2778b1e969b146c79b4b4b9426192419d8b4b16992d5e16a8b82969b3d7c7d382311b012d2e04080df071924ee74d82e912762e9a3b6c76d16ca2d6c4ae8ffa968b199c560cd17186a13cc4fb48ed956e290c56088ed13552cfe8f992b8966b49fc1be8354966301d46704439840a10e40994365a1160d9256dcca5196a33244158c6a82a702d405d8e2502a5076e7e487e303b5247e49a8169123d144e125851294330e94722446188c2406c28e4a0d944a1124500427f84fe434248dc24924be199c3db8a191236283256acc6b196a112466441bf952a06fa3f4c7e919e92ad60eb917486cb0d94956491d8bda02fa2a8c1c50bf6154405f457380aa15ca481c6210cc2434455a91c50046475a289c1750a2509968dd91b90ac507860f08264911f0dcc9cc4537889214da3e1c5010f85212e447891c87cb0f944814537909614dc3f64aa98cce1edc24e925e8abb157428e4a9d8cce300a53bca77176618dc5e54a778c7218ec6554a7395f2025c63241499e5a3afc0a48d5094e326942798af2919f233c1c44a138b8a039a504c1311dc115861ee856089cb2824272464f9426332218dc64521e20c6a2a2caef18b6025c54340038c9e15140014a6f9c5648ba535cac9040219922bfc6330c62074463b8c6125aa327a18bc31706ad13ee32484fb0afd295e49a84f31009293e3198631193d28be1d98df68ec71d8c680489f899e23e4872422f913e08ba4f7c49d18f1092612489ef1a0128566c48f3902aa3a0a509cc0504962c022b0c5210ac246e429f47e78fce3f7c5098fed07f63f8a3f3cd530fce3fac1fe8fe09427101c1fa8ff49413282464583ad076231aa504c3af0762316a42fc85f04962332477c581146d166e47785a10b3628a20b3c16302ce3cda037c06f1b023cdc0a48ed694070a3c2e48d5e8f3701d44fd43f9a2261e6a151c3f91ecd0a6e151829b1f490d8e1b1851c92cb3d0c1ff8f4084932d8c0aa82488823280c2088419081a104c6c640079f6e3cac7d18fdd1d32001c70b444188822824940814112c928260a18a09142525969208cfc92a7254c4b28e849427393c1fc8e50941305540a48e2707f238a2501c4111406103c2038da09407364420a8fec90873cec93d8d908823210c20884090816368a208cd9f08223fe24f7cb811a391f961f387e493db145410249e99eba0da418bc6e7062d237e1678373070d23464688d56888311044f488de91df28dc2cb8a2a91bf49f468a455787da08120a7c14f1f020544760414f82ce053c762455591be15542ab8fc691bf3dec2a98f8491a33dec1ff8f7e916b3d146d181491ddd210e7f78feb082e363a2b8c57107d920660e388168dab23bc46888b51086206436a88de816f3d246f9826d1edd01be03780b684f709ec959484f9a9235341f98d468a8f213c67a42058a8e08124f4c40b07f23b8a4e6c9ad09e22be24c9c5170f3514e629c8d811f9e0ffc7e2498780ea05b246ac52325e5223e447851d06fe23524bdc2ad0be12476321888f10e2206c28e48f787624b4c47b441b8b1612241d6841a917b16042908ce88fd722f427987d88fbb4dbc3f584ef0fb913ee27d84ef1425243662f84f313f923fe54b817519651f0e076907b07861254258851d0f86459a470c1ef22bd235e0408eeb12c64b920e7c9cd039e2832139c11104e6291a454c02d11ad226e1b688e089ef243427b489581aa34ca335c0c30cd51aae06986aa909b0c9c74e434d869a2132187c30f13d920fe23d88fe8bc300842f0482181a23432406c91d10191aae23e92ec8c9b4a2c41f40bd8c6e02f22cacfbf1f8a0fcc7e745898b1213ac27c89da8b1327642798be88af313ec2778a168aef199c24e422f845e15e2247c4f30956495a21fc36d11c507d60e2936d01f60682073c66701cd042e155929281cf1924082810b01ce07d4116c5010676087a0fac6dd03ea08b436e843f140619248df90cb091d15d619685888ae70a1c8e141f581ce07d4293810b020a192419d80250c8607144b390bd112a0dcc33180db02ee15d42bb81a10d5615ca2c8d005096907d636e81f5130e071436e89e91152226c2c88cb88b130cdc4e9448f8b3a328a21fc59d14510d1e5d384f913a508b62ce8c8881cf08b436e928f045a0d1c36e810b0c9246fc29385890a0211d4073843f091d162636e822d12f604143338b17169e270c4108b5a886b19342c48594845b08b40858501068e1b743248993037611d41e2924907de10d24c9c22d021614041a380250c96147246ac1c711a9192e0e3881b11a908b6333822d0dba192c0fa833313d227348a986fb0eae05a445449878b2228ba454c5911951192e08286dd150a192c52e422d8cce0414199864906761b744c3822d150a192e4c990cb151d08b608286dd0c920cec19989870c2a27bc50681cf1d3a1bec32586b318f604c40b6822d115127be08286dd0c920cec1998987139a454c37d875702d2192c83c8c9a930f2e9c52e86430e262ec40a58b82893b33cc63d84f914310d1e08583470bde140424e89ef078a11d44a8898700b2407a326ca9d0b062a5a1a3c10b092a) (ReplayFast.packedGroup 6 0x125c99041618c920bd44a0414b8b9e01ae0a5816106e2455c03581d90c8a05f410081ef0cce185416f846b14d6144c23088310c1e2522289c8e312f6003c05c80a888d701ac0a5816122ae07640be820103de199c30a82df04561edc92f84e70bda0ef65608a570f690b7e57b8afb14862b3c23584ab0cf21a4c4738cf084030b7c0f6820085bf3c0c3338b6514a605d459241d9a2ae0a542f581d880d705848ab85d9029619242138991091e07bc4b588a3084e455c2ec806b04561edc1de88150c2e0b5432884e705be1fac3da43bd877a0b543398ca7145a2a6c65b810f11d50ef65f983bd0c661942035c06b102a151c16a8ac680d72b340358b02891f15ac291848f03da1fa42a3824b163a1124590448f955628e45578ab10e622a9a230c88f026e052c0f786670c2a123c11587b724be139c23087b5026613bc6f78c63012e2a3a247cacf15ee33c427989aa88d72b94567869d15d905860b08649029607bc46041618c9205840a5820103da2302100c667156d05860a5813702c2185c31a846b0b8604bc40a929a82c3052c0b081ef0c9223020b0c5c30ad605843e8814b091e376c0f687810f7a1944273851306e608043da8b1f04963d4a289c7d10c9213ae1669320891f2a9455382d90ad6148c5578997091e2ac20b0c64902c213120a5c1371236052c42a84eb03b22a7416a866715fe331c6348a971946055c65941d986e20b6c0ec829489d704dc0a58855123619242628a9d0cce2bfc6638c69152e2f0c3c591e10496025c88b44c586da49e44a0817b0066007c01a927f0c99052e09b891b0c922644316915711461764289814b09d6293c4b59157098a07ac67884e705be1f3c3da81b30fee24f443d882689d730045f28bff17e22fe42928968829704dc324891b132218b48ab85d90a26228c275814b03d604dc54086d90afe33620a5c14b1481144e5598b3d149a15ac591851316bd18b632489910fa218b46e5881b12170cec3d3462d8c9204dc48d89911216253c49084c503d64d3c67886f320ca1c1431684f3144e24344158a1c8c5b2a2c6508bad0c5a325a262ca4114e213144d2492195962dfc490895082972bcc0a58aea9217192409b891b13222acc59e8a4d0ad62c4c591824b05b22d544858b5e93230db46e5928b052a0b344a0c33b1a21246e48d81370b8621540be8a9d0cce2bfc47f81eb1e05246e1b682a1052a19240b0c33b02c121563338b6a89d729945f58bf109d60d1a33ac09526d909fe1b4827f238116464c884f315190ef64f184f317e50dae0f78ab686af0ebc09942e591760dac26e42b985720e2211dc2e51e25086e33381ce82d30b6c33a8356826f05a409b821b12364ac41de83c50476149c0e292110b2221522aec5010ab9246e0b483710b8a05a44a090d1043705a41b881371236086c1b7c5cb0aed086e09b816904360f142808475204e4ac431186270c5612cc4c9836f0242008400e93330aba0dfc18e4993826e086c48dc3c5204e18ac23a92b10b9617140b4831f12e9086e2e9816906e204dc4c98125043617140b48a130b9619148ab82ad0a2e17c429392b1019a0eac21883870646246a4c9c21b103a04dc2e281691426264c9b08a3a932709348e082a70f69086e10d8169128b0dc428b8388843717140b48a130ba6455c2e5821b256215bc424900f1475086e1b8812522ae191414a88e314d602e415b80a91bda25fc73b8e5f0436399209bc169026e2d148ab896b05bf139c3ee88190bea14720f1c4d111f235aa09bc5c502d20b7c0f183710c8a455c15689930b96174c2f882cf23f60d7409b80db128a21c24c9c2df03c619244c948538c8a214c3894993838a274a4a2c37d070606840d2811d1a89137684584dd055122ee0e288ba83c7174c4c985cb0a4e0b7c2e2816912324d840f191fb14ba25149584a5d82d217144c9891905be4d8440e8a130c92142451d431785b60da48e087f9062d28ee0928fa31eda385c74c826d12fd274e284836293270b7c2e281691283172c4bd915685bf25042e982de8dab145c26842df93a60b7c958816906e2149c32385c5123229ac0f185cb078225149ae83e7016a1b54251899307110b7e0b485c513a6284c32481250c8e246453583710a1205f4230800683c70b740f141378c8e1fe456482df026d274e2e281690b960dc4322915711c602e415b80810e1d0c6618c929e928305a41b890d092770dc48ab84bd123923b61b8864510e1230619d8f5e82d3174c0b4476d878a4ac20b4c5cb02d219240e2833b12ce42f415582cf01b607d40d084c1211505a63b689d302d11db6196816887a7082c6f44347822a23044a0865082d3172c4768a130cce05a45d38b1714ba045430a83470ca21edc37a8751127505a647686670b8a05a45a78c590ba60f4a27cc4ab22dd0f4e5428c9115da478404b81eb0df21bac13b824704962fb493c939119dd05a633381690b8a18d450983d30ca21db43db43d389f2270a0b4c5c50cce28ec31a8a1322a61bf43e0865109f228cc3338a3b1426174c31a91530dfa1f0432884f9022a1bec3ab816916c62bdc8228ca903d614941e94b63a5620eac5b18b809477284c52985d3148628ec4a845758cce15d25c0c115262a454a5b1c4a914452d2e19d838c9107220c37c49518c6a3e5c8f048ed91da0f14280895091db)) (q (ReplayFast.packedGroup 6 0x23260d188c891b30ccc1928b8a919330d40998835118f199c61b435b83d60d6a460cb77017d22ee00e8d5c915b259469f488980ce022c24090b4910b06940d080fb270d220665d820b177905460a681511a7d21ee2e388d90baa0aa42e88179178921c629190070e461dbc3b887790e7e14f42fb92d8867f0cfc1f348678a0203b242fc9ad0496279a2b2c5870a42159242ac28d157d028e23c85d5033e028a3f1c47b08b21eca357c3f30d5d0d3e1a791ce83af010403b876101963cca0acc7e303ad051e9aa8a3f10aa051c0ac8d0490ab28fc66a8cea882339c46b681431d950fe61fc841090a70204071902a907f05ec919483b855641d2418c21724ce41d240dce551a76050c75943198c8a0dc418c47d59b0a26b218ec623063914c6019801f03fd0cde42f897886671f5491f881b066e0ccc3e94003800614c41f98d831dfe360c6ec8e3e904f4ccc7e490748edb47cc99983548c83199c41341db8e7219048ab837103b61db220dc3dd083502a64d68a01024a2dbc0548d591329209e1998b6a8433084c3f1821890372244198880a8fef06ec7ad47eb8e0a176487f913c8fab0c8c47647bd96f20cc451b436b83da0daa3c7c1ef03da2ac2353c1ed03de265a18dd2490d4d0b7601982dd063514a637c86f30dd61c1413c852921a91e2e066904b21e11db6997929e8e73140c840431d8c4e18ac18e44c3a60a130a2b0c5850ac11a4e1d886928e0f2de42c08b728dbb13a4964469d894e13a4494469387ba18dc41d46739ec23d8c1ff884e8c9b425c267437785b60ddc8d0462d812a0aa2307c3dd1ed116de2ea8289091d164619b894a8aff0da443345778122330a2bac6f50e0e12ba277cb3109dd157e46c82a88a270db493a886489df13bc2ea81e70c92171c0bc82a90142226c2c744ef8a6a0cd403581e70c920a242db44c5898a0b140bf44dd806e25da262c1c5242212fe8689221118d12be86b88ad21a90f0e14690e0877b137445d433583f201aa0f3cb310296079c2e380e683e712541e18501204e34d428e8d73212611e20f3c14b0baa0cd42d48649098a199c19a814b03ce173428941e7866a16a432484c502960cd41de85350b521f0c0998667097e4a6c29184570b9a222455b8b5b25122214592925f1a7a092c16c87b703e6079c3d4878f095a12bc25585af0e72466a25fd29b154a2c3c27784be877b052c2ea83bc897f19443db877d1bb50cd60a585d5066a052c1de85350abe12fc3e181330aea199c58345758456199c3db8cad09de497a2afc56b097f171c0a543bd866a0ef425f85770cce2bb41a38a42897f08ac55443bd866a15dc333925f169e2d943db84a90ea2073c25f43358b9a052e29a814b066a123c0fc85cf0ae90cd619a83bd091e0794333864903f217242f18289128210d440a82e7195a32f44728c08886b0b544c043bd891e0794333843503f217242b585cf16e20ef469e4435891e0794333863123761e043de865103f2173c4f84335866a039c36e855f08690cd630783350c1e123c0f2862d0afe0b4c31a915f102a1bf43e085910ca118b60f28a590c66158c52d8cf50f021ef432884f313050cd619483351305183e247866714a6178e2e781f88aff123c2b1c5c903f114ce48e89010d1d130e1d984c2891f01ac24783331c81123e0358533020a04dc2e781d922ae109c2ec89170666123a2afc2a11a0e2a541b685e2877b139c44783bc8a8f0db41504533966201aa250c6110942226c88643578a6a0d5a28fc5870ac512f619288e0879b02d425e412780a6049a172c393107d06fe3b683cc82ff484428f4161830605fa035c1bf05ca04dc0a5806b02c214cc2a382c922ae0ab4324885324221f522a3d1570bd60ab4167835d01b60aa2299c1bf22ae0b940b0897b0b9206fc172816122ae04dc1568371029601ac32282cf23f6036c43882a906e21186322815b85b63d7459f815a85cb06fc1b88137029643440354153803a054a0dfc137029601ac0df82e506da1184235c28b0551118609b814b00d619242db42e5826e052c03586490b1d06fe0b081bf05ca198c324932123f625ec1dfc64308c10b9609b814b00d6192417281bf0c92058409b85ed02960efc0354461867621c21dfd321059e070444041bf826e05842eb8649026e052c0358161037e0b961b687d105520cec29982e4840303748db88bb003e422a0dfc6650982240c1544161826e052c035921102c20dc43e2915682c304dc0a5806b0c9248440e2890a8297192408280e70b8606ec0df86430bd64e243328a191a3501ae1df816122ae0dc40a5806b0402199c23081ef0b9211ac4648b5912e511ae8ab8371097a125c00d80bf051e0adc6fa870e88c30dc48ab82010bb2222c5a08a53164a2d9449d81750ad6148c69743bf82c2052c035813710aa455c1b882010cce2a5c6018cb3194612ac514824d821e19e2100c24d238212f400d4161829604dc1008161077e07bc333846b08c21edc92f84e70a2604bc4b98cad05a613bc339813310963332289c1ef1a4a2d5c40a446183de1df437a8cf508c111ae2e4806a88c3238409743bf82c208040a5806b0cce2d6c58b8b4114a62c942e4856b0abe2d920b0c16100d50bd624b8b4a85bf12f405f4201826e01ac0a5885502c219243338a9d12b2328c16a820106be23fc1df8cb28403) (ReplayFast.packedGroup 6 0x1ff620c8f828eeb05ec78345bf92460274133826b1e9216fc7b7476b863e3b023aec72d02aa14a2386c5151f011b167318183030e15fe3df8f0681d303a47b880e3044b08946ab4529863e398a27ccf070dce3b0227bc6ed1cc512be75c90ce85f70ccc277932885c70b040f6832b0416410487a4253858207b42cc82fa8453195c00d866482b722a405f817b04a60d620abc15b0baa055a0adc4f7095e08a4603815718da0954667815b0de64194494415b89ee2a7c5b9815b05c62f2a27bc4af02ae13dc16290d089ef12bc0ab896f10c912be114836d180d0b8e4268a308453055c2e981570b923314667852302b62f2c16c81570baa31b465d8449195629dc27c4191858247840f5888282af056c5e58b7302ae13dc64741578322333c0ab8cc5160a056c5e58b7305c607cc6278cab197618ec25592f70b9a08a2171c157198a064466785231926056c5e58b7305a62c142578a9f18da025c65d84490a820eac1d78c4f195629dc69a84ab021a4c420c8ccbb095e2c1454f8b7302b62f2c2e38c6d012e0644603817505c506460c885c718d906465b984af153e24f42578b05153e2dcc0ad8bcb05a6055c6628c93012e0bb437c86fb0dd61b143fa8191048e05c41b6835885c7414c5184157997632ac255815b17962dcc1698b05095e2a7c2e285d1199e31b4224809702ae301c1719279036605c43b542e3a50649e41b6817b071200cc1718b3489ef32ac9838a30895f2dcc58284af09ee1bcc38285c7160a333c48b891b180d13de0ad8bcb05a621ea257c4af195633140ad8bcb05a62c145188327234a1bcc37f87fd20ed12be636815b17960b4c0e28b050b8a333c5188327095e1dbc294810d05d21bcc37f8cab02b62f2c19382d320ee0d7c27b89108a53067c65584f782e2480c65d44af82b62f2c37b91e083bb0b540f5926b058214a20adcb7319760ccc257815b180e0774647880d16e907760ad8c070afe2dcc16a84af066607140ee8cc50e1a333c29181ef0f3e205466887cf09ed1c3625781dd198a15fc0e2833302b6301c5b990d70df21e0451885c90b86171c58281f9192633440dd8c6d1e5a0b0444e8e611eb6313c8698501063e1d720eec5c516e6333c0ee85d3160907762bf815b180e0ccc86b81dd123512be08684af197615fc0e2819f02e2413465544af821a15fc0e2936d02b6301c5b982d506661dbc3ba86f70e1a12bc1af838924d60a2c582457f953e2dcc49e833302b6301c4908b73125e2c1454f8c6d012e435c37d86c50afe064249ec10f146124be0ad8c0716e624846368a9f066625bc518810f21ae1bcc832893b199e24a665d882b195524862e3815b180e333c2ea8b0504962a7c5b9833303d624142bfc1751975056e32291c106d247cc0ad857e90f707ac17391e1066621ea48dc2d504960d241a2817106be244248bc5d102f23312488d0d112ce07140cf810d0342036c04a836706460aec4888b05014e174466281f111060bba488d0d1038a0a2c0d04273878607e2088c273148e0444595427384e629b408789ea921b297c08a8ba8893f0df424f4903809616c247fc4cd266123ce178813107e20fb409f8ee68e0f1c1c5b648ad80424582044c08922a10bde45682f7080a0ff469d42f79e7a105c69c42f39a5a0bcc17b48dd803a00c41e848d98bee1232463cbd109de2f0a3b6c1c310d911861bd81f684b70da467c91c104b60b6c3b6846113d1230e0f787f8898f1fe426381ef15711fe62638b008cab199c260433186664b9c192833106662722260c4c10666231a260c65518aa240c26046358b8a04ca260c6550ff229e446184c10caa31544618b950c6a04cc3fc8a790ba204dc0f28b3717c233c4273906110aa0aa2461c1330caa31543fc8a790ba204dc0f28b3711e6230c5f088ff219d230e32291c105b649d428985c511851fe659b87f911ba195462a88d911ff1bf43e08ac124bd236632a88dd18aa060c47f848f03ca23641774903942604ca3fcc65518aa1fe45098c4691ff1fe42e88c4691d3092c473c95f21ad237632a8c5506660ca45ca48d9821e27da463cb95064a2cda411c5270c7e499441182b707ce24ba32acb370caa2f8431e8133118e2e541698713064627dc2e98ae123c21bcc37f88dd11b2313246ec65517c218f44638b950266174c57091e10de641941b68665111e17ac4988c5102e2174460d92bd187d231e32a8be10c7a0ce438946558caa2e5459b863d13ee0c9c16a833d0266231c37986ff11b2313419f81db1b3647e246cc20b0c720bfc09881da918f0c9c46348c9867223b2463d34f0ba62b8232ac6550e7230a232acb3713ee044c1998c3f16ea13b40edcb2d11b230d44648b8b03b60ce446341db91b230d432a88c91716199c0ed8c3691b323744648911171523263fc8c2f1192174c56b48c98caa30c446c88c9186a23962c682c1041634ac8f048c98ff2172c61748af84964d5c86b47f98a6a04ca32ac133165a19543238527119217ac2e988af05b60e8c2bd87f9238122be56b88c90bd630cc2f38c350caa0ccc5eb883985820d6a32ac5d315ae068c61a8839186e2cb40f58b8b23c21be437592a7048e225c191863f0caa0b0429388c90bd630cc1ad8bd719de23a41f39191211e153241cc1a3115d186e0f792a70dd21bdc3bc926b0c3620e2470c5d1026d))) (q (q (ReplayFast.packedGroup 6 0x3cbc06b8d5708be061c13391790d221d343d9418780da3cbc1c08f7701ae355c030845f01920214002818703061e7434386910e9a12342f982cf05220a9c39a81b1035e3b0478381011a8a471a0c3c06d1e5e0e047bb80d71aae018422f80c9010a00143d98745059a0b3c1488735036206bc760814f928e3c1a048cf77011e0244049928b1e0e3dbc23c83411171013e43d80479be6040c00e804f009a3d247318f830a760274111845f008e01b479780d7029e061c7bd871f08560ee425d8f80830f117c06483d4829f01b479783db1a9e20242aa414da1e23b0206bc47f10123e12036c00500da355c06b8ec102821f247314103800a407a074c45f0d59035e0368d57015b00148ac90f0813b0014040406d836601c42b34045a63a026a004c45f263a1e72002c0051ef22274074809d008a053c6ab81d70d061b3c0048f2f01fa03040de4045808a0274797800901ae37cc036818703163c1c7318799009a0de2036c0051ef203a47bf80d700da37ca022c0051ef2002404e8f2f01fa03a47bf80c1030601140c180051ef2002404e8f2f01fa227407480c11aae053c87581d6808b035c6f9879d0f8e1a32002c009013a3cbc07e80e91efe03040028d5701c2035c0288f711be602140228f8123223dec033847d015a040c0838e63033a010c1a980990d0e15b439a8f7705320a5a083c43112c5040e04e8f2f000a355c02880d71be601147c080ad0862464407080090c52189444e838b1f0615ec4a08a74815b060c0c3818b1e0e398c2668878808b00146ab80d71be6027479783a5015a00146ab80d71be6002404e8f2f01fa03a47bf938b0da61d340818045072e0e647bd8f7d08b61aaa081c0e91efe02b404e8f2f001203f49c586cb0d1200146ab80d71be603847b880c10412026c0ea845b07323df207ec1ab03523ddc1878ec0808b035c6f980090c4a18ac05a804500863d2473180fd0e6502b604e8f2f001218a4312814d019a3b02002c09d1e5e01c40a781031d8206a40028f8109261a0c34286cf0e9a215c0568f7d074a1af46f940ad81d23dfc23d88a8800b027479781031d8206a4038814f00c200240748f7f018246447bd847d11b2036c7b882250d020a4c7b781df015a022c0438f7d1e0e041c00240ad80e2027479791911ef6236406d8f7100c2040c76081a901d23dfc23e814f044a1a040fd8f77015a0a5a112c071092507ee038809d1e5e46447bd88d901b63dc40748f7f08fa053c03088210cfa124a081c009020643c20a7c09d001218a431280cd0e59027600486290c4a037c6ab814f044a3de405a80b90e063dc43018df301be355c0748f7f125e02720eac009017202d4133826f04d63d247b781d500ba1dfc12e409d913a216c33f868900760024312862b018202e405a8923013a026c133826b06a63d240c18f6f1e0e075402e81fb04ba06243bf83c10e16398a112c0b501721c0c7b886031be6037c6ab80090c4a18ac44e80e91efe030422f82251e0e14a43a089230312099c1378e631e9203f402c888d03f60e3c29a92468a53037c6ab80090c5218940a7c0cd0a2e053a112c0b90c0637cc0748f7f08be02d43818f7101be355c004889d06a6248c28b8f81044a053a1a9c0090c52189431580b904ce09ac1a98f6e8927355c44e885b092513de28b8f2e844b05748e38e6305b645ea004c009044a124e27b8df2852f198c7c24225816a02e414b8f2f0e063dc4004822487bf3e040a7815d0a510a5e0048d5700760a5c7c0889d01d23dfc6eb867f0d120f7c7bc892f12410f7e0048d57052e3e0401d889d1bae19fc34480e91efe117c3ce86ed0d89002606b80df1be63cbc00483a58306062c0c3857f1cc5002606b8df301d23dfc0048f7900db117c0708f71113a03043ce86910e9a245c249400980123dec1cb842507cd002606b8df3052e3e040748f7f00da3de449780e91efe11f406f8f2f01ae37cc14b8f81113a1aac3a4874721661a243768e63074a00241ef860589b21daa1d2c0d71be6037c4908f2e80db037c79780d71be622740748f7f0182117c02386ab0e921d1c859871f0d1242240368d7501363b0425b8e63030635da14bc0e91efe03041d28f7b00ce11f43ae8df3123603847b8893d1ef2117c14b8f771f0618143578749216605944a0c6630aa90a5e06f8f2f01c23dc4042889d01d23dfc06082970356245c87e493da0ae246e05a80b9074a3dec3ae88d91e5e1c0c43d48d99be6355c0748f7f08fa2274060891b0e9223647bc848b125f115c22d89298d763df2490c0c10dda1b1404d48d988fa117c245475d81ae036c43d456d86be0e2a2b3cf2f0eba355a1d2c3a51be6035c27bc0db07950e967c191911ef222740748f7f0182117c2b68f7101ca03846ab84f70ace3e141d2865f25ad159e23f88d8874b3de40748f7f08be22740608567074a24466f28f7c89ef3cbc3a487470d021a2448884f6874b0e942e38d728adb03a47bf80951f06227415d86050ada10ac28b80ea8adb0fb41d184c10ada184248dc07103662274340875d10b5245e3028f82922301c444e885b063e1cb2454c89d01d23dfc060848b08b637cc06d8f7119ae3e0a44ec0e91efe22747c084131f0522760748f7f113a3e0c20491911ef122761f880e91efe23447bd83f311074d747bc487b844a3dc2406c4051f05) (ReplayFast.packedGroup 6 0x13601280050922335c2fb8f71044e3e1201dc03b0a2e0132036c42b0101013601d8f791efe011c797806d1aae014c0268f7c80db10ac891806d015a3b02036cf791efe3df422c847b0116034c0088e63008e001403181a90cda37cc0468d7b0306427c02dc291017d014e3b090f90fc501361cf8a95206500ee7bc8f810022398c25d80471f06406450780e70b8a170c98d8a06802301b47bd8011008e001403c803501f63c1c029804d00763dfc10e86830d9e0f9c24a851906223cbc3a18df2807701346ab807900da3dec02d8f79007611fc8bb8f8480a7016c7bc80531f0201ee2068f8280f3016c7bc80531f02001403c83f1081e107c6ab407980f23c1c03d830f1e5e016c7bc80531f02004402380410d061b3c3a191711be501ee02d8f7900a6004400285191efe0a4c86e8d57012600ec6f9847f249e0c447c2828d003624ac326812680f3016c02980111ffe133c09240418082375a036c05b1ef2014c7c08011008e0fd403684b7099e03fc03c8ec109b223d43b286a5026a1dd203cc06d00b6014c26780ff21e101b6008806d1be601e476080f9120d01e603d800500a63e0402d8f7907ea0f6c26c81db092a10da036c07b00a63e0402d8f7907ea01b47bf849500f23b0426c81da80f7001400883111be601b47bf80531f02011c03c8ec109b21464797857f0c3a1d0a03cc06d1efe014c7c0805b1ef200446bb8d570a32251c79783a5077101b60298f8100b63de41fa8011000a11f414980c90076122c6ab874900f242cc8448ec080b701b47bf807b1ef6014c7c090131aae100c029806d1efe404c6ab8011150637cc03d8f7b00b63e04023885b0cfa1a0c3528769010e12dc09480f901f63b0478384d90269021e0298f81008e23d43b5406d80f63dec0298f810022011c00283fb00da1d2434080871efa030c6f9885b03f5030e236831080db01ec7bd806d0186014c7c083fb08fa121c0268d57019e122c22b843d271d030e008870a810f014c7c083fb216618147ac406d896e3dec0298f8107f611f4023860503b613f432e83c50eca3e0c392806d07c501ee02d8005030e01ec79f8f7e80f701ec6f980870126115c22d83788127011c0298f81082a216c342874d0d061b3c33f868901860044245847f08f63e147be817b012616fc7838f710e86035c797407b80a63e04008804715063dfc03d8d57019e105408387490d02046c7a490bf079501ee0088a8300a6109403d851c810f0e5c0438df302060f9a083c01115063dfc002831100a63e04067841500e1040e0028425052d021e07c8ec101f63c1c0d6808700c600b41cb8047000a0f9c1f884250842355c7bf80c310b619f48bb80bf1f0a0a448a740538206014c0838f7900b613341cb839d0ba24e3a083c10700a6040c00287c91aae00ec23d81d6820f14547bf4103800a1f246ab8f7b00a614547bf88d108fa033c01d8f79099a040c22b848b05321d22081c03b1ef2033c0088047000a463c9c78df30732216c7be868508b635a2029c0110a02049201dc011008e0a4c3b090f90f6500460238183002237cc029819b03323cbc78381a700763de40838f7f01a606e436686810ec2040c6ab410780763de40088df303363cbc0cc8f07034e060c02381071aae032c1e04107802237cc029800522e600446f980530b622154111403b802237cc029803b020e05768098d56820f041c7a482310b623dc2083c47310a900ee0088df3033600ec6ab81070a3900ee0088df303363cbc0cc8f07034e011c0c18f7f01a606e43668681000a00ec08d902d1e9101c622b846d122100ee03880111be6066c1ef4011830600447bc815d1aae0f54797803b1efe0f7c1a0403b80763c1c1ea8f2f02ba355c0088f7900b61c3404780c30306011c002847108663dec201885b0cfe1a0c34486cf037206ac7bb86570b723dbc3358f70886710844e085cb094500ee1ea8f2f02ba355c01d80c300223de40c180470e861b3436586810d12216c04d83f108ae1ec43fe8f8087bf14748c888d087ab05740088f79030614641c0cd571efe3e0c01d8047082e24bc1a9415d82ba0e040088f79020e06cc28e4381802209768098f788023004406180c502ba355a008c183000a0e047c0831f1d8209742198011083e3dfc7bd83f108fa002212ec183008e355c3a08f7f0a363cbc12e869a878306e412ec25d0d990ee67838047081e1d0442d8f7f0d061b3c3a181d48703139c10f4379a06a3df21a9c85b0186457210ecd57008e216c1e5821d217e37ca1a0c0d3008e00ec42d867f0d12026c8ea845712510c3e6ab804d809a040a14ccd57008e0014340885b1be60a5e816821c8527001422b845f062237ca12ec68121e63e0a112cd6708f108264fe8a010b0627fa0fdc7c91aad077e2c188ee83af448c7be406d9166286a023c0471efe01b40eac5191e5d057686e8f2e829b049409080ff099d011e0ae804700da3cbc6bd8d5703aa424c8d48e63003e050c0a641d5808e05746bd828d05161fc20d8c057000a40b423b91c50fe10576023806d1e5e066c73181b11aae05740dec5171f0106c636b8046830f1bc46ab4091882e3e0a023c005008e3de410a806d1e5e145c1ef8d56809f032445f809a808f001402383f1081602046ab40479be6117c1d5848700da3cbc023804f030e0e04048418780da)) (q (ReplayFast.packedGroup 6 0xa94002803b1ef6019c0388f7f1fa610bc09c40718356013c7be808b008e001406987f3213e1d340c18071231d00ee2128eea802700547bb82a5035600e47c0804f1efa022c0088e63008e0eac25d803b1aae004c031800b00ce3b047bd80531be6016c03c84591efe135c21488d280f3013c7be83930022398c0248047076a1c843518119030606140a7405388ba378a009c04f1efa022c01c8f81002a3ddc0d582a50076355c0088e630026016c6f980c508ba374c34a4013809e3df404580391f0200547bb81ab054a00ec6ab80130083034c06280d11efe37cc4818f708027013c7be808b03560a9401d8d570726004473184bb0092011c85a8695232e1a8438f86e30d920ed422b845d1be6012c6fa8ba50306099c03c912f1ee2004c8f4824f1edd00ee030840f01964254020401580723e040278f7d0022398c00286571ede00547bc804909760e4c01d8d5700c2103c06580410cfe1a0438e83b508ba37cc04685bb1f0a02240d381a91e0e3b040c0810106ea04ea01dc0111cc600e47c080151ef212ec0278f7d008e001401d8f85108e16ec6f9808f08ba378c0788f068077004473180151ef20124002803b0cae3dbc01c81b3009e3df414f80530b72023c0468f07033a138c6f987cb08ba1eea029cf711ede0a7c0278f7d0b5600447318f811ef212ec7c1840d0bf2014c7bd84290982135c2e18c2680a724fc2a992a4802b00ec0ae80391f021ff406580111cc600f4002803b0cae00e47c08dd70cfe1a240298df30316026405b80151f05014e33f869f0cfa1b8434080cb0022398c01e8061000a195c7b7835f009e3df4023808d1fa62a0c2dd80bf0b72099c0c18f85107a0a447b8824f011209448e58013034e44c201dc0391f02013c7be80111cc6011c0028f7f008a034c6f9808d0b763e1401d8d57007a014c20a8dd7118a3de433e86850bfe015c370874d1ee201c405391e90ae6099c7b78f49039a093a01dc0391f023dfc00280451be602342dd8f8500b6034c01d8f7b009e3df41ca8f830bee472485987490ff500ee002808d0b763e140278f7d007602fc32b829105563dbc7b888950bfe1d2c17287771ef2177c1cb84252289016e1f88eea8077013c00288470cae20f201cc03900763dec02d809b1ef1016e01c803b1ef6415c4068d568073145402380111cc602746ab803d019601dc33e803b1ef601146f980391d8206a402d4039812201146f98057011a021c0ed803b1ef6013c7be8481072a011c0088e63013a355c01e80cb00ee19f439283e10c6e019c273808b000a016c0d380fd03563c1c7bb8101238e16ec1898f850736156401c81c90cd203cc07a91011771016e046804f1efa1204033808b000a016c39a409d8122021c06140458022398c0c5804481233de4043804f1efa00ec7bd84810022398c02385151efe034c22c80530916355c3a386890dda3bac6f940878022398c0438f7900920fc40278f7d00763dec1ca8481008e14542838f7f01a61164245874921661c7c7c18165076e153c29a81df0b9a0822043c3f1009e3df401d8f7b072a120403380111cc6011c002842d08623dfc6ab8f8301a600f403b8025053219f439283e10aaa16ec7bb81ab1a16006c7b7403b809e3df402391911ef214547bf803b0856014c6ab403b802214548c883e70742135401d404f810e37cc0278f2f0022398c0c580910089021e2378086809f145c027409b87ee3e0a048c515009f013c6f9846f009e37cc043c005010e3af405340878b921142027cf810022398c04a8043009e3cbc062818b008a021c78390111ef212ec68c85111d81021e0278f2f0022398c0c5804501221a8404340918d9a02b2042c429013901760028aac809f14640088e63008a060c0c48f0702f600d4227803f8b8e115200ac04502ba01140088e630086011c1a9885b0e7a115c33e867f04ce1c9434f804f002a3c1c42084b70a96403200acf7100ba00447318047010a3e1404889c11ef600fc1c7801519c60f5a048cf850b8a11a47be80911ef610841cb92a307d102461ca803e810b00141568898809f099c02e826b21da3dba022c0450702013a022c04f000a2ab40278091008a115c35d40459efe3dec23e80851f02024404d80c90022398c021804481370fec1208f7a812302147c0804f1efe00447318043008e00147be845b0122355c04d83f10105026e0088e6300863dfc7be845b0192026c348874d1bc9024620a8352810b3dfc0088e630086011c0428d5701ae3df422d809106a5035e0428d57009e035c46884f71efe0d040274085a0ae013e7bf80111cc6010c0238f790f3a1a2c350804f07e63dec07c8119096e00ea027cf7f1ef21e7434586a1008e0044731804301d212dc25c80f9022e013c01d8f7a809f1e74345871f21661a1c22f808500ce013c1c88b1502ca0edc334863703d2160416b90c081f3004473180ef01e213e2074c79d0d161a84064804301d2005408c404f88fa117c1f9804e81af108c89140c3800a020a043c0111cc6061407880471f0244bc04340ad800a21ac0088e630d7244740568f710e120aac39440ad834e011c03c4093808e0ab403c8f70810f40447bc407981a206da01dc00500762ab401d839707ce3dfc6ab80cf0022398c01e8047000a0fc403b8f830d0a00943a6804d08fe02fc7c282ad0795) (q (ReplayFast.packedGroup 6 0x1582058c02b0baa26d2056c0e70a6a199c04ec9c30b9a00e64da802b937a115c0158039138a014c277806b2382455c12d81e5048e17643f4856a807300ac1b689bd247e41d44d785d90072004c04e80b1075e26cc8938265137d02761b690750bb248fc4d789b7076602b44df9345007900e605b8039136d00ae4de80c30056004c01c850d136d00e631e80d1013900ae06189b1137a031406580d5136e265c1d980390a8617643bd878d10c215ac2f589bf015a00ac4d740c5818626f422b89b3075e03144db83cf013a07e47b2409d8c7a12dc04e803d137d0356061863d137a032c4db80d1813a4d144df40cb818618f44d889bd0e72141489389af0cb226fc16c83230c72082c8dd90c10ef61bfc3c382ff0aca136c4dc40c58a1a030e22b89c500a601ac0fc85cf1bb902de22b87d3016e19141bb91c105b6455c91f856b048e144c2ec89c50b3a1fa40f2848e816f26bc27789c50c7a02dc05883af210e26ca05bc59f20e214144d940b186da41d42ec80ad137e1f5c2b583a7137502b628f91b92489027629083b3047e1dec3c3809d13620db433285d9015a147c4d740ad86ee47046b8856a813b1f4c05685cf11da270c19c809c815b14844d7863905b219c425389b8813b199c4e2409b878a11d4280805902990266415856a81272a2c5248a6316b22a32048c63d0a1101ee199807b0ad5022e088848507ba2622044cd3902823452043ca0d1469021616986dc80f70c945e74079921a2c6203bc52526c501c650089711329004e353801280db131c7af406783da2f12030c33306460174030806720e62752033c06100ba0c9482489c480a70174029406396de08e2030c33316610176195904906662cc49ad405b881233da029c3331662271419289d4809f17342e583ce809b0db44b340479dd62212021c9f100862d92022c33309dd010e021804516b612ac0238b6b009a1dbc3dc8a130b22497a026c5c512ba142a023c48f03ca052c199810524be34f43db856b0efa33e48dd8b70808b010c445804516d613bc199864506e24dec035886503f101165ad8043168217142b580e70b2223c492f40438b8e17445b580430ad6039c27785d5156e0d2c592824b22ae0dac2ec87e8808717445b581e7020a171c2b585d503b2455c55b8b250bb2092c1b587e88083082c000403d936e00ec4de89b91366167c25384e9007a26d496888f70ad61724353403d8b3e175435388f6807720d42e585d9138626e42e889b30b4a26dc4da92b50912174c3aa89970cee182201cc03b20ea0db401c403b936e18f44df89b90076402c4d9403ba52e1a4a01cc9b722ae26bc4dc863b094e099c35389b105b21f4c01c89c3224a170c44b84e70ad6127c46a89b28073166447b8019a68a26ca00acb690e0d004e4d281eb1379004623f909e80170b3c417916a800b237c1c6400180263e0c0088e63000a355c01e8001009e3df4023847b019e105c03b86850e9a0132002c00100ba00147c0800b1efe013c7be80111cc6011c7bc80490726101c22c84bb076a1c6c39087190ed208dc2d48f8301ce13fa002c001000a01b2005c0850003002c79785171f0200040088015027e0c7491b84d109e9005600a800b1b623cba00ac00b1e5e04f4000cf7b00163cbc76080151ef6013c7be8ec1000200647ac800b1e5e146428b8f7f07f63e0200cc0111cc6013c7be83950902011c00287270e561cdc814844d026a365c2d48f071eee023c2dd883d05860d4433081e0802b13640de40019d820004009cf7f00160752000c4570022398c077804f1efa3dec1ca806700163cbc0458047000a116c22c8df31ef2015c8f880d91e0e06b400980cf01aa355c7b8901d04fa0a1c7c08f6f1e92136400081cd0031004e0d68f7b00163cbc0278f7d002642bc44482910c05004e0d680111cc63dec0058f2f008e4d4c26c8f81203a06c2005c04f1efa002c240847b1ef63dfc0098f3f1ef1004e01c804f1efa002c23d8f7f09063e140098f810022398c00a8d57007a375c34186cf0cfe1c7433e86e10162001425d8393076a115c22e84451be6023400d80bf002e3dbc0498f710306472c7a78f48802b00e40278f7d001612047bd847b1efe004c7c080111cc610a48098f79097600541f683e70cb600d42698f831856041409d40158022398c7c084bb009e3df40238ec101de3bac0298df280273e043fe8d57202601ec7bc400b80723e0400587fd1aae004c022805b1be5004e01c8f8100161ff46ab825d00723e0403d800b80263e1400a8f77035600e47c0804f1efa022c0088e63000a002c6ab803d019600ec030400b80263e1400a8f77000a010400580430077006c14e400b80723e040278f7d0022398c031800b00ce3b047bd80711efe01146f9803b1ef212ec22c807880e3019c7bd8f810022398c79f842907ce3de426984bb11a5010e00a8f770356013c7be808b008e1cd487b4013802a3ddc0d580391f02013c7be808b0022398c15280131ef201c46f98043018a0114044815d00c30184043408980263de401c8f8107e202246ab840322663dea044c3f10026220a038c0131ef200e47c080710112016c6ab408980ae001420a84031efe3dec239843280e300547bb82a5035600e47c0804f1efa022c0088e6300e2355c030803d0196021e84a8dd680e3004c7bc80151eee) (ReplayFast.packedGroup 6 0x1ba42e385350faa26b41b68995003228040388f73004e091c15d83590b4e48820f0c1d913aa07044ca81e10bd6190c332835f144a098c50d41e1803207644ea82d30b8628dc0ab8053178d07662e18a3700320ccc67c825b02ae053c16a8bc68383170c51b801903b2053c16a81c1066633e40efcbc702ad070600c85c3146e27542e489ad0382077608c8156838317244d681d9029e170c51b880b0bd6190c332835f105e00640e0805303b9076629a85c3146e00641b6825b13aa0b4c2e487d5009a0c8c43782a102ad075e37b877922be16f419185b502ad075619d80c0839b433c5fa920e8393161c71941bd9686295404b8ab8837322b402c939a836f199c08386151f2e0bba07dc4770342069407d88fe836307e473041af803a2f320d6ca6f103506ae339884f08160a8a0d4c2e7020d058e2cd80f882a322d40a8816283372a040f6897e83333ffc0f141639a3a058c75b418b8aea1c020c3c01911ce053a032c06524c5060e9ae896309ad06061fc935d07da1f9a09ec24719dd03061058325000101a6192806881370b040134093842e437c1c2404586360f9a01dc4c50075005e00b80450cce0302022c017008a026c33385cf0125026e02281830f8607e42478183002e199c04981c50f9d024e51484f3194501160c187c309ce23844ab809b0ba600ea00bc0930af2060427784e7002e13cc3ff8667146625ac3da4017812615e40c081830f8613bc2738017142e15ac02280e7091e2a340f28957021e04f417783ab24dd024e33384ef09ce024c3ee8ac112d617d48ab88190a39024e27781830a6a139c3e18017091e061c04981fd1095061e27386490056041c279896b10e61ed200bc4e706e2455c0e28016812713bc32285350306011427380e7091e07944ab8815027a0b4416a83ab0776489c55a8fff1eba053c279810f0125060e27380e70c92282c27a818306de1b6427788ab0cce27bc24d85cf11464184574829525d20b542c441838c920ccc19689ca830303e427981da81832b042e584fa80230044322863d0676014c0c0813f0b9a06ec0604181892a145c0c04011892a004428e818190fe1b5c06f8215126623f2008c5170b8e0604283849510ce18a406685cd00a606ec06081870022060c05d88e28307061c2ea800b071103062ea81828023014c05c80c10432238c2f88ba1069e0d3440081871dae39fc7e780011e423cdc7ea81ad0282061414d8010830f0c0419d4181a016014c0c085cd0b8e06ec2ea878b0a2e060c19d837112e9060e0fc8ed71e6e3d7c73f81410025060624a851d25ae21fc06f88fc82ff0ab441d4041865601020b2c6b102d9050e7588d370286393a0aec5c70f85053e3ec815d13be05944f3866713ca13bc4ee8019029e455c1b885cf13b216243e28999056226120b2c15d13be18f480580f90b3e00640a781ef13b223dc4ed415d82ba279c3ec8845029e03cc464884501f2276c4f083dd07da271c418886881e7149c447923f01ea153407985e10421053e0a789df02ba14344f3415d8cce172c4f2414f8fb214d428689e70cce279427785cf13b6455c45180130c66176440c89e10ac21f3c07c414b8a4212f40f785871e1d04f60a684d68277173c2e189a90a4603e42e685350d4e167c29f87830eae04ec4d0899d01f24ad44cf8503113e44941d083ea8277173c2e189a90a4603e42cf86a70a7e1e0c3ab853503f217344ce89a1256a267c28191250c1e269a07cc13301f217144fa40f9827627240d184c10272266c160833101f204cc31e801906b604644eb89f30a1a14ac44780f5042204d209dd23f01f104e62e98132826b149c07941298346130207cc0f913f1049e83081c51fa6068208dc013219d046619288e4822f096c18b411584b6447a083c04316f1040e12d891882030454254867881ff0da48e0825b04fe434493f825706b903f60f28cf081f3068c32a40f59046174c84740f38c7e263c2a640c7889205d486b86f320ca143a024c1f10a460b5412590cf120a4bfc37c86f300921bac3c987050fea48d42d785b3227a031c0c4845d054a120c0d790b881e3092c19990d7115e1fac37940ef864a0d6a074cec910550366333804281af09241838a1481ab3a5c2058e8881a30b040f5824524d5032e1d7859f03de49bc25e4017a40a418400b90d0819329cc548400981920022062cc1917a62b4c41c8b2881332d9c04c8b5c81870bbc3d283331709026604c8b42816f455c19d40b195722be40588ac280cf019c56140b185a60c9c09882e90de61bec37f86b320ee21d40b540ad8876329204ec2ef05da0ccc16989d4807700ec83091b7055100ee1b681c507124a2c830817f002e0d8c153922520ea08b200cc019137a00e62e8802b805600644de402b8056172c4e1402b8cce27144da802b007226fa015c667138a4d140154039a0e218f4281900b136e26cc20d89b8805718fc368803a803300ac00c89c4805702b427784271bb9006629a8019137e161c01589b5007217648398339135e147c3c4877d21ea17544cb403d86320b747e440398a6a00e44d98019137e161c01589b50cba41d41bf93408033006401cc5350fa60fc401c89bf007a167c01589b5111e140c32588030a3900e629a8585007214d42c2809d0162265a04ec2670a6a161404e89b90c6e171c2b585db0026))))) (q (q (q (ReplayFast.packedGroup 6 0x61c5fe8071177a0b4c093418781c6058c62082d5024f061c0938c86830f04744a685d30a0232d442581de824f047409340ef82c6038c3d680ef030d049e64e9103004103be33380ee8053171486881c504f600a423040ef929a2bf408e80ef22ae01c45fe934f10721bec65f87570bda14cc0108c9d038e218c2ae8c8681df2bf416085f3177a049c0ab85c5197e03bc5fe833b0b69061e3338afd023a32d4160861b0b32091c11586db26a2080c0c38bbd1102349465f85eb07ca25520c3c61b048e47045fe82d510722f1c65f8cf902ad058e071866716cd038e42281330a1a03cc61d80e3007b0dc48ab83390079038e0998b8d165e04642e98ad8801301cc04080df01c63f3c7758e071f8a11f44b1935d1cfe3efc2ca8d610011056e3f0838c81cb1914321821701c905362b581ef199104ae65f8aa118164e5c657412799822ef408c8afc823f2b4408c8b8481cb191431e833b000102ae21a81a8808312bc0e440018c8619140498385070e02ac31e8061038a04fc166800103760bcc46386670042055c5e28b1914be1484087879e80030e14321864501560e1c16681c500c2024c00080e5036618f4312811f0042055c44080411632297c2e9810f059e41441538355170901060208020823f17441c286430c8a02ac1c382cd038a0394049806100d608cc87d80270ba60394321862100c20b3c84782ad060a11441f780170a32145c7dc411d86662ef41928b66822f0ccc5c28325164d02f66a88f6b07fe3da2055d28b103d02a65a3809d813a199c643409d98fe07bc04e923f17460b4c192934510de320204ec09d247e2e8a04ecc2118fe0c9416981ef0b3220540658c830b8e315a043c113004101c68ab83710c8a470412d82db24ea006c1e6835c80b34a2c0ad4027901e05f2010c1c1004e016401d8087013a26b403880bd16de04940548063017202ac06d8451004239d472d825f04d239ba05ec1170b9628dc01d8059013a01c40e08087144a280450d84ab017a11d407c848908c619ec39d40bd80b2070401d80bd013a01c44d68087004e006468181eb1bd5045e0e08059007602f404e8071010e28040138a3514561f5429185411bd6340c0e9409d838201640438a25140228d4405809d0ba628ac29185cf146e045c2808a1b0956212c6948156822f03e40b183af1a3e224c29e40bd88a600dc01a80230962081a04ec09d0ba628aa04eca0f007601645008995038228d400c81ef1e2100ee04e85cb146e01645008027038228d4512803b141e02f408b92b102ad045e2548d28817b289401d8a0f0952070402c8087013a172c51b81c5140228d440583ab017a1c44694876f02ae1d4c02f84e7109502f61d580f920764b3c96692c30e7500ee0e08059010e02742e58a37038a280401d83ab078a03e4967873b20ca045c0b8819f023a23fc2e981268077027402c81c1146a174c01d84d5021a047c026885f0552471486890bd06be0c8c0c3404d809a03fc19d403b838a188c315937b007600841b3825f19de3b4a01dc4b3038a00ec264936d033e422c8e29220813b01645008a2b013a02f408f812b075e27e4280803a825707040e2805914022894043812b03420254232873b20ca3fec50d412b838201640438a251456280451a8171022e1dbc3b887790e7e1e4c8ee891525b22e743ea85f70b9e28da08bc1c100b2021c2878a24817b02740868a2b038a016450081c1146a283c1d980bd012a06840b88a2526d6419c95540bd813a01645158a01141e0ecc0868a010382289404384cb26d502760e08a351456071402c8a0126da067c04a8171017a283c5128087013902f60e2819f02e24db404a80591402074c50d81c1146a28045128087095611944b69006813b0ecc8d992aa80b3063c0e08a350032201c02c85d5135a1744515809d02f2062204ec019038201642ea89ad146a28ac3ea8179013a053c42f86f90de60b543758705246a0d0c1a240598baa070451a85d11456016400c8027135a1f5404e86f90f02376c2e68a3702c612540f981250c02397202cc1c1146a006440385d1145601640a781170baa26b202cc1c1146a04345b785d11456148c50d886701f217542e687d5146e058c29f877b0f0e02f42b78156804f075c2ea81e50032009c3c286fd0256009c3c286fd03ae079400c8283051247044ea915f06463442013c0271456070451a81e523ba0eac0eb8a011fb60ebc50789f903a6140402c84c50299075e01381f883a70eac1d78d3513f1045e0c781168313053c08bc0610091009e0f285cb146e075c08681170df21bcc37b86eb0e7e1c140c4814f0ba617444d680270cea0782013ca01135a07044ca8071004e181c04384628313174c00c82d5067a070451a89ad10be48d41a4935f04ee0aec1af818921a2265208bc1e50032045c095c14f00a6433a08bc0190ba607940e085d100c20b9c8af82d113aa0da48e08117257609ec0e990d1273a0a04038812a83af079400c81d70dee02720ebc5d30ede07940e08a35135a075c0a785d1140207640e281e1012a06840b88a252406286a0f0c1c50dd209e415d922083b328044d686e90d822654038802703260aec0d9922083af26b437481c1146a172c51b81e5058248d20e0c1c10b8a28aa0e0c5c3146e006429a81c103b227540f0814f06da09543ea81d70d82) (ReplayFast.packedGroup 6 0x199c32480aa8003000490881c5000e125c25f40078002484417d8335000e0dcc1b68550800f1924000858f00020ccc322837122ae48440e290d100e20b1c07e8497066a002c2fd80a11da1000600385c905f6001c000800f066a0624008815d0249001e013800f000e058c093848e800f009c0738001001e05f4016864506e2455c471897b002e058c15980b9091e3d3c3d780070a2e03f2016c00109de00bc27780e7001e1f0c17d80170301009e0738001001e009c1b884ef005a005c01787c305f60602017c0e7015d00b62e68186804f190c332802703820f3433740279b96000444780e7001e0bec19a80270c96005c2ae925f0f6e199c0218169039e0dac2be40279b961f448fd8389035e145c076811a80030db401680010c86223c33285eb004d0006016800f005e49e40008323066a1efc008400186da0002017c36d005e00060008712805f0c8c046802d83520db412a85d5091e173c0cb862501de40e2007c02d0baa040c007802d005e0db412a81970c4a40e4077848e832f294421f4103805a175408141818cce05a654b8043068e3222081c10322ae13bc016800f0c9200bc00685c9015f005c32080ae8207040c28c8103001e04cc42c81158a2e0fe2081c00f005e03f42f885c9005903f615682b8815f123c0f2818e805f173c016c2fb005a173419a402d805a13bc09986490cce231c57f804305a6137c6514009801214e2016c00f005a00bc00e81ff091e17348fd8152805b003c8ab8333005a0b344bd808d8b8e0cd2016c00f22ae0ccc099833503f225140c0885310060adc387400f8c86065c0e4810302fa33e453588a306e204140998649005a007404691fb071206bc28b800f005e07fa016c02d039203f43db86f5032e040c1b881050666223c324864b066a0454878838902d214746918509049201142668438805b072407e87b70dea065c0818371020a0ccc0998649005a007c01a85311182192c03f83e7091e04541c481690a3a036c21c82f70a12343c057876302aa33920e4c197111e07242f581d106da009e013893083a313bc0e485eb01ce065c2f3817d083a199c54b8cb31806331c7798afe839313bc0cb86430cca0d7c1b687d103920b3425041c98cce010c21a8a971966300c4088ca2832f223c0cb8371079a02fc0e0c5b710b906a6447836d25160b7a0cbc4ef0b9e21f4324864b05e9063e324925f0f6e199c37a80aa8313171c354418785f6173c19a4169911e200a055c0ab008505968af90cf16f903c61058b1880930124078414f8a4a1c8a08dc0fd0f6e1d4433381cf123e192a08ac0190236053a06cc5d30c8e03640b2811481b3036447081690b9603f43db86f503ca0ccc17790cf0cce299c087814e82d3174c2e880fd0f6e1bd406c88e1066607948ef912b06c9059616d825b06d24aec0b440d98b96036207ec0fd02ca199c08283330c2a194400b849d158205742e2833481fb059433381050666061c40280fd1269061e0b2810506661854328893b002d05960828333084e228c2e780170ca2185c319863106062bd465385cb25d2293a07ec63309e61942013c17b2356009a032c18f00c901260c7804881bf063c34a40a998de2b9c1258be6813b0514010400f801e001c00b89cc813707ac9ac403d83d6026a01cc0df013a021c1f890710a0602a45af803916a603cc5b085a507ba00f44798b10815341c4281808707e2037c04e80a9143a28440798a1f07da16941ee803d143e273c4188850815341c428180df013a03f463f8113013a325c030907109ce021c91f8075176a0b4c09880a881fb41c404383f101e60fb407e803d07e22e8c5db8bab0226169403a83dd1b32258c74840fd810e0fc41f6806109ce0bc409f883101fa31cc64c85a500ea044c1058e6712c6358a07ec2d3026203f4089922b0d62261a07ecc8104160f7476140df810e2d945118061247e2eec169907109ce140c03a8c9b190a04c408980a9a456059204ec50d0a6a027406f80a90f1e021c2cb83b10a861e1436f86fd01fa2ac400c82c100c24be207ec08720e2139c3c780e30fde268c8f088c9139d038e030934281bf0274286808716ca25246428afb0762167c92887850dfa23248f08bba813b1434043809d16ca252464288c920e22eec27381ef064a4d0c511409d810e165c286853507e2027443b8019168e23241d88b11027e17545a983cf1411027629a809d00c2021c1d8859703de150c3c1875720e2139c3ef934319be250c4c5814f021a065c9b6408781c603f40438cc1108a1302043c5c301c603f42e58133108a173c2e6894d16ce32fc65a8afd03e2126c04385010f9e061c30686110bce205c06f887e810f319c643920b010e130a0c3cb670c46191426784d1177a0eac08682d31e9503f607e8649030e071490882c722ae242a0c3c1270b9a123a0b1c0110f860492093c5cb0bc503f65b2816301fa13bc5dd8cb30ba204dc0f28fa10dfa1f0450982af0b8a005a014c36d0ba600a207ec071024e04145b2816301fa2fec0e88a23193613cc67881eb0baa2bea093cb6502c613bc659812711c1058e1998329177503f65fd80fd09de32cc09b812799362fec5b281e5219e1bf43e0812714260aba093c4f3144503f60e88b65020a326c511806b09e603f2071c66701c503be817817a81c703bc0b180e31882)) (q (ReplayFast.packedGroup 6 0x253403683710b9e021c1e6849707e223040408235022a0e22020c06d00e2018c6608bfd0082172c65a404180f2055c57e8b6700da0ccc0f8804080f3018c66088a300d9018e57e8b6700da0ccc043807117fa0b540318cf9107232fa031c06d16ce018c199809301a101b6043808500f2029465a806d177a2d9c0488afd00a6165c16991a525d21be465f878124a20ebc2e38c668123021403c80a5196a2ef45b385d50121029603c808516ce2ef4549806d0ba62bf40c880970ba2319a049c07500410216333806d80f201b40428cc103ce32ca042c00100da021403c8cb500f22ef42e680870123032c633406d80f20004036408580f200045b34079a0e2139c42280170a0601e45258b1100322d1c5a981611b8e04c403087590d6a261a03cc08520e2140c422801709ce01e45d58a8918e6326c16980610b9606541d88c9680f30214838884509ce01e4048898b139e288c16985cb0c3e28740f8813a812301e40429071108a005c27393071776172c5da808d83de038a03cd0710a06211400b84e714fe2e8c502816100c204c442680790df502162f9803880f31acc4c3406d8b963302031c58b0b42055a02cc4dd07cd013600084e4808700045b7403380020082017c001098d00a62a780930181005e09c8029005e018401981330b9617142608b9315be046416991e118961bcc37f80f9002e076c07a81310c76364c09a4033805218d42b54029825200a419e85a9005e005c19881330ba617440628033161a010c0438537166500ce00b8133066220e455d803315ba010e838850301e500ce29b8086805304a42d4802f002e17cc09985d30ba220b4019802906da488483a856f12f500a65bd8b1b158a2f4c0148a608067174400b863d0be616a4838850326f6076c0798087087e12ac5e98d2917b900be91f80178266172c32a80168053025c0c84017826617440148be302722b8c00b8a7b1672068c19884c1183a4d3c016d115007900a609c80170346130409985d1183a076c62085c50956314c2b7927902ae05c42ed814e802f18d4629804d17c62ce40d18331098204cc2e9883915c500561af935e801f1d8c49b925c801b0004016800d001e00a432286430c7a18bc0ab920b000e005c2e4802f0b860052017cb4316da2c6438a8a2f0f0a0b6436f8b27004e488419182bb01e2131c121402d8b8e003a006c001001a005e2e2800e801b003c2e180170c7a190c0ab802d0266003401483ed0a1200ca016c3f1010e005c31e920b0c86055c00780290c8a18bc01080610226218c276874f0b8e00b45e28bd1117a2e7a016c75b0dfe0b4c450813105fe156c27040178c7a482c32181570c8a02b45d9400f8c8618f4000802d005e06ec014802f001e18f432280010c86055c0168017241618bc312802100b2044c6578ca500860c542ea8c6480b30004010806110c648743aa874f0f2645fc0978bd1170a04f494e4043976632bc65292f715f100ce27492c6805f00cc2e68645000200b4099800f0c7a190c0ab8017241600a431784e5005e2f140428ca48067003c31e86450002190c0ab802d002e482c1f885cd010e00cc5e28ca515aa4bc48b640338b9e18f43228001005a1734007920b005200cc03388b1025e2e7c261804300f100ce321863d000210ec0ab400f8c7a1914000864302ae00b490580290c5e2db45b38033020e173471d8b430ad611245b68b5d1632005c2e7800e80870714330886c806718f432280010ad600b45b6864302ae2d9c58c85810bb600cc2ea8ab905c60082019ce3b074e2d0a017c5851bc20b4c097869d1765003e55c85a3164e008409184ed0eaa1d3c170873f1f1a003a016c5cb0c7a190c0ab802d19a6149431e85cb020e190c0ab920b0c8a2f448bf86f30ba64784585402d8ba218f40168caf00521914097856b260e0082016c63d2416190c0ab86450c5e00b458c8b670a6e2d0a016c525005a0b4c3d487890fd900b65de8d29173d00ae32181dc8053000432286430c7a055c5a88ba901ca0752013c0112505005e2908525199100461b6928b038a071c0088a51017d00460e2882d0002001c1b68071038e0084311862519de40e40bd8033003e02940088b6f00c60164000854524fe06f406484ed260e02c45cf809714bd00463df86d4800f001c2f586e50c95003e54c8a551522096452f40078b8a20b400385c30376000403085c9001707e40364007905a02dc1c185c50ac6054c0e3891c8003001c2e98000800f002c00085c5002e00042e5801101ce001c09b81e500c2063a003c0010b9604dc0f28649066604141b8915701b2001c013801712f6434400740278b8a0002003c00101b20dc42e58137000e009c2e288e2804f455c1b880bb056e423c8958b490c56488c3ed4011800e1c4c03890e6800f00440038001001604dc014837b1dd2471433090d08023000400580110b8a005c0738623026e07942e5864900c206dc086854b09a9004609280070002002c09b81e50b96191431786490b8a039c00b8061027e19443db86f50022092481b8b4a802300ac10d82ee800f000400581370c8a190c3178625038a071c2e2854b01ce005c03086510f6e001c00890fb021100463118699002206e426a4011824a02443f281111d31001e37a813703ca172c01b8035107e001a007c21b036d002e2e88000800f) (q (ReplayFast.packedGroup 6 0x193c16a80391532018493580570de6055c38280151b9500e62e7803880af18dc2928b6d05aa2c044ad87f924d60d6c03b809b0df21bcc15e82bf0bba05cc0ba86eb0f26274406f82770b6612b439b8097089501462e78b0106da007c0388dcb18d600440188bc502ae488454c881d21be025c3fc81f907a5011e011803f178a2db41698061038a30142358ca51456434431d813106be062c17e403f910e011c01f8cca808f2c041998b6d008e171c66480ff10723012023cb0116da17cc19985d704b63014461934f05821be4375862d04f100fe2e180398b9a00c64b081c50bae00dc0188c04806f0b3491040318bae07146648b0112c2092c3d3832316da00c40b881a1033e0d9c17c810d238a49cc1af88e680632db426389048057372c33281570bb224b2011c36d00e206a42ea8019178a055c63580110596332c2e485371991007e2e68b6d199625840388bc51602077400ec07106da0efa009c5c91602004c2e18cca8027096c5e28b6d0056096c5e2836d16da19942f581dc801f000464a4003a0e2141c00b87170026000c102800f000641c4283801d07ce00dc01183a120e618f40fb870f0ae233ec83a400f8006004c38b90710a0e005c102800f00620f9a007c17f017e036c001801320e2145c38b8507002e140c00e820507da0f9c01b80350046348402c819d00b607dc9584003a0e2141c45d800302fe348a001d0710a0e3bac009800f0a2e1c5c00b8503003a072c01f803900fe258c00f802300b2113c0ce800312fe254c51e403fa0e2141c0394039807200fc20483f31c223da41378fb2807f021404083fd1c1a09bc7b24039807200fc1fb8fad1ec609bc705403f9f6a3dac1378e148073383c7d8826f1ecd004e00e800f002647c405c80388027004c00790710a0e1ec4281903b0a2e01640ce4039a0e2003c2838503079e004c2e288dd0b961ec431e936d01e6232421f80570791004e83885070a06003c1e7801d002602e401f9057211e00e201fc0b9079e0f448a380510073172c31e80f30432022c8394013a0e2141c281800f11ba02fc8388517273e05fc05d800f003a212483885170e2e233a007d0710a2e1c5c2838503003a23ec00780b902fe00e400987ab273e233a009c039001e41c428187170a0e145c00e85d10172005c31e85c714a205f4009912308aa008c03e82048027049400b863d044a11e4051803f003e008c87883e70882004c0d54039801e02e483885030e2e141c47d85170072011c03c403f82b241f201cc03920e1003e83885030e2e141c47d8517017e003c07d80a108f20694690803e801f17448388503024a1c5c2838017003a07e4046805b2322003c540819b0b3e02f202dc1f9024a016c540819b0b3e3dac6a8840b1ec9023682b807f044a008c01f408b8b8a1c3c1be88e2810f07c417740819ec209bc7044059834a05ea00ed071003a141c0e585150ba6007428380590a2e140c00e83c3003a0a342818507002e020410280f3010d02062818507002e020410280878baa0f3a040c503024a007431e81590a0e005c13385cb104e08142a482f7001e073c242858b0102092404588691dce462470840818c7a033200ec081059241c40408507002e140c043801d006222ec1f385d507a227b2043c17f017d020631e8081051e08a48388517010e020428a80ea810f141c03f80230102216400f8503096a02e431e9221140502167d783fd1f51016e04280f700b633f2042c0d51a0102062ea857720e202042838eeb0a06145404285d3079d021600b863d040a0fb40428b7714a20cfa042c017040a0fb431e83a3010a0c340bb4085914e1c3a040c5071dd6140c2e9809f0baa0f3c28a80798a0e01e444780be80f3155c00b406780ce2f445e287a3163101b65ae810f1521013e18f90f109661352020ce030fa100e60e280fa803300e4036907109ce020404380170a0601044e78019140a2844169863b256a129c3ac86fd23c2268c2e48a2111aa174c50e4041810201b4020808720e204fc28181c5008e005c0278ba318e601d40988d1d0b4a167c64285cb18fd013e01c8081002e0eb4027806d00c2044c83884e7247a1d6404286b500f2021c046807502da024409885d3176902462e98c9680f3021c040801700f2261a027c08100da01040439071027e140c0e28047002e2c445a980750262344c0278d1d0b4a2d92042c11303d622da01cc06d20e2139c043850300722e6459d8c5718ba27ec169811300c204c491586b1010a05b201cc5cd0071021e91f806c810b02043cd8016810321140364079957a268c0988af0807300e4036c00100da01e465a81ef16cd01b6043806d01023302036c04100da17cc0e283a9010902062e7806d96ce02045fe82d500f232d457e81f100da319c04383af010a047497f85c3197d02160368c6700f232d41d780411982165c244862d08cd02060208b6700f232d457e81f100da319c0438c9d00420ebc03084f10a5e33042cb848924e2119c086867480f3174c03c85cb198201b402085c50552080457e8bfd197e092c036804118ce021c24483bd0172036c13082c11f2901e6036802780e20cec013406d80da17445fe85cd198201842ea8afd16ce0b540438cb50b2e4ba42e38cbe80db01041a585d11969018e24480168083018c000804080c748fc03640418082) (ReplayFast.packedGroup 6 0x1f40da852701a901269ae80491e7a3d0c04b8d3a8093012405480b51a7d012669c80991e81005e086850d006600ac28a800901121354311862b074601240d6808f0286028400b8d38811f05540a08d13002e3452024c009021a022426a862b0c460e8c313850d006600ac28a81cb1dd64db405e854d011e00040a080491dc23bb400b8ee6811f153400080491e863cec00b8f40811300249ae810d001244cc2868033005614540d68249013202d4044402b89ae147480988a5028d0026286810d1a6a140430984b30056147401990f1085e00240a8402b8a1a043423a8001013a02442e480210a4634d4280802b002600640ae805f00661764036810f12d2023a04ec10d0c26189c311850d1a6a14041e3809d038e0334019901f0165027630984b30a0234d4286851d085e43c404e4091821a184c25985011a6a1434048851d21e200cc2178146812305740868475000e175a02fc37f0a1a1a3c19d4009801220cc02f400981220f1405c833b001102e602f854b037d024604885ef00bd024600881b480131454004405f80be0f1424d80030375017e001807d01a9002603090130012017c6bf80971e7e3f0a02fc0612026002402f80911e7e35e2004c8130066018400490131b0202e47e8851902cd02e603090131b0202e45a6400980c244cc00440b99026133401981551cfd004e00c85d5002600fa03fc23b089d004e009808502ea026c0088107017217242e9856b0002148c03f80a30e6212ac2ed887101aa0d5c280884a80ff026c03f80c5095221c205bc3f10915005e1f98016816b0ff400b40a987fe005a050c40b002d026620b8016812f101400b40918802005a03ac075002d01f62c9801680bf106400b404d89e2005a024c597002d0106030820c806f018441c401583520052015c01f041d00960308242802b151c2b740138baa026c2e480210022041c00c81a901aa176c3af87950ee60262008c5cd0b9e000c2e580010b86008429180130032024404d809f012e004403c80a9002a0ccc024401580f212ac0f88523014218ec97892f713a21ba43798271047a0592008c003002602ec00880368027170c00980030b96000400c84570042148c22480c10a161dbc3b887790ea61cfc3c9920d002a005c026876708ca4b648ee841304da173c02f807c802b006400180210892004c06080150a161dbc3bc85cb000200944c68cf503de01fa012c49b004a0b343084015800600640108013001a0304331802a8027006400185cb0002004c2ec85e90bce179406a80210a4211245ce87910ef2337400b87cf0a02198c32f812d12d2005425280b7124e23e40e181208027000c2e780130cca226c05a860b0f99004e8ab85cf00061894020866109d500060008012802b000400a402b800200aa033c00100cd01b6000806c81cf0004078400b8002002a072c001023d02a600080a881c700040de40df8002045a04ec0010139036600087bc8133000404c40c38002030a06ac00102ad03460008336819700049a340c980024d22062c0011c750306000920a817b00040af40bb8002243a05cc001112102de00089388163000449240af800225f2056c00118f902ae0008cb0814b00045fb40a380022d72050c001173d027e0008ae6813700045a1409780023192049c00118e102460008908811f000453e408d80022a8a045c001148902160008b268103000458c407f80022d4203ec00115dd01ee0008b0a80f300045f3407780022b42039c001181901be0008b8480d700045f7405b8002233202cc00117a1015e0008a6880a3000457c404780022ae201fc00114a900ee0008a908073000452f403180022a1a014c00102f217440094021800215ac0148aa10072008402e810f05de1bcc832812b000200c42e98b09004200a4550856b00e249e42e88bcf02e2492c6374039800215ac01c81eb161100e62e980318002004c03d814d000215ac0148031181601c45e7814b02ae06a42b74031800200a42b5833d219e1bcc832812a805300c42e8801f00520ef40008031038a172c669801f161215ac01482a9012a036c1c4837103222f3a018c001006200a400f8979038a17341de80b90eda182c3d340318052007c2af85d6805b3ba405085d68053000400c856b003e0714038927925062c245e78171195e0c8c169926b0de6419482640238002023c0128221119900260048016803f174c00f8845038a232c16282c9242202fa00fc003003e008c04f9211067600a448090d080530a2c00f4023851642f200fc8d7038a07d42e7801f21e2008c000850d036a0cec037803a8047071407f8ee8803f000c2ea8061038a09cc03583cf0b9e07d446b803b036a13948788842802b1344252862300560062009c015003e2a64009855e803f329400c84ab002630145b6802100a6093200ac0230051004e0118b01002a332c5b6801f00e231ac5e28191012e004a011c5d5008e008c54c402980462a640298021007e2f14652813f02620cec3fc81f91d75008e6358053004200546658b6d021e008c5808097005206445e24029960231ac00a8ccb16da01c4602802d21ad008e0108b6d021e014c014803100463012018cb6d12c2435c379906512762b6a014cb6d178a258419d802902ae192c24b838c80272a640098030802b170c2e78b0116da33246528051180a)))) (q (q (ReplayFast.packedGroup 5 0x1be437984ab0dd619dc832850b04f2116c304403d80ee02140f5801100e60b0406f805b0012192c17786f90dd600f413c805700a30254774404f809e016c008801b0c96125c465404f850a004400a801a809b17540174049809a00648ab801101560164255863b009e03544148048809f002400892c50b8a0d7c01080d911d1013622b82d522ae002400c8011067a000400581f10c864b14176835f0df21bcc3c98705241e0d14010824700fe3912025c0190bb2002402580d5258a17141af80210892018416a88e705d2092c379832f00a1012e2ed80498b8a008201cc107008e171c1298020806f027c049809b006e01e2014c285004b171c014401b8ba6002e00585d5037603540008009003607bc030804c803706ec005800101aa00bc0fc8047020e46ec16087850fee1b7c01285c712f6455c073400b8002002c06a806100121cbc009400b8376002c004800101aa14840dd802f2376018401c877d0f4207e4025804d008e0b0430487f70036434c024404d8a421e8c01c400b8bb2455c030833b001500e603d8039020d012e0dd802f0361012642281bb00120184019802f001639841c1831f0291001600281a08027007c009403983e23c3c04340178032000403080090956005c01c80670cf2035400a806e802f006425582d31d3618ec37986ff1b3a19c483b80d50a46005a022c5c724f100d6046807311d602aa015c08b00ee23ac0284023801a20bc46d80be802f110c01040098012005c0018042800b071419d80048037041c031809a802f000c0e2810d26da005c06d88ca802f043400881c5033e4db400d801700661b9c36b860b0289005e0e2936d000a211400b88d7242216ec00f936d06fa0ce432980230e1e085c67d82b502ee189c1d18912804707e402a85d1014d006e00881c5003e00241c482cf001a4dea00bc1c5002e0e249b69061038a067c2d8804b20e200cc3738146802f4db483080dd2422240410f9071067500260088008800b0e3406d828b0009002600b810d00124db485e8967003e042a004c01700121434086801b006604fc011851702b60512011c1830165006e00b8009021a01c41b891570c8a0ccc28680330632011416e82b7042633e42b4822f019a008c32580bf071603840a24017801214340868017038e07141bf838300be00cc036804d0a2e006c26b84d103320d6404186230c4e18ac066841106760c8415b80bf1c4a217467c80d0802f043428680330056002428a801721e21b9c09f80350616013c1f3935d0092055403280cd00fa3662032c03302aa0c24185810d019a01f46d08d3101ae358c069847d030a069c03290c880fb) (ReplayFast.packedGroup 4 0x4c0218005092a049474a800d016218343038e76802700cc02e800509ce13d42768019104a06cc0e28043006241440c6806b02e21754022400785aa013a002c00900220014055801300f600640838093004e001c02485c50bb2008412580e8800f004400280ab002601ec00c84ab004e041c16a80930002014c0648087039a1bf40108697000e0352009c011000a024c00c8107004e002400f801b01b2023400380c70041001601b85d3004e00dc0098005004200042cc8040806f018401e8005004e008400c8009008e092c01b809b009600fc07184470d861bac3c982750bfa4022025c021004e092c19e81c50582012c3cb86ef00a209d2025c019004200dc04d8449004e092c19e8361201203542ec8643258a29ac2288f9b06fa3e4a01bc0270496002400c833d0022435c47386f906be1e4c1b080d5258a17648048036808f002400c8027008e027c02590d708921be4379879320ca16b430c850a807b001400885d6800b014c01e8004809f440c019403d804e004400385c50015001e004833d0c8617ac150852d19f20d7c473824700fe1702002c007004e004400c85c500160a8467c835f0146020425586bf02e205d4002803e804f009c027801100e601e4042807701be0b040f5803d01aa03942c680190012455c17785d9014a)) (q (ReplayFast.packedGroup 3 0x940e28016801b001400680130baa009400bc5d5002217442e39211005a008a009c0050026125402181250ba200142ea80190066017400a802b002200d4000804d0016005c0fc808719f2397437c80210c020baa00ac005002200542e8800a8027004c284801b00860494284803310a601d467f401b800a003428e84992422008a006c00d002607142848043024a146474a801b10b233fa00dc0991d3100360e28517000a12540d98019002600cc0088043024a3a5400d800d001d006e02e8457243a218c41b874f0eb211ec83286b50d8e1bf42e8904d02d605bc00080cf010e02dc3a386b70d12474c1ec8192801b) (q (ReplayFast.packedGroup 2 0x2c3218a6b03f23d4c0658069018500362e380048017002c2e88004801700440054007800e17cc007800d000a004c04280290029004e2e880390001003e2ea8004800f004400285d1001e02bc0058007003a01ca003c0ab020e0364003400d8026005400c800d0066017405280ad020200ea009c0050baa) (ReplayFast.packedGroup 1 0xc00285d5001a1744000800702f20052003c009001a008400280070baa00bc000801102ba06d467a87850dfa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31828 : (runProg 6 (evenMask 217) (s31828,get4 s31828 0) p31828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h90 h96 h111 h112 h116 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4037 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4857 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1826,Z5573,Z1826,Z1826⟩,⟨(R u64 Z2895 64),Z6986,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4299 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1108,Z5015,Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5763 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3353,Z7141,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),Z4539,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,Z5301,Z1368,Z1368⟩,⟨(R u112 Z2279 112),(R Z6746 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3574,Z7313,Z3574,Z3574⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4735 u76 76) u90 90),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1640 96),Z5427,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2667,(R Z6846 u116 116),Z2667,Z2667⟩,⟨Z3780,Z7593,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4088 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z974 20),(R (R Z4879 u76 76) u109 109),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1845,(R Z5664 u109 109),Z1845,Z1845⟩,⟨(R u121 Z2955 121),Z7042,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z288,Z4352,Z288,Z288⟩,⟨(R u7 Z1146 7),Z5052,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u112 Z2076 112),(R Z5803 u107 107),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3415,Z7178,Z3415,Z3415⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4582,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1393,(R (R Z5332 u90 90) u109 109),Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z6764,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3637,(R Z7360 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4775 u76 76) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5464 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,(R Z6876 u116 116),Z2683,Z2683⟩,⟨Z3827,(R Z7676 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4207,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z990 20),Z4931,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1871,(R Z5685 u109 109),Z1871,Z1871⟩,⟨(R u121 Z3048 121),Z7064,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,Z4400,Z334,Z334⟩,⟨(R u20 Z1195 20),Z5219,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2160 u58 58),(R Z5835 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3454,Z7217,Z3454,Z3454⟩⟩,⟨⟨Z547,(R Z4635 u109 109),Z547,Z547⟩,⟨Z1461,(R Z5370 u90 90),Z1461,Z1461⟩,⟨(R (R Z2585 u54 54) u58 58),Z6793,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3677,(R Z7472 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u96 Z798 96),(R (R Z4795 u76 76) u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1746,Z5495,Z1746,Z1746⟩,⟨(R Z2771 u125 125),Z6897,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3864,Z7749,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4256 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1073,Z4967,Z1073,Z1073⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5720 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z7093 u116 116),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4490,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z5255,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,Z6721,Z2213,Z2213⟩,⟨Z3517,(R Z7270 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z563,Z4688,Z563,Z563⟩,⟨(R Z1574 u32 32),(R (R Z5392 u90 90) u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2634,Z6814,Z2634,Z2634⟩,⟨Z3721,Z7539,Z3721,Z3721⟩⟩,⟨⟨(R u65 Z856 65),(R Z4821 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5529,Z1788,Z1788⟩,⟨(R Z2850 u63 63),Z6938,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4008 u76 76),Z7799,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4042 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z922 20),(R Z4863 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1830,Z5581,Z1830,Z1830⟩,⟨(R Z2901 u54 54),Z7009,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4303 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u118 Z1115 118),(R (R Z5021 u107 107) u109 109),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z2042,Z5776,Z2042,Z2042⟩,⟨Z3373,(R Z7150 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),Z4545,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z5308,Z1375,Z1375⟩,⟨(R (R Z2292 u76 76) u107 107),Z6751,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3593,Z7323,Z3593,Z3593⟩⟩,⟨⟨Z657,(R (R Z4742 u76 76) u107 107),Z657,Z657⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5444,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2671,(R Z6854 u116 116),Z2671,Z2671⟩,⟨Z3786,(R Z7610 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z978 20),(R Z4891 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1851,Z5669,Z1851,Z1851⟩,⟨(R u121 Z2962 121),Z7046,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,Z4356,Z297,Z297⟩,⟨(R u71 Z1161 71),(R Z5196 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z5808 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,Z7184,Z3425,Z3425⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4592 u107 107) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1398,(R Z5352 u90 90),Z1398,Z1398⟩,⟨(R u121 Z2541 121),Z6772,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z7375 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),(R Z4780 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z5471,Z1706,Z1706⟩,⟨Z2719,Z6885,Z2719,Z2719⟩,⟨Z3835,Z7705,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4216,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1024,(R (R Z4943 u90 90) u107 107),Z1024,Z1024⟩,⟨Z1879,Z5696,Z1879,Z1879⟩,⟨Z3071,Z7071,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),Z4412,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1222 96),(R Z5227 u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2166,Z5858,Z2166,Z2166⟩,⟨Z3469,Z7228,Z3469,Z3469⟩⟩,⟨⟨Z551,(R Z4640 u109 109),Z551,Z551⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5376 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2596,Z6799,Z2596,Z2596⟩,⟨Z3691,Z7491,Z3691,Z3691⟩⟩,⟨⟨Z811,(R Z4801 u76 76),Z811,Z811⟩,⟨Z1754,Z5500,Z1754,Z1754⟩,⟨(R u126 (R u118 Z2807 118) 126),Z6913,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩,⟨Z3881,Z7755,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4268 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,Z4977,Z1077,Z1077⟩,⟨Z1951,Z5740,Z1951,Z1951⟩,⟨Z3317,Z7107,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z370 71),Z4496,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5268 u107 107),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2244,Z6732,Z2244,Z2244⟩,⟨Z3530,Z7279,Z3530,Z3530⟩⟩,⟨⟨Z567,Z4700,Z567,Z567⟩,⟨(R u96 Z1580 96),(R Z5403 u90 90),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2652,Z6822,Z2652,Z2652⟩,⟨Z3729,(R Z7550 u116 116),Z3729,Z3729⟩⟩,⟨⟨Z873,(R Z4838 u76 76),Z873,Z873⟩,⟨(R Z1814 u103 103),(R Z5542 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u127 Z2860 127),Z6946,(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7807,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4060 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,(R Z5654 u107 107),Z1834,Z1834⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7020 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5027 u107 107),Z1129,Z1129⟩,⟨(R Z2055 u48 48),Z5783,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3380,(R Z7156 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z453,(R Z4554 u107 107),Z453,Z453⟩,⟨Z1384,(R (R Z5319 u90 90) u109 109),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),Z6755,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3609,Z7332,Z3609,Z3609⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4747 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5449,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2675 20),(R Z6861 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3805,(R Z7628 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4112,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z982 20),(R Z4896 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1859,(R Z5675 u107 107),Z1859,Z1859⟩,⟨(R u57 Z3020 57),Z7055,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4364,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5200 u90 90) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z5814 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3433,Z7194,Z3433,Z3433⟩⟩,⟨⟨Z503,(R Z4604 u107 107),Z503,Z503⟩,⟨(R u20 Z1408 20),(R Z5357 u90 90),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u121 Z2551 121),(R Z6777 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3653,Z7416,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4785 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5478 u107 107),Z1726,Z1726⟩,⟨(R (R Z2743 u54 54) u61 61),Z6889,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3841,Z7713,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4231,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,(R Z4948 u90 90),Z1047,Z1047⟩,⟨(R (R Z1921 u103 103) u109 109),Z5702,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R Z3095 u58 58),Z7075,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z4472,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5233,Z1235,Z1235⟩,⟨(R (R Z2185 u110 110) u122 122),Z5866,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3473,Z7249,Z3473,Z3473⟩⟩,⟨⟨Z555,Z4675,Z555,Z555⟩,⟨Z1487,(R Z5380 u90 90),Z1487,Z1487⟩,⟨Z2618,(R Z6804 u116 116),Z2618,Z2618⟩,⟨Z3708,Z7508,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),(R Z4809 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,Z5506,Z1760,Z1760⟩,⟨(R u126 (R u118 Z2815 118) 126),Z6923,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,⟨(R Z3984 u76 76),(R Z7764 u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4276 u90 90),Z141,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4994 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u118 Z1962 118),Z5750,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z3323,Z7114,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z392 1),Z4502,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z5277 u107 107) u109 109),Z1341,Z1341⟩,⟨Z2251,Z6737,Z2251,Z2251⟩,⟨Z3551,Z7294,Z3551,Z3551⟩⟩,⟨⟨Z599,Z4711,Z599,Z599⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5409 u90 90),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2658,Z6832,Z2658,Z2658⟩,⟨Z3738,Z7578,Z3738,Z3738⟩⟩,⟨⟨Z882,(R Z4843 u76 76),Z882,Z882⟩,⟨Z1818,(R Z5553 u107 107),Z1818,Z1818⟩,⟨(R Z2874 u103 103),Z6960,(R Z2874 u103 103),(R Z2874 u103 103)⟩,⟨(R Z4025 u76 76),(R Z7817 u116 116),(R Z4025 u76 76),(R Z4025 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R Z4873 u76 76) u107 107),Z969,Z969⟩,⟨Z1838,Z5659,Z1838,Z1838⟩,⟨(R u57 Z2945 57),Z7037,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,Z4332,Z268,Z268⟩,⟨(R u7 Z1139 7),Z5045,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 Z2071 112),(R (R Z5791 u107 107) u109 109),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3386,(R Z7168 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z462,Z4570,Z462,Z462⟩,⟨Z1389,(R Z5325 u90 90),Z1389,Z1389⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6759,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3620,Z7346,Z3620,Z3620⟩⟩,⟨⟨Z683,(R Z4770 u76 76),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5456 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2679 20),(R Z6867 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3821,(R Z7641 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4191 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z986 20),(R Z4921 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1867 u116 116),(R Z5681 u109 109),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3033 57),Z7060,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4380,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5206 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R Z5829 u109 109),Z2145,Z2145⟩,⟨Z3445,Z7202,Z3445,Z3445⟩⟩,⟨⟨Z519,(R Z4616 u107 107),Z519,Z519⟩,⟨(R u96 Z1427 96),(R Z5361 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2570,Z6786,Z2570,Z2570⟩,⟨Z3665,(R Z7459 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R Z780 u48 48),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1738,(R Z5484 u109 109),Z1738,Z1738⟩,⟨(R u118 Z2755 118),Z6893,(R u118 Z2755 118),(R u118 Z2755 118)⟩,⟨Z3860,Z7737,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4243,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1064,(R Z4957 u107 107),Z1064,Z1064⟩,⟨Z1925,Z5714,Z1925,Z1925⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7080 u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4476,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z5250 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6715,Z2198,Z2198⟩,⟨Z3505,Z7261,Z3505,Z3505⟩⟩,⟨⟨Z559,Z4684,Z559,Z559⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5386 u90 90) u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2625,Z6809,Z2625,Z2625⟩,⟨Z3715,Z7518,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z849 65),(R Z4816 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R Z5524 u109 109),Z1764,Z1764⟩,⟨Z2825,Z6927,Z2825,Z2825⟩,⟨(R Z3996 u76 76),Z7777,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4291 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4999,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1972 u110 110),(R Z5757 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3337,Z7128,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z415 65),Z4508,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5283 u107 107),Z1358,Z1358⟩,⟨Z2258,Z6741,Z2258,Z2258⟩,⟨Z3568,Z7299,Z3568,Z3568⟩⟩,⟨⟨Z631,Z4716,Z631,Z631⟩,⟨(R u127 Z1594 127),(R Z5415 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2662 u116 116),Z6841,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3763,Z7589,Z3763,Z3763⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4847 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1822,(R Z5560 u109 109),Z1822,Z1822⟩,⟨Z2885,Z6972,Z2885,Z2885⟩,⟨(R Z4030 u76 76),(R Z7844 u116 116),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4038 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z4859 u76 76) u107 107),Z917,Z917⟩,⟨Z1827,Z5574,Z1827,Z1827⟩,⟨(R u64 Z2896 64),Z6988,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4300 u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u118 Z1109 118),Z5016,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u7 Z1993 7),(R Z5764 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3355,(R Z7143 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),Z4540,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,Z5303,Z1369,Z1369⟩,⟨(R u112 Z2280 112),Z6748,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3575,(R Z7318 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z652,(R Z4736 u76 76),Z652,Z652⟩,⟨(R u96 Z1649 96),Z5428,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2668,Z6849,Z2668,Z2668⟩,⟨Z3782,(R Z7595 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4091 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z975 20),(R (R Z4880 u76 76) u109 109),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1846,Z5666,Z1846,Z1846⟩,⟨(R u121 Z2956 121),Z7043,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,Z4353,Z294,Z294⟩,⟨(R u7 Z1148 7),Z5054,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u103 103),(R Z5804 u107 107),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3417,Z7179,Z3417,Z3417⟩⟩,⟨⟨(R Z488 u76 76),Z4583,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1394,(R Z5334 u90 90),Z1394,Z1394⟩,⟨(R u57 Z2512 57),Z6766,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,Z7364,Z3641,Z3641⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4776 u76 76) u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5465 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2684 20),(R Z6879 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3829,(R Z7683 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4208,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z992 20),Z4934,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1873,Z5693,Z1873,Z1873⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7066 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4403,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u32 32),Z5220,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5854,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3455,Z7220,Z3455,Z3455⟩⟩,⟨⟨Z548,(R Z4636 u109 109),Z548,Z548⟩,⟨Z1464,(R Z5371 u90 90),Z1464,Z1464⟩,⟨(R (R Z2586 u54 54) u58 58),Z6795,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3679,(R Z7481 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u112 Z799 112),(R (R Z4796 u76 76) u90 90),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1749,Z5496,Z1749,Z1749⟩,⟨(R u126 (R u118 Z2800 118) 126),(R Z6899 u116 116),(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩,⟨Z3866,Z7750,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4260 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1074,(R Z4970 u107 107),Z1074,Z1074⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5722 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7097,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4491,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z5256,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2214 u47 47),Z6724,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3519,Z7273,Z3519,Z3519⟩⟩,⟨⟨Z564,Z4695,Z564,Z564⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5393 u90 90) u109 109),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2635,(R Z6816 u116 116),Z2635,Z2635⟩,⟨Z3722,Z7541,Z3722,Z3722⟩⟩,⟨⟨Z859,(R Z4822 u76 76),Z859,Z859⟩,⟨Z1790,Z5530,Z1790,Z1790⟩,⟨(R Z2851 u63 63),Z6939,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z4010 u76 76),(R Z7801 u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4044 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z926 20),(R Z4864 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1831,Z5582,Z1831,Z1831⟩,⟨(R u118 Z2908 118),Z7011,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4304 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u118 Z1118 118),(R Z5023 u107 107),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R Z2052 u48 48),Z5777,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3375,Z7152,Z3375,Z3375⟩⟩,⟨⟨Z436,Z4546,Z436,Z436⟩,⟨Z1377,Z5310,Z1377,Z1377⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6752,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3595,Z7325,Z3595,Z3595⟩⟩,⟨⟨Z663,(R (R Z4743 u76 76) u109 109),Z663,Z663⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5445 u107 107),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2672,Z6856,Z2672,Z2672⟩,⟨Z3789,Z7613,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4107,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z979 20),(R Z4892 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1853,Z5670,Z1853,Z1853⟩,⟨(R u121 Z2963 121),Z7048,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,Z4358,Z298,Z298⟩,⟨(R u71 Z1163 71),(R Z5197 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z5809 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,(R Z7186 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4600 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u20 Z1402 20),(R Z5353 u90 90),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u121 Z2542 121),Z6773,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R Z7393 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z713 7),(R Z4781 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R (R Z5473 u107 107) u109 109),Z1712,Z1712⟩,⟨Z2735,Z6886,Z2735,Z2735⟩,⟨Z3837,Z7706,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4220 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z4944 u90 90) u109 109),Z1032,Z1032⟩,⟨Z1893,Z5698,Z1893,Z1893⟩,⟨(R u64 Z3088 64),Z7072,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4414,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1223 96),Z5229,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2171,Z5860,Z2171,Z2171⟩,⟨Z3470,Z7234,Z3470,Z3470⟩⟩,⟨⟨Z552,(R Z4642 u109 109),Z552,Z552⟩,⟨(R Z1473 u61 61),(R Z5377 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u118 Z2605 118),Z6800,(R u118 Z2605 118),(R u118 Z2605 118)⟩,⟨Z3694,Z7495,Z3694,Z3694⟩⟩,⟨⟨(R u1 Z814 1),(R Z4803 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z5501,Z1756,Z1756⟩,⟨(R u126 (R u118 Z2809 118) 126),Z6919,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩,⟨Z3898,(R Z7757 u116 116),Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z4991,Z1079,Z1079⟩,⟨(R u118 Z1956 118),Z5741,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3318,Z7108,Z3318,Z3318⟩⟩,⟨⟨Z386,Z4498,Z386,Z386⟩,⟨(R Z1312 u58 58),Z5271,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2245,Z6733,Z2245,Z2245⟩,⟨Z3531,Z7283,Z3531,Z3531⟩⟩,⟨⟨Z569,Z4702,Z569,Z569⟩,⟨(R u96 Z1581 96),(R Z5405 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2655,Z6823,Z2655,Z2655⟩,⟨Z3733,(R Z7559 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z875 20),(R Z4839 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1815 u107 107),Z5545,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u127 Z2862 127),Z6953,(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7808,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4064,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z4870 u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,(R Z5655 u109 109),Z1835,Z1835⟩,⟨(R u57 Z2939 57),(R Z7025 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4316,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5034 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2056 u48 48),Z5784,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3382,Z7158,Z3382,Z3382⟩⟩,⟨⟨Z456,(R Z4559 u109 109),Z456,Z456⟩,⟨Z1386,(R Z5321 u90 90),Z1386,Z1386⟩,⟨(R (R Z2321 u47 47) u61 61),Z6756,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3610,Z7333,Z3610,Z3610⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4748 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5450,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2676 20),Z6863,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3806,Z7637,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z983 20),(R Z4898 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1862,(R Z5676 u107 107),Z1862,Z1862⟩,⟨(R u57 Z3021 57),Z7056,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4374,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5202 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5825 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3437,Z7197,Z3437,Z3437⟩⟩,⟨⟨Z514,(R Z4610 u107 107),Z514,Z514⟩,⟨(R u20 Z1409 20),(R Z5358 u90 90),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2556,Z6780,Z2556,Z2556⟩,⟨Z3656,Z7418,Z3656,Z3656⟩⟩,⟨⟨Z758,(R (R Z4787 u76 76) u90 90),Z758,Z758⟩,⟨Z1729,(R Z5479 u107 107),Z1729,Z1729⟩,⟨(R (R Z2744 u54 54) u61 61),Z6890,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3854,(R Z7716 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,(R Z4949 u90 90),Z1051,Z1051⟩,⟨(R Z1922 u109 109),Z5703,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z3107,Z7076,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z343 7),Z4473,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z5247,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2186 u122 122),Z5869,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3475,Z7252,Z3475,Z3475⟩⟩,⟨⟨Z556,Z4676,Z556,Z556⟩,⟨Z1490,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1490,Z1490⟩,⟨Z2619,Z6806,Z2619,Z2619⟩,⟨Z3710,(R Z7510 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R Z4810 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z5521,Z1761,Z1761⟩,⟨(R u126 (R u118 Z2816 118) 126),Z6924,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7765,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4280 u90 90) u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1099 u54 54),Z4996,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1963,(R (R Z5753 u107 107) u109 109),Z1963,Z1963⟩,⟨Z3326,Z7118,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z395 1),Z4504,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1346,(R Z5279 u107 107),Z1346,Z1346⟩,⟨Z2252,Z6738,Z2252,Z2252⟩,⟨Z3563,Z7295,Z3563,Z3563⟩⟩,⟨⟨Z602,Z4712,Z602,Z602⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5410 u90 90),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2659,Z6833,Z2659,Z2659⟩,⟨Z3739,Z7582,Z3739,Z3739⟩⟩,⟨⟨Z883,(R Z4844 u76 76),Z883,Z883⟩,⟨Z1819,(R Z5555 u107 107),Z1819,Z1819⟩,⟨Z2878,Z6961,Z2878,Z2878⟩,⟨(R Z4026 u76 76),Z7823,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z971 20),(R (R Z4874 u76 76) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1839,Z5660,Z1839,Z1839⟩,⟨(R u57 Z2946 57),Z7038,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,(R Z4336 u107 107),Z269,Z269⟩,⟨(R u7 Z1141 7),Z5047,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u112 Z2073 112),(R (R Z5793 u107 107) u109 109),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3388,Z7173,Z3388,Z3388⟩⟩,⟨⟨Z466,Z4575,Z466,Z466⟩,⟨Z1390,(R Z5328 u90 90),Z1390,Z1390⟩,⟨(R u112 Z2498 112),Z6760,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3632,Z7353,Z3632,Z3632⟩⟩,⟨⟨Z689,(R Z4772 u76 76),Z689,Z689⟩,⟨(R u65 Z1694 65),Z5460,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,Z6868,Z2680,Z2680⟩,⟨Z3823,Z7646,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4196,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z987 20),Z4925,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z1868 u116 116),(R Z5682 u109 109),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3034 57),Z7061,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4384,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5210,Z1182,Z1182⟩,⟨Z2151,(R Z5830 u109 109),Z2151,Z2151⟩,⟨Z3446,Z7205,Z3446,Z3446⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4627 u109 109),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5365 u90 90) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2576,Z6788,Z2576,Z2576⟩,⟨Z3671,(R Z7466 u116 116),Z3671,Z3671⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R (R Z4791 u76 76) u90 90) u109 109),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1740,(R Z5485 u109 109),Z1740,Z1740⟩,⟨Z2757,Z6894,Z2757,Z2757⟩,⟨Z3861,(R Z7739 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4244,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1067,Z4962,Z1067,Z1067⟩,⟨Z1928,Z5715,Z1928,Z1928⟩,⟨(R (R Z3121 u116 116) u122 122),Z7089,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4478 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z5252,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,Z6716,Z2204,Z2204⟩,⟨Z3509,(R Z7263 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z560,Z4685,Z560,Z560⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5387 u90 90) u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2629,Z6811,Z2629,Z2629⟩,⟨Z3716,(R Z7520 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4817 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨Z2826,Z6934,Z2826,Z2826⟩,⟨(R Z4002 u76 76),(R Z7780 u116 116),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4292 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1103,Z5000,Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R Z5758 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3341,Z7131,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),(R Z4524 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,(R Z5289 u109 109),Z1363,Z1363⟩,⟨Z2262,Z6742,Z2262,Z2262⟩,⟨Z3569,Z7300,Z3569,Z3569⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4722,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u127 Z1597 127),Z5419,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2663 u116 116),Z6842,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3775,Z7590,Z3775,Z3775⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4851 u76 76) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1823,(R Z5563 u109 109),Z1823,Z1823⟩,⟨(R u64 Z2886 64),Z6976,(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4040 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z918 20),(R (R Z4860 u76 76) u109 109),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1828,Z5575,Z1828,Z1828⟩,⟨Z2897,(R Z6990 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4301 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u118 Z1112 118),Z5018,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u7 Z1996 7),(R Z5765 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z428 65),Z4543,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5305,Z1372,Z1372⟩,⟨Z2282,Z6749,Z2282,Z2282⟩,⟨Z3589,Z7320,Z3589,Z3589⟩⟩,⟨⟨Z653,(R Z4737 u76 76),Z653,Z653⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5429,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2669,Z6850,Z2669,Z2669⟩,⟨Z3783,Z7596,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4092 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z976 20),(R (R Z4881 u76 76) u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1848,Z5667,Z1848,Z1848⟩,⟨(R u121 Z2957 121),Z7044,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,Z4354,Z295,Z295⟩,⟨(R u7 Z1149 7),(R Z5193 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5805 u107 107),Z2083,Z2083⟩,⟨Z3422,Z7181,Z3422,Z3422⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4584,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u20 Z1396 20),(R Z5337 u90 90),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u57 Z2518 57),Z6769,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7368 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4778 u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z5469,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2685 20),Z6880,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3830,(R Z7687 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4211,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z996 20),Z4935,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1874,Z5694,Z1874,Z1874⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7069,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4408,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1210 96),Z5223,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5855,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3456,Z7223,Z3456,Z3456⟩⟩,⟨⟨Z549,(R Z4638 u109 109),Z549,Z549⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5373 u90 90) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u118 Z2592 118),Z6796,(R u118 Z2592 118),(R u118 Z2592 118)⟩,⟨Z3689,(R Z7484 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u112 (R u96 Z800 96) 112),(R (R Z4797 u76 76) u90 90),(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,⟨Z1752,Z5497,Z1752,Z1752⟩,⟨(R u126 (R u118 Z2803 118) 126),Z6900,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩,⟨Z3868,(R Z7752 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1075,Z4973,Z1075,Z1075⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5723 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7103,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4492,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u90 90),Z5265,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2215 u47 47),(R Z6729 u116 116),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3524,Z7274,Z3524,Z3524⟩⟩,⟨⟨Z565,Z4696,Z565,Z565⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5394 u90 90) u109 109),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2637,Z6817,Z2637,Z2637⟩,⟨Z3725,(R Z7544 u116 116),Z3725,Z3725⟩⟩,⟨⟨Z864,(R Z4823 u76 76),Z864,Z864⟩,⟨Z1794,Z5536,Z1794,Z1794⟩,⟨(R u127 Z2853 127),Z6940,(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨(R Z4011 u76 76),Z7803,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4054,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R Z4865 u76 76),Z943,Z943⟩,⟨Z1832,Z5584,Z1832,Z1832⟩,⟨Z2914,(R Z7014 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u118 Z1121 118),(R Z5025 u107 107),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2053,Z5780,Z2053,Z2053⟩,⟨Z3376,Z7153,Z3376,Z3376⟩⟩,⟨⟨Z440,Z4547,Z440,Z440⟩,⟨Z1378,(R Z5315 u90 90),Z1378,Z1378⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6753,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3596,Z7326,Z3596,Z3596⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4745 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5446 u109 109),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u20 Z2673 20),Z6858,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3801,Z7614,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z980 20),(R Z4894 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1855,(R (R Z5672 u107 107) u109 109),Z1855,Z1855⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7049,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4360,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5198 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),(R Z5811 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3428,Z7189,Z3428,Z3428⟩⟩,⟨⟨Z493,(R Z4602 u107 107),Z493,Z493⟩,⟨(R u20 Z1403 20),(R (R Z5354 u90 90) u107 107),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u121 Z2544 121),Z6774,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3649,(R Z7409 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z716 7),(R Z4782 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5475 u107 107),Z1723,Z1723⟩,⟨(R (R Z2740 u54 54) u61 61),Z6887,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3839,Z7707,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4223 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R Z4946 u90 90),Z1044,Z1044⟩,⟨Z1894,Z5699,Z1894,Z1894⟩,⟨(R u64 Z3089 64),Z7073,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4416,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1228 96),Z5231,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2177,Z5863,Z2177,Z2177⟩,⟨Z3471,Z7241,Z3471,Z3471⟩⟩,⟨⟨Z553,(R Z4644 u109 109),Z553,Z553⟩,⟨Z1484,(R Z5378 u90 90),Z1484,Z1484⟩,⟨(R (R Z2610 u116 116) u122 122),Z6801,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3696,(R Z7499 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4804 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z5503,Z1758,Z1758⟩,⟨(R u126 (R u118 Z2812 118) 126),Z6920,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩,⟨(R Z3974 u76 76),Z7759,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4272 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z4992,Z1082,Z1082⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨Z3319,Z7111,Z3319,Z3319⟩⟩,⟨⟨Z387,Z4499,Z387,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),Z5274,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2246,Z6735,Z2246,Z2246⟩,⟨Z3533,(R Z7285 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z570,Z4703,Z570,Z570⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5406 u90 90),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2656,Z6825,Z2656,Z2656⟩,⟨Z3735,(R Z7562 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4840 u76 76) u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1816 u103 103) u107 107),Z5548,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u127 Z2866 127),Z6955,(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨(R (R Z4018 u76 76) u109 109),(R Z7810 u116 116),(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4068,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z4871 u76 76) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z5657,Z1836,Z1836⟩,⟨(R u57 Z2940 57),(R Z7029 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨(R u7 Z1135 7),Z5042,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u112 Z2067 112),Z5786,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3384,Z7163,Z3384,Z3384⟩⟩,⟨⟨Z459,(R Z4560 u109 109),Z459,Z459⟩,⟨Z1387,(R Z5323 u90 90),Z1387,Z1387⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6757,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3611,Z7337,Z3611,Z3611⟩⟩,⟨⟨Z679,(R Z4749 u76 76),Z679,Z679⟩,⟨(R u1 Z1672 1),Z5451,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2677,Z6864,Z2677,Z2677⟩,⟨Z3808,Z7638,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z984 20),(R Z4899 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1865 u116 116),(R Z5677 u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z3022 57),Z7058,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4376,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5204 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5826 u109 109),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3439,Z7198,Z3439,Z3439⟩⟩,⟨⟨Z515,(R Z4612 u107 107),Z515,Z515⟩,⟨Z1410,(R Z5359 u90 90),Z1410,Z1410⟩,⟨Z2560,Z6783,Z2560,Z2560⟩,⟨Z3661,(R Z7442 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z759,(R (R Z4788 u76 76) u90 90),Z759,Z759⟩,⟨Z1734,(R Z5482 u109 109),Z1734,Z1734⟩,⟨(R u118 Z2748 118),Z6891,(R u118 Z2748 118),(R u118 Z2748 118)⟩,⟨Z3858,(R Z7725 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4235,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,(R Z4950 u90 90),Z1058,Z1058⟩,⟨(R (R Z1923 u103 103) u109 109),Z5705,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7077,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4474,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5248,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6713,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3501,Z7253,Z3501,Z3501⟩⟩,⟨⟨Z557,Z4679,Z557,Z557⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5384 u90 90) u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2620,Z6807,Z2620,Z2620⟩,⟨Z3712,Z7512,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),(R Z4811 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,Z5522,Z1762,Z1762⟩,⟨(R u126 (R u118 Z2818 118) 126),Z6925,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,⟨(R Z3990 u76 76),(R Z7768 u116 116),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4283 u90 90) u109 109),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4997,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u118 Z1966 118),(R Z5755 u107 107),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3328,Z7122,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z396 1),Z4506,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1347,(R Z5280 u107 107),Z1347,Z1347⟩,⟨Z2256,Z6739,Z2256,Z2256⟩,⟨Z3564,Z7297,Z3564,Z3564⟩⟩,⟨⟨Z609,Z4714,Z609,Z609⟩,⟨Z1590,(R Z5412 u90 90),Z1590,Z1590⟩,⟨(R Z2660 u116 116),Z6835,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3741,(R Z7586 u116 116),Z3741,Z3741⟩⟩,⟨⟨Z909,(R Z4845 u76 76),Z909,Z909⟩,⟨Z1820,(R Z5556 u107 107),Z1820,Z1820⟩,⟨(R u64 Z2883 64),Z6965,(R u64 Z2883 64),(R u64 Z2883 64)⟩,⟨(R Z4027 u76 76),(R Z7825 u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4083,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z972 20),(R (R Z4877 u76 76) u109 109),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1843,Z5661,Z1843,Z1843⟩,⟨(R u57 Z2947 57),Z7040,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z270,(R Z4340 u109 109),Z270,Z270⟩,⟨(R u7 Z1143 7),Z5048,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u112 Z2074 112),(R (R Z5794 u107 107) u109 109),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3390,Z7175,Z3390,Z3390⟩⟩,⟨⟨Z473,Z4578,Z473,Z473⟩,⟨Z1391,(R Z5329 u90 90),Z1391,Z1391⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),(R Z6762 u116 116),(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,⟨Z3633,Z7356,Z3633,Z3633⟩⟩,⟨⟨(R Z699 u94 94),(R Z4773 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),Z5461,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2681 20),Z6870,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3824,(R Z7650 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4200,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z988 20),Z4926,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R Z1869 u116 116),(R Z5683 u109 109),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7062,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4388 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z1183 20),(R Z5214 u109 109),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5832 u109 109),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3447,Z7211,Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4628 u109 109),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1447,(R Z5367 u90 90),Z1447,Z1447⟩,⟨(R (R Z2581 u54 54) u58 58),Z6789,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3674,Z7469,Z3674,Z3674⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z4793 u76 76) u90 90),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1741,(R Z5486 u109 109),Z1741,Z1741⟩,⟨Z2758,Z6895,Z2758,Z2758⟩,⟨Z3862,Z7741,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,Z4963,Z1070,Z1070⟩,⟨Z1931,(R (R Z5717 u107 107) u109 109),Z1931,Z1931⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7090,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4480 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z5253,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u47 47),Z6718,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3512,Z7265,Z3512,Z3512⟩⟩,⟨⟨Z561,Z4686,Z561,Z561⟩,⟨(R Z1499 u125 125),(R (R Z5388 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2630,Z6812,Z2630,Z2630⟩,⟨Z3718,Z7524,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4818 u76 76) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,Z5527,Z1773,Z1773⟩,⟨Z2837,Z6936,Z2837,Z2837⟩,⟨(R Z4004 u76 76),(R Z7792 u116 116),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4296 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1105,Z5010,Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5759 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3351,Z7133,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),Z4531,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,(R Z5290 u109 109),Z1364,Z1364⟩,⟨(R Z2264 u48 48),Z6743,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3570,Z7301,Z3570,Z3570⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4724,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u96 Z1637 96),Z5420,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2664 u116 116),Z6843,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3776,Z7591,Z3776,Z3776⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4853 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1824,(R Z5564 u109 109),Z1824,Z1824⟩,⟨(R u64 Z2887 64),Z6978,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R Z4035 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4041 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z919 20),(R Z4862 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1829,Z5579,Z1829,Z1829⟩,⟨(R u64 Z2898 64),(R Z6999 u116 116),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4302 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨Z2030,(R Z5766 u109 109),Z2030,Z2030⟩,⟨Z3372,Z7147,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),Z4544,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z5307,Z1373,Z1373⟩,⟨(R u112 Z2285 112),Z6750,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3591,Z7322,Z3591,Z3591⟩⟩,⟨⟨Z654,(R Z4739 u76 76),Z654,Z654⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5443,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u20 Z2670 20),Z6851,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3784,(R Z7603 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z977 20),(R Z4890 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1849,Z5668,Z1849,Z1849⟩,⟨(R u121 Z2961 121),Z7045,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,Z4355,Z296,Z296⟩,⟨(R u71 Z1158 71),(R Z5194 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5807 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3424,Z7182,Z3424,Z3424⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4590 u107 107) u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1397,(R Z5338 u90 90),Z1397,Z1397⟩,⟨(R u121 Z2535 121),Z6770,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z7370,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),(R Z4779 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5470,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2686 20),Z6884,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3833,(R Z7695 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z4940 u90 90),Z1023,Z1023⟩,⟨Z1876,Z5695,Z1876,Z1876⟩,⟨(R u121 Z3059 121),Z7070,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4410,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1217 96),Z5224,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2164,Z5857,Z2164,Z2164⟩,⟨Z3458,(R Z7225 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z550,(R Z4639 u109 109),Z550,Z550⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5374 u90 90) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u118 Z2593 118),Z6798,(R u118 Z2593 118),(R u118 Z2593 118)⟩,⟨Z3690,Z7490,Z3690,Z3690⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z4799 u76 76),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1753,Z5499,Z1753,Z1753⟩,⟨(R u126 (R u118 Z2806 118) 126),Z6901,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩,⟨Z3875,Z7753,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4267 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z4976,Z1076,Z1076⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5730 u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7105 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4494,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5266,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2242,Z6731,Z2242,Z2242⟩,⟨Z3527,(R Z7276 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z566,Z4699,Z566,Z566⟩,⟨(R Z1579 u63 63),(R (R Z5395 u90 90) u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2651,Z6818,Z2651,Z2651⟩,⟨Z3727,Z7547,Z3727,Z3727⟩⟩,⟨⟨Z871,(R Z4824 u76 76),Z871,Z871⟩,⟨(R (R Z1813 u103 103) u107 107),Z5540,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u127 Z2856 127),Z6941,(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨(R Z4012 u76 76),(R Z7806 u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4056,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R Z4866 u76 76),Z958,Z958⟩,⟨Z1833,Z5653,Z1833,Z1833⟩,⟨(R u118 Z2920 118),Z7017,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5026 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2054 u48 48),Z5781,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3378,Z7154,Z3378,Z3378⟩⟩,⟨⟨Z452,Z4548,Z452,Z452⟩,⟨Z1379,(R (R Z5318 u90 90) u107 107),Z1379,Z1379⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6754,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3608,Z7328,Z3608,Z3608⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4746 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,Z5448,Z1659,Z1659⟩,⟨Z2674,Z6859,Z2674,Z2674⟩,⟨Z3803,(R Z7616 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4110,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z981 20),(R Z4895 u76 76),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1857,(R Z5674 u107 107),Z1857,Z1857⟩,⟨Z3018,(R Z7051 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z314 7),Z4362,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),(R Z5812 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3430,Z7192,Z3430,Z3430⟩⟩,⟨⟨Z500,(R Z4603 u107 107),Z500,Z500⟩,⟨Z1404,(R (R Z5355 u90 90) u109 109),Z1404,Z1404⟩,⟨(R u121 Z2550 121),Z6775,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,Z7413,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4784 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5477 u107 107),Z1724,Z1724⟩,⟨(R (R Z2741 u54 54) u61 61),Z6888,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3840,(R Z7710 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4224 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R Z4947 u90 90),Z1046,Z1046⟩,⟨(R (R Z1919 u103 103) u109 109),Z5700,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z3091,Z7074,Z3091,Z3091⟩⟩,⟨⟨(R u7 Z341 7),Z4470,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1231 u84 84),Z5232,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5864,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3472,Z7244,Z3472,Z3472⟩⟩,⟨⟨Z554,Z4674,Z554,Z554⟩,⟨Z1485,(R Z5379 u90 90),Z1485,Z1485⟩,⟨Z2613,Z6802,Z2613,Z2613⟩,⟨Z3707,Z7506,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4805 u76 76) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,Z5504,Z1759,Z1759⟩,⟨(R u126 (R u118 Z2813 118) 126),Z6922,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩,⟨(R Z3976 u76 76),(R Z7761 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z4993 u107 107),Z1088,Z1088⟩,⟨(R u118 Z1960 118),Z5748,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3321,Z7112,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z389 1),Z4500,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5275,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2250,Z6736,Z2250,Z2250⟩,⟨Z3534,(R Z7288 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z572,Z4704,Z572,Z572⟩,⟨(R u96 Z1584 96),(R Z5408 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2657,Z6829,Z2657,Z2657⟩,⟨Z3737,Z7568,Z3737,Z3737⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4841 u76 76) u109 109),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5549,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u127 Z2869 127),(R Z6957 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨(R (R Z4020 u76 76) u109 109),(R Z7813 u116 116),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4074,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R (R Z4872 u76 76) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1837,Z5658,Z1837,Z1837⟩,⟨(R u57 Z2941 57),(R Z7032 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z267,Z4328,Z267,Z267⟩,⟨(R u7 Z1137 7),Z5044,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 Z2070 112),(R (R Z5790 u107 107) u109 109),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3385,(R Z7165 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z461,Z4566,Z461,Z461⟩,⟨Z1388,(R Z5324 u90 90),Z1388,Z1388⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6758,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3613,(R Z7341 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z680,(R (R Z4768 u76 76) u90 90),Z680,Z680⟩,⟨(R u65 Z1689 65),Z5452,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,Z6865,Z2678,Z2678⟩,⟨Z3809,Z7639,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z985 20),(R Z4901 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1866,(R Z5678 u107 107),Z1866,Z1866⟩,⟨(R u57 Z3032 57),Z7059,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4379,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5205 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z5828 u109 109),Z2136,Z2136⟩,⟨Z3443,(R Z7200 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z517,(R Z4614 u107 107),Z517,Z517⟩,⟨(R u20 Z1414 20),(R Z5360 u90 90),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2563,Z6785,Z2563,Z2563⟩,⟨Z3663,(R Z7451 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4789 u76 76) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1735,(R Z5483 u109 109),Z1735,Z1735⟩,⟨(R u118 Z2749 118),Z6892,(R u118 Z2749 118),(R u118 Z2749 118)⟩,⟨Z3859,(R Z7728 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4239,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,Z4954,Z1060,Z1060⟩,⟨Z1924,(R Z5709 u109 109),Z1924,Z1924⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7078,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4475,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R Z5249 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6714,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3503,(R Z7255 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z558,Z4683,Z558,Z558⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5385 u90 90) u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2623,Z6808,Z2623,Z2623⟩,⟨Z3713,Z7516,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),(R Z4814 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z5523 u107 107),Z1763,Z1763⟩,⟨(R u118 Z2821 118),Z6926,(R u118 Z2821 118),(R u118 Z2821 118)⟩,⟨(R Z3992 u76 76),(R Z7774 u116 116),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4284 u90 90) u109 109),Z163,Z163⟩,⟨(R (R Z1101 u30 30) u54 54),Z4998,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u118 Z1969 118),(R Z5756 u107 107),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3335,Z7124,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),Z4507,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R Z5282 u107 107),Z1349,Z1349⟩,⟨Z2257,Z6740,Z2257,Z2257⟩,⟨Z3566,Z7298,Z3566,Z3566⟩⟩,⟨⟨Z620,Z4715,Z620,Z620⟩,⟨(R u127 Z1592 127),(R Z5413 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2661 u116 116),(R Z6837 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3756,Z7588,Z3756,Z3756⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4846 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1821,(R Z5557 u107 107),Z1821,Z1821⟩,⟨Z2884,(R Z6969 u116 116),Z2884,Z2884⟩,⟨(R Z4028 u76 76),(R Z7828 u116 116),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),(R (R Z4878 u76 76) u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1844,(R Z5663 u107 107),Z1844,Z1844⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7041,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z287,Z4351,Z287,Z287⟩,⟨(R u7 Z1145 7),Z5049,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2075,(R Z5802 u107 107),Z2075,Z2075⟩,⟨Z3413,Z7176,Z3413,Z3413⟩⟩,⟨⟨Z484,Z4580,Z484,Z484⟩,⟨Z1392,(R (R Z5331 u90 90) u107 107),Z1392,Z1392⟩,⟨Z2507,Z6763,Z2507,Z2507⟩,⟨Z3635,Z7358,Z3635,Z3635⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4774 u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z5462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2682 20),Z6874,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3825,(R Z7665 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4206,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z989 20),Z4927,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1870 u116 116),(R Z5684 u109 109),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z3046 121),Z7063,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4392 u109 109),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u20 Z1194 20),Z5216,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5833 u109 109),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3451,(R Z7213 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4631 u109 109),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1459,(R Z5369 u90 90),Z1459,Z1459⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6791 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3675,Z7470,Z3675,Z3675⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4794 u76 76) u90 90),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1743,Z5494,Z1743,Z1743⟩,⟨Z2761,Z6896,Z2761,Z2761⟩,⟨Z3863,(R Z7746 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z88,Z4248,Z88,Z88⟩,⟨Z1072,Z4964,Z1072,Z1072⟩,⟨Z1937,(R Z5719 u107 107),Z1937,Z1937⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7091,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4484 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z5254,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u47 47),Z6720,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3515,Z7267,Z3515,Z3515⟩⟩,⟨⟨Z562,Z4687,Z562,Z562⟩,⟨Z1553,(R (R Z5391 u90 90) u109 109),Z1553,Z1553⟩,⟨Z2632,Z6813,Z2632,Z2632⟩,⟨Z3719,(R Z7529 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z854 65),(R Z4820 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z5528,Z1787,Z1787⟩,⟨Z2848,Z6937,Z2848,Z2848⟩,⟨(R Z4006 u76 76),Z7798,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4298 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u118 Z1106 118),(R Z5013 u109 109),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u7 Z1987 7),(R Z5762 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3352,(R Z7135 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),Z4532,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1365,Z5300,Z1365,Z1365⟩,⟨(R Z2268 u48 48),Z6744,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3572,Z7302,Z3572,Z3572⟩⟩,⟨⟨(R Z650 u109 109),(R Z4734 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u96 Z1638 96),Z5425,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2665,Z6844,Z2665,Z2665⟩,⟨Z3778,Z7592,Z3778,Z3778⟩⟩,⟨⟨(R Z915 u90 90),(R Z4854 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1825,Z5572,Z1825,Z1825⟩,⟨Z2888,(R Z6980 u116 116),Z2888,Z2888⟩,(R Z4036 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31828 ok31828)
