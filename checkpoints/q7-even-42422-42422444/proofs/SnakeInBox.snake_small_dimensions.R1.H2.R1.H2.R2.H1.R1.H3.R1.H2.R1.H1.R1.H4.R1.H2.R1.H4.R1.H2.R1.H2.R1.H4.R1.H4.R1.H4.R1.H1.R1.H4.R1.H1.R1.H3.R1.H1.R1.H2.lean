import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s28396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 855777391849848854) (lf 57349)) (node (lf 1368103) (lf 7822239236948668891180) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1026930674659786824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772475619) (lf 1103496269324222506) (lf 15772475619) (lf 15772475619))) (node (node (lf 1663115) (lf 981879282806915079) (lf 107758045659168) (lf 1663115)) (node (lf 8707709976289488486564) (lf 900818889976905780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634058123378647646346) (lf 8412724223781565628506) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906480301) (lf 138004682096728) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 1008916276754251848) (lf 1071957873766629432) (lf 14161191059)) (node (lf 99517816152213) (lf 954863185017077814) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151171) (lf 137997836812296) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 7231952413996934955016) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279039888305635348) (lf 8043600157037493141532) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 136347495825466) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 1130512368456482842) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 8781478918390379118604) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3457381) (lf 104459510726678) (lf 1204363)) (node (lf 1450151) (lf 9150485875051465343020) (lf 1450151) (lf 1450151)) (node (lf 127008023109831) (lf 9150611993433217990732) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369543845) (lf 1130517867491098672) (lf 15369543845) (lf 15369543845))) (node (node (lf 6346382602072256233604) (lf 98965375664180) (lf 7010528451209908797478) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 9150593965840568942644) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323533) (lf 123153758945376) (lf 130306155323533) (lf 130306155323533)) (node (lf 1076488969238724782) (lf 7231790284410349322248) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954848892909928580) (lf 117656804900950) (lf 8191246189211708604484) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 8634112154473037873206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544182333624451366932) (lf 1130511268005314572) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007229) (lf 891787498916200456) (lf 2007229) (lf 2007229))) (node (node (lf 2080595991) (lf 8043645193033766928412) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 963875880890449984) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 138001460477984) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 6789095454835348815892) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3539315) (lf 828746997589868570) (lf 9463472261)) (node (lf 58827831877675) (lf 1053936879261270060) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 1008922872280514644) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941383) (lf 1130525564609478712) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 100064618741814) (lf 828755795830571050) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 954863182198292534) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14027448519) (lf 1117021358905032810) (lf 14027448519) (lf 14027448519)) (node (lf 2056437) (lf 999873890375352328) (lf 2056437) (lf 2056437))) (node (node (lf 3825393673) (lf 128651921064042) (lf 3825393673) (lf 3825393673)) (node (lf 66524279136309) (lf 1026926274868150330) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232641372183) (lf 1130504671472320532) (lf 52232641372183) (lf 52232641372183)) (node (lf 925793) (lf 738667307118805004) (lf 925793) (lf 925793))) (node (node (lf 2617548835) (lf 8043735265026314502172) (lf 2617548835) (lf 2617548835)) (node (lf 106115490054320) (lf 9150611986836148224064) (lf 106115490054320) (lf 106115490054320)) (node (lf 123710025162959) (lf 1130507971080994852) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309873) (lf 7010591491709087449108) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 819740903416971292) (lf 90165859352608) (lf 1122439)) (node (lf 26941055082509) (lf 1116991671687921716) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979623499) (lf 981902374027870294) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 1103496271203270726) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957257) (lf 9329164346) (lf 7674701319752812838968) (lf 5435957257)) (node (lf 12282405043) (lf 8633941017687197483062) (lf 12282405043) (lf 12282405043)) (node (lf 114912858317001) (lf 1130496974085505032) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007269) (lf 7453223270889304653832) (lf 2007269) (lf 2007269))) (node (node (lf 85231410240267290920763402) (lf 774704901707366428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 116556688949306) (lf 16711688377) (lf 16711688377)) (node (lf 6510288983) (lf 138001997414422) (lf 6510288983) (lf 6510288983)) (node (lf 3293449) (lf 6789140486433576091660) (lf 3293449) (lf 3293449))) (node (node (lf 11611185315) (lf 1008892086894460956) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 9150539933640156676168) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212113) (lf 1103490771497566246) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 84668301131798) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286727) (lf 3359063) (lf 855780690384781334) (lf 286727)) (node (lf 88859811120685952352403462) (lf 819749698637578284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9150639012831959007304) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 1130525563669954602) (lf 15772442787) (lf 15772442787))) (node (node (lf 42333143932933) (lf 1053936879865249836) (lf 122052099637280) (lf 42333143932933)) (node (lf 8707709976289488437388) (lf 8043735278220454035508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 1035947769519194202) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 630578716770140168) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3557007381) (lf 112159515082828) (lf 882809986475393086) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 963870383332311094) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 1130534357481406472) (lf 14430150867) (lf 14430150867)) (node (lf 1117028512710705334) (lf 8191183105831576469512) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 103914386186389) (lf 819740902544556060) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638576148511) (lf 8265042170506912530496) (lf 34638576148511) (lf 34638576148511)) (node (lf 1558295504352788506) (lf 1130525562596212762) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293467) (lf 891789697939456012) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3408231) (lf 107758045659158) (lf 1597587)) (node (lf 12416589989) (lf 954857687458938924) (lf 12416589989) (lf 12416589989)) (node (lf 8486466157489772093574) (lf 1117004866230616140) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61029808365607) (lf 1103512762401538096) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7527046286980775231620) (lf 864791188308672523) (lf 7231979452087373643814) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 1026919679543509044) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 1035953267077333092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211025) (lf 693629111150755848) (lf 7584211025) (lf 7584211025))) (node (node (lf 954862087519248516) (lf 1117012563684425818) (lf 999906875724726340) (lf 954862087519248516)) (node (lf 135802505339063) (lf 1053942375879884854) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 134699570364428) (lf 117112149942421) (lf 117112149942421)) (node (lf 1126034063100707004) (lf 8191291192222633558024) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 6375858207) (lf 864776897878818844) (lf 6375858207) (lf 6375858207)) (node (lf 4362592305) (lf 8486484164185122619456) (lf 4362592305) (lf 4362592305)) (node (lf 14832804045) (lf 138002265882656) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 765693303332274196) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 6494019610548032061466) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 7084369478396991160372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101460473106039078920) (lf 9150611997831264501844) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16711999717) (lf 1130514569895690302) (lf 16711999717) (lf 16711999717))) (node (node (lf 1695879) (lf 100064887291958) (lf 8781505956480817807402) (lf 1695879)) (node (lf 106114751783085) (lf 1035927976698921014) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 1103463281693196296) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 738665108095631368) (lf 2056439) (lf 2056439))) (node (node (lf 3825475605) (lf 136347495825415) (lf 3825475605) (lf 3825475605)) (node (lf 4362543157) (lf 1116998268757737530) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951430) (lf 137999044263958) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 76971719704588) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 9150539909450900865052) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 1035933475868033088) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973774) (lf 1130512369127571492) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3473717) (lf 828743701202665492) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205138888510980100) (lf 1053928084040663068) (lf 855780690384781344) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 7896071253637961613364) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 9150593984532266614870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 1130525565549002822) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9731940489) (lf 1053947873035026439) (lf 7305793459875714990136) (lf 9731940489)) (node (lf 12282388627) (lf 900819988549009462) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 1130504670667014152) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523817079) (lf 6789149491433807593480) (lf 8523817079) (lf 8523817079))) (node (node (lf 120407194837147) (lf 7895981168451274506268) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629418) (lf 1008926169741606970) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332425) (lf 16442392598) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 6272640659568023879692) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565667) (lf 1035913684658733084) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 963880278936961096) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101313232) (lf 1130517866820010022) (lf 15101313232) (lf 15101313232)) (node (lf 3293511) (lf 108856349032470) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 891813885987192854) (lf 1106053)) (node (lf 15503646887) (lf 1053936877918699564) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 1117002667207360584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 195719848542244) (lf 1130504673351368752) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81000834017446539126980612) (lf 94566456066055) (lf 6789194542823244169252) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 954862084565925940) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082885) (lf 1117012562812010586) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324327) (lf 7305541231908302716936) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516339626131) (lf 116557561593940) (lf 8191246185913173721150) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 9150566945342316298294) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698602707) (lf 1130493675819008012) (lf 14698602707) (lf 14698602707)) (node (lf 136905708437688) (lf 7674701293364533772296) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 990895282651873428) (lf 954848888547131420) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691372719) (lf 8265060184905422045248) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956933029675210) (lf 134701314785312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 828743699054903316) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3441003) (lf 1071965570347876374) (lf 872488965)) (node (lf 1515685) (lf 963864886713696300) (lf 1515685) (lf 1515685)) (node (lf 48933166964805) (lf 963886876006727764) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007367) (lf 1103489673193881656) (lf 15504007367) (lf 15504007367))) (node (node (lf 647215) (lf 954863185889493046) (lf 8781505954281794551846) (lf 647215)) (node (lf 16040452263) (lf 1035926878798266420) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 1117018060370149476) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 765686706262425608) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 123154363039840) (lf 8781587036667273412678) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 100064014762038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 137998641659924) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826438225983) (lf 666609712141336588) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846493) (lf 7822320292945868685340) (lf 2214846493) (lf 2214846493)) (node (lf 106115691421881) (lf 981890280339488832) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690034775) (lf 16845045792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 81369766297620) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 8781415875692177211418) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 8412535051706494795828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 9150621005030519259220) (lf 114912455614601) (lf 114912455614601)) (node (lf 2040039) (lf 1130525565012131902) (lf 2040039) (lf 2040039))) (node (node (lf 7600842271574581133446) (lf 117657073008698) (lf 7674674293757002055728) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 100064014319670) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 1130488177992351752) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 882780298318970888) (lf 2056419) (lf 2056419))) (node (node (lf 5973155861) (lf 8456634375) (lf 5973155861) (lf 5973155861)) (node (lf 106115288719541) (lf 1117002666804314170) (lf 106115288719541) (lf 106115288719541)) (node (lf 135254830145734) (lf 134701314785302) (lf 135254830145734) (lf 135254830145734)) (node (lf 3260675) (lf 7010456379322219577356) (lf 3260675) (lf 3260675))) (node (node (lf 12013887651) (lf 963856089681149980) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 1116998268758130752) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 134701180977188) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424567) (lf 882786896731209748) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 810742500255236140) (lf 101160975794208) (lf 1138699)) (node (lf 130303739125925) (lf 8633941016587685855284) (lf 130303739125925) (lf 130303739125925)) (node (lf 129206375243971) (lf 1026938371241181270) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444023324234301610) (lf 138002265997386) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14026940553) (lf 105560632983563) (lf 7674737348549831868472) (lf 14026940553)) (node (lf 31339638464533) (lf 8043699250522946633782) (lf 31339638464533) (lf 31339638464533)) (node (lf 941365585509941392) (lf 1130511267736879112) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 7010528434717234380808) (lf 8523800679) (lf 8523800679))) (node (node (lf 981871590655615114) (lf 7379508363183486566428) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953559221) (lf 123153758814266) (lf 12953559221) (lf 12953559221)) (node (lf 5973385289) (lf 137999044313114) (lf 5973385289) (lf 5973385289)) (node (lf 3211535) (lf 765688908372852748) (lf 3211535) (lf 3211535))) (node (node (lf 15369347237) (lf 1116978477548830748) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 981894677446475848) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 1130534359494672422) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 765702099425329174) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1071957873766367254) (lf 1597573)) (node (lf 11208532105) (lf 864785693971841068) (lf 11208532105) (lf 11208532105)) (node (lf 118211393167559) (lf 9150548943038434689100) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369789605) (lf 1103490772168654896) (lf 15369789605) (lf 15369789605))) (node (node (lf 95118293049477) (lf 954862086109429812) (lf 828752497295687716) (lf 95118293049477)) (node (lf 7449468971) (lf 963869284760207412) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 1035951067114553440) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 5682263782215928414216) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117108525670533) (lf 1008923973604081750) (lf 999903577189843006) (lf 117108525670533)) (node (lf 31339772698647) (lf 1008906380545622070) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 1130500272888872972) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 7674728314962298044424) (lf 2056413) (lf 2056413))) (node (node (lf 1302559) (lf 1116978477548388380) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 8265096213702441074752) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956382669815962) (lf 138000520839200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277089) (lf 81369766215700) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 130849266401302) (lf 2483134469)) (node (lf 1450121) (lf 1026915280557473836) (lf 1450121) (lf 1450121)) (node (lf 48933166964745) (lf 9150566961834990714964) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 1103496270263746616) (lf 16577781959) (lf 16577781959))) (node (node (lf 1302673) (lf 1008906381418037302) (lf 8191291208715307974694) (lf 1302673)) (node (lf 35737416605713) (lf 98964503134260) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989319) (lf 126452293828710) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 882780298318888968) (lf 811059) (lf 811059))) (node (node (lf 5972877333) (lf 1117018061242564708) (lf 999913472794493008) (lf 5972877333)) (node (lf 1107989974220161190) (lf 954868679756480570) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106587159) (lf 1130494775867523092) (lf 48934106587159) (lf 48934106587159)) (node (lf 1040449) (lf 6789068428839538032652) (lf 1040449) (lf 1040449))) (node (node (lf 4362346513) (lf 9150485866255372320796) (lf 4362346513) (lf 4362346513)) (node (lf 869299194305118384) (lf 1008911877164236864) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69825364451415) (lf 1130496975964553252) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 747678907909849108) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 136348770959367) (lf 7231979445490303877146) (lf 73735)) (node (lf 1417261) (lf 9150404814656219037748) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 1053958869493825620) (lf 14027399305) (lf 14027399305)) (node (lf 2040009) (lf 134703328460868) (lf 2040009) (lf 2040009))) (node (node (lf 3288473613) (lf 128652189450298) (lf 882802289893998640) (lf 3288473613)) (node (lf 3691421747) (lf 8043645207327418089526) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 1130493675550572552) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 1071931485487104008) (lf 1859763) (lf 1859763))) (node (node (lf 5973155849) (lf 136348502573176) (lf 5973155849) (lf 5973155849)) (node (lf 16711622839) (lf 963886874261880890) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 134702522892310) (lf 66526426882133) (lf 66526426882133)) (node (lf 3449251) (lf 765688905285763084) (lf 3449251) (lf 3449251))) (node (node (lf 55528894341157) (lf 9150566931048665137180) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 9150503904843137646664) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 1130496976098770982) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 936830092259754004) (lf 3473723) (lf 3473723)))) (node (node (node (lf 614411) (lf 864785695515344940) (lf 936853181466918944) (lf 614411)) (node (lf 103915728511117) (lf 7822320306140008218676) (lf 103915728511117) (lf 103915728511117)) (node (lf 129207314768067) (lf 1053959969005453398) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726093) (lf 1130525566220091472) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812111379) (lf 105561572507659) (lf 936849883469054008) (lf 1812111379)) (node (lf 1387137825643986964) (lf 7896161326730020814902) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728595) (lf 1130514566271811592) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7305703361494888349704) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236565) (lf 810733702350274588) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058205) (lf 126452293746746) (lf 12685058205) (lf 12685058205)) (node (lf 8120967257) (lf 1130500273828397082) (lf 8120967257) (lf 8120967257)) (node (lf 3162391) (lf 7010591487311040937996) (lf 3162391) (lf 3162391))) (node (node (lf 99517413499013) (lf 810742498443296812) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 9150593976835685220424) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 1130507971483648042) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 891803990382395414) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 909820588183601174) (lf 155653)) (node (lf 10846928735012479320070) (lf 8633895976193365557292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670170696942895236) (lf 8634112164368642523208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 1130517867088445482) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 981879286095626284) (lf 108857557303328) (lf 1155085)) (node (lf 8707655931444491223180) (lf 7822338320538517733428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634058124478159274122) (lf 1008926170815397978) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1067481769849749676) (lf 1130534363252768862) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013756563) (lf 109960223391816) (lf 8781650079365475319864) (lf 12013756563)) (node (lf 103916265447573) (lf 8043744286519220420662) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 1103503963624030216) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 7305739390291907379208) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279038238836817932) (lf 8633895967397272535068) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 8456634426) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275530) (lf 1130514567479771162) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 7231979437793722482700) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3506533) (lf 999903577189629974) (lf 1335435)) (node (lf 12416508041) (lf 900814491930394668) (lf 12416508041) (lf 12416508041)) (node (lf 7896134315035445444742) (lf 9150621000632472748108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 134701986283568) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7526974222789667537028) (lf 100059450884103) (lf 7453250308979743342630) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1008905281033994292) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898132676) (lf 1117015861346893920) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344681134) (lf 7305577260705321746440) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 954862087519248530) (lf 117657073336406) (lf 909834882774548548) (lf 954862087519248530)) (node (lf 93696104703966975552176150) (lf 1035927977370370102) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531270608053633044) (lf 1103490769752735756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 8191246156226359771144) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 8265006121918684200988) (lf 4228112411) (lf 4228112411)) (node (lf 35738356228145) (lf 963875881829974080) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305045) (lf 134703328296992) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 7453178241490100633620) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 84668301180954) (lf 10000343173)) (node (lf 58827831894059) (lf 1116987273641852972) (lf 58827831894059) (lf 58827831894059)) (node (lf 12101460473106039095364) (lf 9150593983432754987092) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407143297191) (lf 1103512762938409016) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 100064887177270) (lf 8781478934883053535274) (lf 1695883)) (node (lf 11216124835161333678096) (lf 981884780365168694) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966989007) (lf 136347898544240) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 1071931485487022088) (lf 2007267) (lf 2007267))) (node (node (lf 5972877321) (lf 128652189499498) (lf 5972877321) (lf 5972877321)) (node (lf 4362543159) (lf 1035933474257109050) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 1130507970007253012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 925761) (lf 765688905285681164) (lf 925761) (lf 925761))) (node (node (lf 2885984291) (lf 8412670146501176623132) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1026926276613275712) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 1103489671851704356) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375413) (lf 7231952420594004721684) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 85771235573788) (lf 828753594659684384) (lf 1368199)) (node (lf 1351106279510458404) (lf 98964502691892) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979639883) (lf 9150566962934502342742) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 1130517868967493702) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288604689) (lf 900825487650652224) (lf 855785090176237624) (lf 3288604689)) (node (lf 12148170915) (lf 864791191529979958) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 1103478674856214536) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007253) (lf 738665111585325064) (lf 2007253) (lf 2007253))) (node (node (lf 85232590831888008332066826) (lf 7084324429206577840156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1116998273120780468) (lf 981902372551442490) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426882121) (lf 138002265882646) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 7010501415318493364236) (lf 3326217) (lf 3326217))) (node (node (lf 12148056227) (lf 1026906484464451612) (lf 12148056227) (lf 12148056227)) (node (lf 55531042054213) (lf 954873080621727816) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709958095056) (lf 1130512369261789222) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 999883785980035094) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 891809487940616214) (lf 286739)) (node (lf 11745419427) (lf 864785690750566444) (lf 11745419427) (lf 11745419427)) (node (lf 47833655337027) (lf 1053952272424058952) (lf 47833655337027) (lf 47833655337027)) (node (lf 8634112179769926238370) (lf 1103512761998884906) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 42334217805837) (lf 1053936880133685292) (lf 130849266401312) (lf 42334217805837)) (node (lf 1433647) (lf 8265096207105371308084) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1053962168028708954) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 6051162634893771505672) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5704491029) (lf 1117004867103031372) (lf 8781532989073698357310) (lf 5704491029)) (node (lf 9002857885867424759956) (lf 9150548930943806783542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 137998104707084) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 8781478916191355863048) (lf 2039929) (lf 2039929))) (node (node (lf 103914386137229) (lf 864776894657544220) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823216705591) (lf 900825486107148352) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 1130534358689366042) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 693635708220522516) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3457383) (lf 936857579513495574) (lf 1597603)) (node (lf 11879620745) (lf 8043744281021662281772) (lf 11879620745) (lf 11879620745)) (node (lf 8486466157489704943750) (lf 8265105231896812109908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 1130534360165761072) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139271) (lf 864791193341919286) (lf 7305766428382346068006) (lf 139271)) (node (lf 12819226795) (lf 8634112153373526245428) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 1053967665586847844) (lf 1695823) (lf 1695823)) (node (lf 7584210993) (lf 74768938352648) (lf 7584210993) (lf 7584210993))) (node (node (lf 3691241495) (lf 119856096591962) (lf 8781560015069509140550) (lf 3691241495)) (node (lf 105015642841255) (lf 9150639002936354357302) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330671253) (lf 1130525561656688652) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800671) (lf 8781587002582412951560) (lf 8523800671) (lf 8523800671))) (node (node (lf 12819095707) (lf 9150449837458353291292) (lf 12819095707) (lf 12819095707)) (node (lf 4362592289) (lf 8634058116775067467840) (lf 4362592289) (lf 4362592289)) (node (lf 14832803997) (lf 134704133701664) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 828743699054985236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 6789167515727921758234) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 7527091336166825705524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455614661) (lf 1026937271729553492) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504023753) (lf 1130517868430622782) (lf 15504023753) (lf 15504023753))) (node (node (lf 1433759) (lf 105557411708935) (lf 882798991359115306) (lf 1433759)) (node (lf 12953460911) (lf 1053942375476838454) (lf 12953460911) (lf 12953460911)) (node (lf 16040714443) (lf 1130484879457419272) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 792708304429383688) (lf 2023651) (lf 2023651))) (node (node (lf 5972959253) (lf 136348502524016) (lf 5972959253) (lf 5972959253)) (node (lf 66524816023605) (lf 105561572507706) (lf 66524816023605) (lf 66524816023605)) (node (lf 122060220809414) (lf 16441933846) (lf 122060220809414) (lf 122060220809414)) (node (lf 3219847) (lf 693631310576697356) (lf 3219847) (lf 3219847))) (node (node (lf 15235063971) (lf 954848891365916700) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 1053947873438023744) (lf 13356277955) (lf 13356277955)) (node (lf 8265145767599913156766) (lf 1130514568150859812) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3506485) (lf 8781478922788425629716) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9731907717) (lf 85771236016156) (lf 96762929217568) (lf 9731907717)) (node (lf 97318390292621) (lf 8265006135112823734324) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416455883) (lf 1008923972731666518) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411765419) (lf 1130534361642156102) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 1053947874981527616) (lf 7674728341350577111096) (lf 11879456909)) (node (lf 819754100241744018) (lf 9150485880549023481910) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709085556881) (lf 1103486371437723656) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147495) (lf 747672310840082440) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407060603027) (lf 8043555121041219354652) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 119855223881786) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769429) (lf 16845045782) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 6789167508031340363788) (lf 3260685) (lf 3260685))) (node (node (lf 125906229436579) (lf 1053928082228723740) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 9150548940839411433544) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101296848) (lf 134701315194918) (lf 15101296848) (lf 15101296848)) (node (lf 3457353) (lf 5905842198) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 936849882931986454) (lf 1138821)) (node (lf 8486322024707295297670) (lf 94566456180780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 954875278705459276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603336999258325028) (lf 1130507971886301232) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293082253) (lf 94567060717612) (lf 7010555471708161441828) (lf 95118293082253)) (node (lf 7449485359) (lf 9150539922645040398388) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323595) (lf 1026943867859796064) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438324303) (lf 7453115184498247565320) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108525670547) (lf 1117009265149542484) (lf 8781541996272953114686) (lf 117108525670547)) (node (lf 1499191) (lf 981884782781349942) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 1103473177566429196) (lf 14430134467) (lf 14430134467)) (node (lf 2056427) (lf 855758701897170952) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 963856087936090140) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691372703) (lf 918839884616663104) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956933029675162) (lf 137999849668640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 855765297221779476) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 114355115524118) (lf 1409359877)) (node (lf 1351817) (lf 8634058105779951190060) (lf 1351817) (lf 1351817)) (node (lf 40136939708425) (lf 9150548947436481200212) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007335) (lf 1103490772705525816) (lf 15504007335) (lf 15504007335))) (node (node (lf 81605370723245044590002182) (lf 963870385144250422) (lf 882796792335859750) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1053941276368257076) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 1053968764158951526) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 792708304429301768) (lf 974931) (lf 974931))) (node (node (lf 2214780949) (lf 123154631475296) (lf 999907975236354118) (lf 2214780949)) (node (lf 1107989974287311026) (lf 1116992771602710582) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9003002017000365523092) (lf 1103472078591655956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040505) (lf 5682263784414951669772) (lf 1040505) (lf 1040505))) (node (node (lf 4362346525) (lf 8043681221830785957916) (lf 4362346525) (lf 4362346525)) (node (lf 106115691421873) (lf 8412724209487914467392) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701915) (lf 138003608223776) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 6789140490831622602772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 7010591495007622332442) (lf 13221798021)) (node (lf 1053937981860438154) (lf 8486322028001467220020) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027399365) (lf 1035944470984310868) (lf 14027399365) (lf 14027399365)) (node (lf 1892553) (lf 1130534361105285182) (lf 1892553) (lf 1892553))) (node (node (lf 1187857) (lf 119856096297018) (lf 828759094365454384) (lf 1187857)) (node (lf 12953460881) (lf 7379562420672666271798) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 134699301470216) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 891787497707929608) (lf 2056403) (lf 2056403))) (node (node (lf 3825475593) (lf 9060728944) (lf 3825475593) (lf 3825475593)) (node (lf 12416639157) (lf 109959619084346) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 137999849668630) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3285391) (lf 7231817308207136849932) (lf 3285391) (lf 3285391))) (node (node (lf 15235113123) (lf 9150548916650155622428) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 105561572900928) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 1130525563267301412) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3359035) (lf 7674737328758622568468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106507) (lf 819749699509993516) (lf 882809985133166624) (lf 106507)) (node (lf 103915460059277) (lf 864790092018352180) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314784459) (lf 1035945569556414550) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224435015574619766954) (lf 1130525565817438282) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14027202705) (lf 1116998269764829248) (lf 891813887195267128) (lf 14027202705)) (node (lf 1387139475112869924) (lf 918834387058524214) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1008921229322190992) (lf 1103490769484300296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800663) (lf 765686709349597192) (lf 8523800663) (lf 8523800663))) (node (node (lf 981870491076804746) (lf 8043591149838238384156) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559213) (lf 125352782102586) (lf 12953559213) (lf 12953559213)) (node (lf 8120901717) (lf 1130493676758532122) (lf 8120901717) (lf 8120901717)) (node (lf 3244303) (lf 6789194529629104635916) (lf 3244303) (lf 3244303))) (node (node (lf 12148056197) (lf 85770363600924) (lf 12148056197) (lf 12148056197)) (node (lf 117111478853765) (lf 9150566955237920948296) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778806339) (lf 1130500274902138922) (lf 6778806339) (lf 6778806339)) (node (lf 3260747) (lf 792723697592205334) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 891817184522125334) (lf 1204359)) (node (lf 1368229) (lf 9150449846254446313516) (lf 1368229) (lf 1368229)) (node (lf 127008023060679) (lf 981896877409255500) (lf 127008023060679) (lf 127008023060679)) (node (lf 125909316706469) (lf 1130512369932877872) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479093893) (lf 98965107114036) (lf 8781478931584518651940) (lf 112710479093893)) (node (lf 4228243495) (lf 981883682330198068) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301381) (lf 1035951068054077536) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407411994799) (lf 666607513789169672) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136348821) (lf 1035945571099918422) (lf 1071961172301512766) (lf 117110136348821)) (node (lf 65424767508503) (lf 1026920778115612726) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972369477) (lf 1130504670935449612) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056381) (lf 882780299661443080) (lf 2056381) (lf 2056381))) (node (node (lf 2214846491) (lf 85770363158556) (lf 2214846491) (lf 2214846491)) (node (lf 105565935485086) (lf 954868681635692608) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305051) (lf 134702522892320) (lf 15101305051) (lf 15101305051)) (node (lf 3293473) (lf 6051225691885624573972) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 738675003700281370) (lf 4630618117)) (node (lf 1515657) (lf 1026915281496997932) (lf 1515657) (lf 1515657)) (node (lf 48933703852101) (lf 981901275455766612) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 1130517868027969592) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433745) (lf 1026920779927552054) (lf 6789194546121779052586) (lf 1433745)) (node (lf 62126769446957) (lf 1116991672091082804) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 1117019159881777254) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 891787497707847688) (lf 679987) (lf 679987))) (node (node (lf 2214780937) (lf 125353654730852) (lf 1071971067906162768) (lf 2214780937)) (node (lf 1515577) (lf 963875879145439290) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 1130496974890811412) (lf 52232775721031) (lf 52232775721031)) (node (lf 991345) (lf 7010429357724455305228) (lf 991345) (lf 991345))) (node (node (lf 6510092321) (lf 900805695837372444) (lf 6510092321) (lf 6510092321)) (node (lf 106115624304824) (lf 9150593972437638709312) (lf 106115624304824) (lf 106115624304824)) (node (lf 123710025195735) (lf 1130500274499485732) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211569) (lf 765693306419363860) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 774704906874748956) (lf 855768597501820954) (lf 188423)) (node (lf 26941055131685) (lf 819754096684089396) (lf 26941055131685) (lf 26941055131685)) (node (lf 936859236700815496) (lf 1117009263874408532) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136354878750920) (lf 1103512763743715396) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 5435957261) (lf 9060614202) (lf 1071953475720118320) (lf 5435957261)) (node (lf 3959857203) (lf 8265006136212335362102) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192777) (lf 1103473177297993736) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 6272631650169745866760) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 136347898544139) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1008922871206674490) (lf 12953526453) (lf 12953526453)) (node (lf 5973401685) (lf 138001057775638) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 828739301008474124) (lf 3178761) (lf 3178761))) (node (node (lf 55528894275589) (lf 981870489130188828) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 7896161336625625464904) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 1130500274633703462) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 999880487445659668) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155211) (lf 954857688331354156) (lf 104459510726688) (lf 1155211)) (node (lf 103915460010125) (lf 8265042163909842763828) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043708269824413548682) (lf 1117010363386036310) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726061) (lf 1130534362313244752) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 105562445430848) (lf 8191291218610912624696) (lf 1812127763)) (node (lf 1387139475112755220) (lf 8486457137089800208438) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5839167571) (lf 1103496267042521096) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7453277314084833198088) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 9150395794262824747036) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 128650377510970) (lf 12684992669) (lf 12684992669)) (node (lf 8120901705) (lf 1130504671874973722) (lf 8120901705) (lf 8120901705)) (node (lf 3227927) (lf 7305739392490930634764) (lf 3227927) (lf 3227927))) (node (node (lf 125905692565637) (lf 9150395803058917769260) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 1008916276150272072) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 1130511270018580522) (lf 15772459235) (lf 15772459235)) (node (lf 3342673) (lf 91265370996758) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 93464394285078) (lf 286725)) (node (lf 10847144907794593103878) (lf 819749697698054188) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 1035937872975020104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 134701583630378) (lf 15504007331) (lf 15504007331))) (node (node (lf 24740152582149) (lf 1008900883859898412) (lf 111056580591648) (lf 24740152582149)) (node (lf 8707709976289488486540) (lf 9150503893848021368884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 9150593986731289870426) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 5460866824533992112136) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 109960223506504) (lf 7305793463174249873470) (lf 14161240211)) (node (lf 101716973625493) (lf 8412679167994082541622) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 1130525561388253192) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 7674674271766769500168) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305586188) (lf 819740901605031964) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956087) (lf 136347898544186) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224275482) (lf 1130517866014703642) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 855760900920426508) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3539301) (lf 1071961172301299734) (lf 1597579)) (node (lf 1515687) (lf 7896161321232462676012) (lf 1515687) (lf 1515687)) (node (lf 8486430125394151096454) (lf 1117004865827897420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 138000521166896) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046280383705464964) (lf 100064886734902) (lf 7305739406784581795878) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1026919678603984948) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132620) (lf 1035953266137808996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407076245678) (lf 7674512142180183867400) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 954862087049461892) (lf 1008926172627337306) (lf 936856480538820676) (lf 954862087049461892)) (node (lf 105015777091763) (lf 9150620988537844842550) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531272257522401300) (lf 1130514566540247052) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1941693) (lf 909801897425715208) (lf 1941693) (lf 1941693))) (node (node (lf 6375596059) (lf 8412580074508629049372) (lf 6375596059) (lf 6375596059)) (node (lf 35738356228129) (lf 8265123235300205346880) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101305037) (lf 138001863180320) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 693635712381304852) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 6272640667264605274138) (lf 11074084997)) (node (lf 58827831861283) (lf 94566456623148) (lf 58827831861283) (lf 58827831861283)) (node (lf 12101460469257547055112) (lf 1008922873220038740) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 135805189808295) (lf 1130534360702631992) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 1116992772475125814) (lf 7453340383171314171946) (lf 1302663)) (node (lf 11216124835161333661712) (lf 1008906378532044854) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040730831) (lf 1103458883646619656) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 6493947543058389352456) (lf 2007251) (lf 2007251))) (node (node (lf 5973155863) (lf 1117021359777448042) (lf 5973155863) (lf 5973155863)) (node (lf 66524816023607) (lf 1053947873035026490) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215052822) (lf 134700107235348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 794689) (lf 792710503452557324) (lf 794689) (lf 794689))) (node (node (lf 2886000675) (lf 8486457122796149047324) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 1035933474928508992) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 1130511269615927332) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391797) (lf 7305739396888977145876) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 864776894657298439) (lf 91265370996768) (lf 1630343)) (node (lf 1351104630041640972) (lf 7527136372163099492404) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979607107) (lf 8634085150467459645526) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630361895557480490) (lf 134703462678598) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5436088337) (lf 963875882433953856) (lf 8191210153817619808312) (lf 5436088337)) (node (lf 12148170899) (lf 9150449851752004452406) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573321) (lf 1130500272620437512) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007221) (lf 6272640657369000624136) (lf 2007221) (lf 2007221))) (node (node (lf 85232590957989897477251082) (lf 7379472334386467536924) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 117655261069370) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401673) (lf 134704133701654) (lf 5973401673) (lf 5973401673)) (node (lf 3178765) (lf 738667310608580620) (lf 3178765) (lf 3178765))) (node (node (lf 15369281699) (lf 1026906485403975708) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 8043744296414825070664) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101313244) (lf 1130514568285077542) (lf 15101313244) (lf 15101313244)) (node (lf 3162439) (lf 101158828113942) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 96762929217558) (lf 548899)) (node (lf 12282290339) (lf 963864884029112364) (lf 12282290339) (lf 12282290339)) (node (lf 56630151028807) (lf 1117002666804641864) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 94567060602924) (lf 6789167521225479897124) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 8412670159695316156468) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104460) (lf 1117012562409291866) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574823) (lf 6272523563778688778248) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5704687637) (lf 963886877550231636) (lf 7674737351848366751806) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 963870384271835190) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916739) (lf 1130488178260787212) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264353848) (lf 7231979435594699227144) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 846763051944411276) (lf 900805692213379100) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96111964126363120197550110) (lf 9150485886046581620800) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 134701180551200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 81366008119316) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 108857557303318) (lf 7158066364012550996100)) (node (lf 1450149) (lf 8265105209906579554348) (lf 1450149) (lf 1450149)) (node (lf 1646665) (lf 8486466160781729382484) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219142) (lf 1103486374658949176) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647175) (lf 900819990092513334) (lf 855775194571587622) (lf 647175)) (node (lf 16040452267) (lf 1035926877858742324) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 1117018059967430756) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 738665108095549448) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5838921751) (lf 1117015861950873696) (lf 936857580050448454) (lf 5838921751)) (node (lf 135802505322663) (lf 1053942376819408950) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 1130534357749841932) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523735103) (lf 999873890375893000) (lf 8523735103) (lf 8523735103))) (node (node (lf 14966579355) (lf 864776898818342940) (lf 14966579355) (lf 14966579355)) (node (lf 35737953509409) (lf 981890279399964736) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832738461) (lf 138002668584992) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 855765297221861396) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 7010528444612839030810) (lf 13221601413)) (node (lf 129204227498147) (lf 7822239241346715402292) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490512069) (lf 8634112170965712289876) (lf 13490512069) (lf 13490512069)) (node (lf 1892581) (lf 134702925807678) (lf 1892581) (lf 1892581))) (node (node (lf 1695903) (lf 105562176487482) (lf 8781541985277836836906) (lf 1695903)) (node (lf 12953460909) (lf 100063074795574) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 134699301388296) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 828737101985218568) (lf 2023635) (lf 2023635))) (node (node (lf 3825377289) (lf 136347495825419) (lf 3825377289) (lf 3825377289)) (node (lf 8120639541) (lf 1008916274136809530) (lf 8120639541) (lf 8120639541)) (node (lf 135254830145746) (lf 16844587030) (lf 135254830145746) (lf 135254830145746)) (node (lf 3227907) (lf 6272586616372495335436) (lf 3227907) (lf 3227907))) (node (node (lf 11476983971) (lf 8486466129995403804700) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 9150639008433912496192) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973726) (lf 1103496268921569316) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522869) (lf 855765298966937620) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490004101) (lf 1116978478823964700) (lf 855785088431357984) (lf 13490004101)) (node (lf 103915460059301) (lf 8412580087702768582708) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206509478091) (lf 1026938370301657174) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234498250) (lf 1130517869235929162) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14026940557) (lf 1053947873035026443) (lf 882806687940509752) (lf 14026940557)) (node (lf 1482805) (lf 900819989488533558) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 1130507969201946632) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147479) (lf 6494019600652427411464) (lf 8121147479) (lf 8121147479))) (node (node (lf 711654513434574986) (lf 774704905331245084) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814563866) (lf 123152819290170) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510288981) (lf 138003608223766) (lf 6510288981) (lf 6510288981)) (node (lf 3293453) (lf 7010528436916257636364) (lf 3293453) (lf 3293453))) (node (node (lf 12148121765) (lf 9150638988642703196188) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182403) (lf 963880279876485192) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 1130525563401519142) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 122052099178518) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 101160975794198) (lf 1204357)) (node (lf 11879637157) (lf 8043645201829859950636) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821735768159698950) (lf 9150539935839179931724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848296484) (lf 1103489672657010736) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 112710479126669) (lf 94567329153068) (lf 792723700276658212) (lf 112710479126669)) (node (lf 3154468903) (lf 954862085505450036) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 9150612004428334268512) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438291535) (lf 630578720528236552) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117110136283283) (lf 981902375571374166) (lf 909831584239665214) (lf 117110136283283)) (node (lf 34638441930791) (lf 1008906379606097974) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 2056411) (lf 8781505937789120135176) (lf 2056411) (lf 2056411))) (node (node (lf 8117414155484147122316) (lf 981870486714007580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864796144030826654) (lf 9150503900445091135552) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029609626) (lf 138000118136864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 891794094777614356) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 999913472794427414) (lf 2483101701)) (node (lf 12416589961) (lf 981879285223211052) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852103) (lf 963886876946251860) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 1103492971728814136) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187979) (lf 981884783653765174) (lf 891803991590617126) (lf 1187979)) (node (lf 8781505959783715651750) (lf 1053941277307781172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375989323) (lf 9150639029324633423974) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 828737101985136648) (lf 974899) (lf 974899))) (node (node (lf 1543675913) (lf 125353386180708) (lf 1071965570348023878) (lf 1543675913)) (node (lf 1107986675685277862) (lf 900825483422728250) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1098999269653250196) (lf 1130493676355878932) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1040497) (lf 666609712812425228) (lf 1040497) (lf 1040497))) (node (node (lf 6509830173) (lf 8633977032190565351452) (lf 6509830173) (lf 6509830173)) (node (lf 106115691389105) (lf 8486511185782886891584) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701911) (lf 138004682096672) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457325) (lf 738671708655091732) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 828746999737548826) (lf 7231862348606289805445)) (node (lf 1053936882281627786) (lf 8633895980591412068404) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455598217) (lf 1053958868554301524) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040037) (lf 1103490773510832196) (lf 2040037) (lf 2040037))) (node (node (lf 1140957193) (lf 123154631229498) (lf 7305766433879904206896) (lf 1140957193)) (node (lf 864788446912544912) (lf 7527136373262611120182) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750395977) (lf 137997836353544) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 936823494652723208) (lf 2056371) (lf 2056371))) (node (node (lf 5972959241) (lf 8456634379) (lf 5972959241) (lf 5972959241)) (node (lf 12953526455) (lf 981896874993221690) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 138000118136854) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 693631314334793740) (lf 3293443) (lf 3293443))) (node (node (lf 8338730055520019054755) (lf 963856090620674076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1116998269160849472) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 1103512761596231716) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 891794095985967124) (lf 3391803) (lf 3391803)))) (node (node (node (lf 221195) (lf 94567060160556) (lf 891817184522125344) (lf 221195)) (node (lf 97318390243469) (lf 9150449850652492824628) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416439491) (lf 1035945570495938646) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224444022773874507946) (lf 1130534361910591562) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1204243) (lf 1116998270033264704) (lf 8191246182614638837816) (lf 1204243)) (node (lf 1387139475112869908) (lf 9150503894947532996662) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1008921229322158224) (lf 1130512367248523272) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 8781415865796572561416) (lf 8523800631) (lf 8523800631))) (node (node (lf 981871590588432522) (lf 8412526031313100505116) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559197) (lf 1053968763756265530) (lf 12953559197) (lf 12953559197)) (node (lf 66526963769417) (lf 1130494776270176282) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 7010555458514021908492) (lf 3260687) (lf 3260687))) (node (node (lf 15369412773) (lf 1116978477951549468) (lf 15369412773) (lf 15369412773)) (node (lf 125908377247941) (lf 981894678385999944) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 1103483075184492586) (lf 7181492323) (lf 7181492323)) (node (lf 3391821) (lf 90165859352598) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 909831583300042774) (lf 1335431)) (node (lf 12416589991) (lf 864785694911365164) (lf 12416589991) (lf 12416589991)) (node (lf 118211393151171) (lf 9150593979034708475980) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676933) (lf 1130514568956166192) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 98965375549492) (lf 7231979450987862016036) (lf 112711552835717)) (node (lf 7449468967) (lf 981883683269722164) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323589) (lf 9150639026026098540640) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877774) (lf 6789068426640514777096) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117110136283269) (lf 1053959969877868630) (lf 7674737355146901635140) (lf 117110136283269)) (node (lf 34638307581975) (lf 9150611981338590085174) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522516036) (lf 1130507969470382092) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007277) (lf 8191237149027105013768) (lf 2007277) (lf 2007277))) (node (node (lf 2214846487) (lf 7379562406379015110684) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 9150539929242110165056) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853205) (lf 138001057775648) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 6272586620770541846548) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 765696601867157530) (lf 2483200005)) (node (lf 828759099600830600) (lf 8634112148975479734316) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 8486511196778003169364) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 134702523154488) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 792726998811541546) (lf 1695889)) (node (lf 11215908654132681342992) (lf 864791188308705334) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 1117021358502314090) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 909801896485765128) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3825475607) (lf 126452897808486) (lf 8781650092559614853200) (lf 3825475607)) (node (lf 35737953558581) (lf 981890277923356730) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232775720983) (lf 1103478675661520916) (lf 52232775720983) (lf 52232775720983)) (node (lf 991329) (lf 666609716570521612) (lf 991329) (lf 991329))) (node (node (lf 87046201075363972919820304) (lf 7822338307344378200092) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115624304816) (lf 1008911878103760960) (lf 106115624304816) (lf 106115624304816)) (node (lf 123710025195727) (lf 1103483074781839396) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 6789194534027151147028) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 774704907143184412) (lf 8191246166121964421146) (lf 319495)) (node (lf 26941055131661) (lf 954862082686664756) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 116556689178708) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1130534361507938372) (lf 1925227) (lf 1925227))) (node (node (lf 2214731785) (lf 9329049658) (lf 7305766438277950718008) (lf 2214731785)) (node (lf 3557187619) (lf 8412580088802280210486) (lf 3557187619) (lf 3557187619)) (node (lf 101553901350691461298487312) (lf 1130494775062216712) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9224480056518695862450) (lf 6493992579054663139336) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50029859676187) (lf 136348771008632) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184565) (lf 1053958868151468090) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287348809) (lf 138001460477974) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 855760899175350284) (lf 3227913) (lf 3227913))) (node (node (lf 10773132750418740527108) (lf 1008892085954936860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 8265096218100487585864) (lf 1613893) (lf 1613893)) (node (lf 6510338081) (lf 1130507971215212582) (lf 6510338081) (lf 6510338081)) (node (lf 3211583) (lf 1071938082557329428) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1269899) (lf 963864887317676076) (lf 1071961172301299744) (lf 1269899)) (node (lf 130303739076749) (lf 900818889037381684) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 117656200806486) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 134705073340504) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 954873081225707592) (lf 8781587028970692018232) (lf 10403094675)) (node (lf 103915996995749) (lf 954863184077553718) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107603027) (lf 1130517864806744072) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 792708307113869320) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 810733703289798684) (lf 15944730714125) (lf 15944730714125)) (node (lf 864795044384964764) (lf 1117021358502264890) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1794139) (lf 1130507970409906202) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7674674273965792755724) (lf 3277079) (lf 3277079))) (node (node (lf 125906229436549) (lf 819749694074175532) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167502018) (lf 1026930673720262728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 1130512369530224682) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 1071947978161569814) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 828759092217905174) (lf 548869)) (node (lf 10847144912193109417990) (lf 9150404810258172526636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670172896167501956) (lf 1035937873914544200) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442819) (lf 138000118513706) (lf 15772442819) (lf 15772442819))) (node (node (lf 42333143965709) (lf 1035922481624170540) (lf 114355115524128) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 918833288486420532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 1008926171754922074) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 630578716099051528) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1220629) (lf 981896878281670732) (lf 7674728344649111994430) (lf 1220629)) (node (lf 103915996881045) (lf 8486466144289054965814) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586579) (lf 1103512759717183496) (lf 6107586579) (lf 6107586579)) (node (lf 16577650871) (lf 828737104132898824) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 9150404801462079504412) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148527) (lf 8043681241621995257920) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224209946) (lf 137999044771866) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 882782498684698636) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3359079) (lf 891820483057057814) (lf 1335443)) (node (lf 1368201) (lf 9150539918246993887276) (lf 1368201) (lf 1368201)) (node (lf 8486466154191170060422) (lf 112158642667596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1130525564072607792) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 864791193073483830) (lf 828753596807315494) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 9150611980239078457396) (lf 16040468655) (lf 16040468655)) (node (lf 8707854107422429315212) (lf 9150621013826612281444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1076488969238724782) (lf 666607517547266056) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7822230220957683957892) (lf 1053962168901124186) (lf 8191291225207982391364) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 1035927978309894198) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330785941) (lf 1103496267310956556) (lf 121510330785941) (lf 121510330785941)) (node (lf 1810621) (lf 936823495189987336) (lf 1810621) (lf 1810621))) (node (node (lf 4228112407) (lf 8633941003393546321948) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 8412697187890150195264) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304989) (lf 138001997414432) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 8781343814799604269076) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 8191102050933888303130) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 1116987274044571692) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101460473106039095304) (lf 1026937270790029396) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9076870067985174806694) (lf 1130512370872401982) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 100064618856502) (lf 855777393594843178) (lf 1433735)) (node (lf 11879702701) (lf 1026920777309962294) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 1130480481410842632) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 693629115311538184) (lf 2007219) (lf 2007219))) (node (node (lf 2214764553) (lf 128652189614186) (lf 2214764553) (lf 2214764553)) (node (lf 8120639543) (lf 105560632983610) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 1130534358286712852) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 828739301008392204) (lf 3187075) (lf 3187075))) (node (node (lf 11476967587) (lf 954848890426392604) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 9150620994035402981440) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099679) (lf 1103490771363348516) (lf 122610245099679) (lf 122610245099679)) (node (lf 3424565) (lf 7674674278363839266836) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 93464394285088) (lf 1122313)) (node (lf 1351106279510409228) (lf 7822284277342989189172) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99739700883462732043010058) (lf 1008923971792142422) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307900137643) (lf 138001997561926) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5436219409) (lf 1035933476472012864) (lf 8781505964177399201848) (lf 5436219409)) (node (lf 12282388643) (lf 864791192469504054) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 1103483072902791176) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 6494001586253917896712) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 7822194192156302082076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 117656200593466) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901719) (lf 138002668584982) (lf 8120901719) (lf 8120901719)) (node (lf 3195149) (lf 8781388846397831544844) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499043) (lf 1035913683719208988) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853827) (lf 8265105225299742343240) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709958095056) (lf 1103496269055787046) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227975) (lf 104457765650454) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 855785088431357974) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 981879282807029804) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 109959619412040) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848542276) (lf 1103483075587145776) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 81000833945388945089052676) (lf 1116987274916986924) (lf 765702102512386084) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 8486457135990288580660) (lf 3288719399) (lf 3288719399)) (node (lf 1495237412451287052) (lf 119855224062042) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574799) (lf 6493884492663606050824) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801187861) (lf 1008922873824018516) (lf 891817185730150462) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 8634058111277509328950) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 137998104789004) (lf 14295916691) (lf 14295916691)) (node (lf 16712130745) (lf 7305766411889671651336) (lf 16712130745) (lf 16712130745))) (node (node (lf 990878240020267148) (lf 918820090991296540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96114251527134608588390430) (lf 900825487046672448) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245001371) (lf 137999715434528) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 765693303332192276) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3391851) (lf 999907975236206614) (lf 1089541)) (node (lf 12416491657) (lf 8634040091381441675308) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453701) (lf 8634040113371674230868) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238163494748198) (lf 1130507972423172152) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385055) (lf 918834388870463542) (lf 8191210143922015158310) (lf 385055)) (node (lf 12819226791) (lf 9150620987438333214772) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 125352782200932) (lf 5436465223) (lf 5436465223)) (node (lf 7583965233) (lf 747672307484508168) (lf 7583965233) (lf 7583965233))) (node (node (lf 47832447049751) (lf 1117015862219309152) (lf 8191291226307494019142) (lf 47832447049751)) (node (lf 855785096552530086) (lf 1116992771199991862) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1098999269653364884) (lf 134700106776596) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523604031) (lf 1071931485487562760) (lf 8523604031) (lf 8523604031))) (node (node (lf 14966841503) (lf 7527172387765978988572) (lf 14966841503) (lf 14966841503)) (node (lf 4362477601) (lf 9150566950839874437184) (lf 4362477601) (lf 4362477601)) (node (lf 1826911) (lf 16442392608) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 891794094777696276) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 8191120065332397817882) (lf 11074183301)) (node (lf 783720904639398026) (lf 8264961099116549947444) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399367) (lf 1035944470044786772) (lf 14027399367) (lf 14027399367)) (node (lf 16711999689) (lf 138001460691006) (lf 16711999689) (lf 16711999689))) (node (node (lf 1695919) (lf 116557561364538) (lf 7010591507102250238000) (lf 1695919)) (node (lf 11879686289) (lf 1116992771199549494) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 137997836271624) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 855758700152094728) (lf 2023603) (lf 2023603))) (node (node (lf 5972860937) (lf 136348770959472) (lf 5972860937) (lf 5972860937)) (node (lf 8120705081) (lf 109958679560250) (lf 8120705081) (lf 8120705081)) (node (lf 135254360342726) (lf 137999715434518) (lf 135254360342726) (lf 135254360342726)) (node (lf 3252619) (lf 6789095450437302304780) (lf 3252619) (lf 3252619))) (node (node (lf 15235080355) (lf 8634040082585348653084) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 1053947874377547840) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 1130517866685792292) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 7305793440084505690132) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900799099506311300) (lf 85771236130844) (lf 891813885987192864) (lf 900799099506311300)) (node (lf 95119232770189) (lf 8486367063997741006900) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 9150611998930776129622) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224444023324234498218) (lf 134703731114058) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 11879456905) (lf 105562176880704) (lf 8781532985775163473976) (lf 11879456905)) (node (lf 29140480991253) (lf 7896125297933001785398) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322191048) (lf 1103489669972656136) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147447) (lf 6789167505832317108232) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043492070650799079562) (lf 7084360458003596869660) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 1117015860944044090) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865737) (lf 138004682096662) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 7453250294686092181516) (lf 3162383) (lf 3162383))) (node (node (lf 11611185285) (lf 1053928083168247836) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 8265123239698251857992) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 1103512761730449446) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 130849265942550) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 999900278654697494) (lf 1335429)) (node (lf 12416508069) (lf 8633941012189639344172) (lf 12416508069) (lf 12416508069)) (node (lf 118210990497987) (lf 8043744298613848326220) (lf 118210990497987) (lf 118210990497987)) (node (lf 15369789637) (lf 1130511270421233712) (lf 15369789637) (lf 15369789637))) (node (node (lf 112711552868493) (lf 98965375107124) (lf 7674674287159932289060) (lf 112711552868493)) (node (lf 4228243499) (lf 963869283820683316) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871749) (lf 1026943868799320160) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291503) (lf 666607513118081032) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626117) (lf 1008923973335646294) (lf 936853182003937342) (lf 99516339626117)) (node (lf 34638441930775) (lf 9150593966940080570422) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 1130496974353940492) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 7305793433487435923464) (lf 2056429) (lf 2056429))) (node (node (lf 990895282651824268) (lf 1008892084880883740) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 105565935550638) (lf 8043735284817523802176) (lf 105565935550638) (lf 105565935550638)) (node (lf 9224362949183415074970) (lf 134701985955872) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 909808493555531796) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 122052099637270) (lf 4630585349)) (node (lf 1515697) (lf 9150593961442522431532) (lf 1515697) (lf 1515697)) (node (lf 44535120453641) (lf 8265123246295321624660) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1130514569493037112) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187975) (lf 1008906381149601846) (lf 936839987864404006) (lf 1187975)) (node (lf 1450033) (lf 1116991671688364084) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 1117019159479058534) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 855758700152012808) (lf 811091) (lf 811091))) (node (node (lf 3825393685) (lf 125353654616164) (lf 8781587038866296668234) (lf 3825393685)) (node (lf 1107989974287311014) (lf 918839882200645690) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761367) (lf 1103473178103300116) (lf 1761367) (lf 1761367)) (node (lf 1040481) (lf 6272559594774731063308) (lf 1040481) (lf 1040481))) (node (node (lf 53330676293661) (lf 900805694897848348) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 8634085138372831739968) (lf 106115557171377) (lf 106115557171377)) (node (lf 52232909938767) (lf 1103473179177041956) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522861) (lf 6789149498030877360148) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 94567060045835) (lf 8191183115727181119514) (lf 1105927)) (node (lf 1053937981793255562) (lf 819754095744565300) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13490495625) (lf 9150639019429028773972) (lf 13490495625) (lf 13490495625)) (node (lf 1876169) (lf 1103496271069052996) (lf 1876169) (lf 1876169))) (node (node (lf 2214731789) (lf 126453166161978) (lf 855780692129726512) (lf 2214731789)) (node (lf 1466419) (lf 7822284278442500816950) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 1103472077786349576) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 74772696530952) (lf 1859795) (lf 1859795))) (node (node (lf 5973155873) (lf 9329164400) (lf 5973155873) (lf 5973155873)) (node (lf 136902151184567) (lf 1117004865827602490) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603593) (lf 138000520839190) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 8191048000041778364428) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 8265123215508996046876) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 918844282663174216) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 1130534359360454692) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 909808494495481876) (lf 3440955) (lf 3440955)))) (node (node (node (lf 352267) (lf 864785690750451719) (lf 909831583300042784) (lf 352267)) (node (lf 130304007577765) (lf 864790092957876276) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314800843) (lf 9150639020528540401750) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 134704133767248) (lf 15906726117) (lf 15906726117))) (node (node (lf 1543675923) (lf 105562176995392) (lf 8781541992974418231352) (lf 1543675923)) (node (lf 11363446580124630417428) (lf 918834387998048310) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1008921229187940496) (lf 1103492968507588616) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798679) (lf 7010555456314998652936) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 8486313007608072929308) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 126451354222650) (lf 12685058221) (lf 12685058221)) (node (lf 6510288969) (lf 1130496975293464602) (lf 6510288969) (lf 6510288969)) (node (lf 3293455) (lf 792710506137124876) (lf 3293455) (lf 3293455))) (node (node (lf 15369281669) (lf 7822230229749414133804) (lf 15369281669) (lf 15369281669)) (node (lf 117111747289221) (lf 1008916275210747976) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181459523) (lf 1130504672948715562) (lf 7181459523) (lf 7181459523)) (node (lf 3457357) (lf 828753594659684374) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 936853181466918934) (lf 1597575)) (node (lf 11879637129) (lf 7822320301741961707564) (lf 11879637129) (lf 11879637129)) (node (lf 127008023044291) (lf 1026932872743518284) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676901) (lf 1103496269726875696) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 1116991672963498036) (lf 855774095059959844) (lf 112711552966797)) (node (lf 7449600047) (lf 1008905280094470196) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 1117015860944175200) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 7010429355525432049672) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 810733704834072708) (lf 117656804786262) (lf 891820484265033796) (lf 810733704834072708)) (node (lf 93696104730989123407855654) (lf 1026920779055136822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522515988) (lf 1103489670241091596) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007261) (lf 7674737322161552801800) (lf 2007261) (lf 2007261))) (node (node (lf 4228128799) (lf 7822284264148849655836) (lf 4228128799) (lf 4228128799)) (node (lf 105015575691422) (lf 954868682575216704) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853197) (lf 134702925594656) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 6493947549655459119124) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 792718200034033690) (lf 4630814725)) (node (lf 1400875) (lf 1053936878321745964) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 8634085149367948017748) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 1103503966845255736) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 1053942377691824182) (lf 7010591503803715354666) (lf 1302667)) (node (lf 11216124826914795126800) (lf 900819985864540214) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448523) (lf 128651317084266) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 74772696449032) (lf 2023669) (lf 2023669))) (node (node (lf 5972959255) (lf 126452897923174) (lf 5972959255) (lf 5972959255)) (node (lf 3825655861) (lf 1008911876090232890) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1130500273425743892) (lf 48934106488855) (lf 48934106488855)) (node (lf 991297) (lf 693631310174011404) (lf 991297) (lf 991297))) (node (node (lf 1335331) (lf 9150503880653881835548) (lf 1335331) (lf 1335331)) (node (lf 106115624272048) (lf 1026926275673751616) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025195679) (lf 1130504672546062372) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260721) (lf 792714904183635988) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 810733703893778460) (lf 999883785980543002) (lf 581639)) (node (lf 24741897609229) (lf 1053941275965210676) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829174317131) (lf 1117009264277127252) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076604459) (lf 1130514570432561222) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 136348770959418) (lf 7453340390867895566392) (lf 3288473609)) (node (lf 3959873587) (lf 8486367065097252634678) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 1103475376321282056) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040053) (lf 7305649318299359805448) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 6641602571436743295004) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 1117009263874179130) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769431) (lf 138001863180310) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 76971719786508) (lf 3260681) (lf 3260681))) (node (node (lf 10773348923200854310916) (lf 9150593952646429409308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 954873079682203720) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 1103489671985922086) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 765696601867108374) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1400971) (lf 963864887586111532) (lf 891820483057057824) (lf 1400971)) (node (lf 6936768500368374268044) (lf 9150485879449511854132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634058124478226456714) (lf 1117010363788755030) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906676909) (lf 134706147213400) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 963880280480464968) (lf 999900278654959672) (lf 12013707411)) (node (lf 103915996995733) (lf 9150539923744552026166) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107619411) (lf 134699301928968) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7010591485112017682440) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888187405) (lf 7379517370382741323804) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 128651317035066) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 1130511268944838682) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 828739303156154380) (lf 3293463) (lf 3293463))) (node (node (lf 8412526040113556504708) (lf 7084369473998944649260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 9150611991234194735176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 1130514568553513002) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 792726996127137814) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p28396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47628efc1dd238e36d4152839b076a39140a991d9845634228ebc8510f05474e69681dd238e36d406b91d3054a01cc12c87150e2609a412b8dd7004e00ac01c8a151b1605ec04687650e8e1e048eb839b019a06bc2418e831ade39d407d858102c5475e0ee82cd238f1c6c38b8713050a0a2403f82ab238d47160ee871b0e2e1c4c05a80b901760e6c16891c5050a472e14491c7838e095a8e2c1dd017202ec1cd82d11c560e848e180bd016a096438d87150e26025c07680e908fe39ec6da83c11a1239d48e9832700b201e46f8828f1cb946fe42787e4a37321443b8483d816620f43bb51a18166471c3c941dd83ba28d66da8e45027a35ba517c07d02e128b638d839714570e7c15283c091031b543648063066a47120eecdb503ba38ac6b78235027634220eec79d1c1a22040ee4a15835646d2448c13b1add220612d8dd71ade08bc684813b1b691fce101877d106a1e9a1b3c84f0eb5077638a81dd146a1fcc1b3873914291fce38a8883110247543ce8e0d0e261b4c36480b9035e06ac7418d6f1b1603ec3f98e75231222421b3c71b0daa1b241b3839f06aa0cd411083c0912339ac2a9854114550d9e1d0879d1c1a1c540ee8a0f0e2628cc12188831102475403b8a2e83bb47543ce8e0d00ee1c4c0ee8891112a284c5208243145a46841d08367145f02ec0678a2ea3430774516839b055e28741cb86d50d920cd41ac873f148d452642a8838945b1c5438986d30d9206bc0d58e831ade362c2c08e75231228b4735436783ba1b5436491b9076a39141b38a39873e15fe110833486cf46fc51c8713148217c4509879d1c1a06bc0d583931d0635bc6c58a090b0215fc1b3831b0cc245248d08830a3730e843ce8e0d14261c4c52082431122475403b8e2b237206bc7418db52392038c8e751b98e3645ce1cf8e8186aa0f02516c5530a8228c23cec7130ef301fc8eb47538e360f02178c49508fd07768e591d50e2a35bc0ee8e8305e20e6c06782ab0ba6383429b8a2d01ea03ec8dc42f19ade016c8e591d507420bc405d80c1019e0a2c15282ab1c56383403b875285e335bc8e5839f06aa0bc4722472b810245ca178c1451d0107766b7805b239647548df871b0e2a1b5436085b90e5601e42c08d8b00fa05d48ec8015004e03d407e8e0d1a8e28b41d091df073e0c4c1aa81311c8a0c2c3bc81ff0e8e375c3ce81c305e200f40ee51df80fa475405d80cf051628be1528e2b0ea71d4c6da4a2d80b60e5c1cd831305160abc0988df1141b1dfc0e2883d84061d663ab87a88e5716cc2dc85af239646fc51c87190e2a1c4c36986c91cea02048c491d90aa638345168a0d145e17c433088310eb220f43958d8b02ea00a424191dd897e179a395c57f06ce1cac8a451cb8e361c6438a87130da61b2405c80bf019a06bc0d58e831b1636d42dc85b30b02472c73a918908fe154c4b48a2d032612542f3482f90a620ba8edc7a901661d5c3bb51d98e26475e1558252a3ab36d48e9c19d1add47460e28202a39f0af405991cd8f72471e427876e9cbb1c5438980e7057a1ee43a3876f016612b425791c68ea71c5407182bd0f721efc3a387530ede1e6405991c91d06173c2ea81bd02ee472c0b88d8a92d708b41e047f39b1636d48e591c900ea1c6c38c87150e2616045198a0f048625ac0b1819303221e0c3c38049014a1d2c3a984850ee21fcc23380b3078e039472e849f1cf5472e0bb817902f6351c69680490141472638a8713097212d48e3ce6b231239d28e2c0c5018e0e7a8e1c0b901760e7a8e0c3271c8946fe32a91bda36246da8ddc735148d46e68da8d8aa36f291c39a8a42a36b1c548d9c07d02e946c6399873b148946be36986c9084a109c266854c873313342f143978732032c1cb51ad8e260acc35380cd073546ae37183ef0b5214b28d2d1a50fa5025604a84a8a353057c0c047c590a61f121abc7010dbe0d5c38851a7a2ee00b23e7c8550f9d469642a87c2a34713f428f4a3b825a0c82400c849100128e651d87351471202e42a880aa343212441e519f8ffa202642a8808a33b0bd48cdc78d0f8f21243e3519989fe16128cbc0270052182a8aac6d10d8645528cac3750e51464e155824e89ef16a433e83f5094513be27780bd09ed46462ab84fb0a39463e00a802907fd46360e3826d049d462e18080ff023d15461e98550a313020426383d30905461e372835b06e20c228c2c2bf23071e848c0c84f0f7145fe1b98728a2fb01942128703084545ee03284c722f3109431cc6310c721b728bbc1c903961b728bac065098e108a8b9c4c9090545c626880d0a2df1694252516d8d961b5c2a644dd895a13728b5c5a5095145a626184f4a2cf1c4c5bf5165854e1a922a8c081098e11ea2a5c5510d9a152a8b1c5e10e51458667c85811a09457e2a6854b0e0617320fec081079a07f22e6c4c100ca112c1e584248b93173406685c8a2bb0184078845500dd07f624884bf08f507ae0fe81eb0059456e34086d30d8a45662d6837b0e51455e36986c522ab0dd48a9c5ad0e5145460e6824e903b214c40e514f8b4a1ca28a6c2110669452e2308588a29317c435e514789ca13b4068416f820a05ba8a2d1451882156463351458abe15ac61851438a1a143c0165141839a0aa4109455d89fe160a221c55d09aa110a89fc4d709b63072221c40f0885) (q (ReplayFast.packedGroup 6 0x331a01dc1dd09761e843a387b90eca020405687150e2634845bb82f1097e07f4663847f19e201cc130803b238d2dde0ee80ad052633f435682bf16ee09643ce8ce09a431e843a38765006a001c21b8433027636b404087150e260bc425f81fd1a4211fc0398261238f12140484d5f80ba0a4c38a8d631a9e333c6b081c101be12ec3158205000e10dc2198d6703fa357a448c0cd073d1d2e056920f242e1d2a3a7cbcd0e662f3a3a5c1dd1122197c908920f241612dc03c80ad05261d3c0ce874b04b608c46c7474b838a017412487ab0f5a1d1c3a587b90f46478c15e474f80ba0a4c059876f0ee61d1c3a787b90f4a4744189839707421aac1614891a422483c448879d1b2a04ec11d8ce09123483c38d8717112208c41404891a38e01ec12c9211241e482c0ee84b700f202b438982ab04ae009c0df8a152426224490bc0e301be485611d8cd4a42706740d08d70a423483c90581dd096e01e405687132422355403f82ab04a6095c12c8027037e353450a80e31a92066c448521180f20a4c38d87170e2608fc32f81c5047608c46678d4f0502037c12d8dc50492290434687ad23e20afa907c00912c5483612d8d10a41700244b180091b2600246a9823b02763372904cde50c56397a3b3c8510ecd2df63998b7ca2931af48a4881a9b8b01dc02e81c51b8a0924903c7a3240b21443d64e3b9c761e92901c19b02f602cc04792018ede213c3b251ff81b2098415f51fd80f6010405047e58062001c03482050eb600343a387e508250bc625f82f08fd3038c06f8cd48eaf12dc25d8e5e800f1e843d487470eae1d6c3f48006a3db1dcc0594007800e01a2659c7a9102e1fa25bbc71319662ddc12082bea3d7017402f8de2a3cb06fc12b4dc5838a08126adc0e51b3110561e484149a37116403742f180f61c5438982f0815b002405689638e361b543648335064f0f041cb40ad84762202055c7150e2612dc25d8e1d2312386a004c71b055e00240cc91d8801307746e280ab238e1e74157871b015a0f041cd81af035647b438d8719032601dc68d825d12c6356c25e8009064e0eb411391ea864f089c8f240ada38e1e741578217064e088c1cb839f074206bc05688810012474e6878d0b0276331a440cd9919ca04ec6ab400980ee097406c8008815b1c5438980ad096e12f425d8881231239a26e2c0ab238e1e746e249639b6636248e9817b12c547ee6c091891b05346e68d8d0f027a342a160c2c1016528ce51984b119f947e632f8e36a3ef02348fac2bd23e71d9c8f8c8510f7547be04084bf01a147b67088d99027a355a594c713159a28141208b28a3d7050466a51e990861dea8f3c71317a62f2c3488bc4a3cb367409d8ce8a3bf038c1d691ce9ab735346ad8d6d01c60eb425e8008a3a736cc1d68e40a38b1dec71dc8430ee502ae10d80aa94670a4c14c8cfd01661ab4160c77705821f063ab87c0800f001c209400985261c5438982bd239e1ee4004805b00be1d1c6aa8d610f564624124865f1ac521de03a80771aed0a6607380df19f902ae157871b23be02ac6a78d8f027a04ec6df822319b102ae0558d991aae04ec1138ce481570774157807b04ea37140e181ab035e0664066871b0e2e0a0412d822501561c6c1e0839706260a62055c07b0e2a1c4c05580e301ce28cc6d682f11b510a6614c80770e2a1c4c43b8d711a9a36cc07d805b097a28cc0598da90ee646243a78da70ef615040984877853201dc71d87b90e8e1dbc3d58249238a0eb443b8a1d0d2602ca8e2cd5b1c82016c25e80b29c770a6403d87150e260af415f83ad0d5a356c71d805b14660bc471b4dc59aaa3654112813d1bed1e1e41a878694670a6403b87150e2612dc32f8a3304921eb43a587710166038c6b885811b6528d66e28cd908663722440c29900ee38746e58da91ce6096c07184bd239d09d638991c483bb1c6c38b871303ba474c03d827511020abc51a8281238b073412b4a359102471451a51d5889610028e2c3b5064e0e5a440d1d5110147068c182bc910309d46eb8df1038201748e9807b238a07748e08e2b054a09ac7068077052a47948f3839f07360c4c1da82030f4a210c440877301a212ac05951e783ba474c1358e0d052a01dc02e81af1d0635bc8e480b30ee61d3c3d291d106260c641cb83b51c8947960ee91c11c5636d406e8d0923ca0b341cb51e58daa1b2411a8334a38309d46eb8df10382474c03d81dd04b21c6c38b8713056e0a041558257004e28546c58075238222440718db4a3830aac38991d300f6095c00e91c50956472406881af1d052246147805d0166473c3b983a10e9e0e5c3d28313040509d68e981dd04b209bc13a8e0d1c5601dc1468891033206bc7418d6f1b6a472402d80e301661dcc3a787a5238237c48e791e3a3a20e841898396a38322440cc91d303ba09bc706807704ea38ac14681af1d0647246b7805b1b6a038c059876f0e8e1ee412c82bd1b6a474c0ee82751c560e841d691c1072d477e1cf839b064e0f021b3c3670f4128b61578334912336d48ef82af1be2224468491d303ba09bc70681c500ba09d471580e3051a09641178e45145a0eb418982bd2306080a8f0c84f0f41477e8e981dd04ea1c6c8ecc39f1d020e6a8e9c1dd0e361c5c8e9807f017e477c14351d383ba471c6da871b0e2e474c1438d6f0276) (ReplayFast.packedGroup 6 0xe0c5704215846e085218fc743197d085638d83bb0daa1b2419982150e261b045708bcf07160c7c6ae46c18daa1b2419982150e261b041c1838116591b0636a86c90666357418f822d0e2638bc38d86c10daa1b241848a5506961c44595431f9c5e0c641108ddc842b1c6c36086d50d921c4c8b38a11059a0b1c5a2831f046e0ccc56583851aba38bc18c833d1bba297c10a8308863f1c4c5bd9167072e0e6c06681ab0d461d4c0ee8bcd0d1a08445ba40ad8daa1b2438980ad22ce1d3c90d831f245a06ac3a3833504222dec5ba869f22e50c7e18f80ad0ea608845e6cd491af61b5436487131aea0cd418c8aca8ea735c411a87528e9f0c7c056874e96fb0e14565474fa2ce1c6c36086d50d921c4c11b83331596489c5a283851aba38bc19e831914be377410d8308863f02b48b386d50d921c4c3a78bcd063e2df47098d431b0e2d126a1c71b07792df618f871322ce350c5a2836116f9350e18f91670daa1b243898d431b0f0e1456582250671350e12c921d1aba37e412d825d1b82347411792231a8633b218fd1670e361b54364871307720ccc5a28acb070a384c18f8e2e979b35e4056874f0e261c6c5bd82bb077a2d12594c6270d391d3e12c879d063635dc3a792290fa335c43a9cbcd1a911d3e01d86d50d921d4c1cb91ad06690c6e90d871b03564762056c6d50d920c6c90d874f0fa248b40d59219066a0e6c11080ac95571cec65f4a71827a35223e8c74f0fa11f4e10d83348fa335246bd813d1ae11d3e18d921b04b21e743a381ab1ae235249158d7686db0b6c179431b8e9e0db470982370e9e0c6c6be8259243a2ca46fc436d86361d3c6be8259243a37e46c3836d0fa621543e1825b15560b6c179833b16510c7e1d68da086371d3c1b687d710921f4412c831305be29c49168d5d243a37e49178ddd246238bc18d831ea463085c10e8dc104b6384a917c313245a096490e8df91aba0c64717922f04b6384c11a9225a44a33b290ec07d0e264872917ce2f00fa09643898dc1045e08a46768e13245e347412e8df9038e0952917cd5d2446350e09a8d42863f0c7c189922d1aba04f46d0522da436487e0d5839e94e30b7c189874f06da1f5c42487d10fa621543e182591afa1e741cb8d771a9235c453886f5243e0c646bd922ba4522f3290fcd7d062635c46a483970e3635d418f833b078232ae10f8bcd82763342538c71b1956075c538833b06320f0410a8d7494e31c4c6bd82f306b62ad23a7c2590e262f343a7838b128e29c46bb8255039a35d418e8d4894e31c4c4a3825914e2487612a8253004e032c8da4a719aaa0c7418b8dd9044a37da3a7c37f0e361b54364871314e20e0c3a7922a94e30dfc6c3474f8e2629c41aa83590e9d29c6389921f16590db636a86c90e260db41bf8bcd06de0b7c16d8d87070629c49168217243a0ce4570522d8e361b54364871324570ccc9154a718daa1b243898a71243a461c1998a5494e31c6c36086d50e2629c45708353061148ae1dd8ae099571b543898d73230e096c55a8d7903b232ac11b86551af60d046604bcd86fe1c4c5e6838b07022f3c913871b046e0ef2913c71b0775488611483bc979b0dfc6c3838317992ca66c382590daa1b245944bcd9b0e096436a86c9179a2ca6199873516512f366c38713179a487e57083610e662caa5e6c71306aa0d643998bcc9b0f1b543648713165a0ccc1aa8359179e1cfc660436d8e361b0436a86c90e260dac1b682df05b62aac5968ab506a60c2c1848d87238e0cca6c3c6d50d9235f46c38cd1243e0cd48d682150011361e36a86c904320cd2555d221244e2aac6c35229846a08bc6bc825b1ae5361e6a48d71027e361a913cd7d19da35749138d1d2446350c0998da0a44f097c12e8dc10456384a910d221244b368409d8d5ca44701f438a80fd030e05ca910caab1a9204ec6b8521f8e2648746bd81531ae148761aa835b14a92aae90d81ab24322aac1cd521b85660a9401d4aab8356471c38d86c10daa1b2438980ad05960ed41cf830b066a0844559869f155645ce34681dc815b06ac38d80ad056645ca90cc1ab0e360adc01d82b323b1485e16f838b06d5482e26286a2a38b35dc32f8d82a2c345846684327a38a0adc38d8327238a482c36a86c90669484e26792118c6a1a9a907c7130d45483626280d0a4170adc01d871b078246b61cb82112359478e07491fca38f03f450a4d359a6a04cc6a751c59bc60acc38987471ccf03343514de3856e00ea3f2c2db0fc9373e9098d49033635326e4c0b323721eb2688cd11241a345a6afc7150e2637fc8c48dfc9a43210c3d24d1184c209746dc475d90861d725bbc7150e2612dc25d8de52312378a4b1c05b01664714098403ba416002401d8962946b039c059403b846200ea3f2c2f3234a0daa3a5c8550fa51d1e1cd8355073d00ee3a587150e2608ec01d91890533358c67c813b1b5100ee11d874b03ba02b414980090da21b24323803b1b96372466c8299097618ac3a38dcf0d5a10dc65c8c050cb21ccc65b474799b2372402e871505e207f46888a350fc900ee0ee80ad0e9601741498009038200ec67c92090eae397c06f8205000e10e4738403b83ba02b43a58d5f007618ac3a3403b815a0a640e080090d921b44323805d03ba0a4c102803b0e8f33d40a18e668533037c06c829905e2))) (q (q (ReplayFast.packedGroup 6 0x197c6aa52959c1a18ac6ec49078e321c5438b807d00f6020468684a5120e360a949c29b1bb11a3e18e868ea52346fc3ad528f898a35da946c1a7035235b2945c3a7167948c619c91d9a3b248c2928c3a7246102ae0558e2aa42312ac9289211249d4a2612c82bca50f0d9418e8ac2a50b068c0d08d5ca50718b441d882899131cc43158c8896d71c541b2873116d54a0626884c51cf149fe2a785d2920f121c4834b638e2a2dac5b485b516c506960d181a51ca138ee71d80b2a4fb0a548e8524582f6491293dc71324b11fc642887f0a4f317ac2e7447f810211fa68ecd1d04d637e293bc3b5066949d638a8713090702042415273863a49c632f8aca96eb39b473d865f08121b44364871316ea37a2321c2b10c8549be1d38b44a3d31c4c8f45261834601d49304e6b899a1344735526d89a21a8a935c4c309a239ea91dc1bf247549a626185d2a3d30ac48f4524fa4d2397c6fe84ad249e398a934c4b3095e37fc9278e6ca4cf0a4414d8ddaa4cb1c5426885d30a6e068c03a92111bb249846aa52118e260ab4908526389a235de3898d76a4c303ec18e8962a4bf18ac91d525d863a35b25bac6470c562dd2135c2a104d50a7e14f838b0d1a081a1d4c29f01661dbc42783a89c8b08dc7224e5383ba394a92dc75d0f5d0ea63dc83a8a4b3189c34f4b29965248ea1d4c3a90585495e692828524ab0974505525385661a8a928c07f0e260ab412b802b0e2a132c241524f898a1c4c926c2ad0d450bc67048d171c0616041788dfe96ff0d943898b7ea49735b42c08d628e9b210c3a652498e2a1c4c7238e51231216047244d5f9abe1604704524781661dbc427875b00d1471605691c51b15491638a87310b02276a5bfc65f0e5a2dfa321c7130c85322e39c8c8a8d1f15044b1468b8e261a2c3478bce8eaf1d5c73584b31ce9490e3b780b294170e9c1b28a0aa48348ac1488df8a3f71c5438984b5097247ea91ac0cb017e1c4c0df81c5246947368e682c2a47f18d470d523da47a0a7414f8ddca47b37c414d8e52a477476c1025239819602fc38981bf038a095c6aa51b98e2a1c4c25b84bb237148de12c8252a46b095c6ca483b90a620ec35e476d811a1db43d4523380ce1ffa8ecc71523b20e041c28b6aa4631c5456c8bb107162cf2907c0cd0196483a1c6c365071948be3ae87bca4570a5c1468e12a453343c9118d308c87190c35352279bf20c5c6fb5219874e0b0a900ce49062e38da8f4c6370d4d479606580bf0e26474410191e51b29472625e91c89c7738ec10351d98e2a2c4c1c18ac2a37336a48c48da6a35b12d405951a19c260c746ab5181854a487a8b9d1e90f09459e51f8b449b8b003c05991b90e911ece40b87b29957071c6554d87838e0a12135c07b0e2609ac1294d77854e1a8a6b5d2010165350e6f983651c25340603f8a5499571c4c03f826904a91ffe3ff875298f31ccc6574bcd86ca091a5bec1ab054a0e6a596c077048d203640680b294ab1c4c52a47d590a61f52595c73318f129c63d9876d902e1db252fc735179d29560e682a904ad290640b8754947b46840de480d906a1dd23ffc7ff1a9a055466747ff828604fc66a47539ad636c409d8d008e9f0ed41cb457f90a62032193c77701650c6e42987fe84eb0b6c17a417185b60daa056c7150e2602b410a831b0ea60c9c2bf8e131aba016c6d0819d02e2032c06681ad1ca228f46fc825704ea00ac6ee8483051e392403c84b50e9d28f63898a3d0d46394a51ec4bd14bd05c62bf8d5d1b42067402d8e130ea61c6c38c87150e2605d40b88027005203f40cb8a3d1bf2290452a8e5314be12ac25b84831c91297e146807701c602cc8ef87711c5e21443d68225049207146ee4a559b42357438c86c90e261b4c90784c509a2133c7258e510bce391c2a985db0a823192520ce131bf20a343a987150e26033c2418e4914820ac46ee8b291b8929067098df9051a01dc72982b5096e477c1128e2e947b35740ce805b0e2a1c4c90e8257013e033c14582ad08fe394c7248079096e1d3e8ef813b1c5e08ec676457f8e3615fc51e87530e361b54364871706720ccc1078275042e0d54140874e8aff1d4c38d86d50d921c5c1d0874f147e0ce4199820f04ea15fa51fc3a10e262902193c31b0e2635f41938a3f074229063608b7d22cd1eae3d59181057928fe38d8215063635f41938a3d877a23b638988ec864f0c9c18d86d50d92083c19c474f8e2628445208383142d0c9e18d8215015a1d3c1938d748e9f35f43a9871b0e2609d43a78a3d142229041c18a1706aa0ee251ec71b0e2e086c140474f9af235f438d87170e261d3c14082171af60ee41d188ed8d822d123a7c7130e9e2842193c21506361c6c10083bd064d1d4e38d87170e2601fc03d828511150c9e1938d708d2b017438991d1040647946bb4327863635d402e82151af235f414880ad0e26067c1d380e3168a23b45e782bd239e0e2c3de84ab10861e94103920f0d2a362a18dc21506360c9c6bc457f842e0a0210ac0ad0daa1b243898215243615fc3a9922d03561d1c1cd8335059a084451f869f22e628f23a9c0ad042a35c43a98397076a29c46bd47538daa1b243a98a03846e0cd23a9cd49195635c22bfc2150daa1b243898a41059a0e5c11b857e8e9f29041c58a028d831c4c360838107162f3a360c713165a) (ReplayFast.packedGroup 6 0xbc6041871b077a134c36a86c91be636541788995867249424c7c71b0e321c5c1428193131e0d944ca8a0d0b0236cc92a8d2a941b1c5459e8a0f074e097468749958e2a366468c8e2702f616044ca498f8e2a37cc68b8d951c1205ec1d3858113411156919871519c2339466a916106ca4a2a042c4551bb20d940178ddb0e361c6438a83bd1b260e9c59e8581010a37b24c1c4ad146926062c088a38476121e38d86d50d920cc41dc91d888ab00bc22a92670e361c6438a83bd090e02140b2c0e900ba068c03a877d06ca07143d8877110a21e0c3d6824704b247f40bb816502c203ec92547b18f4e38846d68e7901c646b23d3c4ad0166039c6ad477d8e32179c38a8df31b2a38247018757874e16042ed8ba4890f1c6c01783bd0e321c5438b84a50326021438d8717050a1c6438a85e7090e0d943ab8581132a2d545b48b3d141e022c0db8d0e890f1c642f38df31a2e36547048e03090e0e9c2ed8b9088ab48cc67083650e321c54204808589a249e2017c713005e02fc06580b9019a06640428d7d1b0635d403c805d0536483c8e28d8b195609ac12984b71ae6343412c803908aa069406b8d7088ab48cc66884850912121c6bf8d8508aa13c2042c08524664602042d233010a08e467c40858efa48f438d87190daa1b2419c8085195609ac0c9823900ea48cc38a871319ba333c6848cd519b2331c02e831d096e00e40bd80d71306480c2308980810b1b5436483390efa02123c2d2330e361c6468491611a0a33545b58ce104d6064c9228cc68eff16045b58e7a8efb483c01747579a5636cc73c817b090e263a204c7190bce48cc38a91611a0a33f466a85db16d1021611c808484570d949384085a46633841b287a6805f48cc017823919a100be919918100ea0214017871300fe0a8412b801d04a609641358cab034610243a88239246608ac67c475181e61304068422ba466342425b8cdd00ba08aa204c02f0e2601fc1508257003a32ac135825304b2021403a81a304721d5c8f5923319f208ac204874d81e61a3e26180d088131b24368864724661c5466e8d0919ea45846448d04810b00bc13587190daa1b2438b86d3251e129420484d1099e02146c48d811afa360c6ba8d851a1a121c19c8d490aa60c742a08aee810b00bc20484cf09a21c5c38c826b251e129411f87150d921b4c0428e491c9634747288e47090e16046ae85530a82305a204c71305421a8a042c075010a4a3c017826b047e498c92784091bca358c72f8e6d1a4a39cc14d831d01f6150406d89628813498c36486d5067247ac03a826b251e1c4c03f82a104ae06fc12982591956102407d868f0b020b348ec468f9cf239a46e98d2b079200e424380db0122003c3a6876888131c5c38c84a50e2a492c6b38d0b090e2d5460d838b15e108ae9198cdd19fa3364663829b0072121c06d81a59ad60242017c02f010a4a148e24085810a35f4931928c810b498c0d2402fa4ee21dc91986d50d920ce434791c504562c0c0178ced1c9237747298d5d0cbe2d8c07d805d08121c543898b0f249213342e98537141a04c2017c6d50d920ce493b87150e260d940178de51ac639d402e81c501f60c745688acb0e621a447398209099a174c3d48537102e1dfc098402f8daa1b2419c927708120d943d380ef005e241c18e8b7f1add00be1b287150e26228c4528ac31596118c2c092970cbe119407d8df11d0639ac0e285d30a6e4984098877d0ef620d442187510f621e14007824702c200bc042825902ee02846964b0384561a3c36a86c9067248cc36887130c8e2c0c6768e491bba391c7298d5d0c56197c5b18b2096071b2434786d10c8e08ac8e286d506720d945818de51ac639d4904831d15912c0e115868f238a1b5436483391605357e38a86c90da649fa581c36504721e9a483cb7f1be11e9e919871319ba333c9398d0884571a3c8e286d50d920ce493b92330e2a33846fc8dd91aaa383402e80fb063a241c2048b03099a174c29b81310efa20d43d3822b1b7207041014b038e2a38246af87311625241e70686d10d9237f432392950e5a2c9a347c6d50d920ce491987190e2e0a9c947868f015a35f46c18cd11aea35246c2806101de0c7458184cf01a201ec9518906960735d46a4831d0d921b4c9318d810aa636242a0872f16191a3e15387132542484c36a86c9067249dc43b87150da6498c2a992870d1e39246ee8e471ca235742a0858116062d8e18c82351c5d1a3e9318d77251e0d9436986c90aa612ac8f587190bce2d8c925928101f6379472f8e73253a1a3a5b1c71515862d8c92e8deca50312ac2c0924b1bda36cc94080fb063a039456280b30ee221443c181b502c14a1e36a86c9067248cc38a8cdd199e33b48b09286a5434a3c15386d50d920ce491987190e2a1c5c3898ce11bf237fc6ec8d5500c203bc18e92a1099e034403d88bf116a4a8e2528461115d4a866aa87150d921b4c9318dfd0aa638242a08581160539ee74187191cf54a7e16580d09cf7179c73d871506ca2dac5b485db1b694a7673680e51b514a4e9198cd501ca33f293bd277052e0a546ee5277a52637e28c0c23919d9059e123800b038a059c6f285811bd92df65be9277230147a626891e8a53712ac25986431c8d4a5e94b8d6ea53338746f9865f1c55490618e8130a45748ac9208df2a52f)) (q (ReplayFast.packedGroup 6 0x176473842479c3a36a41d38e750e360ef43898dff06ca2d145a581658d122d1a055c71b005e0ef404281650156091c13782b50eae0e8c6ce923324291d5e6da8d930daa1b2419c8d4d090f0c741d4c72d15cd0ad603f9267034601d491987190e2a0e9c07182b51be233745bb83a90b9e17ac1788799106a1dd4059805b1aa50ea66f886d10d92130c2668de90c8e1df215ac0e3074e01fc0d180750e321c5402e82b5096e02cc3b7884f0f260ea422885cf05e217aa228c05d00fe1c4c067825304b2473a1d4c1a300ea038c02e84b7074e48cc38a83a90ba614dc50843a980fe48cc38980cf0986094c12c8a32856b017407183a700fe068c03a92330e321c5468482b50b9e174c29b85eb05e21e5c421877b1ade03ec92042f18baa03a40208061037a05dc05184e700dd0ad602e807f0e26033c935825304b23972137d2670e361c6438a81930572033c2e785d30baa14dc1378d931b6a46e468780d9158509be0d18075074e038c15a8d1502f6219413742b5834601d402e826f02f634b425b88a284df1c5438982f0848f1c6c01783bd010a091c137845107520ad46f64451930236ca1d4c0e900821c6c1de848701c61c6c1de82b5074e01843ab83a908a201ba1d4c4b700ba068c03a8e790d5a0ea23abc6d10d92191c734862b0e5a2f22243c0e300ba499c0d180751d0647242c080b3090e49443b9831310861e9411782030382375a137d2330e2a342466a91611a0a0e9c3988bb0848f1c6c1de8719032609bc38d83bd0daa1b241238db284df0e9c13782b51a5605ec39689ac84df1c547418d2d0b0205ec4d040ab8e360ef493381a300ea1c546ed8d99015638ac02e82b51c4e1d5c3b885d30a6e09bc6ab91a101f61fcc098426f80fe1c4c0df81c104aa09bc6dd420580ba08123b8c05d1b3201fc38980cf0986133412b8e211c3606fc072925e8eaf1c5468c80d70572033c2e9853714150ae603f871b0e2e1c4c8e58252856b1b5436482478b0248c20b2c71b005e0ef40429267034601d436886c9056a1d5c0b2816700c20ae403d80e901a2130c26691eb0c8e1e0c1b2877f13061dc442887ad048e07144834247848e092c12d865f0466375a3c1ce0d1b2a380c1d3877d8d5a479a15cc02f010a1c6c1de87570e321c5c1428193057225840b2871b005e0ef493387150efa130c2e785d30baa20323bec02f010a1c6c1de87570e32064c15c81650e2a49e40e2805d06ca499c0d18075099a1df442887710f4e1dfe5ba8e628efb0d9403a87ad16fe091c12e8d2c8573499c6ec8d951a2e01741d3817b0f061cdc4d64167a4661c4c6848ce119aa197c1b2926e82cb00bc042871b077a0ae422a816502ce1df20b2c98f08aa499c0b2877f1bd91d5e6f98b7f1c55021604282ad0e2601fc1298259047e00bc93381a300ea1d5c6f28e1d1b5201741d380e32422473a3abc02f0e2602141568e670e2e1c6c389807f055a094c12b81c7051206fc00e8259047e499c0d18075246648443ab84d101a203a45078ce48eaf1c6c1de9267034601d438c8715141a283c07480d1098a133c2f391eb0f6237a46c987571bd91ec603a81a324ce1ec43b988430f4a1c4c92c8204941f48cc66e8cd50fd201741d391ce941b48cc38c871519ca366471380e90b02034426285e71c42176c5d28b690706321a042d20f010925866c992551a291df64c08dec85731c6c01783bd1bb2059c3be4085805e021415c48cb80c2346a15ccdff06ca48cc67c80611c3a1c6c38c8715077a36a41d382b901d2010436084d10b9e346c2f546c18e2a2cf45a587191ce616cc2f28b3e857337fc70e871b0e2e495a042c085098a00bc93381a300ea48cc38d87150e260ef415c8cdd1bb2376c6c9806101e20d941d380e311962d1459e846108c6160459b80b31bda1dbc2e7884f0baa139c3c981bd02f205ec69c8d15009201ba15cc71b005e0ef404284c524ce068c03a87150e2e01740b385cf0ba6175429b880d0d820d940e28a0f146a258451f8db1141a2b0c56583a30572367412387af10861e941018385142608bc1404acb898a1c4c5a28461166e127c2738da50d3a2cd421886351b4d2b0e9308d4c947f01742628713074e038c5a28463165128d691987150e2633543f483a7168a2cf42318a11a4c2333a507c02f010a01740b392670e360ef426287150ba6173c2ea880d0d820d9429b8d991c4a25845068a0b037213143898b4508c22cdc24f84e71c2e1a7459a8431247d283636a86c90e26118c5a28339147d282e9308d568d831c5426285cf0baa1c6c1de92670e2637cc6ca8e07074e038c4b086c1168a11842318b3724ca127c2738dfd1bf610c459a49618daa1b2491846c1834601d436a86c902be06f43cc88350eea02cc23183390d81203629b805d034601d438d87190e2e1c4c14281930f060d940e2880d141a2584687825d01b2284412384631b9125861b28a0d0e260e9c0718a0b168a097423188a3a4c2342a406c365246633946cc8d1902f625844c5825f074a36ec1178e108f07068c03a87150e2637cc68b8d9502f603641d382f1837a269c4d0879908c620320b3c05d0e3600bc1de9267034601d43898455131e0bc41b28a0f114616046d983a701c62d1423180b30ee21dd442888350f061eb43ef8167071a096c18a8dd3045e3902507c9811c4d) (ReplayFast.packedGroup 6 0x276a059c0790e26355494b8295251e1a9c6b3862701ca476c104402fa4661c6c36a86c90e2e00bc0ad816501ee0ee419980ad016633e47248e1d1c6e358c90083a3157a088c6808dff04820b040b34223816636a405981651c3a03dc6f2871b07721b54364802f0666358c9008e491c6e0e8c5738abd1152069c02d829102b602b4071821f1bfe487412c91df0d26484473a421fa3a209048e04215851e03648e8825d0ed9059e4ff89fd07062822059c079005e056c36a86c901ee0ccc05681650e360ee410a80b31aba36847178e1300b606740b38ddd1a0208649158df91b82197c12d8e532536477a0b3c3ad02b635740ce805b00f202b438a8319051e2b6455e846323be0964120921d1bf102ce017816501ee085403c815b0daa1b2419980ad0e360ee438b91d908c611840598d01043248ac140821f044646d4065822f02ce36746c78d9507460c5c12d89fe82cf069c02d922b02b61b543648333015a1c6c1dc82b52446059a117cd991c2237cc18b83a8844748ac0ad86d50d920ccc056871b077203f411781671b3a04dc6984167834e016c07183a70446473c18b8167244d08be70881371a7d087e03c8d4d1aae091c1d3821e816700bc0b28215046602ca111c0e3074e473c55e8241026634ea0bac07301b2098401c808c81ef00bc0b280f7246633e41118de5045e372c0e08e4924ce358c02d831d04061e8442787b90daa1b2419c8e1d02b602b438d83bd1b52038c1d38abd057a090412c921d1bfd03de11d821481671c6c1de82f10daa1b2419c807902b602b493391d908c611942308247034e05d406582a31b32364c6c7831d246a47943d488170eee1d5405980d9245203dc20442a3834e499c17882b524460a8a15ac2b5057210541d38d11239d105668c8dbb1be6097c01c81a482eb0bc4933824700fa1c540ba80f501fa10546c98d8f1a620c740e0803d040611460078a410f51105638a807d02ea03f40d3926705e20a8e15180e3074e473c12c921d026634d412d8d3a854704cc69f42479a9a355c6a7819f01c60e9c8e7825904b648746aa421580f2056c056807d24661c6c36a86c919da3394667829100b6069c1de87e919aa08541d3921d14aa096419c91cf08c6494210fcd010e26017c4748d61048e4a5a10ad23319ca333c66a83a7042a04cc6654215a4663384672871b0e2e488c07e8cc7050a46d412e81ad143a1cbc6824165805e056c1518215043e0a8c680923319f233840b2865f1a11102601e800e854748cc8c0802f0daa1b2419c823905450ea61d28abd048227fa178c05b00ba354a151c15b015a01f491987150e26337467c8cd5199e017414d8079033e0c740428d09096e197c670921d195609ac150825704b23364663802701ae00e40d291b508c206b458987311a09021603c805d24661c4c153928f19fa4a4c25680b30ee6210c3d28085041206fc0e2825719c10216153927a805f48cc0178085044e33420b3c25b1b7d059615187130c6e1a7a042c02f010a48cc1138cec810b1c6c04283bd005e340438981671c3a36a46ff83a706ca2d2c5a286c123d2059473a42c184320a0215ac0e301ae34620b3c02f010a1c6c1de82271a0248cc672845523d2059a042c02f24660b040179233056a0214017821f05e10e3620d854e85e334049198d0916fe3382042c02f05461c4c936802f24660214160c21f19d902160179233010a0ad610f8cf8810b00bc042821f0f090a7e6e4824a810b00bc680928f043e0212123c4cf0c8502169198ce106ca1022017c0851aea01746c18079005e35f49338d79015a1c6c38983bd1ae2067c1d380e3053e091c8e28d8b00fe12dc059876f109e1ee48e7921904b21a1c91d8254848f35f46ba80ad0daa1b2412384631329091e071819f00ba01e4059877310861f9c26887150e261a8c34e80cb0c4e18d42e982471b010a7e01780851af235c40718d7d074e067c38d83bd1aea01746c1807924ce1b5436487131b1247ec059876f0ee6213c42187b90f4a0ad41988d7b062a486455e8ae711561a5471d829f019e189c34e8d8a856b48cc11d8cd084df011c8ae4085810a3684727813f1ab9091e29b8414845702cc35691cc815713343234085810a00bc93381a300ea1c6c36a86c90e260ef405580bf019608ac6f28e1d1cea36a402e83a701c60ce46b188ed063a2af457383650d261a246ff9237058108ae05580cb017e1c6c01783bd010a48cc36a86c90e260ce41158253048e364c6cc8cd51b6a353418e83a9074608ec6ce424784b21b54364833923b2499c0d18075048e0e9c07188ed08c60ad41378d5300b61aac16042b59be209be02e91ce848f1b5436483391bb638ac8d083ab075108ae36a86c906721c6c1de92670e26091c1378d931b2a36d46a6831d045509be8ec81a300ea0e9c07188ed08c64a5c02d80b30eea20d43ef826f0cbe121c6ec426f834637c4706831d0719091e38992991a86459a055c71b005e0ef40429267034601d491987190e2a02ac67c8de51c3a39d46d4805d074e038c123807f04de39cc15a84510b9e17ac1788799106a1dd43df80b30d164862228c4ab08a10ad670e8da901c601d438d87190e2a1c4c6928193057205ec06789ad134e173c34985d5147909be6d48e75034601d438a91c90e6202cc5d88b4b0ede057c4278793037a)))) (q (q (ReplayFast.packedGroup 6 0x40a2678c28d051e3da2596c04f024929c60468a71165933b632f846899d3068407d816099cb01fc15580d099c309740e28b2c99bb180c38286dc81cb0a3415e80e51659336614681c304b6092266ac4cd08512eae2638baa99a3090434490c8999f16b404f819699970a941cf4cb399660f02663c4d122c932ce42185ea995717bc3084c8b8e8e206a644c5a70bc9321e2d1852c983714442c9412981fa05b2091c129002a048a60bc50b0a592f36156866e97570f4c21244078f8e09d21fec3fd0032101a5c8c0ed01492dfe3be82f296fb1674285852e96ef0c6c40e860f0d6e14725bac50b0a652dae383855296c71c1c1994b558a1214c259ec5090a5d2cde1b8872896530dc41854b2187ea1662587d1a504e92c0e2fd846495e3167c239859095df1c1c2a64ad985560e6a565c5ff0bfa00b2561c11b061d2af60c687d894ab043c0c14a418e961e2a1b7c2db06dd28fe16683b8947b13f42c44a358556487a03cc079096e1e02519c07b032528762cf859694270134051498393063f8a508c413141f4a440344a0d8c021192505c5a7032d27fe219843921b127f602080a28b8b17142888590932b1a04253416f8b1a05ba4c7c5110b3616ec2c8482b8cee20aa4c1c16d145e04142c8483d80ea017414d81a31079190601a8068845f1824117463d8c7a190436e49818c161b724b0c5ab0e51241e1eb83d50db90a7e1bc830880ef01dc14b8365053d23b61e883fe91d3130421248ab824a16ac0c948a98a1214b2451c2e10611219626680b290ab113421248538e82253a428c3b70e51213e33c8624909317bc3094843854a06bc3a6482d835e20b2420c121025203fc184483f8d4a1a8c3008624907314248d54837878a104241ac3d1080520ce26887f6905b0acc8b8482b8bf61892413c4cd0845208631387f6903f0b6c1b448198b5214ba141c4fb0505205e2608422902702ec05c839a901b00ac20048058dbe1ca23fdc02703fd1fde15986a48feb18942fd860903fd1fce18989628fdf16a439447eda2ee07fa1b3c06906ce1a2a3f5c4cf079610923f3c6e50dbe0d8a141c6930f8509fe141872504fd1f8e1e5844d08051f86159839c8fbf11343d047cd8796100a11ac25d051a01dc3d3800504691ede33d82848f6b0afc3a182bc8f63496c03443d187a20f3c36e424784fa091a3d7c7cf0f851eb614787ab81b200e413087a6866f1ebc690868a865f0cbc36783368f5332cc209421f80ba087a11ac28d04691e9e03991f6842b01cc10a41a580e606923d2c0d724051e860329178800f017c003479f87a645ea3ccc07717991e5e14d92608f2301948d7475180ca1d423c7d23322c101a602c806882c301d40b0420380ba080a048c0730121092603b824882c701d40b1441380be104a046c073011911a603c84688823017c208420980ba0822103c05d040d04c602d813088cf01e4233408f80e6023a125c07704951e16424881e8f07214c3fa4781909e490a3bfc84f0fdd1df63f187cc8ef71f8c3db47778fc61e423bac81910251dce40c88048ee320643f6476f90321e3a3b6c83710651d9641b882a8eaf20dc3fb4755906e1faa3a7c83710411a4e42a86928e932154416474790aa209a397c7e10ff51c4641a8798801f214400746c190a21e7a35ec8410d791a5641f86bc8d2720e435e400f8e92003a345c05d24f919d690d87468ce701fc8c94671809e462a337c07f231911ee040847a815301ec05440a580f60292186c6e506190c3e372830e88fb020423e448181021202336c7130cdd084e031821284af01fc12b424f80fe093a128c07f04a1094e03f82528c8701fc8a8425580fe0952297c6e30a5d164e38a85928c4b1c4c33945958e2a16522cbc7150b2d164638a8590884b0194212406f80c201ba051c07b0145028603d80a0814f01ec05345998dc2189229ac6e30a6914c637185308a5b1b8c29645338dc614ca25ac7130ce1121e389867488cb1c4c336430b8dca0c2a188c6e506210c26372830888c71b7c388416f80fa05ba0b6c07d02d905ce03e817288ab1c542cc442780ca109a214c0650851108e0328422810b1174042442b87a645d220ac063228110269198d04875348cc67e42f1a46633d2160d23319e10ae69198ce8856b48cc66e42a3a4663362135d233199d091e13d8728846b1eac124422f8c0e00b2111c6790e51063e3e4818d906e1ed20b3c67d0e5105960c78727031903de14880e3074e0af2072d1f10f5902ce032842a810b00bc36a86c916fa00bc059839701ca00bc059874f0e2a1c4c04280f7161e08e49198ccf19d20c6466e40f7810a02b401782a501660e7c0d7874f249616046d9813d1c81021601780b30e9e0a941cf80bf033208e49198ccf19d2337418c808481671b2436a80b306690396166879c816708d418980b3005e0a941da839b035e48cc38a871322c203da059c0b3005e0a941da839b035e373c03c80e5195609ac3ce8259046a48cc6688cd522c2336466380fb007205ec06b808d02c61d94427878081cb00bc15283b5073602fc6e78235010b48cc66e8ce1052a197c0428d08816700bc15283b5073606bc0668dcf05e21c543898d531a92353491c8d6d249612d407280b301ef322c5d540e5805e0a941da839b035e35249258d4d0e361c6438a826b0326342c0bd89a10e72) (q (ReplayFast.packedGroup 6 0x304040807f0d961bf42c048af810201f446e8926910b355c2cd808100fa234a441c861018202fc03f839f0d45214e0858d668d4742848008319217d172e22a8863016622ac03880c3018202fc03f888f10da172c2d2894f10a624a41c38885073e257435188831289214e447894f10c621b4060807f004601f40af8853128a09048258fdf06324114109863704424144355904890a7020403d807f105619e48b7862509ce180432d45cb818202fc040807b00fe01f4485808b0b9609044a2882b115e214c49448af9272242c06080bf00f600940098387122610141cf895d07ca0e2c7c145cb818202fc03d807f0b95214e0af8f3f1e9e0c5c1cf8f5088ab22ac22a885290ff0dc418445cb9ed63d0c18b839f1ed911560388d3108aa246439b892288ab11541ba8071018202fc1cf83ba88ab14dc05980710186030405f802300fa11542e5887f0dfa084c1cf88af10e622c41c58d5702be21ba458d0e520460c6485748af915e24942da892a915f16c42dc893290ff01c42314873a0ae3f8c18c904690c30304011865104251156038853708c6030c05f808100fa1b342e88454816702cc45c8737119102ce45588c500e2030c05f8081004a01f44318861116a15f40af8d31116621cc2d184630dfa02cc46485d30b72260c82f853f20b921ce431886102be21cc040807b004a004c03f807d116224242d288af01163d3412088bf105622ec202887e921334c4431886110e623240af857d018602fc03d807f00fa22cc2e985b9209e3d5c120808b117e221445748b580e2020403e88b511bb166c469c59711871b3423148ab8e66255a44ec4e70bd52216040807f105601ec01280130cf22422441c38b19a121fe1f28f528d2b1a5443dc7730a3921c62d684a48b031a9424342299f563e840bd8f3880e30cec1b080710452234c44e887306b621fc43885ab0b0121c643882df0042004c03f807d10f604942b9810d05ea1f0c3e587cf0ee635b446e851e90ff0d6c43882df067621fc43d89110ae622aa43fc8c30b030e1c441835b10e201f442e85810212057c7c5812d10fe1cf46c188849223020403e84f909fa165c4414909894e1294273840291bb13f443f873d1aa9230e4318d52913b0b341b9833b00f601fc142827f0e461a0433d867f03ae1cec46189371286242437782df0be20d6c44e836d0f921f0c3a786930c2613e41ee83e50a5a244246ac74f0f91234e1b088dd00e1233e16c810905e9225e16c82f48b030084009835b023d08a61b0807104521604452486386ea24ba1c6c70307191606377833b01020084009807f06b6225c16c8d4f023e218c08482f50f861f2c40487730e7a23546ad88cf070e234c6c188d10ace04b427f85431f1e3e5c2c08d809b07168c59e4d5b810215cc28f8d6709fa23444c788d284530d6c1148d4f86ea0592114c36100e2353c010801306b6047c03d807d1ab6360c6c082291e7e04cc7a54d8386b60084009811f1ab6030405f807b06ca0e7c69c422984ba097c0bf903f045240ea6c0c07b00fa3ccc12e825f1f3e08a47cd4d7f84be096c7ba4d7d86fe0ef26bccf6304ba424a6bbc5f10c21356e03f8d5b1aee05ec0be8fa89aef356c03d807f1e6e05e47ac4d75818202fc040839f005d35ce39d89369ae317c412086628fbf1b7c2848b3d0dfe2d542a787190fbd35b616f8d6c870f020403e859d070d35b637d812d06423e3c1b28f8a94771bec51d4d6789f6156c28f407191be01c46b3886d02be24a46b6859b10a535b646f80711ace21b40af8929118a030405f808100f601f42cb850b1ada0e7c4ae838b1a7135be37d812d0ab6042c2a1919f0a3d35b60108013024135ae1208461218a400c18e90a29acf0dd41ad81649ac7118433248ab821a216628f845f85ea0e263be880682cb01ec010801300fa0592038c07b0042004c03e807110da0dd41ad8165915605921c3c50b0b2d01c6038838702ee01ec010801300fe01f41ad811f113e04247998f9b04be3e721c3c17700f60084009807f00fa08a41ad811f113e04247998f9f04ba3e72038c8c505be223c6b383870712223c03d807f1ac6223c1b9817710b20e84040807b00e20084009807f00fa08a40f68285023e227c33d8681021225144858f331f463e7c043845f239d359e19d807b00fe0dac3eb87c7059a09fc0eb836d06b6227a6b1c2cd04fd358647a873912b91f663b687d89abb1d3c3074d5b80f601fc03e8f4d207a05fc7ce4d5792560e2c45a4d558102220c4c788849aa71cf44424d2d9a5a414a69ccd391f5a05f47ae4d4f8e6621ba4abc73b12ad2cde3728b369a9b416c83d817b1f091ebe3d783209a930dd41dd492f80f601f42d3819291f71cfc39988fa90a7214c4974d438e4e0f0269fcf7f02f641c269dc8df11bb1cec46e4d3982f205ec79d4d3582fa3d7a698c6ff08c534b67bc817b20d934ae02680a49a4b1424296854d0a9e133442a41d183a2074c36e44f38ba202e427948558796215268ec0d901c63a222efc5d90bbe3ca268dc5a5092e1ca268cd0ed087a43e268bcfc7087a3f0a68ac4cf085109a615082691a23071c1274d0f808a01ba686c73b0e66303a685cd091a161cd439c8bd09a17330c3a18bd49a131cec399873f17a534162f8861299fb3cf40a18f3099f301942a54a7184ba29c267ac441087a) (ReplayFast.packedGroup 6 0x1947908485018e015c00e84930d0219e42508f2504a23a54259888891271e5c032806111263aec09f8ed2912701842188eb9027e3b42446c06500c233fc679843119dd222644481a490af032406280651abd20fe1ba811e8f2f10b46c2849d093e124424281bb1aae353c062806500c60184118883f10ae02148b183b1076e062477b8ef91dce3bf47658eb31df63a3c762853f0966035c3cb408580c20214440485787420adc42b83730511215e44680611a3a031c00e824f10ae224c46688db1d5a3b8c09f8ec891b700e48fa8090919b018c030828f051a3b92449c0611a3a019403180571d223a247498e8719e2067425991ce911b031c030801d04b2093c4448e8b04b63a3241fcd57085a361424e81bb1a9e12446c49163060608dc118849f107d222612e82611db521f648f88e5057621f241fc0c50312032441f852907ea28742e988759a76333c32d483f8192031c030801f0036004400e8403024e0dec127883f105621d44668e8f1dba21e612f8eec90eb031c062839b00c2223443a8889112621e41c186891e29233606380c507360184466894111b6254c477824107063bc2466c0610576233447b88eb04821a2477a4d89818e03141cd802e9b0b007c00886e30dc2100a6a7c42d00ca01847968f23086a10c47948f1d0937179400f8011093614ac1ff493184ba0692042c0c900c6018400f9275010a0a62249c0c9016e124c278492388060ffc33e8922925b0c0c39441bb9a9e06ec4968733126136067e984411fa9355e03080651aae3a8c7ca81431fa935b621689109ab710e421b8fd89aaf355c21c8f9902763ec26abc0611d2e3a6c09f8ea69aab3a9c21a8ea49a9f17546a747a589760a7403a80390f49354e36b86cb0a9d248e00d8011024a048437289229a9f1cf40dd873712b134ee381891299a31f1417d4a8d8d0245fa508d015130704ec838495783160282492c13b1f31246e0328fe9026a3eba47fc47308c923f60ec8614801b00340028a10916f17bc30748ad8cfe1ca23f0c10d0a4906ee47e88b7115a1f844c1836106b206ea3f0c06500c23cb421b91328377031432c806500c2007c00886510caa270c4718ebf1e423b5c21781bb1e3604b418e84031e26333c3f08a8d1235238e0328437117b40b409d9082915b196447e8061003600444ab836106be0d6447188ad1fd6422476b812d026a22f447f8fb11226049247ec65911fa1bfc4924ccf8dfe244a480c9010aaa15a447f49019202155c48b4bcd85ea23543074b7f8d4632aa546c06500c23cbc3158f20857f48bc15f48b7916e22f406480b700c2196427a88fd1e4e29c6819813b210d23f6492891311f9270e03180611dd63fec09d9064924b249448b857711fd24962b085651201244e032890f8a12153a47ec8fd0ae215b448048fd921e15dc47e48bd8192031437f85d0916f22f481b88b7122604ec84448bd916e249445e891300ca40bc21c8fed0cb2238a45ec3611179249645b8143122701940308f2d1d8214fc79148b780ca152c45b48bd88c6260c06480b70dfa1c0432c84f5124a244c45e4983819203144c14957819203144ab89c314e2050c4c1901694e3270c06480c5130643fa4e1c957019203140a08159206e260e69885d092af032406280611a6217447968f09028a3b024a1c94300c23b5c4a3ceab028a3b324a1c06112863c1c09f8eb4928701840ab813d1d7d24e674e813d1d2d24ce0998eb49257006c008812106f20492493c92702a604ec0a38f90924f249c7d581411f19249e09a814d1fc9249631380c9018e02dc032806309ea1a9485c912f0c5644f2489c063122522de4908737122d229e1bd8cce837722dc0dd88a691c724040dd88e292470de48a9491d8b421ca21c4c38904e92466032806120223c0c09d906e922742e487d83192069244606480b709e9001e003820492130f14218841091c3070446ec29d0409235e092811f11a716ac29647b3882602c41024799808203a403747898032007c012802b228614c23c3c4cf084916361e6847a801716348d9400386ca09743c381610006002c46947878f121e1c3d9876b0f32001404648d3851a29c2098c1a101f604c2104c295041123462cf846b0b8923261fd804f0b3106260c48128918b178c67c914690231db440848bf8e921f0a45dc77d11332134386486790ce042408689c290cf25d40858a8c90bf226442f810d10cd22660858109113122e628487070db922d6380835908c522c61f188af8be2183a452c6b30d6a216244ac5a70bcd222e1f0860e910f1c4c0ee82b30d3d22161f18b7691071c9439181930322012405248738bf620ac5e6846490d3013405448618be21844351cb7f1049172e06a80310349115603d807f059a07b413f40b3816634ec05984548a871ff4404854288ab01c469888d110c2229406180c1017e118c37e88b111ae1a9c1cf88e111b21a44096902520320c547fe40b380e202cc22a85cb10c21a8c23188b11116197406180c1017e1bf444386a7073e2254348838b204a439c18c90b08d4701c44308863018202fc03f8873116621a4120839f10de0e2c351487380e2218469880c3018202fc03e88830afa057c23188b1073e174c4398885048224742dc8946910b01fc03e904b208a0c54826488380e222144418241115e22ce23188b18186))) (q (q (ReplayFast.packedGroup 6 0x244439a8733197924465558cc0921b243439a873b12b124364a987331295240648087350e8629da480cab90e7229ca47cc7330e762ae245ccabb0e6a2ada43bc7a70e6a1cec55d487399421ce45dc47f38ad215ac5ff41b7836e0602154c733173907360e682a904ad1e9e55c8733156d0b3e16782888de3310c3998c4489e71ccc4f044098e662a8a178c5690ad629fa0d1c73314ed01de0d18076853303643d340dd8de20372135cd7f1af108d626184f28313036411a409180720242064c72510e5031637188b8810b13ec6b740638e2a05cc0148713145e033424181ab005d007e00e8713018e095c00d80c5236a21dc030826b0fa203ec03282f1003e1c540648483053212cc0428063056a0a3c0c484090ba614dc0d0802f0fd21fcc1cf48f38cee2c0a005c1ad001505be0d6816e8c870aa432140078c56001a475c4d1055a0342473c7350e8623e2472c10d1acd238e1ee8c8691bb1b6c19a48db81da029a350c25b01ed003626582ad0cd61a82003c00d000d23360d785ce841307141044395872a34d482148cb8b4614ba44dc6f70dda1bcc65d415182a23a5a446c88d180e1a1c605488d8d1a1a24601400b820a002a43ec1c10536080a43ac0e913f920fe28585928f7706b409447978c0a00b23c7c3cb102d1a7e31a87868d3b03c446545e18cf2181c23884648bbf1a74067869e8bb7013405045d79d4e05047cc4303808e115c03742158c562372001c303042a000c2eb84390bb3051c7f545d780c23afc2a9c14b1d5514762d68196893716a42994493885e3ca2206c4fd0a390e560bf81791ea90c0e0018135000604e4030800302663b5a15dc3e30aae447a10ac003042a0aec083891a8577000c0a3821484a316ac59e4215800601840328ebb02663b4a0ddc6d70a6506262d780c9018a0194030801f00361b4c364871504d649d48da85530a821e3c48a409184c20242093c1c104050376346862c816f1b6c367855280af015c781843f21d1015e21c84311e01004621990ec80070374216801f0036004400185a50b4e168c1ff80b70242015a05bc01b002204840328061016e3a8c21f8fce816f10e42188ea080af01940308ea71faa10cc7e84003885a244406e80030b5e33e403281270bd202dc02b818911c644b20c4c42d00ca240421f8441223a40ac295853d121902de2d785e919f210b403080b7120210e421a853b086224342958f18816f06ec05b40dd800616bc0c4821504a203742f180b681bb09442d78cf900c210d429d85e301ba245a128c06500c216bc67c8f1f1e423aec2eb853d0bc6245a10ac065042a094422081432055094603288bc842b10e40ddc43714e106266b681890005062e6f18880831316bc2f2412780ca049c6ad8d80824f01940308d551d4503762ec8ed4816f16bc67c80611dae3c9c75f85db0a82245a02bc5af19f201940308ed31e42177c75d853d122d000e2168d570376062c0938437086610e402b8003016e08dc87c40b7885a10dc219843900ae124c91980c7016e006c00880dd111a1ca409582d506ea0dc408f412b803600441bb82ba81bb08dc87640578f7644a42f09124800706ec2f5818b024e10e42198003210204ec81440039aae06ec0c58127087209440958feb202a403406e830304623fd401a840d119a3d2413088cd1e92018c7fd828f018e031402b801d0312093c7f09005033605ec10a800310b60c4c81083750729103600d801105770dec08f412b8316049c21c812b027641aa095c18b024e10e44e1818b024e1e5c15d849f04b204aa15dc18b024e1e5c21c8d57119a103424d883f05763dfc1309098907f004400e830703fd0aee216801f0022100c43a818b024e10cc6ab8303107e21f4207889b0576239c328873b11b5226e44d89351127076417d888991aa185224dcd5707ea24aa206c42d019202dc278812b88721214095813b1ebd04ae14780df0872015c01880910ed23484508813b046241840e0840d0256080a128c42d086610e424982510bd5124e6c28e5884a310e42199233085a032406380b700c6015c00e8729111a40a485989ff0926037c147908109e2448c0ce84850d0219e425084b304a23e1c24d90ca824f355c0dd818b085a01940938893087e1104444911c91270194216912d087a222488f41278316019445e81271231223606480b7093a13c242bc7071a49049e0c5843f00ca049c83f80650276409a24dc0311261049e05b842d019213c40dd8d570316126c2f092331b0a12742488729111a20fc093837b10ae0fd443a856510f9049e2168d570606006c00881270a520fd443a889291b7252c15d88f2912703240628189143a174a41fc3030036004441f488d80ca08dc0a1900a893710b40329133087e1104890849b225d062e0dd8d57085a0194030818b111a3c8478f843b11123c5a446c061085a2234793842f11123c6a446c061085a10d42188f1911131eec2f54857803e004449147bb803e004429585a507fd062e4a1818b0f2d1b0636087ba8f2f02dc21680c909e1062e0dd8d571a9e215c216806500c6018402b801b002212143cb8231111a224c7908ebf1dd63b5c7718f1b033a00fc11b8efd01c622248b18303081a3a540c5811e881b0a3c0e082610819233605b801112ad10360d28091081a1da469082049113018c0308eeb051e) (ReplayFast.packedGroup 6 0x260e80a89831e0d3c263828a370db92b967848ae4957f0e0c55f4de98af237a2799ccc104822e1252fc70714bd3cc6088802c9e5b0b8c172802c946f0b9c7964a21944228dc2b48a269e5b0ba40164b498ae615e45ee4ae596920e2c5724e0d8b6a318a53dca7b1c1a310a570cae10d222b7a794c7070a2a0ba436e4eb98b56450c01681130a5d21c604f88709c433ca475c8e2115753ca65ea834d14ed3ae61a58eb89e2b438c86983a720e10e8e1d183a520d52f6e2b68bda95af2ce41c58ad69e130e141c18ace900b169c4024f0181fe040436e4efb8cf61c4c39446f58dd21bd277cc5ad13293bde2d085909deb0b6c16c8ac49de3024c0c94eed8a32164a773c6eb18e93b7633d87130b4e45fa76acedd0ae23b5276ecc350aca2f8a76ac55b17d93b4e1b08d308ac731f42b18c0e9d973b2c2b8855b17d529ae535870b0682293250fc5730af6287a768c73517d93b2e619856517c1222644482f29d930d1c52d4ec58be2222a760c6e90dda31f275dc6e90dde2cc275cc34f14ed2f2e39d8bca9d4b0d3c1a38a488ccb08fc3324ea38e722aea332c45d0cc93a861e584269d2337747484e938be21982748ca7506862962747c46118313a3638589109d17211c3864e89825a4052743c2d910c1398e1f28e629d071cd45404e7b981e1ce45c549418d0e250273cca4303b22ada73acc110e6a3032585cb0b192139ce1ac8d3096171cd464646f58de61bd45854e718b4e17aa736c35d077539ae05e85d29cd31ce43a18c8e975b2ec439a8bac9cc70f8c5ec4e5f89fa13fc6194e5d89d6138c0684a518b5614ba408c34d068e29423cbc6611022161a351c6a30c21180e30187969ca70fa42994e518d761612710c34917a9341619d8d048843108432347858f0a3882727c7351629392e7258c6a9c07380c3e14e4b8e6a319a724c4f91b652f5e1f283e317ad147616c833f1b15026e04d851c9c8f103c8164e41825a405a71dc15b032138de3b888229c57013c3fd4e278b5622a2712c1d7061131862d985b518c138862f8866284cb076447e82650ef62092430c1d910c136560ec8d949c3b195469245cf8a9a153c26685ce90b313f442c4e1b8322064c70bc04902491a5627d86948a8713ec2a14bdb8aee15845ed4e138ae2156c5f34e11817a1742706c57717c111fe264847e9c13144c36e4e07897e11fa701c80b0b0937fe02681949b1704346c54dfd899211f26fdc4fd0b0937e600b802b07fd29ae1a58ad6949f29ac1a28a4e951717fc0f2859894f715b42b88bf88aeb321427e8c4285e30bc453f8aa10ad22a4a178ca7b05e215d453c4a7b94f615bc5454dd989921742526ca9314ce0d145264b179bb22c5a6eec34d069237726f9c6e90dde1bac5934df18bea1a1c3314deda4420eea6f4c5670af62f9a6f2c07d00f606526eec33f15c9353e6a784a6962f2c5c19e8bba9bb70f3423e4dd986820d2c56d44cf899e108a35ac3cd09011a8e35a86a29baf01240504dd3a24e44bc2198f28922f042448b4c178b3a305a6e7c3f50a59329e2fa8ca69b971ae417c4dc98e0a181436e4dc1809203ac0504dbf8b7216cc6344dbb85b2042419f919d030536e62ce850b0a5a2df41e68db580a210024efc74513bd36ce1ee852c940f0cf45034db18e061b72682cd931a0936b6029804f0a6521ee1f188b110f6208a6d4c4fb18c502562d680949b4f084c11e4c978e7a325a6adc4091ab53696029840296ef0f945bb4da1941204b4518445f88be14926b6cd6d104525be4be873912dd367616c86f90d2536662fa86911281365616c82f29b27235417d4d8f8a222daa6c5c45f11c9362616c834105e5123e045848e88131cf42044d8583b2022c1324d818e663162279c73d09e5357e6588737192928466af873f142135e641188250efa1dcc6bc82f89aff07c41404d798d76148a6b7c0ed014535b63b985248de31bc439b873d18bd359e1f2860e9abf27d439c89aa9ab72aec39b8aa09aaf1f1448b4d55897e11f2632c3d3098e11f22acc55918c933c61b98cf09a9f120c25f84a8873b03341ce483186aa0cba3c2c8310f0a22ba69dc5a50bc934d669a87350e66316a69acc5d0e76317a622cc450e6a1cdc6204c4598ba1d0462242a99a6a1ce41544d35973e1cfc62f4d259a4a34d439a8733193d34d66928ca10e76328a692c7370e821cf46614aa39a4a2a7c39a8aa29a4b1cdc3a08ab89a33346468ec73d0e7e1ccc5de4d199a321ce43a28ca29a332f5439b8bba8347346439f81a29a332aec39c8a749a2f345c39e873f14d5345e550874514e933e6014801902492f2e39f8bca99e30b341444ccf8a2600b262ad1a5103d31363b9882298171b5c3658548980f211c3e2831b05ea301635d851e98070b340f8828897732ee462a4bd39a2e3a725dcc68d18992c0e344869118092aae3448691189d29c6668884694bf145436e4a118e6626b24ffc51516d527f668c8f0693c31afc39449c38dbe342a4acc2d10511255e4ab8b9f0e6a2e6a4abc7390e8631724a5c68718a5250e54a873515212506207862c926b0e0c5b24873926a1d0c3a28872926b24d439b8735177124d65e98741177924c61f1919092571d0c3a28a9e924729ac3a08a72863f246c39c831e9237297c5e549198676118a48bc341112d24561fc81fb0b31101e19d84069223)) (q (ReplayFast.packedGroup 6 0x1cc37191ab07e2112c0ba805b033a04ec09f813d037a3bcc7838793076a21447898683043a199c775829b1e4905d60ba8ebf1d62055c75a835b023e009c7b44175874205540a99015076a01a4810875f033e3b6a0b1c0d710b6217404688430ed61c440de819f033a3adc0aa902082c305bc81a83a10baa023c770814b00a203241e08371023e009c82d40c9800240d40a587ff0a5201440b785a30dc60c1408f802701fa405c1aa821707ea0fc4311897f135e058c4b2872904da165c4c680c9076226cc6b589b48003035c81a814b0ffe168c2f585e5098614a40b783a10baa1b8c216816302c200041e5917d011e1a3c0ce81bd10f21e546ed876702ea3ab2347c5d5085a0f2c8be8eb30ffe3afc0ab8eb51bb63ab43d6868f1d5d3ace3ff815502a604ec80a87ab1bb63ab2047c08f02aa04ec806408f811e3aca6edc3050ce245dc81e86dc90f30e8406b81bd0f2a1d9c3ff805107820efc3c08371023e415c0138f0110f240f47564161885a1ffc261805101ae0e84823904b209e0dc408f87bb004e03d4754819b037a1e548eb81610f023da46dc83651dfe3adc0a28f129b733bbc09e8eb082c7035c81a814b0ffe168c2f285eb00a205bc1d085d5092207f46ed857d0b1e36e4754867703362cdc0de811f0f2a03d48eb816280033b7c21685e50bd60e842ea80010e4a12741e0904d1dc31eac756cead02aa3f4a3d5c0d702ea1eac3b580af1db71c440de4001885a1ffc02880d707421ca459b87bb023e3aa40138029033606f43ca879b0f261d9c3e081750002417476d4edfa01604ec047c13f1df90006127825504da0a2c156800111e6023c24284009db73b6c0aa813b20093ab6771813f1d593b6e82d8eda8f0305540a9813b20290006039800100621e0476f84b31dc14256013811ea017403475984392015413602883050c464132849c733211f1cec4f9508d88a617aa792cebf1e423c940ce84b30f01421e2fd8677210d4226780811ea10f3db43a64879807205d443c808ca0ff0dd40c9506b83a2093a0a5d03520d6052c2ec4d1b9a3613242c7858ca0d740d4835813b02aa3e62835cea71d2f04fc74b505f8b46179282ec25d051a0af282dc621202d415e0e88672a0a70e7c05d84f0a09f0ecc823504d880200a408f504b876e411a824c0630fa1411e394849d01e613c20bbc44b0f1d05be2d1816f0bca05dc81a87bb02f63aa68238155027e3aa2823cec702763f820b7c16f1195411605c80cd09e105be81a817f02f605dc2d185e502de3a640aa8fa49bb712fc6ed503f85be0daa49cc1ad02d905260a48927127140f630d901684570a4c11540e58386096c072503b805600a417583d08313197c0c450358b4640d281bc4c309e10c6624884f0862f0c5c852831d21b90c5e18c8317215540d613785eaa05f19643cc502b808604927efc6771fbd40a602d805d064528fe1b98a3e95ab1e6411e4a1d88e62872532c5bd23ba1642525ca6515aa0d2c5254a65868a0d045325027821e225a351c6b10d450afe06f82bf00d1405e02981fea007132423d4ffd8db61b3c2a64ff5a28614b27f6c393077d0d461b883509fd30dc40fa8350978f11e42c84b258a2a153a1a8c35111452abe5928bc7067a2aba484c059248d1a3e31d8854882312e448443c981e201840d7868e84a712cc1e4841083a7094c12781d308c919ae335924c9fc703b425f84950146006423d4fdf8bf619b241fc59d107d3f4e09d8ff49f9f037c0344fafa3360602168c4bb03820b427d6c5ab23293ea636c86cb06693e8e16d86929dd33ba43158f029f43028c1444f9f83a2095a228c1c108a221f2601c37318053be604f8ef8913b169444e49158d022452590c67d1641024606c80909837166c60d4eed8b423bb23d4c2a705a9087e121821e84db09b43378f5903fe0ab447942d18c561ea410a42c985a20b240684f9d8b4617aa7cdc04300dd3e5e40e86149f2b0ddc0f683089f1f043c13a4e67a352466c13a495981262562065c0cb1ccd28ce03e8a329d4b01ec04084a69c4301f4040859694bf153c79d854c91eb28dc52f489f9c421ccc47a8349113d3a4607480a487470e8c86b83ad20f5293e58b8a4e8b8b16842e24ddd9d2237747524a6b94d629327c5c6d90d960cca765cecb0e663b52505c37514153bde0d7839a8b8b3bdc2cb85c5035a03427c3c197032603f45964e0d80a204926dfcdbf1c1a321272fce5f17a93b9e28983da9c131c1c704489b91363b9a766c24104c5306e2dd8c1a9267249c76689331d3922fe45f86628d2b17d416d86949ef3103c63f4f7787da14342994f6ba17642341308f6a9ee34304869825d1efd3d967b290bd1eee097c84a4f659eca096c1308f709ecb3d9412e908e9ddb05ac7764f758542094a7b6c2a1054e19b27b4c2a1049d3d8e12083689ebb0d1c5694f59838e09522ebc5d7029a04dc75f4e8f835646ca631cc631d1e31da00fc01f0326065c03e8f4b01fa471c028802f079a00b27abc4810bfa0f342cc4f55819e093a2ecc5d9124b3ec44928ea68bb33d4c2ec8ebe9ea704cc09a8ed69ea30aac12b4f4b8056009c38a91b3142a033479fd275005d0f661ec847a9cd702e47354dd99bb2165a353c2b30d4d3cee26684249e673ccc5234e5f970a0e045994da99bfa165a61cce5f1b5230e279bc1690b25) (ReplayFast.packedGroup 6 0x3b7e084810d133d3b6e4e3860b232e005c08f46bd8bde1bdc35e488985b62222736c3711cd93b360b68173035a1642676c4b719d93af60418c951fe209847ff425d810609747b54423920e108a596c017004e0482547c305165925de4bb810b02122a3a75ac5511ade116a6f8c38107162e3a072c0e3074e0d940724d6f897e11ea129c43304a5283e0c980490321094e5078252999f09046f847d98202333a331c391065d0da633187d906d12a860248d6e814701240514a4f949e2a82759cdbf19452a8658b8aa09d6316fc4e248ff8cf223fa546c6bf0d922a322f0c02b049e095415685e087ef0fdc24d4a898836152a4e3c0290032047a4e0c9c1021604344bc49c1938e0424548497392e627040848a8892e7042c08689729d5f27c40848ab687731c941dc4ead89ce45aa755c5b118f9320e6418c61191d0cce36686db066522b637088ac9d5329ec21e8f20928f0dd40b641dd8e26052c0ee407380e6251a748c10f07121492742d21b0735397e33f859895870de45614e5782b60dba6edc473109d21c60fc811d061d175e340887082a31b643658330828b175c0a2815902a124ce09189329b9f126435a4db9863a11426b5c375077933b61e38cec99fb177c35284cb0c4933a633c8a0c96f319446854b738bf6166259fc3cb167d191627885a509e90a9e07982a68c7f18fc32286dc854f0a9c9064b49803201ba43ec31d10f92d0679e8cfd1d0a3cd40ab823b1e711b062d1853283bf1b040ef4207a306081a587cb0f02e104c6098917319d12cfe226869e94f729ec78d8437224929ee21784331e4d08a653d857b1691006e00d8228819303245bc8381164d2b7658f8bc307022dca563cac715ba0e2c5a04ac7870a0e0c5634ac981920e141c18ac8928f251c76b907102823faa4a3c947028605647f24ae595ca397a56dcadb07162cfa68dc143029e05547c64c95992a097c12d8f44992b3d0412e8ff2973b338c1d38cea93ef2e744d5810f14e9259e51b8b6292bf27dc4b3810d12bd27de084810b13ed27162d08f3687470e8c78a440580a610123c9c04d0f2525de4e2810d12ed300e086810b12f92b161c1838515892e460788f9a957f0e1455f4b6796022d841c08b9e968b2d9c58683811745249e59b837502450526493893302923a6c09b8eaa968714246d84b1582360de42d58de491b319f458a43958482020403d807f00fa022c7b78f4d08c2057c46c401d872a007258ac5a907ea3a92536c3f11151288633f8c02817f030405f839f14411ede03d807f0f6d11563409158816711540594a4da0da04ec80747af8df604b43d7418f831e3b32510ca21149929ae2cd859692771cd449d458181860304040807f0b01293651f80b294430d5403848e9975623a425249b5805600a417541bb8b520fd40dd8b2088d711ac2de8590905701fc040882a93670a1c07580a2935f17fc0f48b20931b1cf439d8b1492ff132c3fb497b8b76178a4b2c34f14d92586108865a926b191c32d48f58e662ae245cc0e101be387a451c73b13a121e635c82f290df1ccc4e5486b90d604344374495892a03b425f84f090df1b7c3728573117121ae36f86e31a6921768a4860e90b707645bf48438dbe3492406c23907811fce21f84411cad1efe0e087b5851e08123d5c49f14251e6e5358a4d15fe0cf45ce47978e3e17923cac71f035e1792178c6e50dbe1b8c17886e11442076462487f319291e4e37086e30f991e06656873519611dae1aa83308ebf17044624711939204344bd422b81ce08aa347c4610f2d199e371837b12c1188e00b880c87b316a46e743b191ea00b214cc51107b109de3918725032509c6284826d8e0e153a10ec6e30e2a167439442178e461c9c14241b98b563fd2020c0411d2101de1b284b70cbe01dc0dc8b4483973cfc1e6802e838f142457741bd9b06168c0bec0510a59052e26892528037052c00d817d208106763a284de8313098406c8d210f7a1ed20bfc049172105d607e81010b2505be2d5853282c70d4c451416189ce34620a5c17f003503265e48b4307162b7a003c4bb000d02be2608428811f16a429a408d974224d463e403190de1cd4435401d9e7a3e940bd8fb080373d6c0bc8f4e80030e842d185d50dc6020c81a816f029617943ff80730002046c1ba907f0e52346c00d8ead003a0ed43d5808e803b40d42d180010ffe1b8c1ba85e50bd601cc26183bd08a6412a00dc86306ea37b403985eb0bca130c02880d7074217541da8217011e007412c867b04e2006c0de80af033a494c0468031053102367588ebd03123b0a00dc27104b2023c06b87950ece006c046828d051e00c4772401d8c46127480b801d0056072c0e3840109da1a0c416848680371e6c3e0808f01ae4a22000c0d7206a052c03987ff0b4617942f5805102de0e842ea86e3000209641b9917f0d0203247568277060a413404783bd023e06bc010801b01fa451c754828b03360af40de87110f7d032606b8039011a1dac38881bd0332066c0948ea8800340d4039800101923ab2039c78100e604fc09e8f0680e71e0475a81571d7d00060b085a3029617942f5816f206a17543718001074200e40b1825f0ffe130c028904720960dc408f80271ed21e046dc40018baa0e8406b903502de052c2d185eb0bca058401c816304be00043ff852900a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d3207fc69b1419030600e8a7506f60ddc1b985af0b8628bc5d6812301822ce4533899f02be0aa407dc1091a620cec098815504763a62060c0c10ae2284432c899c8183030407d8735168d03ee27e815f0b0a203c40a87c70eee03ec399871113ee055c8d440fb9a620cec7c7873514e5030627e8c03169629dc2b9815f17aa16146988407101d00f60608a3700790396531899b021e2d82063ca5b1312043c580407780a618843f140758e723c6a02dc1e103de00b201ec707145a259a00ec37b06ee1c9c00e81bd1b06186c08f80fd007a3f842f5826f1d8e04ec821403d803a360c1bd83770256031c53a837304b2360c0de811f01fe008430d85090e4e1c8438d85e50bd6170c0fe826f0f5600f42a385cd1e0217e471b84851cba0a2c03a8feb210a3b5c7af805b034206042e5407582f6018674a8f48807b186c2f587ab0a122b7448787071bba0d8c69f401d94ea0dec7a685c3145e0ddc09180c70a6e0dcc393803d072e0e6c152831305160acc2f5801d1fc6018431e813302be25ca030cfb11f4a3e647df8fdd1fae01d40cd80fb01c612dc4b1403d9e9a170c2e080c70e4e17ac53a837b145e0ddc09183730e4a007403d8fe304e609ec13c87ab01da0184068803d056212d40728fb11f4a3f347cc8fdd1f6a3f5c7dd805b038601da072c13302f241ec83383650c7900f6072803d0267410c0998fe0807b01d40bc80f91fd641ec84290612102419402d83c7007a36e2072cfb11f4a3f347da8fbb01ca3efa030c12300c2217c492463d8212042c52e461b8a12321a1c4ce6917610606390871b096612dc841908b0c7a1732098c1810f1a1e2c3e3880b1ca20bd2063c37b06ee0dcc4b78a7506f60ddc1b987270e421c6c4d68131072e031c3998e731331031e393837b06e61c6c390837714ea26b4098839707120d2439980c71b0639cc4e440c79e9a170c1bd83730e361c841bb81310736031c06083970e0e170409189c70a12321c0de8a370dba21546a943898e4e3d342e1837b06e61c6c390837714ea04c42f5839b055e0acc15280c701820e5c3838ad90e4a0e242848c87037a360c1ee81fd0f56041c4e3811f096a09fc51b8f29134e075c30d83351a0a2692098ca7506f63d342e0871b0e421c9c1b98377135a04c42848c87037a360c08f87330e7226ac37f8add10aa3c02098c5c3145e14dc09181310e720e264d0899f14223b7c698833b071104c64c589911f323f347d28385026126b64ed899b0bca17044d6834913b2272c2848c87037a360c08f80ff1e9e1b7448788558c6221527a7c6ff1421276660183889393276438889c913320e261c491a29e9b1c9c2f24a9384ea06cc7d747118e22042c0848a9294eb0dcc7a68d0a93ef27dc13a8a749e9b3d3437f85110b7615327a6c37310e53d1687090cf0d5a439a7a1cc9f0ada316a748c3e31d2118fe390871b0c7e0ce24c8c109021a26425cac221039a09fa56ec6ff0a9d292e5258a85172a0cf457a4ac7958e2b7279ec38302e13ce639e873b18cd3b3676685968207040c0b946e98dde1ba458646fb8dea1bec5994f379b7e3242670c28f19c12d0e3718b429e4f036482e4a658b3629924acc37512b1271607989c4951b1694546487186ee21c2729c5a91ca511ae2cd846a8cd7132c33544118a76104244dc70b113506f628481bc8f5703b43d54dc98b4614d22e2c5110b89007e38d801e827304e47a9489b8dd2226a5fac2e71b912f965f28bf50b6a2fba3c7c42b0f1e129278fc04f234d0c9e2d285ea834f016c0d383269e3308e48694f17809a0f3424c8400863312fc18c4a7b87661ca246ec6cd11b928c65188a7b087210d42188f18946328c478b843f08763c7a78bd11d08823c5a518ca31223d3aa608c81130c0538de1e591d4888738dc2214ab586ea3b8a2e8d169098602e42e84ab3956a2aca71dc2df147536865bf89309967169c1ba8cb31a9136760838e3a9aff08444184ab58e6a2ad26aec5671d112dfe6ae880294633aa48964a298cfe0dcc1668d7e93ab17bc16d8727145236847938b7f03b2367413a81070a5e2cf429a84f907ba183c40d86930dee27541bd8a309e4f0cec1a4833f08c61c045738375131136762f787270f921f0c3be874f0c1e0f744548c8709f21b346ce86bd08c60d645864da18bde0424793837306ae3cd40ec8a0906c2196419f8d31144628c46d0856520293cd630888d51de53c9e16d874302121c9c793827506760cfc231870115cd3c9e2f787c90efa1d3c30783dd1152321c5d184f90d7928a616d87270e421c6c3928f2703b228a48bf89569e4f17bc5bf8611069220945cf877d06ea3bcc08489ca9e4b323c0af89f29e37324478ac15f13e932d665a8cb70d2232f265ac6890d1a32d277eccbb19861a1c6604a4d949a3bfa4e2c4c509e9171e2e389c49c2715cc61a4c2b8c4a11945eec2ad0d492f6e5ed8e1317ba15946154ebd8b5214b264acebd192a3d0a6d8c5f91b613bce16d82f89b27364c6554eef86e20d741844a4182be06cc1c091a9148240fa184c309125b1b3c23145278dbe1b343698527125a118a775c509167a14b402884011dcb0f2c2a74b738cee2dca41dc2df1075372e0ec881d0f8a372c3084c1383b220743e2887990f218425ebcbd717be0f846094ee385a60f02770c70b1a493a5609d813f1d29) (q (ReplayFast.packedGroup 6 0xc72e496f800628da4b3c00319c920b6001882c8e9b000c3a641eb800607aa068c00301a125960019146805b000c01649638006450a4aec82f10510da6120836892a7411444a494f96ee3a2a4a0c3471d1524fe16b887e927b1a0404f828691930fec4648532926b02a4434804b16e524ae5f08e6317fd249e0018519178e00b21d5c6dd045f000c117427b875609ea492c725124d248e33e916a87d30fa475e4337866e3382490c003022e3cc21a7c34f06862baa48fc5f51281035614e80d485a30f14168490d86e20eea481c6790b4a2cda463d0f3214e18ac88042f785b20bda460c3750781215e460830e901f046c56186db0a5d019633d866c8007243432c880f000624341ab8857118d000e486890300060cec0328d31123e159409689210ca2391c49e492180ca1cd43288e47127d247e48f87351241244e1f185ef1b41241604582668007243432c80031207240c39a890491ef19dc39448ef8b3a2dd2475d1e10eb63f3a460c6db0a6522ae33f86668a831504811488b86f6027c340828890bf3c840a0902c90b313ec37b85ef07c62172407c80f0e72203c3a1895290af1cd446040dd8bde103c3078c8b01b90c5e18b901a90ab0c5c80d83151ff1203e40788f6902b1504810480f8e6a23ba400c0511bfd1fbe1b883c08fc7086c49a47db88ca1894156906a8faf16ac29a44b18e66325a115c4b104551f1e39083c08e631cc488b47ab84b63d823d0c73318191e36455894e8f1722ac4ae477991f63582374c6ed0dd11dde8a18532876338241d845418eee150429e910e8eef444429f9118874f1cd465643a58eee0e941d390068eef403c1d690088eeb1ccc39d8c268a33146428b802c895f440435690d2895b12bc25884ad22551d165d0868f8e7231f226fc4b10d5a137a31fc373078116d62fd80ff185507760ee802e836f17ec0db4295a28a327c63d855518b509266498c6d0b6a32ba0e2c1c5052a0922265c4cb17820d2455341378286422a09ac1351dfe04dc74f4135826a05047e0414d9f26403c0a68eb68c7b190c3bc83308c6301fc47540d581aa001a2eec0b9019a13d22edc5b30b622fb22e6c6e30fdd04ce099916c8b971cd44c245858c0e11e4243457593ea1cd44f8456d98f61cd463f45698cb2342a265c34d12c9128e5d587030a9912261bb81ed0621101e07984f4875714dc6f4856117f106866608c9119760684614439b996a3bf21acc3e51ada359a13dcde917d615dc63442798a7614f480d4273894a176c25141b783e2397a0d9c5ef1115068e211864682af0f6436b8b20803b0dec00e815704f2068c4ef801d02ae29d40d18279080e09ec1b9872703662dbc642815f036e2c5c42b8c430aea043c13987d70fb620043b787750a46295451e83dd0912020c22e8995183909ce0af8f3d194506de39381b706b2041c1394359990a057c13a87c30f961d2c3b78171075646a20dbcc8502be043c7c787c30f961d2c3b781b683671d1413c41a384f21d1453a801d06f61c9c1bb827b073609e420381a313ae30dc5b4865917de0d242b88e910caa32020d1c7270736068c4cb8b5b021e048c1a481b31f5619641ac8b4d1dea15c442c41a38346057c0848349152509e6203827b02ae007453a837b06ee0dcc3938279174a268c5dd8bb507362e6427e810f099619545d944cb8bde19645c483e316fe148a13cca7506e60dec203827b02ae0ddc3938279175e26845d4839b172e132c5d385690cb22e1a2b4c5ef021e15a41f18b7f0a49132e13c8a7506e6055c32a8bae84f30dcc13c87410e4e0dcc1bb837b04f6132c1cd8b9a8997101c1bd83730e8215b44d48741021e468c3fe880710161ddc5a3815f235217746fd4407803a0ddc1b9892306ee0074495439b8a122cf44548add0736271c2268f3a87371bfc1ccc5090a9909ee1b9865104f3007468c41b79e7a06dc6514273967a310a0d1c74313b905e6284817882f722ec13a41798a5a09c408181c682af0dcc00e8d1c820b02448f991fe82070f2c79d40c7957e2d4a060c1d104fd01d60b9810500521c1c0818a2f019a06b45b581ab0c7e109200ec37b06ee0dcc060801d00ea1cfc06340fb899611ea063c1071b06068c39c8c5f021e27d203ac0c7018205e41c082df003a29d41bd837701f63a8c19e82f50f861d2c03a903e81f71cfc06040c7818203ec00e87390e7e2cca00ec0fb018229d41bd83770e4e055c00e8ad1018e05ec2f240c7820e360c063417b8b5e296c16d89891626057c698833b04ea04c43e1874b07560daa00ec1571a620cec060801d14ea0dec1bb872702f2194432a85e50b5e170c517817b04e627cc4f489e513aa19642b889ba84e70e0408482750f861d2c81f87431e4905ee4be8a9d1482042c0838d8302f5070e03d827e82f705ec54a41a18bea1a3a0cdc72709820e6207dc37301f6342a095cc031396042454a40fb86f60ddc390871b01f606f46c1812b0303008408f40fb94ea0dec3938377003a17942e18a2f0b5e05e4060812302ae1d0c79289f3157203ec647417b9876272c0af80fa82f303040ab87431705055e39c80c082571c1c28481bd1b06186c489854d15ba271c22685c1146e1e82060c0c10e361c841b9837706f604ac68541339e76354a095c61b1b0606f428486ff15ba11341e5854d1e7618c484440c18182) (ReplayFast.packedGroup 6 0x2bec5608a010dee257466741218bea1a1c1b4408586ba1f4c4018c0f136e2ba45f48bdf10a6042c09680850ffa3e442d785b90f9e2fc42cd81751cda04841bf804f127e28ea401c7d317ce200c4e8810b0caa31b44c2c3e31ada22c2401c7d306ba200c4c2812d0ca227cc2ef89e70d224062401c7d317ce214c40187650ca2195427d887b195e3294379c6f31b312f9e6188c5d06ba2bf4096865117ab177c555901880230d6c5ea8d2517b60dc423183090d9e1bf418585df002222348804bd59a4a2f6c1b8846306121b3c37e830b0bbe00448808b03181d2f1e0a5920b0bd1135626a8c24978310fc21c90ef1d4243da5ddcc67194216e46414bb798c23aac6414891819e224248dc91b156529ce1cd8a72935f3c1c21990f29237246c488891d86ba0dc44b58eee907720ec188448986e20b3424481ed0bee2102008c04f024200a421390f30caa08cc20180108fa70d741a882e10e021f4a27bc7151239012e02581ba814339ac2f4404b91b20fd42d4867d1eee353c0258003135e028405e80ed090613da5dac50b107e0f342cb499b99ba180c4cd4b99911624f41508f9e972f028427585ea850f01fc03d8286960f007410e491d8cfe1b8448e4ae185ae389256cc5f10c1e39243494abf87ea23ba41fc50b1b5220fa28dc51b115d266608c811313312abe5708ae694e7177c8804a0d8c3634624efc03b005d105e3678bb5082e262a4cac7030a122e624a8c10b021a25c21eac42707aa14b22fcc5f915b125061b98ef089bf039c26f46fb8dda1bea492c71b124912c62588d5e83d72c540f549038e26240a467c33f119d007e38c801e923f14347294189851e0622228c05d08a11e7637f8eea84a700dc129425d856e097214ec79d20ad001e14e8006868b0d1455748859056265237bc6f7123d199649e86651df100460088f069077014442042cf8e7a2eda0d1c6cd0345025e3408097059d17de0248043172a08f2163c289050e0b1c12b450394e611f40668129157d0a6e326829a822b045464343538e66283214dc35305361cec3298d0d0af63aec38587331a6a2cc42fb8cae8537221439d8ebb0c4e1c2c4a08733122231f45c18951166232bc4aa85f105be0d1c3868847108a207441d8d77115e140c01f829a92831c2c2bd8653133d2216684835b0e761c2c4908d0d0e6634945988ba71b0615ec1a38b9713bd17de442894086a70b843828353229914061c58e3a822b0fcc1f3811512c6232a191c5a7141603f483f429b8f9e04b451d832303820a6c10287a3001e17dc2808692952b02e454a4b05868e357256fc6ed0dde2c12566c50d190d2b2616c8acc87df0fbc2544a53823e00b41f380028ad715ac2af8c2e8dd7005c0f08fa081932b24064434b8dd62c1a1a2c34b06820d14537434b95be0d2c52949ab98ca152a3ebc7d71a5626aa490c7030836243a08bc11703e6078c4904bb58db6153a5d9cb190ad62c0208bc379053e0c4408b898a92430de4490898b06150c3e171830e8c271adc3094bb183b2022c7b04b078dda1bbc5834ba78b76417a407c10f08bd14be05d8ba683d716ac08d8f77101e14bc28781ea975f1a042e64ba99cd6179a075c0eb174f0e7c6b54ba5869a295a5cdc5c320bd2e66508841f0a9d2e5e1ad869a971b032c1cf4b8982b6020c83f4b87809a282a5bfc12316812dde2cd8ecc96eb1ce45df4b478e7e2d1a5b7cf0102412da628a8a5e96b7143c58b4b538e1634d25a6c5a723292ce6120815f20a12cde43b8fe91a152cd616688c0965b19fc8bf45798ae615e46204b1783ee079401643eb931e299423e43b187d60ec2589c4d10bc52b76454859d15ba1532575c6e10e2617ec7944add835e173a52fc70714bd2b662fe813293230f9c4c84ad5989a184a569c59b0e512b2e00a80a4957f20fc2648a72952b0dd42d08169141f283c052907e9527381c01745c78a22171a53ac1d3096929ce285859d14cf3b3407e859694bb258c36e4a5581723842520c6e30dba1c642974a3d808614ca51bc5910e3e1b72517c049051128b600e8286822b047408a417d82fa14ba508c1bd0802186a506c5671c25108e260842293ef06bc06849e992ca17aa4efc17317063c9482a417381fa05ca4eece851e7d276e2dd8d8e90af215c13a4115822a00b24ecc35505a60efa4b7c73b18f111d62de859108d6225423a84771aa90ec64b783b08b672f942d985b917cd128e251854a93af0dec04f85ad0325275639b8bf693970b3456a8cf089130d6c244499f9a1a39d234dc863133e322234cc6990d360342063c0c715a6031c6f88b34818f031c1c08abf15d927268108f13027641ea4ddc08b02be36ea0bdc10902f526b63718fac8d534064354901290af057c701434f92c614ba0fcc34f1eba2e320f3c3770a66215c287850d03f2079c01649ab8b56065a430c2db10c108be11784868017002c44a49a7a36641fa49ec37b12792696077806e83471b5c36d81a2861f2cb4187477785a6265a001c0030eed18c600186308a33000c28c43b180060ec24d1c0031e3d016e001805a807b000c01e49a180063aa24cfc00319651f6600187d88c07000c301499d800647ba153c003054d266e0018f089333000c565499780064a7a4cac003210d06e600181b88593000c16445c5800617124c8c0031d71262e0018f2c92e7))) (q (q (ReplayFast.packedGroup 6 0x119c3bf87f909ba3d1409e888283f3437c09e907683d740748008fe7192a197c1d28a168187030c83e414d85c62b840f54135901a04446988655022a0e5c582806b0b4e07e418581970db60b5c3cc88cb03d604d40a641f980d6203408881f9022a0e5c2d38d3105ca2c1432a810702360a7c0eb82e3028107e6496811083d70e0c56380c9011a21640634111960a02942ef806b022a34241cd865b03d63424572839721ce07e415485712235030e873813d204902960358787014a22cc08b40a580d60294185811b101a1e1c32c829f03ea1c4c402867907fa34c40f18f95160a181c1b8884f101a1e1c03580a5053e078c7ca830b0e26201408881f301850b964868b911751030e32c8d310cf2169c06142e387062b1c06383e30a410296172806b160a1b642c0811700320b8c36d880d0b4e2c0c0f681f5060202941ad84790f0e1964465837107fa0f6a20bcb450f5225ac158823c85cb01ac4068d31160a1b642c0811700321c4c2d386e5082e23dc32d40a5860207b4172819706b6064405280b923652aae5c885ea873b033c1ce462d8bde18b464586109297252c5558bb88a430e0c046855b0a41178630384718bc211c2290cac70706032404684fb0bde2b54290438196e22ef41c08b18968b02ec05e86a487b71b6c36c83db0b02045a58ec2331461252e62e894b18b12c0e184878695ff316c3448c5e936726cc1404ad795fe2c0c6244ac1958232bc3a18bc295831cd45ba408d968a1cd4046438396ce2b5c1c1838515812c1608a8b78909f11e428b83da855b19e442782ad08c92c0e1ef83e318412bfe1f083e31829136689f84d8938b139c33c916a8f5b2714629406b80d60e8e08a856885370e8c84f8f85215a435c6a687ac80d701cc486806b15fe08cc14d4aff901a01cc4868afb81e23e7257cc7430e72303a569c12d18f5293688a90c70cbe446a111c7130445262e38a8ad2818717ac2f28e6b01851e1e08a8d0a8187411427880cf049e030a0a9d0e1203e04f483c4141949a05040a9813d1d6d05067f381411d9d0d6e4c585e106b5109621287871756033c53a45cd8e2617324d7cf130866443a4b5c2d51b4d220e834907d0d5a41e2406c11510e50dc62148f5510190d6e36c847113150c4612788b0822b0d6c08a837112d60c423f7c47916ed058e2638486822b0d6c3f7822d00221b948c386d9135e1b6c171835b06e2058c05f81150d9e1b540d58b6f00da01ca250ce93194e19820d5cee311820b346a488c10b4e2d3466581ab035e064c44184a10bcd289611683be943f08cc22d4a018736221a4e9c7130bbe08b401d447188e2213a4e6cdd90b25271639b8c3c8b6336fc7598f370b6231fa4d7c011133b1964692490d9a1e01bc0218310920f09fc144867b1f3d240e483854e90ff00a45b4401186e20d6c1e0822d06b61fbc48682cb133a00441ad887f1206170c7fe490d86b624324cec35b1a4a34c400849938e2635ac44085db1bc5261e2f585e5130b03cc81b4969a312153a08ec969023a10cc21e910c92d3441c7868437220916362c68c2a92bb1c4c3008b42927f287c2b88a26923b14b4391859892070d441cf4011923a0042420d03319ea3afa008c01106b620ee34d8d2489b330345ec84d917f100461ad8010840b2384102828f21b50476787842f1e210046008837100e63b8c08e480d885624fa3e9c42b1a2a23ca19bc489165d087e10f833684f709ec6f487d2899f16a4253430f8b4645fa008c01106b620320acc2cd078103561878159099e050c8088f4701aa4062267cf7f21e60354880415982b20504816903901aa3d22187c30f214e050c7fb430f82b205047fd42a78e6a30c2059c67b19e100461b8801106b60f02008c35b00220dc4166822d06a20c3c41d887f06222dcc36786d91ed2210400c84cf01663bbc32d40b381660b2c1698651133e28c4110895d054e240c82244cf8856133c243495d89de17744e2899d19d1030e27884c5133a030c117493f9a2a121a48dd0b5216610bc85b48b199fa19b2249cf1d09263c8a156c2ad049d21ee028840280230e84176801112350a6e42083108023004414d835b1fd21cec3998b31160a31f240bcf65236120361b8880c85371c2c14d865a87930f242f2401180220cec1b8887b062221040218072854f0a9c40b864690f7004419d823300e5176e1598b8c8b6716cc5f285db17f5214e26185e490071cd461445b998f632342dc8cc2823b343c037811d06211f4e2bb856518d11bf60e081890f691bde33e85cc8d231d04635435d8e822c6216fcbb717750216633873718f900460088ecb1dde0d7423186fd1daa177c1198085160640640a18f0a810b02145e08f0a810b1a2455586910aae31ca008c011010a267c1ad82de89131cd459942df80220214539864d05be0b841b4c70522990b7e80a82df186604b457f42df86d204b416f4369930e0da458e42df93a60da46374121935e43b2042c651024202141ae87d30bbe223480c8175025a3b420bac73515d9048604286510caa0d743e98489024205d437b873518e105d632a84fb1d1221ec39a8b1e82430d7424486510fa6200c0ba8af9186a2d641c582df024105d609681749007177c5ea894b20311bde458881b0e920da44e68969199e264a1b4c10b130904861ae8651091230b40908a2482eb) (ReplayFast.packedGroup 6 0x261c822852f09e10ffe166803a87b7142c54a816f141603ae69580bb01d50f5e1bd84f687a3043c1e6c8a5180e1c321cac73b0e1634d44cf88770ade0f32077c0ef051108a60d785d283bf305c2e940e1938e140a067cd09074201ac306870b019e096433f8cf1145219341668875082a195c1e88123072a13bc114873b13823a9c7ec8fb91f7e3ed4070803503820a3c0ef82c2872b0f4468480cf0cfe33c443a82cd0c9a28a420a8657047a0cec1b9806b0dc2262c39d89c1072a3aec38688470f8a0c6c1eb889705ea301457e43d79522468c54d43d19a12033c77082cd0c9a19fc1b986e1061e262c3898f570bbe277a067c657019d0f3639983cd13e62cc4423810f1aad0d0603588f8819f0d04067838086972d4c2b7899e8683033c035873b0e66317461389f316622ae460783df05b20d0440740cf819e195c385857b133d033e3858d2500d61cec75d83cd019e195c326834a879b1ccc3868b3106822ae21a5c34b174e3aec423884b0eca0f344e889f3136e279c6cc89ea879b1f14385873310ee233c598434b9d761c2c39991b112221dd443b8c8f13e62cc4045834108c21c344238783091a134c7ce429d869a3b22067cee1019e193432b867716e63424370829d231e0d2c4c5859b183625ec82289468697195c0678b730c9a0d2c14ecba70799033e3858d250c9a1c2c384865716e617ec389806b019e0a7476586e107f642245be429d8c9a0f3476540cf8c9a1c2c38486570cee2dcc2fd871300d61b8414e8df9231e0f442cd831105d602ec06786dd09e216d42c585e687a3193432b8b73053a0d2e6fc86770bf60a6a14ecd090c9a1c2c384867716e617ec38986e1079a142c3ed847706960cec14e8fdf12fe45941df429d83a20a747b483be869719341a5870d108e1e0c3858b73079a1b8438987090cee17ec28587db08ba0f74399873b23621dd424789f2879b19dc0fec5a307da17ec2c683cd11e607f480185e2879b131458943c38e7615ec2b38be8875b1cf439d898d06822a7a1d5d18f1bf20ffc28c87ee818f0234063840f01910e9623988ff18562d142628272842b07040c48214874727e44b689171409028e4d980a30176095a1bcc7330ae60de21cac57b0ae62f7a1c0c7330af615cc5f143798e7631721bbc56f08190d7e3998d350ae60d7a1b8c92113290d7e39d8c5d129e1dd21adc71307550cc62b38c7c863f0f4418641f383e61b7218bc023004a182a0f9c1d512c502a605480a7002a07ca0e2c68b240e0712186d17713010c2e39d8b7a861313bc87c404b957e012a183c559187d0c0663b8c9d0aaa315a17fc04d058d01ae03588b50f0d0bf64b9832685cb3de46084219901615720e9c21903a601ba171ca6708fa37f406681290b250b56207862c854330cc628840f17c10a7e56b892a85370c44067858c8427083410783108417251443688df111e242c1ca892883f3144c48141f5954217aa0f9c0b902d907b63ec854c80c301847af41eba116078e797813b2071074e4098330833703c411e415389a230aa0a6c73b168d050e33c85cc82830e045628ada80d701ac1af8786827b30245ec846117e504d602880491389047608e8155027e3ada08ececf02863f9a08bceb101a104565d587eb08c90446067821281e731fc0968b3281a7011c037406b8746045403580c39cf61cd4052c743171d01ae582811500d60e5c1bb80d303c607d40f980f30186177c12a865b1a6207ac0888403079a0c7c0528a4c822304540358b0501a607d4079880d0cb634c40f583970466045c0cd8428818703cc03580d305fa07cc0fa81e3160a04541cb83770e361c9437280c30222342c69881eb0466045e0f68135135d044641a811707f903ce06981f500d60c1c582880d0cb6230c46540d38f0e05344068787160a034c08a80f300d5029608887430e6a0292088c7450aae255a079cd311d420e5c09e814101920234207856510be43ca069c787029a2c1407985df101a1e1c6988655022a01ac1cb837706f21c9c0a981eb01a6478c2f580af01e2179411382390f76130c14d84f1090a04442189113062e047455740d3822a01ac1bb8b050f0e19544068d3102a607ac079839701a602bc0f681d3158107b68828f0d087244220e9c5df026a0f8c4a5911a81e71e1c079814d925a0c32079c80d0f0e1954582811500d60ddc1bc87270e4a0bfc0a98aab01e50446882910b213a3e0c82c90a920e6017c3d240f39a6207ac1cb80d301e6044425a864303a60a8411e4111882e13143048c2a81e70e5c69881eb01a6053425f80f30d96118a079c66d0222190c27880f3047904463368643022208f20f5cac701920e0c489808c829b19a40a6841682a71c942938c86829b19ac67e820b03a904f63938aaa826b10fc2188f0e823b41d486a83ad21b903fe30080ff1a22189208bc4030d9611c2061c4250186181c1b841119eda370416a80f30951034e08e8429084e033c05e802b12d5030e5d5842507ae107461540a597462f0c5cf8913179101ae035880d014a24bc08b40a5822a15a408880a5125a0c2a052c111014a07b418440a5822a2c1405281110caa203469886e5026a262c083806b0236053428b857d0786006401585df072e175412a8683090a11bc2358a6b0852061c0a082390d3a08cc48680d302a612b406181eb03f2)) (q (ReplayFast.packedGroup 6 0x45c4b2800a845f0394031886306ea35ac448835f20be39c40d784ed08de259c23887d7105a05ac2c78119045d0396031829b01c90c3e0d68952853b142c08b413588e20f348d940e580c6218c6b5808f035e0e7c1af80bb05560acc238846f0b1e0f6c2c2816b090e0464304802c811f224444a895320a5018e0358733053a3424035870b1a4a039409a86e3011e197439983950d020dcc187898b00c61cec2e6406380c625f45318a9d02be1f4411d8d7a872b23e404787330e762cc47438a44826b0f44047870b08121bc43998135072a13ca204c40907a32d4c47c808f0e66423c39980e50ace0e5616c86ef0be2409c1e887c90f861d3c28d8692811f1c2c4888395011e03941b98142826b26245d983d11601023e770839511f23a3439980e5236219e42d48c1303b216d439d884717061c3444483dd0c36023c2b18135172e3ab22dac1d90d450e56770873b1d76039444e83948acf2c0423a889d15d9039603580e486ef0f8c1bb40e58eea3424399829d01c914be02787fb023d039639988f901ca3b821a3c2db159103961a384dd03ae1c2c072437d803a0df2051c0a3058d148e1f2852289bb3424030c0611dc105ee43a8a1308b50186030835102f60de61a688f886e3263c5d589da82f70dc41bc806106aa0d44050870b0a5e137401e88f90e661cec63e856702f514be1bc806106aa0d4428988f90e661cec3ba91b1176227ca01ec5a30c362e6c0de8b3d07ce047c010803d13d105ee7608b8302f627ca1bcc06106aa0d44091873302560de47e444dd86aa0dcc1668a3f1dc61374290c96104791376166887500de02cc13f80171ea10dc6050896e80c30284030852f06e201ac26e873b10222b7c2e28c6d0efa159c44c44dd8a5e0d1e39d806b068e149c26e87330b99137603588f4868f23d41a3873309ba29143e4877d03b21d3c42685208b2b35e447e452f80d616542da40618e76018403580a10a5e149c47a8733195e17362d18ebb09ba32fc59887c90f860b643a78ad88a5f0de403585950a5d0d1e1a38ba48b8b278c55288cf163514be0358df30e1a211c3e287330e76137655c89f3122e2cc2030c06108b301ac2ca40618b6a168c03084dd0bd6168c22988a90661018603085b509ba168c2f584591305137605084ad8e16196a1d1c9650bd10186050806b047612b403083a306631ccc39d83308747168c3858b3d0c36041c1ee873b0e6621dc8d88893195d077e2d181af0bd6423427288a903bd01862568df30e1a211c3e285130e6614bc1d184dd00c112b61bc84ac8b6b02841bc806b095b0d7c25643a38e760e8a2cac733053916362ce8bb48b17167441f45378a6e1bea1f4c72712490ed628683e8854b1c543899189005e06bc1528ef7076a1b543648a3884531c6438a85c90bd61c4c2738e07005e139411440098e263a14066839704221a9c11080088b03013c2fb45118a122b721f5c51107d5157603587ec8ab31c5451b447d88fa249a2aac21b172914be6f9870d108e1f14399852e895b1ccc2568c4a89bb304c26e452f93ca2aa44678b1e88eb15bc1e840e59a6a0bb41f28615104a1df4072411790c6169c23a811684ef28d413b435f8e161cec75d835e8a4f1b8c389867b061d148630a861107ba1ac430d83310e1903961b680e505f5145e2bd88ba8a27236c7ce450391aa23f227bc3e50c2913764be808b150d12b64f283d1155111be2378470891f15bc69a447d80fa02042ca44778e762702235c8530bd5028e02480a282f3168c0bc43c389fe3e8a050c0a11a110e0636b899902dd028632b80a0853739c44c28c88819f14240e382711e7617e41f6891c81433b841c0846b05360e0405080cf00d60f0c6f483550c9a350c19243c380d602841c080cf0786193419443818702028638580a11a49066e2d58119032d02860cd846b014111be74783cd959607f20cdc0a1059a193438583cd0336028406782d3059634941aa88631a920e4c068847108de170444a84bf098217144ff8e8e88e3169c1ba8a0e88df226c38587330e762cdc4888d35133e1dd465c8c7d17060f7c34a44678e661c2c23343cd81420f34770846ba0be26147ce43cd819e01ac385873b166e34d44e0834d0799119e39d88771a6a0f444f9442581c223ba050c64d01420a6e14d80ce883b0d541df40a18e16349405080cf00d60ca444d873b0e6627cc55c8b83069a05ea192c509064a2cf21d5cf57005d0ca66c18509064b271c52f40a181423b82191c3550479028606780a105370d5446041fd8b4e0c8c4d340a1819e02843928e8081430a6c0cd80cf0b321b6436585ff01420dcc14081cd1ea21daa050c29b064a0ca40fe88db0142029a0fec19b0b3217fc0fe4329853617e42cc4325819e0d5414d819b0b321b6436585fd0dae166c1718335044e052214dc0cf00d61b848c7829b06ea169c4608d6b1c360c941948e0d142a2e1c476429b819e0eac0cd88691bf207f612a881683373b842fd8b730cee1c4c06786e10536168c1f8830f0c9a0d540fe850b14ca084c2f285bf0bd622140cd84f083fb19dc32681fd16e50a6e067829b082f0b341d5c3550c7d0a6e33b87130dc22d342fd8b731056033c32b864d1bf20d54109829b06220eac16580470479103619d869a83570dd40d540cf8e1634940678d09191239c426185a70cae) (ReplayFast.packedGroup 6 0x1a344bb40a980de0c0c51e408380d602d405480830caa227a05ac0b50c9a020a05ac06b015201f4041807f1452195405a84091836218c415834b00fe01f422140b58152020c32a8021002602d4092811f11b20e1c43186570696127205ac0830cae02a400980b500de0512041c0a9010624ec49b40a980d602a2221c39b0bbe46dc2ba833512222ce458543b186fe00ba1d6c6e102cd0dc61b88dd286f311dc3884371892610dc21e91208543271c3c441b786f207c432b867f139628a4106820f04ae1b8438985fb036e24541d8416b80b609fa054c0a90cae02a432c8083013502a620480a9067605ac32a83710b4e0a821b8c0a902d60dc432a833b1a160de633f8373059a28a45108a3f1dc61bac50981b71ea10dc6204816b0caa0cec05485a50543342c14ec67f03e21b8451489cb1a0245fa0b5c16b0106110c265416b81060d5c04dc3ad053902660f880a10cfe19341668a291442272c24e8fed0132083410785a10a32273412b816b0bf6026c016429d853a32b2054c37901510a761a68aa484cf1d7c06842198b4627a20bcc5fb04ce2dca054c48708de0cec10c829d0cae01d634d8d310c9a05e4388812300ea15d41b884a7168224d4054839b0bbe2c2c1508fa6894f46dc04583f99006309203ac69b0c9a05e40918d310e221b842d2867d06e209cc1cd85df1a8e1ca403a8fa7161615d4150c15f066909ce2d2867d0d3617ec575827307f230ac54584910bd50a7610c833b1a620a820a1c3751a9219540a1829c88f3047c01385628433086432b82190cb2020c656865901060eb639a84a6874b1c4c33b8b4c8543020c3c0421988de0cec23c86550c9a159c34d81231d961c441d287d31faa0b941508219126a2d048db899f0aea022c1d643a58736177c7ee42198cfa16942fd8273074a30ac61c845d0a3e1cd43fe8c7b191a16e410c4567867611e4326846f0caa159c0a18d4906ea0a7614e839b110e1bda2b3c4790caa21dc237833b08f20e04289864d0caa15ac6088a4718fe32ec4fa8c29081e159408485668ad70e0428986550c9a1cd46068a4318f627c47578cb7184a103c2b2856781162d044e384271f110e0632a864d0cfa0fd426a8a8b084e159c1cd85df04aa0e0439a8c1118fe32ec799840f21990e066068a4318f632dc5c08cbd081e0e022b3c67d07ea2a2c2fd856288f3020c1ab8aa7195a1cd423c45638426198c188451b8bf622c2253c47915510fe62f0802d162e0fe45b943d9876a055c5ad83d888f30d346584381848243321b5c61707010b5e39a89d082cf16b40b342679bf20c4204dc67b08f2054c04d41638c021a6406881630c8d020e2438409067601ac114844305ae23046a48159056e0dfc1ba85a710ee46dc19a81d905b6129c779810714160644041815b04ce2af41b544a78f921f0c0c6874b04ce2e240b842d7890e0cec0ac82d688fb057c0b84335970a1cd45c042d7888601ac114887705ae3abc39a810913e90b5e035833b0812110c43b8229236e0b5c69a83350ca607644cf83e30b290cd6035822908f90b5e0358877236e0764253870504220cd416b82f90f921d3c3828211066a1b6c2d18db30c29129e035847d90ee46dc0ec847d0e6a2e0465b85ef094d11f65c2847d197505661b981588813102424344d98e6a1a4226ac9c7123d11ee3528a7508f600ac3038310895b1c941e044a7956e39e479a442188420a6a0b7c5ab023220040b7449d8b9216c427783db04f644e2210c11907e605ba194c699084100f6035803d1b0606f41b4811e84e719e405e846d09c609ca0a1c52706ea050c14ec8c11a922ad41658393053a04d201ec69b007a0ca216ac1d905a9121e68584438e0224620d9c3e1088606ca23fc819080214c21b4c2e906d111f62f78f3488df1024439442b88561e3c253440d8c0e04ca204c3571a490f6e26c8c9f09aa30321e8c1d113650f3657888ff1bb6287452a81ad0c610b961728cba875b30642078c2286971ccc1a54395809e07fa1afc6d50d8e11520cdc09903350d2e1a688a0840f081c15e4025802600942018ea4838701fc0e1406d813207bc03683f302320152183c2e7041a0cd214dc991037108be14081cd047908a6035837883bf027c1bd85ad114e077c0c941ab834634220a9c15308c9068e035800a81d715ac183409b8b423bb423e400b80c6026c206800a81370eb4005409594560eea005c0eb0dc6018c0058ee1012a39c424e849f003e2d3204ac0eb1dc2018c371800b06ea227404d81a3169a025415c82371325068e11480eb1dc2018c00586e30e2e06ac30d83750286227411282371ad622442ed81a3190d08a6770800b113a18342564095812a01ba04dc1190135077e07e8e0c81d703ac770409581e2025208bc6c913c103ae031800b0b5a03ac04f868106ea3e1c67840eb8016018c38580eb1ce2139c1a540eb91f203ac4238c13236103ae399870d0dde16d4504408f84ea36740b8400b8e163494031800b059a35ac047835f03be417a047c00b059a018c6b58891011e06bc1cf80bb01cb13c4738400b80c61834005868301ca0d7c4d6905f0da608a46438b9b01d6007a072c60d00161a0c031837506be26b410e80e508fe00bc0d791c308dd039644a808f1525002e03185a701ca08bc16982cb08e2002c09a81ad0bc9002e2388863152a)))) (q (q (q (ReplayFast.packedGroup 6 0x47a080c123023e040429641cb8af23d0a0dfd063214e04fc7fb418f831e0db20cac195047e395a0dbc9511362042453c40db831219fc36987130d921b4436a87150e3619340f885df024a002401781cb1b9e12442558289058e155411c8237037e0ad482491d30752489415c80db062a20f2004c6d50d920ffc01d83970012280a0c4c67f0dc20dec2d6809f08aa456c1af81170da2007c0f8812482f316ac08d81e682db1b841d24163996e1cd465d41258dc2166438b86dc81ff177c1588415116102f6041879a80eb049440a4061898627da01ec42d01523a84057884080172cbc0058b1a80631954692801b86aa01ac389821307220e4c00d80551a6200c416987770b8202f401e83a30cb500f61098393003601ac389805500620b4c3bb80bd06aa0b3434d83b3072219dc32b807501c2146c1348060806301ac389801b00aa084c1c88355118200f401885fb0cee195c32681b7116209cc688817880630d540ac8030817b1c1c07f403180d61c4c00d80550e0e084c1c983910062034405e80ff8c02084419440bd86aa084c1c88393003601ac3898055118200f401880bd01a234c409183790cb603fc3218189047903fe2e088c508321c8c60588b0817b03442e087071a62344405e865b12ca231420c8a1f0b4a2dac1e78404817b08440b1403180d60d54460871300360154109839307223b8c39385eb017a1c1c698806b12e6259407885210e421c94389866f00621fd414c855c8063005400c816d183611ec6b780fe8037218c009806b0042047c03d807d06aa020c00d803084270d5451f83bb0e4a0d544188f8b1afe084a0bac35516c5030e46c83d88023030c0ba821900223a0a0bac21901060cfc0ba4219981e08643d042558482093e62a82748433303c4ea8255136e2be45c5801114fa22d457482d9049e086446787c30f9e28ec769820684ab39ec1b0869a849f303c45a8ae907162d3a10cc083067e2ba20dac109036a399a107c241117e09d2103cbed0e6a2fa20fdc1fb03d200b20fbc73314c20e2c52c4127851e049a0f2c6270df906ee0cb819301fa40aa0b9c05305fd059e03d8081094905460418ddc8293020c1a2414583b221220a1c4fb0d79038637080e08273007420382888253176468d81290272154a094cd1b1d2e3a6a08ec11d1391049613c854082432ff439a8c0081cf258c29840e18cfa453a054c429084e02f45a4405780ae048204cc4c50d490156055865706aa020c04c80e100aa1a6c054405586aa0384055809900aa237409285a3037602840738b9107ea1e6449141258c42321a073c6e106aa08f4050867d164229ec0a840e19c3a02aa054c123043102661aa80ab00aa237407080830caa0264765869b02461c447e4409986aa02ac02a88dd01c202642d18afb0151038632a8355010609ec3268125028a29cc2fd83cc81330d540558055029219542d1829d11ba19340a18381013207940fb822d0c32187c3108fed000604a423c89c704aa083a04cc3550c9a050c32a85a311ba08f4165809901ce3dd407040e78bf619dc18888c9212902662d186e111ba1b0430e8a7b065d015611380ab0cae015405586550dc20d540738ecb02460fa434d809902e6086c0b380a082e70d541088655010629cc2fd86770425039e055817307b2039a0b9c21101560d540a485a3053a050c055820700a9038607081730885088633b851a840f271c1aa81490b460a7432186550422088410d8fed070204a410383fb0a52187430b8479041f0b8c221420796e6109422141498caa0d54041827b07b204961ed830880ab02ac32b80ab0caa0d5404180551d963f24092883b08ed049632a8ecb0422083c106835501061c4434d8a730bf619dc188809981320b340f8888a80ab083405581250b4601540a481bb8376028202ac355015604942d1829d0422050c1aa80ab024a168c14e820d04421074195832d0b461b8410d81bb0a26015430b83fb14b9015602a8002829307dc1a741258caa0d54041827b07b22df40a280e784360282055c355024a081c127830701560494103814906060e441c9896504720d5432c8083118208641aa83a101060c4c3888fb71f7a3f1c14780e70312096415e87bd1a42049c1198fb283130d540418fbd1f6e478c5a0828f01060c4c1198fb30312049a183c14910610c0e1aa81250d36081c1aa808312650526103812506aa0524127c69b0245052611383550291086623b83531f91081e1aa81250156081c19783910431081e09280ab041e081c10cc3930431081e11089d906aa1a6c1038a3f1bae08341ca8211041e168c32c8fed0772259406881290c860fbc1998f8b14ca22c40308442840f168c4658dc90d9a143c1f9830714a505162e485b121fd04964ce80aa81af0d5451f40ab815608e4055812506aa035c1c883c10e4e0f242f540ab824a0d540a28705060e035c0ac867304220e4c1c8820705a61ddc0b18fa901562f1c2f487510c8d02ae26880aa8413424c2ba420786aa05643828307042208f40ff804f029105161ab865a824b0d5c0a240d786ae09ec1aa83a101060c4c09287991efe05141c8907101ae196c313870504220c1c853820904b20b34869828f040d08261aa83a101060c4c12790c1041234843de8f271e3105166bf865a824b0d5c13d808306aa260a05ac9c10256) (ReplayFast.packedGroup 6 0xa9a04ac0570cb2086432a80dd05da02141ab80950d36048c7e48143067e2c6a04ac0570cb2086432a80dd05da021423186cd0ca234c41ab811102560484124809502873f247e883e3067e2bf2095c6590432295466a9169163a28c411c8227205e3e6c7df891b16823f447ec8fb5051e05ea090c08508c61b341ab8fdb012b048c2d080950b25044610c82ed05be17247ed90ff19f20cfc21381a12265042e584855b15f9037608580dd00ae02d43288d310cb219547508121025631b2085c0dd00ae0d5c32a8b1a81bb0f7402b80b5010a118c37386511a620d5c1d085ef01ba2cc40ac8a051b96076447e8f35105220943be82f905ba23f4412877b03b22c242f786590432068416a86f30c5e1a5c10187a31a4248143de824b04ca098c06c82c281bb0cfc16c80b50bde0f740428bcc80af1cd432c80dd00ae02d43288d311d4204440a1810b025631aa085cd3101ba015c088814309b60cfc2bb810b21f1050e103801117f604b42b0901482230374042869b022201cc176814317223e740914143867e3f22088c0571a623b542d185eb021709bc03940dd8caa02d41ab8b1f0bde015c1ee860f10361d1c23186e71a622c3432c8aed081e18bc10088230ee2037405a8d3106ae2c3420780670aca111206ec0b506ae2c7c2f7808501ba3cd456840dd83ae076411e82cd1411015e05a84630d9a34c41ab80570e6a2c3432a8b1f01ba196457640dd81ba2c646438913160103760d98af712263af458040578e82196419f805680cb08e40a140578ca234c406e80650216015c0578d1513fa3c2c21f90ee8217118c36680b50caa02143738d310242081c2f7873505b20442032c0dd06ae194423186cb016a195416c82ed010a1b9c3668d310d1a01940df86290216081c088cbfb190e2f8c14188968217021423186cd0ca234c402b8427015e00a400c88d717a501963468685082a042c02b8121111a019442d8a228217109c214802b0221037623186cd05da021411c8143036e042c0a180dd1f962ad409141b78ca20d5c1df88910fed050e6a1852c8217195416c808505ea02d43468d310f921df43aa810b0242081c0a18be2821702d411381bf0c561a34342823900ce34c476a84af088d03767cd8fca816b02d432880dd021502d623186cd016a232c64380510b4617ac34e8072816b19440db8c4f036e02d43288d3106ae31cc28e8b22836f02d43288d3106ae1cd463a8b270a3a314a085cc9b0e6a326205ac06b0169037639b80dc816b19440854085810a118c36781071652194405a810b82162ac205ac0b5010a118c3678107165219444bb869b021a1eb2085c735155902d608384630d9a021432888cb016a326c06ec741197102d608384630d9a021432888cb0e6a1cdc64c40859a6202d40858463020e1b3406e88cb09b2021206ec2a7186902d60858107016a118c3678b290d9a250c4658aa2816b041c698865108c61b3413c810b0cb202d46228b7d0a623a8406e812b881e0cfc2b290f281bb172400885b31c8102d632a865908c61b3c0838b290d9a1a6c46580b5138206dc43383b901ba04aa05ac10708c61b34465869b0caa19643678b290dce194454680b5036e219c16a895e8217043408584630d9e041c5948d311532196432a8a8112262aa2085c10d05620c0c34d84630d9e041c59486590caa042c4bc897112ea0f8c06e42b186061a6c158810f1a620b5a158c4630d9e041c5948d3105610c0e08684630d9e041c5948aa284f30d741ab83cf04f20c0c08785ca86070f341ae835706050f3e1e6869b188a043413c43cd88c61b34083835711960d7439b8e4e84f30d5c23186cf020e2ca413c835d88c61b3c0838b2906ae296c3668b31079a26240878b0111960d721e6c4630d9e041c594835714b61b34528810d16010f2679c855f0e661cec650405580d601521d3c27502d10686591840f161104de76c81371fdd05ee245810482f335dc5594157962a05e2080c4dd0736116c0bd83dd04fe08fc48881a10f0a0e9a06ac06b164a1afc01080270a9610b4919905b043628fc123882d01a9012e1fa804b02ae013c080436380d60d8a080c1010a690eee0ab80a08773219c1f083e3137a0424541432d869a0cb20cdc37b03350ece300840c8753020c52543a587a6131c93a879e83a701140e94205838208121d1c61b0a210e56216893e870f00d4475812687031cd410c424588ea3112121c0830346293a044c5090841021e230815f1cce2c3c13a819f0f921f0c3e5876d10161d2c3b7914b0b0e0dbc0c186b70a0a141c12182450112021c33084bd1b890de616d81d906da1f243e1876d0e9635c43968f6286bf0cec42a43538ae2311a0b4c16916e10d2e086835882d31cd45b6409586ea05a404a43458a1616742cb84970b190cce16c87af112d0cbe4fd810d144d0cb6041833f16210cae1b98efa86532c840504315a07636d20d0cc91170a3c540d043118dc236c2184c06b10ed0a1651a8284860f01ac52b43038e6a2bf2180c54311c90b8e1718b2e85ff1c445bf42e381061222158c735152d0a76035815083771e640dd41ff8dc22cb20cac5ad06f6027c0ca893c8047008c03f8013010207fc33d86248533037c66c80350f6109ee3a18b3084f31cd452b40eb81d60c02139cee91e1509a6572906c8427168c1fe41e780d6)) (q (ReplayFast.packedGroup 6 0x28e32c80a31a49005e2b480170a4e02041f886590961005e04083f10cb2005c258409b9b0e0a2200bc83901020fc42b4865900d60fcc1f380170dc6360c2d183eb0bca2e6c2e080a3023e3b6c0108f0113d20b242a3809b12de058a04dc0bb03ea16bc2ef845308ae1554080823101aa026c13940a38102114c7384089872e09a2040c5690c3605ea026c9bf150a233c57a4023805619ec3048022809301fc07d4023849a03ea00cc5a31a49005e004871310721c5438c88a90d6a00bc1cb88910a120e3435383fe8013006401180a30012012441c801707ce013438a8481005e194c4e9404d8092006401180a30012005c38385090dc6194c18f401791522d547138719018a248400b4049882e002411880810012028c28485ab1b5a1b8c3838023009a45dc00c8049063e031418b81b88103012400480a30046006438385090dc6105c040830d063e01ac15040818e0e08c4026c08303a60ae2024c00903de012400e8baf0a12008c371804919ba1c1c00480a3003a100402685330102268c51981e6809b16ac02681e7010306dc0f6404d8a12008c371804919ba028c2008b548093020c004823304620ae2004c00903d9005e0358eda8013002441c80a300460064383801d0a121b8c00b8049018a013459e820714a21c8c040404d803201240048023002e028c062831706a23b6c04481cf1c4e115c166832280930d44004883900460064383801d0a121c5c36887150e320a1c520852d02fa1ad404e802f12b20e4c1c882670b9d005e3298009802e028c00c8083003a142402487170e3214cc0048289047208dc15c40098626013478b802f1d0a032c004404d8e2e09641d082cd05020a246808799056a0a8c4408127051e1fa48e040498092005c05180230e0e007428486e319ba033c39186810a66100402681ed059a035c1c88906819f007400b8e73019e0a041668d831a31033e0248023018a18cc28486e317ea00643838f510671005e02480a3002e1a0428480230e2e1b8c66e8a111ce63492024c0a31ce6196a00bc019003a005c067804904e204cc01180c50032028c30585090dc618e2099c0230092031406786050265033e01180490e0e1b8c0fc4049819e142402440cf803a0a1c05180230e0e14242a78aef0796133479d8401019e1c541528f3f05020aac46681af05f9033e28486e3018a266c4d081b2816f01ac04e40498e3214b200bc01700920b1a051c65703e2008c05185090622033a051c71914da142429683ed0c9a14243c8826c813b06cc08f40818c160c3400b83d080a70bcc3d340239ce6008c5aa8053003202042c082cd1a1502061aa80231419014e01182e905c2142446b402380460b9c174805300f60802029c02305d20b9c383850900a63b94016405380320b8417382e90046007403f8165023e2cf43918217045a0b1a011c2e70032008c00e85090d0202741fb804f058d008e00e850902fa1c8c2d5817316aa19c4051401980a60b9c17480190046020401683d304e1008e011801d0dc602dc2958efa816f19ec02986d90c4a01fc00c82e705d200b40e38ee7083e054a00cc0230cf601440278049037a006441c85a9099e12a42368138803339cc011805300a2013c33d86d90092068451680430032142405b8eb508ca09b420d841917b902de041806b00a6008c028804f0db204640d084dd037a010c00c81b50406154405b420389de19ec232869f1461008e33d801d043a09c402980230db214241fb867b0aa2119459f8b54816f400c05b40fb8cda03ec31241a18cf62c1a073c67b0e26199a011c05305ce0ba400e867b00460a1c01681a101cd03be3cc80ef00dd039e02982e7003a19ec011828701cd008e02986d900d6008c101420787ce2d52011c82b0045080e02982e701ce014c17382e9040300b40d0c7070a123b920bac2f3154502ce00e86e31df5016e06f828f230a049a029c1750a12014c5aa8713018a181c38386e30a9e0ecc20c81a107e61f7c3bc835a80a705d438980c50c0e17ec00e850916aa02cc029847f0342016a059c17516aa142433d8707003a1b8c14380b303420fcc1ad40b392ba21fc059405b859a1edc02d40b382ea19ec383801d0a121b8c143835b06aa0b34059804d1a8614ca0bac1ed0e0e01ac0ba82cd003a142437187b706b6046410041b597e629fc5a88bf9036a26e20bac113036607b40ba87070745080633d87b70e26271c4d18a2f023d07b67398d0a836706840d941b786aa0da20d9c06b024614ac174806b02461b8c1928707164a1454014836906aa008400a802703da13341088339035e277431c41a18e0e1134592417b821634920a1c535008e0d3a095c6f50a6e31fa090c8270c9e2192088c5031b29042e1b0808481bb042c06e41038a122d542a781030a99042e4e381231e760e6206ec90f02450256144827704fd0216035806500ae0d5c042873514b502166988651016a015c03286591d0600f439a8a98807b04b401e406580d6021402b80b50ca234c41ab8a57025a019401ec40f0aca00f4816408580ae34c40358a9680cb196410c405781ba015c17684630d9a194469886590432021464385311d7a305c469806509de0b7c2e489c7084e0dc2042c0570cb2195406e82ed010a34c41ab809517b6042c76a869b0246044419f8fc2822308641a983e30aca) (ReplayFast.packedGroup 6 0x1e4c01f800f1bbe10fc66d400f8e3a1b0c23286270dc61b9402e81c10f6a1e8c08d8cef19ee0f1c00780f510d6385c664411b8dbe1b8c21f8e5b0af615c457f8c56820304e4006844f0c6a18ec3138cff1c46393473f8deb01be0a4447086fd0eb234a424a8e6f096e04046b4409782721c8427a84ef012e03b407b8e231bd61bf469440f7814a1b8c08f82f081d333bc6798cd705a2336a05fc7210272070c38f86c51c421b8436f86e30e3a046c49784dd0415003605f81390dc21c8436f865b077a0584003803f0dc21b7c32d842d089e054400681390e420ef40a3817b01d233bc6698ceb19ae05f45ce8ce7044a336c07b87bd1a4221f466640f7852203dc093825902fe3312074c0e902aa3632074c6e10dbe196c21680df00d21d6c8f081390e420ef40aa8da31b3e05f46cd82251b2221f46a5400d9ba233fc7268e651b5e037c148819f00d203a43b084bb09661f0473f8e6f0d420034702414790d633fc0a38dae82f734bc66481551a89054609c8ce31c4605546cb403f82f633bc01f8cd6800f08c4003818b02a102fe37086df08a6196a05ec6e10dc6112c3e64007800e38c467386e308a601dc0528e33087238f2003c6e10dbe1b8c372818b000e02f40be400799ce02fc10d81bf000e113c052843f1c79001e09c8e0f01be390c37086c30d7e1b7c3f18e33085a001a05fc0bf0316064a05fc139043602fc7078ce7037e38cc06f8037086602947e786530eb638f48df84111c7e20cc716819b001a37d41b3831d1ab1066e71e8ce70272383c06f8e3504a614fc6ac41938dc21b7c37186e5030202f626580bd07c60584052418b82721f1a0c0c1390e420f040bec6e10dbe1b8c37284cb017a0f941d440bf8dc21b7c22780be82f700dc01a8dc282e7398421c8e7682df10ec67f4165835625ba0a8c6e50dbe054209cc153046e08e409c41538dca004209cc1391ab104fe4358d32827b1b7c37289fb140e286a09ccce70276366a099ccdb19e618ac68340a584320e04052810b133d049e06c82610579047e2b78c448237169401284e702cd03067b580c10f563dca08cc2311449014e3e2873b0e16014a089c677045a1662029c05311f102de31590f4811f1f1413a81070b5a1f541ba80e1141612641d8808e813b1ccc5b040879a121c2c692873b0106021c76083310e19021e1aa87330e76021c2b9869b18ba360c0de80b70c35021e04187330e761c3403588f9010e31746c181bd0c361a6c04e4087821a2292032c065010d040603281a681fb019411540eb80ca1142074c0651211003e032800e81b701948f640d78cfe1c4c06d83aa81ab068c4b740cf8e6a0312065c87112c5031664780c50e763242062c10b071103067b5825d04be424205fc6350cb502d654783051c5502ce569800a815701ac00480aa81470a5434380ea80a70d1c029409b93e227b434489f48113169c83f830f03f9021604f8a0a8103041c0ca407d826e04fc0aa8ec280cb0194399873b12a9019603e806511ce255203ec73900ca23c447380658216253439a895a80af1cd45e2404d8a1e142c2868023033600b201ec70b00d61cf4121401380260602008c33b009a0cfc1848d3106861964328801100ae019401e8a6880cb013419f807c80af013419f83090ca20cec1a180b514dd0136040804d00ca0d240418ae70676015a032c33b0692020c39a806515c50206026834d01060b8a026c04d00fb0cec0428308809b020c5248743060d00be1d38aa2803f0f2c6da4019803e16ac00e8191003a16ac3718efb003a005c2d5801f0a1205bc0268019001200bc14e83631a120e5c57290e31dfe0554044402f8a12234c00b802f0236006400486e300fa40ec1f687030cb501f600480bf0b561424469802f0236044c00b86e300fa268c5cc81ff062901f601785ab002e01f40ff8a8d142101f638185df0a12007400f816f0226002405f802d11a6005c2d5804d003201f406685c70bba120c8be89d70c4607a4050839b07b644dc79581eb226210e409e407d8a12007400f816f0226002405f802d11a601f42c588d1068a027c164809a80fb142400e801f02de044c00480bf005a234c00b802f0102457c251807c8103142400e801f02de044c00480bf005a16ac4a088d3002e00bc395916900fb175c4558622809b01bc0748192805f005c00485091aea1c5436487130a9e25a401791c31f361534152882d0315006600b80090a121b8c37f810b0a9e006436a8397074a00ba00cc5ab0031007e2d58251030e0134713801f00310136128811b030e044c08c807d002e002400e85090dc6013404080a30e06180c05980c1134a0ae45a182eb136a07240e88b99145a19fc5088d24818300740048251030e020405980a3018a34241cb80c115ca38ba060c07d04a2046408986030e06046c0c380090a121b8c5a182eb03920302059c29d016603161df84ad0509028e0518e2681670b3414e40a3802e196c12880810226046403e8017003a19fc1f681fb01de01ca040c251030e002400e8363059a35ac1188094809b16ac0594019803a2ebc00b88ad0f39005e32986590ad2005c2938d24802f006459e806b01020fcc051811f01fa002432c8569002e068c1f883dd107216340838163116e0e6c488881b104a1d243be84a1009a0cd443b8461065a09d200cc6590031))) (q (q (ReplayFast.packedGroup 6 0x2e0c36a81250e1a023c423403f82ca0eec22c806b014a1c2c2478466807b1c2c6ad824509e500de2cf800a806b001476e83730d02021422a809f13ae3d2c8e38ded058d00ce26b80a4804b0f8c052400f83b2364a005ce69175a033c005400d87ca184c291400b8216323439980c4800b002c11d8004800f10ec0524005800a001c01281510d5e36ac09d8d64800b0014005c1390f8e270a002c6df0dca1e9c09c8007004a22e40078151001a1b8439086e3067600d4147803d07420d541de82c300160dfc3de82d90eba34843208069000a00cc01b87b505ee1be43e187cf064204ec6c68d2f1b4633e409180b503be101201ec151001a003c012803506761b7c37287a70dc61f9c1898387007a0ebc5e88957010e0434538403d8462363201acd9102763542012c007004a00d466486e30dca048c36f8cff1ce2072a01cc10d18b900d64358cfe804b001c0a886af19f5003e0a8800d000e1b8436f842d001e33ec66d802519de00e466b865b0c4e1bf46628793006900e621686e10dc6003c0128cef000e33ec6d283cb006b33cc21a8cfe804b001c007816f19f5003e003800f004a1fcc73b4025800e003c21681730dc21b8c1fe8007001a379c0a8871f0e3a0f2c3c98da511d2349c0f28dcc801f10b40a8800d0dc21b8c21e8437001e377c6f083fd0f2601dc59f84851a2636dc6f782930d5a0412007c437088210f400782311cb21b8c37280770071003e0a88441085a1b8436f865b1ba2189c21b8441087a10b43df87a30ece396437086e307fa12140488e650f2634a2006c00f000e00fc00681391c3e22e437087210dbe1c7432d8225043610b471c8dcd0c82020c3b084150f823804140828d04b60af41d0803c801b089410d8139000e00fc45c800f0dc21b7c32d842d006a105400680511c1e36f46fa80250532390c32e85de80a304e4390871d0502001c1e0803d8dc21b7c37284cb027a018c738803c801b04e410d800f007e001c45c803500a2105409c86c30dbe1c7407f866d0019014609c87c71a1100d637086df0cb610b409c80831c1e36f401a805104b2096c3218df480a319043b087c10272383c028873f058900d637086df0cb6020c6de81391c1e10b401a808300a304e43578e0e806b19043b1872f0ec21f0401a86e10dbe1b943d38cad03b20afc16280b10339003e007803f844a054c673400f800e1b9431d8653044a029400786e5086e00e60088e32804b00d436f86e50d5a1e9c14986e1057e3f3c0ec8763195a1cbc39e84de801f004471c400d873638a46ea825b1c15001e003800f09ca210a003c025001e10b40068007007e3744229844f1cb200e40288deb044a054c71e4051806a04e47118fcf0eb646fc732875d01be0164147838705a239fc4198e7d0972036c41b812f1ad100fe007803f00a21afc36f86c50ca6153c198816280a3113c007403f9086001c006800f004a114c01f8821085a04e436187210e3a139c2768797035e259c140866d017e0184145805d0b76014426e81351a110176145833100a31c74361866d02721c8414086270dbe0e6c7148dd51c16096c8dd82be804b003c006844f00a2009431387f70dbe003c2278051004a189c2298cef19fe003438f86c30d7e1b8c38e86c51a0e04cc157822519ce020c0c0841509ce13a4752866d00c21524051405199e633fc36186bf0d8e1b7c38e86c5097e131426184e109ca33dc2328d030a9215641e4853b18c50096007844f08a6001c006842d02721c8436f86e50ca61fdc68380e9044a339c1e08148801f003400381390e3e1b8436f80a50cb6189c0078ce319fe335c0128cef086233cc26086350c76341c66d87bf012e1bf43d18cc50fe201ec076849509e233dc2428ced19be0aac03085e4804b335c67f813919c61c7c37087210dc61c741fe849f090a00941448cc501ee024427184eb0ed21e5469080d10f7e0abc66d400f8dc21b7c003865b0c4e0294007805d1ba210fc6e180bd00a204fa02ec6e10dbe001c09c865b0c4e003c31d8635001a036402e80bd0f26014443580f51a790176052800d0dc21b7c003865b0c4e003c31a863b01b210fc361871d024e017424a84650235036626080590272388c73f8deb01be0a4c10286fd0f46348469487f101da12543c984f11cde39642428ced096e381406d819912cd003e05281390dc21b8c3728101023e0362006c00d0ca6003a01cc42d0c4e04e467f8e231cca114c01a80df1cb201a41e2875b237e478420984bb1cfe18dc6f581c10f65003e007800d0c4e001c09c86e10dc61b940528101007233fc06cce231cca10cc72c83fd093e34a40088e3d0dfa08946f54039814a001c09c86e10dc6047c6718ceb19e60a4402f843119de0ff4248849f090a33dc66284b30072036413081a5033e334a08fc0a502721b8439086df0dc61c7421f84391caa38641fe849f0512348c13083948203335c6e384391ba1003e00386e10dc6113c052800f19ae374421f8dc3079621ec09f400f801a1b8422780a50c7618d426086270dc6040400784f107fa03b408f81278272338c21f8e14801f029409c86e10dc6003c671843f1c2a0f2c43d814f1a79003e00680a50c4e1c7c37086e30e3a003c215841f10d603d443d811f80ba10fc66d86fd198903d669b86fd168101766ef86fd1a3d003e00380a5092a) (ReplayFast.packedGroup 6 0x1cec5c1803904e9008632b803e803b07344e540158cae0172004c96f0007000c04181aa800702443858003002a00a436b86db0a1a142c0d58087108e20743e2800909ba075c30a861107ba1ae4010801d0cf6008c07d807f0196258c02782f31b92345a00ec1ab010e211c40e8003001213740eb86110d721f14035801c804301ac0d58087108e2074001800909ba075c30886b90f8a005404880210a4e05d2010c1ab010e211c40e8003001213740eb8020803b0bcc0bc40098356021c423881d002a00a4001809106f616ac015803d001218541ee815702f233440838de5005e09f40cb4009812200540d5860d03ae007447d81d7005a010c0d58087108e20bc40e80150052142c00586db0dae1b4c3668009012217c47628d63014a08fc0368963041a02fa021c029002a0244001802b179500f604880290da6199c00a402f80521b6c00a8ac30122000c01581ab010e211c40e8d770c2a05e41ee8cd10e7e041c6e482cf005b06ac00a80910c1a02aa015c50b0a1a1b5c33d80490099008e60b802280530054048860d005206ac00e8015000600a426e85ab01220dec0438847103a033c00a8bcb1dc2238c457402983ae00a4048801501ce075c00a8063010e211c40e861507ba321c0318087108e207430886b90f8a01ac0ba402980d606ac0438847103a00863e2807c803b0b340e180aa802b06ac5a98087108e207400180910e16342400484f703ae137400c8d2480131dd4001c0030b3e1c540488681003a005400480c51655005600480030b3e1c541a082ed0356021c423882f103a024434085f1115e35dc1ee81d70cca1cfc047837306fa0342004c7330006024400487150e7e1cf40b48097169500260d58087108e1f141a08275020e01ec052831b1262000c2cf80910d021c54047837316fa255a001c0c5068206ac04388470afe1f543e2884506261214048800b00060204004808909fe17c42f987330e7e27bc0af919906de05c42c485b703520a5c1c784690fe21f72004c3410356021c42387c500061f540488081002a002445183410356021c42387c5021209d200ac1ab010e211c3e28341000609d43ea809101020c6c03d80a500160ddc084886e80070d040d58087108e00840838cd103ae031404880150012000c340873f00522cec1aa80a0805300a40108107035600541a08087108e207445783dd0be233440158ebc8053031418540218356021c42380c5103a00a40108015018a126c18585f103560244004802b0e762d92015c6d309f20d0417681ab010e211c3e2884501221bb434982ef0e7a00bc04b814c804306ac0438847018a20746bb830a800701ec1a081ab010e211c04886810006041c0218cd103ae00841bd80ee804303140d58091010e211c3e283410006041c13a801519a2075c03d82ed103a0084014c3dd115e0c2a010c04309aa00aa00ac1ab010e211c18d807b014a002c1bb809c8007031403d80910d0218340018027002a00a401084030f3226940378d4f0176095c10b402b8d0203bc3cc87271a9d00860018021004e16a40a1400380ce002c03d80a50356021c4258755108e2074048860d00060f7402388af1f2e00b4015840300120cc4222834103b6031403d80a503560244185820d05ce075c04388470faa1f14422819504ea00f40ea85ed011204244e7403d841a0c4c11f836f103e03e40af89cf081603ac11d81be805b06ac0438847103a22bc18d807b014a002c1bb80c501223604043884b0eaa1a0400485a9123e0cc4016844909a6059a001c1ab010e211c18d807b014a002c1bb80c506821f1440e80910d0200f40eb804503c235dc1b6800316b900f601e807b0f3100f61a082ed00f6029406a85ad0b4a16a401e40d5812201ec062868119e206ac04388470636029400583770e16353c48f82a8800716a47528002818b1c2c68587130122025c77040a1859a0dcc117409586ea16b405e4091812246c2049c5910015024668481a30106021c4238c130681022637683c280fb21e40bc403587be029200cc5a7003207fc0c4803507ae02243cc87fe806b00641eb81890b4e07fc0628659006a192c0508a0101ad00d60f88019818a218c2d38035059a35ac03e80190122417c03681af1ce211ac14d84ed24d2259c013802b16fa162c0c3816a8123035420b82cd1ad6470c01a80e480fb2cd41ba85a7059a35ac1b0841700d600d403e816507fa06ec14f82c10122025404980e501ab169c235407d882e035459a8361059a03dc6b58c89018a052c329839b026e01f40f140f784762cd207ac557014903a636a8713010618f46fb40978d02169404b401d803a023a06dc1d905f502461bd80911f0d036619382130bd503460688ba081030db413a81d70101034639a8ba2800b001421140cf800a3bea062c0051db902fe00281f2817b001411140b5800a2d32058c00514f5028e0028454813f00144284097800a45fa048c005048d023e002872880f7196403d4085821621ca03dc89d1a4901de002832a80d301ac0084061970a2aec6588a4710c2330202ec1f1007d0166061816480a302940358459007e075c38587330e7621dc75d8b310a2e362201fc165014200fc028832911b20daa028cd0902ca00fc22c806b014a0dd405085ad0cfa1c2c399873b10ee349469a83ad022e45548ab8ebb0ade)) (q (ReplayFast.packedGroup 6 0x5c69a8657001200cc040800a803b00040098355001e01ac085801100d600c2006c10b000600040098355001e01ac00880210062003401381f70039009e00d87c90f96014c8de8209009e06343b7808b1b0a0d940c1400d821601ac008800f00260d54000803100e2000c01088770036009c3e487cb00a646f4104804f0e9e06343b98d8503b2057c0068905013a00ec69a85131a7214bc135403ba37a0824029808b2386029c4168b410a5e3d047b386ab00d900c60108d6b06fe470c047815b10ee009e587804e8003004c007806b021600440008375003202546b581af0cea0eb401840018216004c1aa807d00d6042c013801306aa16bc008802110ee006c02387c30e9600440108209009e215c0af84fd09fe36ec90b8d35005a000430d402980221cd443b8333007d009e0098355013a024404b85af00d6042c010803b10ee01f4008801b0f86009c0208028804f004400d87c31012019c024802d010e34d403d8009018a009c2a2860100a101063e785010e6a00fa01dc10b00d621dc0098355021601ac0488097013a008c2d28011007600c2009c00f00260efa01dc04b1a6a362c00a401b80460bd2009c06b001e042c009803b003621da01dc5a5012e01dc0a5803a803706bc009810b001e230403580110042006c1bf839f00460acc15582f50f861d2c02791bd04123d8c23e89110cf202cc25a401b86fe008400d8911237a095402740138216003c03580110042004c05d80b902b20efc1bf8877237a013c1cf824f003609044884013821601ac43b8159021601ac008800f077e230401083a1014e46f4104805301162d047b980450026038c0d8882d1f020a4c35580410586010c3e487b901fa1d5c03c848c808b230405391bd0412014c0458f73035e16bc01083a1008a134426680ab026205747c08f7b00be130c07e8f7c808b2304053802112ce03040eb82fb0f961dbc0c2803da37a022c029400f80d6042c43b810b008a16bc11b82cd007a003c16982b700d60044010805505b2225c3e1880b0f9e01642e181ad035e028404780a7041234b4027815f0716466401640598626011411b810b00d6004402c87350f1a1ddc2e084d1007e04b451d872d203101660228237059601ac08580110f1600bc3a687770b82134402486a880ab46f403e801b009e24440c7864d03b2000a022d05f021634d401e810b00a60084085800f008a01ac544804d100e1df4008804110ed013606780350a4900a639a8028808f0824733804e808b08dc023905f021601ac0108c890089011e329800e807b042c2d2800f059a01ac008803d017a0edc11c8072808b00440918ecb1f9100f6035864d0063000c0308877122246f41bc804e801f003c08582cb05a600c42d1804d007a0154023403d807a19f42d18657130d00f6166810b00b2168c169806b002200847ba8e45016a027c0588fcb218604646eb804521361cd47c0825f007901662d182d300ab195c04488f3063217aa026ccc70132179a018c00f02160164165806b00220084018816d003619dc2fd80890442048c11b8415037e195c11c81151d3a3f1406f862b1f8e02647e540318216011c48880590bea00c4166806b0216004401091bd041e013a020c02104ea013a018c10b0611003e085805900d6000c43b82cd00d6042c0088021001e00c43e480db237900c63a78cab0e6a0132007c00f00610086085806b10ee0084020810f041101060778d348043322408385a706ea06440ad81ad0082008407683bc80830064431808306aa23043bb84c90b82015436480ad03ba47e4074402186fe041c2d3837503220064505922d004201040944021820e042c034806b003203bc03185a706ea06440ad80e1000621dc0ec810d0fca0082076ca0b1ce2169c1ba8191035a11ac0768863132d03be08380eb8b4614d42f5826f025102de06d88d5028900de05b9102804f02cc01b82ad0016024c0138938814b10bc05240e7886a0292072c4330149037e21b80a481af10e405240d5887e0292067c5710149032e21880a4818b159405240c3881e029205fc57d0ba5002e2cb800a816711cc00540ab8b7a002a050c5bf001502762dd800a8137166c00540918e2a002a047c01908e102262fd8112810f156c180408188ba123203fc0a5011a031c1c182bb158d008e16d82d90045000e001878080c3000c030407d80060cda037c003013501b600180b280cf000c095406380060cba02ec00305fd0166001816280a7000c1fc405180060b92027c003066901360018e788093000c079404780060e6a022c0031e65010e0018948807f000c63d403d8006290a018c003148d00be0018cc2805b000c63f402b80062d5a014c0031701008e0018ace8043000c5af401d80062aea00bc0030a3a0cda00ac0030ad90026285800a80073424770802100060024061896e80130024052801706aa1a6c00d8313002a0e84010822909ba144c7ac857b1efe4304119821b045a3c1c0df8f7121a6037c10f81c4802f0144004c65700110056001870b003a005400b80190961005e00e802100a2005c374805900d608a426e81d706621c340298846803b00740018d730156008200ec3550cae19fc0f88a2900620072010c7330e760024011802103ae2d4c1a082291d762cc46c4877d109a15cc3864023868208a404388470f8a) (ReplayFast.packedGroup 6 0x10806b000600040218005005e0112002c0010086000c3a1800a8003005c0038003000a1ce4000400580aa001c39c802b000632a40028b26800300046294007802e001c001800a800f000c00b8044800b043406782d90029000e000801f00aa00ac0108003001a001c00780090ea600440028b1b15fa17bc086802506b200a45798a050146048c7df8fb51d4e016c7dc40058002004400180090ea6008400f802b05b2004c002802700920094011801b0082028c026400585b21ce46578005021a0056012801c8027000401582d900220024010801f0026311c60f810d006a0072009c0010022002401585ef0026009c1a5804e80270004015802100222f5c16c80090e72317401c801c80231cd400480210056004400f8743007900460008027004a22dc41187730fc1002601080cf000b009c000c0550002175400940018002001402e85a31f3a1794004802101d62e4402c801700ae017c06288bd00590016010804b002200142d185e501d6002401b801880233e74002c0011c96012c0188033000a01ec000844f046a01d2002c031009600040088015007614b429a86d30db6001400c403b800200cc02581770ba201d2019c03301d600de229804b17220472019c5a3009617940048dc9004200665c88018801300040bb8acd001100b606180c51e4100a603480b6804701a4088401d80d2117a00dc069101d000e11d80028023014c001400f8462000a006c2370005001e11280038042015401b8013001e01440068007005a007c03580290d9a1b9c00180b9019a19142f280a109fe004439a803d007e011c2f782d910ba0f74012852d004d000e00780510022030c0014011801e003400b800b8e6a00ca001c073044e001c01680f100521b2c0078051002e02bc006806b0e6a00fc02382d90022000c44884c509860d7c00d40038c8a13c4001800a8023177c01d8687004644d429c9030801f1d0c006c06b0022005c006802f001d003601b800f00c600dc003802d002e02bc030800d001e43cc00e8c7d070a012c86e400d9612003457e4061806e003c030806381861a3a030c01500521b342968007005a005c01b80af20de43cc0aa826f1e05003e003802d002e01140348037015e014406180c521e5001e01b802100aa134c00f801700c2004c2f485eb19aa005404d80071122003a030c01f09a60364009401d81ea009a003c01d000e443c88b80a52211001e003910d0196441a003c00701ce441200ec01d00fd017e00e80c680130484004405d803a050202cc01d0119015e00e80c880ab22d400440538e1e0022028c01d01a1013e00e8b92809b00744d4404b803a0e5a024c01d177d011e00e8a76808b00745e240438c920022020c01d143100fe00e8ae6807b00745e1403b803a2f3a019c01d179100be39c8cb8805b0074016803300d600bc19e8900806700b4017808304f61ce4016400b8cf2002a016c0090ca20024698801d005a0084019802f0106034401d912d0186007402b403b803a345466a8429227644e41ce8730805b002400e802100662f2432a8bc3006e0344061912d1d4200b4892802512ad00de6988008806700840048d31003a034407a8957006300542f58012805f002432c90f9002e00bc87880d701963c14875879901a608e47be822704662d1486881bf212e085487e402f8012005c0178f051a6202a2017c009002e43e406a90eb1a623a82016c01500023a841ea402b803a2402014c4630011009e00e895680471be434385f501864a0a010c6590011007e32a8008803b042c004401b837e231c01b853d0a76404200cc01900363c3c06a910e8037032c0728f128033442478680d72209005e3288008802b002408585a310e5004e0428008801f06bc05f400d81ea030c879400b816630aa000c00b00023494005c00d0cb21944005400d8caa1bfc32c890f001e003400f400f8cb201ac37f8e270ca20372006c5090dfe15341da86ff121e19643288f3a80171bfc081400980023492001c0030bc900060008d0a800711ac05f40018006000469d4003801a042c001800b11b6002401e806b0216002c000905f00b9003600085e880170004644400982160822001c0030216006410440038006000482f400380d6042c43b8019001e004401081230006002413a82f500d621dc010802300560d546a08096801301ac43b87c30e960dcc029809700120242001c417021601ac43b80110042000c3e1801a80071214085800f000201ac43b83730022008400d800d0122026c03b88ad0006002c69a84f90d76362c04989ab002900363a5837300130024027400b8f961dcc2918d34801335f423e4001821601ac43b810b0002014c085806b001e004c1aa800900fa0b641b98021001a027400b87c30f9e35f400540178022225a006c06b02160044009835500fa008444b810b001201ac008801306aa01f4006891108c2006416c85af00421f243e1876d10161f3c2c186b70d661984814806f00ca013a006c06b0022008429380770136225c3e587731a6a13f402685230cae000a004c10b00d621dc085800d003a004c1aa8001001201f2005c011005228ec016400980d6004401088970f921d5c3e1835500a646f4104804f011626ec6dd809b013a056c020802f005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28396 : (runProg 6 (evenMask 217) (s28396,get4 s28396 0) p28396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h75 h80 h84 h93 h108 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R Z7229 u75 75),(R u1 Z3 1)⟩,⟨Z917,Z5212,Z917,Z917⟩,⟨Z1761,(R Z5697 u127 127),Z1761,Z1761⟩,⟨(R u121 Z2544 121),Z6474,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4221,(R (R Z7464 u80 80) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1124,(R Z5362 u127 127),Z1124,Z1124⟩,⟨Z1922,Z5817,Z1922,Z1922⟩,⟨(R u126 Z2818 126),(R Z6700 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4486,(R Z7765 u108 108),(R u65 Z422 65)⟩,⟨Z1322,(R Z5472 u127 127),Z1322,Z1322⟩,⟨(R u57 Z2097 57),(R Z6016 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z6840,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4958,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R (R Z5584 u93 93) u120 120),Z1554,Z1554⟩,⟨Z2310,Z6268,Z2310,Z2310⟩,⟨Z3441,Z7000,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R (R Z7261 u75 75) u108 108),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5256,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1808,Z5741,Z1808,Z1808⟩,⟨(R u116 Z2602 116),Z6516,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z294,(R Z4312 u127 127),Z7569,Z294⟩,⟨(R u71 Z1158 71),Z5401,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1966,(R (R Z5851 u120 120) u127 127),Z1966,Z1966⟩,⟨(R Z2874 u120 120),Z6740,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4618 u127 127),Z7800,(R Z488 u76 76)⟩,⟨Z1364,Z5499,Z1364,Z1364⟩,⟨(R Z2160 u58 58),Z6072,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3206 126),(R Z6865 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4983,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5622 u120 120),Z1606,Z1606⟩,⟨(R u126 Z2384 126),(R Z6316 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,Z7058,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R Z7297 u80 80),(R u65 Z62 65)⟩,⟨Z1032,(R Z5309 u127 127),Z1032,Z1032⟩,⟨Z1836,(R Z5771 u120 120),Z1836,Z1836⟩,⟨Z2656,Z6560,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),(R Z4358 u120 120),(R Z7648 u108 108),(R u71 Z325 71)⟩,⟨Z1206,(R Z5421 u93 93),Z1206,Z1206⟩,⟨(R u71 Z2010 71),(R Z5871 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2950 121),(R Z6761 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u12 Z554 12),(R Z4710 u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1398,(R Z5515 u93 93),Z1398,Z1398⟩,⟨Z2207,Z6132,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6903 u75 75),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),Z5013,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5641,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2432,Z6368,Z2432,Z2432⟩,⟨Z3550,Z7128,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4064,(R (R Z7407 u80 80) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5338 u93 93),Z1088,Z1088⟩,⟨Z1879,(R Z5793 u120 120),Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),Z6634,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4420 u93 93) u127 127),Z7736,(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),Z5439,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2057,Z5984,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6800,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z620,(R Z4923 u93 93),Z620,Z620⟩,⟨(R u84 Z1438 84),(R (R Z5550 u93 93) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u12 Z2249 12),(R Z6208 u75 75),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3357,Z6949,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z891 84),(R Z5041 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1724,Z5670,Z1724,Z1724⟩,⟨Z2482,Z6422,Z2482,Z2482⟩,⟨Z3613,(R (R Z7184 u75 75) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R Z7239 u75 75),(R u1 Z10 1)⟩,⟨Z943,(R Z5221 u127 127),Z943,Z943⟩,⟨Z1765,Z5703,Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z6484,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z265,Z4238,(R (R Z7483 u80 80) u108 108),Z265⟩,⟨Z1128,Z5374,Z1128,Z1128⟩,⟨Z1931,(R Z5831 u127 127),Z1931,Z1931⟩,⟨Z2827,(R Z6716 u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u12 Z452 12),(R Z4544 u120 120),(R Z7772 u108 108),(R u12 Z452 12)⟩,⟨Z1336,(R Z5478 u120 120),Z1336,Z1336⟩,⟨(R u121 Z2112 121),Z6028,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3069 u127 127),Z6845,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z684,(R Z4965 u127 127),Z684,Z684⟩,⟨Z1565,Z5591,Z1565,Z1565⟩,⟨(R (R Z2320 u46 46) u61 61),Z6284,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3447,(R Z7018 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R (R Z7268 u75 75) u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),(R Z5276 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1816,(R Z5752 u127 127),Z1816,Z1816⟩,⟨Z2626,Z6530,Z2626,Z2626⟩⟩,⟨⟨Z298,Z4319,Z7597,Z298⟩,⟨(R u71 Z1167 71),(R Z5407 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1976,(R Z5856 u127 127),Z1976,Z1976⟩,⟨(R u64 Z2886 64),(R Z6748 u75 75),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z492 u76 76),Z4644,(R Z7812 u108 108),(R Z492 u76 76)⟩,⟨Z1374,(R Z5503 u120 120),Z1374,Z1374⟩,⟨Z2171,(R Z6086 u108 108),Z2171,Z2171⟩,⟨(R (R u126 Z3210 126) u128 128),Z6875,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4988 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u64 Z1615 64),Z5627,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u126 Z2391 126),(R Z6328 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R Z7070 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7332,(R u65 Z66 65)⟩,⟨Z1046,Z5314,Z1046,Z1046⟩,⟨(R Z1844 u52 52),Z5777,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2694 116),Z6580,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4368 u127 127),Z7659,(R u71 Z329 71)⟩,⟨Z1210,(R Z5426 u93 93),Z1210,Z1210⟩,⟨(R u71 Z2018 71),Z5958,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),(R Z6779 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z558 12),(R Z4721 u120 120),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u12 Z1406 12),(R Z5519 u93 93),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2236 u108 108),(R Z6172 u75 75),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3319,(R (R Z6913 u75 75) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),Z5019,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R Z5646 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2448 u127 127),Z6376,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3568,(R Z7133 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4108,(R Z7435 u80 80),(R Z164 u20 20)⟩,⟨Z1103,Z5343,Z1103,Z1103⟩,⟨Z1894,Z5800,Z1894,Z1894⟩,⟨Z2757,Z6644,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z361 71),Z4453,Z7741,(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5451 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2069,Z5992,Z2069,Z2069⟩,⟨(R u57 Z3019 57),Z6808,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z629,Z4928,Z629,Z629⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5559 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2253,(R (R Z6218 u75 75) u108 108),Z2253,Z2253⟩,⟨Z3375,Z6959,Z3375,Z3375⟩⟩,⟨⟨Z897,(R Z5050 u127 127),Z897,Z897⟩,⟨Z1743,(R Z5677 u120 120),Z1743,Z1743⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6432,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3649,(R (R Z7195 u75 75) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R Z7250 u75 75),(R u65 Z19 65)⟩,⟨(R u84 Z952 84),(R Z5231 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,(R Z5707 u127 127),Z1787,Z1787⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6496,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z270,(R Z4249 u127 127),Z7512,Z270⟩,⟨(R u7 Z1137 7),(R Z5379 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1951,(R Z5837 u127 127),Z1951,Z1951⟩,⟨Z2836,Z6724,Z2836,Z2836⟩⟩,⟨⟨Z472,(R Z4580 u120 120),Z7779,Z472⟩,⟨Z1340,Z5486,Z1340,Z1340⟩,⟨(R u121 Z2121 121),Z6048,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6851,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z701 u80 80),(R Z4969 u93 93),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1584,Z5601,Z1584,Z1584⟩,⟨Z2342,(R Z6298 u80 80),Z2342,Z2342⟩,⟨Z3458,(R Z7043 u75 75),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R Z7277 u75 75),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5284 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1820,(R Z5758 u120 120),Z1820,Z1820⟩,⟨(R u116 Z2642 116),Z6538,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4332,Z7604,(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z5411 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),(R Z5862 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z6752 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,(R Z4670 u127 127),Z7826,Z519⟩,⟨Z1389,(R (R Z5507 u120 120) u127 127),Z1389,Z1389⟩,⟨(R Z2186 u108 108),(R Z6112 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3231,(R Z6884 u75 75),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z759 12),Z4992,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1633,(R Z5631 u127 127),Z1633,Z1633⟩,⟨Z2402,(R (R Z6336 u80 80) u108 108),Z2402,Z2402⟩,⟨Z3522,(R (R Z7078 u80 80) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z7342,(R u65 Z70 65)⟩,⟨Z1072,Z5321,Z1072,Z1072⟩,⟨Z1851,Z5781,Z1851,Z1851⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6592,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4388 u93 93),Z7692,(R u71 Z333 71)⟩,⟨Z1222,(R (R Z5430 u93 93) u127 127),Z1222,Z1222⟩,⟨(R u71 Z2023 71),Z5968,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R Z6785 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z562 12),(R (R Z4725 u120 120) u127 127),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1421,(R Z5530 u93 93),Z1421,Z1421⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6182 u75 75),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3323,Z6923,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z854 65),(R Z5026 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R Z5650 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u127 127),(R Z6386 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3575,(R Z7148 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z4192,(R (R Z7449 u80 80) u108 108),Z194⟩,⟨Z1109,Z5348,Z1109,Z1109⟩,⟨Z1903,(R Z5806 u127 127),Z1903,Z1903⟩,⟨Z2769,(R Z6660 u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u71 Z367 71),(R Z4459 u120 120),Z7749,(R u71 Z367 71)⟩,⟨Z1302,Z5456,Z1302,Z1302⟩,⟨(R Z2079 u120 120),Z6000,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3029 57),Z6820,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4940,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1539 126),(R (R Z5571 u93 93) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u12 Z2257 12),(R Z6236 u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3384,(R Z6978 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u84 Z903 84),(R Z5054 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1752,(R Z5684 u120 120),Z1752,Z1752⟩,⟨(R u57 Z2512 57),Z6448,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,(R Z7203 u75 75),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7256 u75 75),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R Z5244 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1796,Z5723,Z1796,Z1796⟩,⟨(R u116 Z2590 116),Z6506,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z290,Z4274,(R Z7527 u108 108),Z290⟩,⟨(R u7 Z1145 7),(R Z5389 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,(R Z5844 u120 120),Z1957,Z1957⟩,⟨Z2863,Z6732,Z2863,Z2863⟩⟩,⟨⟨Z484,Z4596,(R Z7791 u108 108),Z484⟩,⟨Z1349,(R Z5493 u127 127),Z1349,Z1349⟩,⟨(R u121 Z2128 121),Z6060,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),Z6858,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z705,(R Z4977 u93 93),Z705,Z705⟩,⟨(R (R Z1602 u93 93) u127 127),Z5610,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2347,(R Z6308 u80 80),Z2347,Z2347⟩,⟨Z3472,(R (R Z7049 u75 75) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R (R Z7289 u75 75) u108 108),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5300 u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1827,Z5766,Z1827,Z1827⟩,⟨(R u116 Z2647 116),Z6550,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4344,Z7624,(R u71 Z320 71)⟩,⟨Z1196,(R (R Z5416 u120 120) u127 127),Z1196,Z1196⟩,⟨(R u7 Z1995 7),(R (R Z5867 u120 120) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z6756 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4688,(R Z7843 u108 108),(R u12 Z550 12)⟩,⟨(R Z1393 u75 75),(R Z5511 u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2193,Z6120,Z2193,Z2193⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6891,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z775 12),Z5000,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1654 u128 128),(R Z5635 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2413,Z6356,Z2413,Z2413⟩,⟨Z3545,(R Z7103 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3966,Z7362,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5325,Z1076,Z1076⟩,⟨(R u116 Z1863 116),(R Z5785 u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6614 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4408 u93 93),(R Z7708 u108 108),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),Z5435,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨(R u121 Z2962 121),(R Z6792 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4730 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u84 Z1429 84),(R Z5542 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2245,(R Z6194 u75 75),Z2245,Z2245⟩,⟨Z3333,(R Z6934 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z882,Z5034,Z882,Z882⟩,⟨(R u65 Z1703 65),Z5661,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z6404,Z2461,Z2461⟩,⟨Z3594,(R Z7163 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4202,(R Z7456 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,Z5353,Z1116,Z1116⟩,⟨Z1914,(R Z5813 u127 127),Z1914,Z1914⟩,⟨(R u126 Z2806 126),Z6680,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4467 u127 127),(R Z7759 u108 108),(R u1 Z392 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5464,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6832,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z653,(R Z4949 u120 120),Z653,Z653⟩,⟨(R u126 Z1545 126),(R (R Z5580 u93 93) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u12 Z2261 12),Z6252,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3422,Z6992,Z3422,Z3422⟩⟩,⟨⟨Z907,(R Z5205 u120 120),Z907,Z907⟩,⟨Z1757,Z5691,Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6460,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,(R Z7220 u75 75),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R Z7232 u75 75),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),Z5218,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1762,Z5698,Z1762,Z1762⟩,⟨(R u121 Z2547 121),Z6476,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z4224,(R (R Z7470 u80 80) u108 108),Z247⟩,⟨Z1125,Z5363,Z1125,Z1125⟩,⟨Z1923,(R Z5820 u120 120),Z1923,Z1923⟩,⟨(R Z2821 u120 120),Z6708,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4502 u120 120),Z7767,(R u65 Z430 65)⟩,⟨Z1326,Z5473,Z1326,Z1326⟩,⟨(R u57 Z2099 57),Z6018,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),Z6841,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4962,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,(R (R (R Z5585 u93 93) u120 120) u127 127),Z1557,Z1557⟩,⟨(R (R Z2316 u46 46) u61 61),Z6272,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,Z7001,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R Z7262 u75 75),(R u65 Z29 65)⟩,⟨(R u84 Z1004 84),(R Z5257 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1813,Z5745,Z1813,Z1813⟩,⟨Z2605,(R Z6518 u108 108),Z2605,Z2605⟩⟩,⟨⟨Z295,(R Z4313 u93 93),Z7572,Z295⟩,⟨(R u71 Z1161 71),(R Z5402 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1971,(R Z5852 u127 127),Z1971,Z1971⟩,⟨(R (R Z2875 u120 120) u127 127),Z6741,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4620 u127 127),(R Z7804 u108 108),(R Z489 u76 76)⟩,⟨Z1365,(R Z5500 u120 120),Z1365,Z1365⟩,⟨(R (R Z2161 u46 46) u58 58),Z6074,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6866,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4984,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1611,(R Z5624 u127 127),Z1611,Z1611⟩,⟨(R u126 Z2386 126),(R Z6318 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z7062,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R (R Z7303 u80 80) u108 108),(R u65 Z63 65)⟩,⟨Z1038,(R Z5310 u120 120),Z1038,Z1038⟩,⟨(R Z1839 u52 52),Z5772,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2658,Z6566,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),(R Z4360 u120 120),Z7651,(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),(R Z5423 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z5872 u120 120) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),(R Z6763 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4712 u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u12 Z1400 12),(R Z5516 u93 93),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2212,Z6136,Z2212,Z2212⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6905 u75 75),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u1 Z817 1),Z5015,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z5642 u127 127),Z1659,Z1659⟩,⟨Z2434,Z6370,Z2434,Z2434⟩,⟨Z3563,Z7129,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4068 u93 93),(R Z7413 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5339 u93 93) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1885,Z5794,Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),Z6636,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4422,(R Z7737 u108 108),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),(R Z5440 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,Z5986,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6802 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z621,Z4924,Z621,Z621⟩,⟨(R Z1443 u76 76),(R Z5551 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2250,(R Z6212 u75 75),Z2250,Z2250⟩,⟨Z3359,Z6950,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z892 84),(R Z5044 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1726,(R Z5671 u127 127),Z1726,Z1726⟩,⟨(R (R Z2501 u108 108) u128 128),Z6424,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3620,(R Z7185 u75 75),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R Z7241 u75 75),(R u1 Z15 1)⟩,⟨(R u84 Z944 84),(R Z5222 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1767,(R Z5704 u127 127),Z1767,Z1767⟩,⟨Z2556,Z6490,Z2556,Z2556⟩⟩,⟨⟨Z267,Z4240,(R (R Z7485 u80 80) u108 108),Z267⟩,⟨Z1129,Z5375,Z1129,Z1129⟩,⟨Z1937,(R Z5834 u127 127),Z1937,Z1937⟩,⟨Z2828,Z6717,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z453 12),Z4548,Z7775,(R u12 Z453 12)⟩,⟨Z1337,Z5479,Z1337,Z1337⟩,⟨(R u121 Z2115 121),(R Z6036 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z6847,Z3071,Z3071⟩⟩,⟨⟨Z695,(R Z4966 u93 93),Z695,Z695⟩,⟨Z1566,(R Z5595 u120 120),Z1566,Z1566⟩,⟨Z2332,Z6292,Z2332,Z2332⟩,⟨Z3451,(R Z7037 u75 75),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R Z7273 u75 75),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),Z5277,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1817,Z5754,Z1817,Z1817⟩,⟨Z2632,Z6532,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z303 7),Z4320,Z7598,(R u7 Z303 7)⟩,⟨(R u71 Z1169 71),Z5408,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,(R Z5859 u127 127),Z1977,Z1977⟩,⟨(R u64 Z2887 64),(R (R Z6749 u75 75) u80 80),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4648 u127 127),Z7822,(R u12 Z499 12)⟩,⟨Z1378,Z5504,Z1378,Z1378⟩,⟨Z2180,Z6092,Z2180,Z2180⟩,⟨(R u64 Z3217 64),Z6877,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4989,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u64 Z1616 64),Z5628,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2393 126),(R Z6330 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3517,(R Z7072 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,Z7333,(R u65 Z67 65)⟩,⟨Z1049,Z5316,Z1049,Z1049⟩,⟨Z1845,(R Z5778 u127 127),Z1845,Z1845⟩,⟨(R u116 Z2695 116),Z6584,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4369 u93 93),(R Z7663 u108 108),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),(R Z5427 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2019 71),Z5960,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z6782 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4722 u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1407,(R (R Z5520 u93 93) u127 127),Z1407,Z1407⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z6174 u75 75) u80 80),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3320,(R Z6917 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z847 65),(R Z5020 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R Z5647 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2449,Z6380,Z2449,Z2449⟩,⟨Z3569,Z7136,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4112 u120 120),(R (R Z7440 u80 80) u108 108),(R u84 Z179 84)⟩,⟨Z1105,Z5345,Z1105,Z1105⟩,⟨Z1899,(R Z5801 u127 127),Z1899,Z1899⟩,⟨Z2761,Z6652,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),Z4454,Z7743,(R u71 Z363 71)⟩,⟨(R Z1282 u93 93),Z5452,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2071,Z5994,Z2071,Z2071⟩,⟨(R u57 Z3020 57),(R Z6814 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z632,Z4929,Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5565 u93 93) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2254,(R (R Z6220 u75 75) u108 108),Z2254,Z2254⟩,⟨Z3376,Z6972,Z3376,Z3376⟩⟩,⟨⟨Z899,(R Z5051 u120 120),Z899,Z899⟩,⟨Z1744,Z5678,Z1744,Z1744⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),(R Z6434 u108 108),(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,⟨Z3656,(R (R (R Z7198 u75 75) u80 80) u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7252 u75 75),(R u65 Z20 65)⟩,⟨Z969,(R (R Z5234 u93 93) u127 127),Z969,Z969⟩,⟨Z1788,(R Z5714 u120 120),Z1788,Z1788⟩,⟨(R (R Z2585 u54 54) u58 58),Z6500,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z287,(R Z4250 u127 127),Z7513,Z287⟩,⟨(R u7 Z1139 7),Z5380,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1953,(R Z5840 u120 120),Z1953,Z1953⟩,⟨Z2839,Z6725,Z2839,Z2839⟩⟩,⟨⟨Z473,Z4584,Z7781,Z473⟩,⟨Z1341,(R Z5487 u127 127),Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z6050,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6852 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4970 u93 93),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1585,(R Z5605 u120 120),Z1585,Z1585⟩,⟨Z2344,(R Z6300 u80 80),Z2344,Z2344⟩,⟨Z3469,(R Z7044 u75 75),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R (R Z7283 u75 75) u108 108),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5288,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1822,Z5759,Z1822,Z1822⟩,⟨(R u116 Z2643 116),Z6542,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4336,(R Z7608 u108 108),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5412 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),(R Z5863 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z6753 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4672 u127 127),(R Z7827 u108 108),(R u12 Z547 12)⟩,⟨(R Z1390 u75 75),(R Z5508 u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6885,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z770 12),Z4994,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1634,Z5632,Z1634,Z1634⟩,⟨Z2404,(R Z6340 u80 80),Z2404,Z2404⟩,⟨Z3524,Z7085,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7353,(R u65 Z71 65)⟩,⟨(R Z1073 u93 93),Z5322,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u116 Z1856 116),(R Z5782 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6600,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z334,(R Z4392 u93 93),(R Z7693 u108 108),Z334⟩,⟨(R u84 Z1225 84),Z5431,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2030,(R Z5970 u80 80),Z2030,Z2030⟩,⟨(R u121 Z2959 121),(R Z6786 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z4726 u120 120) u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u84 Z1422 84),(R (R Z5531 u93 93) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2241 u75 75),(R Z6184 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3324,Z6924,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z856 65),Z5027,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R (R Z5651 u120 120) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u127 127),Z6392,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3589,Z7153,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4196,(R Z7453 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R Z5349 u120 120),Z1110,Z1110⟩,⟨Z1905,(R Z5808 u120 120),Z1905,Z1905⟩,⟨Z2770,Z6664,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z370 71),Z4462,(R Z7750 u108 108),(R u71 Z370 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5461 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2080 u120 120),Z6002,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3030 57),(R Z6825 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4944,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1541 126),(R (R Z5576 u93 93) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u12 Z2258 12),Z6240,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3385,Z6982,Z3385,Z3385⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5055 u120 120) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1753,Z5685,Z1753,Z1753⟩,⟨(R u57 Z2515 57),Z6452,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3666,(R Z7204 u75 75),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R Z7258 u75 75),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5245,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1799,(R Z5731 u127 127),Z1799,Z1799⟩,⟨Z2596,Z6508,Z2596,Z2596⟩⟩,⟨⟨Z291,(R Z4302 u120 120),Z7530,Z291⟩,⟨(R u7 Z1146 7),(R Z5394 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1961,(R Z5846 u127 127),Z1961,Z1961⟩,⟨Z2864,(R Z6733 u80 80),Z2864,Z2864⟩⟩,⟨⟨Z485,Z4602,(R Z7793 u108 108),Z485⟩,⟨Z1351,(R Z5496 u120 120),Z1351,Z1351⟩,⟨Z2138,Z6064,Z2138,Z2138⟩,⟨(R u126 Z3199 126),(R Z6859 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4978 u93 93) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5614 u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2377 126),(R Z6310 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3473,Z7054,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R Z7293 u80 80),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5302 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1829,(R Z5767 u127 127),Z1829,Z1829⟩,⟨(R u116 Z2649 116),Z6552,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4348,Z7633,(R u71 Z321 71)⟩,⟨Z1197,(R Z5417 u127 127),Z1197,Z1197⟩,⟨(R u7 Z1996 7),(R Z5868 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z6757 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4692 u127 127),(R Z7845 u108 108),(R u12 Z551 12)⟩,⟨Z1394,(R Z5512 u93 93),Z1394,Z1394⟩,⟨Z2194,Z6124,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6892,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z777 12),(R Z5001 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5636,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2428,Z6360,Z2428,Z2428⟩,⟨Z3546,(R Z7114 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R Z7366 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5326 u127 127),Z1077,Z1077⟩,⟨(R Z1866 u108 108),(R Z5786 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u116 Z2713 116) u120 120),Z6626,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4410 u93 93) u120 120),(R Z7729 u108 108),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),Z5436,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2047,Z5978,Z2047,Z2047⟩,⟨(R u121 Z2963 121),Z6794,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,(R Z4731 u127 127),Z599,Z599⟩,⟨(R u84 Z1431 84),(R Z5544 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u12 Z2246 12),(R Z6196 u75 75),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3351,(R Z6936 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z884,(R Z5035 u127 127),Z884,Z884⟩,⟨Z1706,Z5663,Z1706,Z1706⟩,⟨Z2463,Z6408,Z2463,Z2463⟩,⟨Z3595,(R Z7167 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4216,(R (R Z7457 u80 80) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,Z5356,Z1119,Z1119⟩,⟨Z1919,(R Z5814 u120 120),Z1919,Z1919⟩,⟨(R u126 Z2807 126),Z6688,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4468 u127 127),Z7760,(R u1 Z398 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5468,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z6010,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6833,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z654,Z4950,Z654,Z654⟩,⟨(R u126 Z1546 126),(R (R Z5581 u93 93) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u12 Z2262 12),Z6256,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3425,Z6994,Z3425,Z3425⟩⟩,⟨⟨Z909,Z5206,Z909,Z909⟩,⟨Z1758,(R Z5692 u127 127),Z1758,Z1758⟩,⟨(R u121 Z2538 121),Z6464,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3696,(R (R Z7223 u75 75) u108 108),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R (R Z7234 u75 75) u108 108),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R Z5219 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1763,(R Z5699 u120 120),Z1763,Z1763⟩,⟨(R u121 Z2548 121),(R Z6478 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z259,Z4228,(R (R Z7475 u80 80) u108 108),Z259⟩,⟨Z1126,Z5371,Z1126,Z1126⟩,⟨Z1924,Z5821,Z1924,Z1924⟩,⟨Z2825,Z6713,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),(R Z4510 u127 127),Z7769,(R u65 Z431 65)⟩,⟨Z1328,Z5475,Z1328,Z1328⟩,⟨(R u57 Z2100 57),Z6020,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),Z6843,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4963 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1560,(R (R Z5586 u93 93) u127 127),Z1560,Z1560⟩,⟨(R (R Z2318 u46 46) u61 61),Z6276,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,(R Z7005 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R Z7264 u75 75),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5268,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1814,(R Z5750 u120 120),Z1814,Z1814⟩,⟨Z2611,(R Z6520 u108 108),Z2611,Z2611⟩⟩,⟨⟨Z296,(R Z4316 u93 93),Z7590,Z296⟩,⟨(R u71 Z1163 71),(R Z5405 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1974,(R Z5854 u120 120),Z1974,Z1974⟩,⟨(R (R Z2876 u120 120) u127 127),Z6743,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z490 u76 76),Z4624,(R Z7808 u108 108),(R Z490 u76 76)⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨(R (R Z2162 u46 46) u58 58),Z6080,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3208 126),(R Z6870 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4985,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1612,Z5625,Z1612,Z1612⟩,⟨(R u126 Z2388 126),(R Z6320 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,(R Z7064 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,Z7320,(R u65 Z64 65)⟩,⟨Z1041,(R (R Z5311 u120 120) u127 127),Z1041,Z1041⟩,⟨(R Z1842 u52 52),(R Z5773 u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2659,Z6568,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),Z4364,Z7654,(R u71 Z327 71)⟩,⟨(R Z1208 u20 20),(R Z5424 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2013 71),Z5954,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z6768,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z556 12),Z4716,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1401,(R Z5517 u93 93),Z1401,Z1401⟩,⟨Z2214,(R Z6154 u108 108),Z2214,Z2214⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6906 u75 75),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u1 Z823 1),Z5016,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5644 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,Z6372,Z2438,Z2438⟩,⟨Z3564,Z7130,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4069,(R (R Z7419 u80 80) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5341,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1888,Z5798,Z1888,Z1888⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6638 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4434,Z7738,(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z5441,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2061,Z5988,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6806,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z623,Z4925,Z623,Z623⟩,⟨Z1461,(R (R Z5556 u93 93) u120 120),Z1461,Z1461⟩,⟨(R u12 Z2251 12),(R Z6214 u75 75),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3372,(R Z6955 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u84 Z894 84),(R Z5046 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1729,Z5672,Z1729,Z1729⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6428,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3642,(R (R Z7192 u75 75) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R (R Z7244 u75 75) u108 108),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),(R Z5226 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1771,(R Z5705 u120 120),Z1771,Z1771⟩,⟨Z2560,Z6492,Z2560,Z2560⟩⟩,⟨⟨Z268,(R Z4242 u120 120),Z7502,Z268⟩,⟨(R u7 Z1132 7),Z5376,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5835 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2830,Z6719,Z2830,Z2830⟩⟩,⟨⟨(R u12 Z456 12),Z4554,Z7777,(R u12 Z456 12)⟩,⟨Z1338,(R Z5480 u127 127),Z1338,Z1338⟩,⟨(R u121 Z2117 121),Z6040,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6848,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4967 u93 93),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1574,Z5596,Z1574,Z1574⟩,⟨Z2334,(R Z6294 u80 80),Z2334,Z2334⟩,⟨Z3454,(R (R Z7038 u75 75) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R (R Z7274 u75 75) u108 108),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5278,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1818,Z5756,Z1818,Z1818⟩,⟨(R Z2634 u52 52),Z6534,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z313 7),Z4322,(R Z7601 u108 108),(R u7 Z313 7)⟩,⟨(R u71 Z1171 71),(R Z5409 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),(R Z5860 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,(R Z6750 u75 75),Z2888,Z2888⟩⟩,⟨⟨(R u12 Z503 12),Z4666,(R Z7823 u108 108),(R u12 Z503 12)⟩,⟨Z1385,(R Z5505 u127 127),Z1385,Z1385⟩,⟨(R Z2183 u108 108),Z6100,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 Z3220 64),(R Z6878 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4990 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1623,(R Z5629 u120 120),Z1623,Z1623⟩,⟨(R u126 Z2394 126),(R Z6332 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3519,(R Z7073 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,Z7334,(R u65 Z68 65)⟩,⟨Z1056,Z5317,Z1056,Z1056⟩,⟨(R u116 Z1847 116),Z5779,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6586 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4370 u93 93),Z7672,(R u71 Z331 71)⟩,⟨(R u84 Z1219 84),(R (R Z5428 u93 93) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2021 71),(R Z5962 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R Z6783 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z560 12),(R Z4723 u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1410 12),(R Z5525 u93 93),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2238 u75 75) u108 108),(R (R Z6176 u75 75) u80 80),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3321,Z6920,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z849 65),Z5024,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5648,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u127 127),Z6382,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3570,(R Z7141 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4116,(R Z7444 u80 80),(R u84 Z183 84)⟩,⟨Z1107,Z5346,Z1107,Z1107⟩,⟨Z1900,(R Z5804 u120 120),Z1900,Z1900⟩,⟨Z2766,Z6656,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z364 71),Z4455,(R Z7744 u108 108),(R u71 Z364 71)⟩,⟨Z1288,(R Z5453 u127 127),Z1288,Z1288⟩,⟨Z2074,Z5996,Z2074,Z2074⟩,⟨(R u57 Z3021 57),Z6818,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4934 u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5569 u93 93) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u12 Z2255 12),(R Z6224 u75 75),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3378,Z6973,Z3378,Z3378⟩⟩,⟨⟨(R u84 Z901 84),Z5052,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1746,(R Z5679 u127 127),Z1746,Z1746⟩,⟨Z2507,Z6440,Z2507,Z2507⟩,⟨Z3658,(R (R Z7199 u75 75) u80 80),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R Z7253 u75 75) u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z997 84),Z5239,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1791,Z5715,Z1791,Z1791⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6502,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z288,(R Z4252 u127 127),(R Z7518 u108 108),Z288⟩,⟨(R u7 Z1141 7),(R Z5381 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1954,Z5841,Z1954,Z1954⟩,⟨Z2842,(R Z6727 u108 108),Z2842,Z2842⟩⟩,⟨⟨Z476,Z4590,(R Z7783 u108 108),Z476⟩,⟨Z1346,(R Z5491 u120 120),Z1346,Z1346⟩,⟨(R u121 Z2125 121),Z6052,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6855,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z703,(R Z4971 u93 93),Z703,Z703⟩,⟨(R Z1600 u93 93),Z5606,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2345,(R Z6304 u80 80),Z2345,Z2345⟩,⟨Z3470,(R Z7046 u75 75),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7284 u75 75),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),(R Z5291 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1823,(R Z5760 u127 127),Z1823,Z1823⟩,⟨(R u116 Z2645 116),Z6546,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4340,(R Z7614 u108 108),(R u71 Z318 71)⟩,⟨Z1177,(R Z5414 u127 127),Z1177,Z1177⟩,⟨(R u7 Z1992 7),Z5864,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z6754 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4682 u120 120),(R Z7829 u108 108),(R u12 Z548 12)⟩,⟨(R Z1391 u75 75),(R Z5509 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2188 u108 108),Z6116,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6886 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u12 Z771 12),Z4998,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1637,Z5633,Z1637,Z1637⟩,⟨Z2407,(R Z6348 u80 80),Z2407,Z2407⟩,⟨Z3531,(R Z7091 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3881,(R Z7358 u108 108),Z87⟩,⟨(R Z1074 u93 93),Z5323,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1857,(R Z5783 u120 120),Z1857,Z1857⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6602,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4396 u93 93),Z7698,(R u7 Z335 7)⟩,⟨(R Z1232 u120 120),Z5432,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2041,(R Z5972 u80 80),Z2041,Z2041⟩,⟨(R u121 Z2960 121),(R Z6788 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4727 u120 120) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u84 Z1425 84),(R Z5534 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2243,(R Z6188 u75 75),Z2243,Z2243⟩,⟨Z3325,(R Z6928 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z859,(R Z5028 u127 127),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5652 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6398,Z2454,Z2454⟩,⟨Z3591,(R Z7154 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4198 u93 93),(R Z7454 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5350,Z1114,Z1114⟩,⟨Z1908,(R Z5810 u127 127),Z1908,Z1908⟩,⟨Z2771,Z6672,Z2771,Z2771⟩⟩,⟨⟨Z387,Z4464,Z7751,Z387⟩,⟨(R (R Z1311 u30 30) u58 58),Z5462,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2081 u120 120),Z6004,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3031 57),Z6828,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z651 u93 93),Z4946,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1542 126),(R Z5577 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2259,Z6244,Z2259,Z2259⟩,⟨Z3386,Z6983,Z3386,Z3386⟩⟩,⟨⟨(R u84 Z905 84),(R Z5056 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1755,(R Z5686 u127 127),Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6454,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3672,(R (R Z7211 u75 75) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R Z7259 u75 75),(R u65 Z26 65)⟩,⟨(R u84 Z1001 84),(R Z5246 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1802,Z5736,Z1802,Z1802⟩,⟨(R u116 Z2598 116),Z6512,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z292,(R Z4304 u120 120),Z7531,Z292⟩,⟨(R u7 Z1148 7),(R Z5396 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1962,Z5848,Z1962,Z1962⟩,⟨(R (R Z2872 u120 120) u127 127),Z6738,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z486,Z4608,Z7798,Z486⟩,⟨Z1358,Z5497,Z1358,Z1358⟩,⟨(R (R Z2157 u46 46) u58 58),Z6068,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6860,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4979,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u127 127),Z5615,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2380 126),(R Z6312 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,Z7056,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R Z7295 u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),Z5303,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,Z5769,Z1831,Z1831⟩,⟨Z2651,(R Z6554 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z4350,(R Z7639 u108 108),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R Z5418 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5869 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6758 u75 75),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4698 u120 120),Z7847,(R u12 Z552 12)⟩,⟨Z1395,(R Z5513 u93 93),Z1395,Z1395⟩,⟨Z2196,Z6126,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6897 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z782,Z5002,Z782,Z782⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5637 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2429,Z6362,Z2429,Z2429⟩,⟨Z3547,Z7118,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4056,Z7380,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5330 u93 93),Z1079,Z1079⟩,⟨Z1871,(R (R Z5787 u120 120) u127 127),Z1871,Z1871⟩,⟨Z2719,Z6628,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4412 u93 93) u120 120),Z7734,(R u7 Z339 7)⟩,⟨(R u57 Z1244 57),Z5437,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2054,Z5980,Z2054,Z2054⟩,⟨(R u121 Z2964 121),Z6795,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z603,(R Z4732 u127 127),Z603,Z603⟩,⟨Z1433,(R Z5547 u93 93),Z1433,Z1433⟩,⟨Z2247,(R Z6200 u75 75),Z2247,Z2247⟩,⟨Z3353,(R Z6937 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z885 u20 20),(R Z5039 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,Z5665,Z1712,Z1712⟩,⟨(R u64 Z2464 64),Z6416,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3608,(R Z7169 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4218,(R Z7460 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z5360 u120 120),Z1121,Z1121⟩,⟨Z1920,(R (R Z5815 u120 120) u127 127),Z1920,Z1920⟩,⟨(R u126 Z2815 126),(R Z6690 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4474,Z7762,(R u65 Z418 65)⟩,⟨Z1319,(R Z5470 u120 120),Z1319,Z1319⟩,⟨(R u57 Z2089 57),Z6012,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6835 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,(R Z4951 u127 127),Z657,Z657⟩,⟨(R Z1547 u93 93),(R Z5582 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,⟨Z3427,Z6996,Z3427,Z3427⟩⟩,⟨⟨Z910,(R Z5208 u93 93),Z910,Z910⟩,⟨Z1759,(R Z5695 u120 120),Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z6468,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,(R Z7226 u75 75),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,(R Z7238 u75 75),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),Z5220,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1764,(R Z5701 u127 127),Z1764,Z1764⟩,⟨(R u121 Z2550 121),(R Z6480 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z262,Z4236,(R (R Z7479 u80 80) u108 108),Z262⟩,⟨Z1127,(R Z5372 u127 127),Z1127,Z1127⟩,⟨Z1928,(R Z5822 u127 127),Z1928,Z1928⟩,⟨Z2826,(R Z6714 u75 75),Z2826,Z2826⟩⟩,⟨⟨Z440,Z4524,Z7771,Z440⟩,⟨Z1331,Z5476,Z1331,Z1331⟩,⟨(R u57 Z2102 57),Z6026,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3060 121),(R Z6844 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z683,Z4964,Z683,Z683⟩,⟨Z1564,Z5590,Z1564,Z1564⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6280 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,(R Z7012 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R Z7265 u75 75),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5275,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1815,(R (R Z5751 u120 120) u127 127),Z1815,Z1815⟩,⟨Z2613,Z6524,Z2613,Z2613⟩⟩,⟨⟨Z297,Z4318,(R Z7593 u108 108),Z297⟩,⟨(R u71 Z1165 71),Z5406,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1975,Z5855,Z1975,Z1975⟩,⟨(R Z2877 u127 127),(R Z6744 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z491,Z4636,Z7809,Z491⟩,⟨Z1372,(R Z5502 u127 127),Z1372,Z1372⟩,⟨Z2169,Z6082,Z2169,Z2169⟩,⟨(R u126 Z3209 126),(R Z6874 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4987,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z5626,Z1614,Z1614⟩,⟨(R u126 Z2390 126),(R Z6324 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z7067,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,Z7329,(R u65 Z65 65)⟩,⟨Z1044,(R Z5312 u127 127),Z1044,Z1044⟩,⟨(R Z1843 u52 52),(R Z5776 u120 120),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2665,Z6576,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),(R Z4366 u127 127),(R Z7656 u108 108),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),(R Z5425 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),Z5956,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),(R Z6775 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4720 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u12 Z1404 12),(R (R Z5518 u93 93) u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2232,Z6168,Z2232,Z2232⟩,⟨Z3318,(R Z6907 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z843 65),(R Z5018 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z5645,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2440,Z6374,Z2440,Z2440⟩,⟨Z3566,Z7132,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z4082,(R (R Z7430 u80 80) u108 108),Z141⟩,⟨(R (R Z1102 u30 30) u54 54),Z5342,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1893,(R Z5799 u120 120),Z1893,Z1893⟩,⟨Z2755,(R Z6640 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z344 7),Z4450,Z7740,(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5442 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,Z5990,Z2067,Z2067⟩,⟨Z3018,Z6807,Z3018,Z3018⟩⟩,⟨⟨Z625,Z4927,Z625,Z625⟩,⟨Z1464,(R (R Z5558 u93 93) u127 127),Z1464,Z1464⟩,⟨(R u12 Z2252 12),(R Z6216 u75 75),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3373,Z6958,Z3373,Z3373⟩⟩,⟨⟨Z895,(R Z5048 u120 120),Z895,Z895⟩,⟨Z1740,Z5673,Z1740,Z1740⟩,⟨(R (R Z2504 u80 80) u128 128),Z6430,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3645,(R (R Z7193 u75 75) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R Z7248 u75 75),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),(R Z5227 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1773,(R (R Z5706 u120 120) u127 127),Z1773,Z1773⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6494,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z269,Z4248,(R Z7508 u108 108),Z269⟩,⟨(R u7 Z1135 7),Z5377,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5836 u120 120) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2833,Z6720,Z2833,Z2833⟩⟩,⟨⟨Z459,Z4562,(R Z7778 u108 108),Z459⟩,⟨Z1339,Z5484,Z1339,Z1339⟩,⟨(R u121 Z2119 121),(R Z6044 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3106 116),Z6849,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z700 u80 80),(R Z4968 u93 93),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1578,(R Z5597 u127 127),Z1578,Z1578⟩,⟨Z2336,(R Z6296 u80 80),Z2336,Z2336⟩,⟨Z3456,(R Z7041 u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3803,(R Z7275 u75 75),Z35⟩,⟨(R u84 Z1010 84),Z5281,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1819,Z5757,Z1819,Z1819⟩,⟨(R Z2637 u52 52),Z6536,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4328,Z7602,(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z5410,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),(R (R Z5861 u120 120) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 Z2898 64),(R Z6751 u75 75),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z512,Z4668,Z7824,Z512⟩,⟨(R Z1388 u75 75),(R Z5506 u120 120),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2185 u108 108),(R Z6110 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u64 Z3221 64),(R Z6880 u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4991,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u64 Z1626 64),Z5630,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2401,(R (R Z6334 u80 80) u108 108),Z2401,Z2401⟩,⟨Z3521,(R Z7075 u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,Z7340,(R u65 Z69 65)⟩,⟨(R Z1070 u93 93),Z5320,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u116 Z1850 116),(R Z5780 u120 120),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2700 116),(R Z6588 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4384 u93 93),Z7688,(R u71 Z332 71)⟩,⟨(R u84 Z1220 84),(R Z5429 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2022 71),(R Z5964 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z6784 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4724 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u12 Z1413 12),(R (R Z5529 u93 93) u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6180 u75 75),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3322,Z6922,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z853 65),Z5025,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R Z5649 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z6384,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,Z7145,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4120 u127 127),(R Z7446 u80 80),(R Z189 u76 76)⟩,⟨Z1108,Z5347,Z1108,Z1108⟩,⟨Z1902,Z5805,Z1902,Z1902⟩,⟨Z2767,(R Z6658 u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u71 Z366 71),(R Z4458 u120 120),Z7747,(R u71 Z366 71)⟩,⟨Z1296,Z5455,Z1296,Z1296⟩,⟨(R Z2077 u120 120),Z5998,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3022 57),Z6819,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z647,Z4939,Z647,Z647⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5570 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2256,(R Z6232 u75 75),Z2256,Z2256⟩,⟨Z3382,Z6976,Z3382,Z3382⟩⟩,⟨⟨(R u84 Z902 84),(R Z5053 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1749,Z5680,Z1749,Z1749⟩,⟨(R u57 Z2509 57),Z6446,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R (R Z7201 u75 75) u80 80),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7254 u75 75),(R u65 Z22 65)⟩,⟨(R u84 Z998 84),Z5243,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1793,Z5717,Z1793,Z1793⟩,⟨(R u116 Z2589 116),Z6504,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z289,(R Z4260 u93 93),Z7526,Z289⟩,⟨(R u7 Z1143 7),(R Z5387 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1956,(R Z5842 u127 127),Z1956,Z1956⟩,⟨Z2843,(R Z6731 u75 75),Z2843,Z2843⟩⟩,⟨⟨Z483,Z4594,(R Z7787 u108 108),Z483⟩,⟨Z1347,Z5492,Z1347,Z1347⟩,⟨(R u121 Z2126 121),Z6056,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),Z6856,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z704 u80 80),(R Z4972 u93 93),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5609,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2346,(R Z6306 u80 80),Z2346,Z2346⟩,⟨Z3471,(R Z7047 u75 75),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R (R Z7287 u75 75) u108 108),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5296,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1825,Z5761,Z1825,Z1825⟩,⟨(R u116 Z2646 116),Z6548,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4342,(R Z7623 u108 108),(R u71 Z319 71)⟩,⟨Z1182,(R Z5415 u120 120),Z1182,Z1182⟩,⟨(R u7 Z1993 7),(R Z5866 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z6755 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4684 u120 120),Z7836,(R u12 Z549 12)⟩,⟨(R Z1392 u75 75),(R Z5510 u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6889,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z774,(R Z4999 u120 120),Z774,Z774⟩,⟨Z1643,Z5634,Z1643,Z1643⟩,⟨Z2412,Z6350,Z2412,Z2412⟩,⟨Z3534,Z7097,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3907,Z7359,Z88⟩,⟨(R Z1075 u93 93),(R Z5324 u120 120),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u116 Z1860 116),Z5784,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6610,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4404 u93 93),(R Z7701 u108 108),(R u7 Z336 7)⟩,⟨Z1235,Z5433,Z1235,Z1235⟩,⟨Z2042,Z5974,Z2042,Z2042⟩,⟨(R u121 Z2961 121),(R (R Z6789 u80 80) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z4728 u120 120) u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1427,(R Z5540 u93 93),Z1427,Z1427⟩,⟨Z2244,(R Z6192 u75 75),Z2244,Z2244⟩,⟨Z3326,Z6929,Z3326,Z3326⟩⟩,⟨⟨Z864,Z5029,Z864,Z864⟩,⟨(R u65 Z1701 65),(R Z5660 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z6400,Z2459,Z2459⟩,⟨Z3593,(R Z7159 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4201,(R Z7455 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,(R Z5351 u127 127),Z1115,Z1115⟩,⟨Z1911,Z5812,Z1911,Z1911⟩,⟨(R u126 Z2803 126),(R Z6674 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4466 u127 127),Z7753,(R u1 Z389 1)⟩,⟨(R Z1312 u58 58),(R Z5463 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2082 u120 120),Z6006,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3032 57),Z6830,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z652,Z4947,Z652,Z652⟩,⟨(R u126 Z1544 126),(R (R Z5578 u93 93) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u12 Z2260 12),Z6248,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3388,(R Z6988 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u84 Z906 84),Z5198,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1756,(R Z5690 u120 120),Z1756,Z1756⟩,⟨(R u57 Z2524 57),Z6456,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3675,(R Z7217 u75 75),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,(R Z7260 u75 75),(R u65 Z27 65)⟩,⟨(R u84 Z1002 84),Z5248,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1805,(R Z5740 u120 120),Z1805,Z1805⟩,⟨(R u116 Z2599 116),Z6514,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z293,Z4308,(R Z7535 u108 108),Z293⟩,⟨(R u7 Z1149 7),(R Z5400 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1963,(R Z5850 u120 120),Z1963,Z1963⟩,⟨(R (R Z2873 u120 120) u127 127),Z6739,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4610 u120 120),(R Z7799 u108 108),(R Z487 u76 76)⟩,⟨Z1363,(R Z5498 u127 127),Z1363,Z1363⟩,⟨(R (R Z2159 u46 46) u58 58),Z6070,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6864,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4981,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5616 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2382 126),(R Z6314 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,Z7057,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R Z7296 u80 80),(R u1 Z45 1)⟩,⟨Z1023,(R Z5307 u120 120),Z1023,Z1023⟩,⟨Z1833,Z5770,Z1833,Z1833⟩,⟨Z2655,Z6558,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z4356,Z7643,(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),(R Z5419 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z5870 u120 120) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R (R Z6760 u75 75) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4706 u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u12 Z1397 12),(R Z5514 u93 93),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2198,Z6128,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6901 u75 75),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z811,Z5010,Z811,Z811⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5640 u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2431,Z6364,Z2431,Z2431⟩,⟨Z3548,(R Z7124 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4058,(R Z7392 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5336 u93 93),Z1082,Z1082⟩,⟨Z1874,(R Z5788 u127 127),Z1874,Z1874⟩,⟨Z2735,Z6632,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),(R Z4416 u93 93),Z7735,(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),Z5438,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,Z5982,Z2055,Z2055⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6799,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,Z4921,Z609,Z609⟩,⟨(R u84 Z1435 84),(R Z5549 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2248,(R Z6204 u75 75),Z2248,Z2248⟩,⟨Z3355,(R (R Z6942 u80 80) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z887 u20 20),Z5040,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1723,(R Z5669 u120 120),Z1723,Z1723⟩,⟨Z2472,Z6418,Z2472,Z2472⟩,⟨Z3610,(R Z7176 u75 75),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4220,(R Z7461 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1123,Z5361,Z1123,Z1123⟩,⟨Z1921,(R Z5816 u127 127),Z1921,Z1921⟩,⟨(R u126 Z2816 126),(R Z6698 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4478,(R Z7763 u108 108),(R u65 Z421 65)⟩,⟨Z1320,Z5471,Z1320,Z1320⟩,⟨(R u57 Z2095 57),(R Z6014 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6839,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z663,Z4954,Z663,Z663⟩,⟨Z1553,(R (R Z5583 u93 93) u127 127),Z1553,Z1553⟩,⟨Z2308,Z6264,Z2308,Z2308⟩,⟨Z3428,(R Z6997 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z915,Z5209,Z915,Z915⟩,⟨Z1760,Z5696,Z1760,Z1760⟩,⟨(R u121 Z2542 121),Z6472,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,(R Z7227 u75 75),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28396 ok28396)
