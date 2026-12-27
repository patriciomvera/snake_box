import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s41109 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539301) (lf 6272586616372495335436) (lf 155653)) (node (lf 26941055082509) (lf 1035926877187244056) (lf 7969930296323065118788) (lf 26941055082509)) (node (lf 972888033719779464) (lf 8043618185729653817398) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047274569) (lf 134700241584150) (lf 7047274569) (lf 7047274569))) (node (node (lf 106507) (lf 100059182235659) (lf 828753594659684372) (lf 106507)) (node (lf 1482805) (lf 1117024657037197336) (lf 1482805) (lf 1482805)) (node (lf 14966972619) (lf 126456320278586) (lf 14966972619) (lf 14966972619)) (node (lf 2056437) (lf 1103496269726875696) (lf 2056437) (lf 2056437))) (node (node (lf 963870385950048390) (lf 954863185889493046) (lf 882787997316579350) (lf 963870385950048390)) (node (lf 12685107381) (lf 1117018059967332380) (lf 12685107381) (lf 12685107381)) (node (lf 122610110881991) (lf 119860995244116) (lf 122610110881991) (lf 122610110881991)) (node (lf 3252619) (lf 5534653800828964536328) (lf 3252619) (lf 3252619))) (node (node (lf 99517413499013) (lf 119856096428122) (lf 7453313359374526644262) (lf 99517413499013)) (node (lf 125908377182341) (lf 125355869110316) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967070927) (lf 1130504670667014152) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 6789167505832317108232) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3506547) (lf 7231889365801174908940) (lf 1204359)) (node (lf 8707655931444491223180) (lf 963872580610506776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8043708269824413548682) (lf 112162400469046) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630361895557480490) (lf 1130494776941264932) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 94567463469188) (lf 9329000476) (lf 936849882931986452) (lf 94567463469188)) (node (lf 34638307680295) (lf 900818886352863260) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948559) (lf 954873079279550536) (lf 16174948559) (lf 16174948559)) (node (lf 2007269) (lf 1130534360702631992) (lf 2007269) (lf 2007269))) (node (node (lf 32437673631771) (lf 963872583899070522) (lf 8191210137324945391642) (lf 32437673631771)) (node (lf 12819341497) (lf 8855247897879028072492) (lf 12819341497) (lf 12819341497)) (node (lf 66526426882133) (lf 8486529212276024311894) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 792708304429285384) (lf 3162383) (lf 3162383))) (node (node (lf 819750800901554310) (lf 1080990363466727526) (lf 7969930279830390702118) (lf 819750800901554310)) (node (lf 127007083520195) (lf 819754095341912116) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504023779) (lf 1130485979237498892) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 7969822176946659196936) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 1879244811) (lf 882782499758440460) (lf 2483134469)) (node (lf 11879702695) (lf 1026932871938015256) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871749) (lf 8486529194683838267446) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192058063) (lf 1103478676869480486) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288473609) (lf 1116987274916986924) (lf 114356189265940) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 954865381221548060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698602707) (lf 13422641224) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 1130525565414785092) (lf 2039929) (lf 2039929))) (node (node (lf 156132597514252) (lf 1035937874786959432) (lf 7010555471708161441828) (lf 156132597514252)) (node (lf 13356277955) (lf 102266124582956) (lf 13356277955) (lf 13356277955)) (node (lf 14564384969) (lf 14630600794) (lf 14564384969) (lf 14564384969)) (node (lf 3522841) (lf 7231799291609604079624) (lf 3522841) (lf 3522841))) (node (node (lf 3288637449) (lf 16644104312) (lf 828759095439196208) (lf 3288637449)) (node (lf 48933703852103) (lf 8855355988668131672116) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307497435301) (lf 1130534357749841932) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440973) (lf 7674755336560062316552) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122439) (lf 117657073008664) (lf 82470351585300) (lf 1122439)) (node (lf 16174686381) (lf 1035945568885194776) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 112162668904506) (lf 1695823) (lf 1695823)) (node (lf 132507192107185) (lf 1130507971483648042) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801187861) (lf 1026919680415924276) (lf 7305658333195195957270) (lf 46732801187861)) (node (lf 12416639157) (lf 1035944469373550620) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785989) (lf 8855473095452583051340) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056429) (lf 1130534361910591562) (lf 2056429) (lf 2056429))) (node (node (lf 15235063971) (lf 116557561544788) (lf 7969930278730879074340) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 7896161321232462676012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224371956933029609626) (lf 16643981418) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522857) (lf 7305649318299359805448) (lf 3522857) (lf 3522857))) (node (node (lf 90067113590792198824411146) (lf 810742494416699416) (lf 8191246182614638837816) (lf 90067113590792198824411146)) (node (lf 99135754527527676485877828) (lf 8855419039062914973748) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407143297191) (lf 134704670638100) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 891789696731086860) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 6125057699778824273932) (lf 155659)) (node (lf 97318390292645) (lf 12080021528) (lf 7969930297422576746566) (lf 97318390292645)) (node (lf 50032947060803) (lf 102266795671606) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500738633) (lf 1130494776270176282) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155211) (lf 109960491499548) (lf 792726996127137812) (lf 1155211)) (node (lf 11363446580124630417428) (lf 819749693805658140) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16040845519) (lf 131953878499386) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 1130525564072607792) (lf 2056439) (lf 2056439))) (node (node (lf 31337759301641) (lf 1035927978913873974) (lf 6272631660065350516762) (lf 31337759301641)) (node (lf 12685058221) (lf 15435874332) (lf 12685058221) (lf 12685058221)) (node (lf 122609976631495) (lf 125358553464916) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 6493884492663606050824) (lf 3514795) (lf 3514795))) (node (node (lf 810742502000967812) (lf 14630469639) (lf 828753597881057318) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 1116987273641803820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827037) (lf 1103490769484300296) (lf 1827037) (lf 1827037)) (node (lf 3359035) (lf 7969759126551875895304) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3424633) (lf 6789194529629104635916) (lf 1335435)) (node (lf 1433647) (lf 12482723864) (lf 1433647) (lf 1433647)) (node (lf 981897982089117834) (lf 8855392018564662329398) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676941) (lf 1103483074781839396) (lf 15906676941) (lf 15906676941))) (node (node (lf 253969) (lf 136348770959388) (lf 972881979022753812) (lf 253969)) (node (lf 93696104730989123407855638) (lf 1035926877187244060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948553) (lf 9150548940839411433544) (lf 16174948553) (lf 16174948553)) (node (lf 8121147495) (lf 1130517868430622782) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 1026922976333217799) (lf 6789149506826970382372) (lf 50031738740763)) (node (lf 1564857) (lf 7896026213243641315372) (lf 1564857) (lf 1564857)) (node (lf 66526426882073) (lf 8855473100950141190230) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 891787497707831304) (lf 3293455) (lf 3293455))) (node (node (lf 8486322024707295297670) (lf 15435874315) (lf 7231916403891613597738) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 8855274923874838855732) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007331) (lf 1130496974353940492) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 7305766411889671651336) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 98965375057944) (lf 972854492306014220) (lf 9463472261)) (node (lf 12819226795) (lf 1117004865827602456) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323589) (lf 125356540198966) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317645164718) (lf 1130507971215212582) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1543675923) (lf 819754097556504628) (lf 6125012669280108625942) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 918844280247222300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569875) (lf 7896161338824648720460) (lf 14698569875) (lf 14698569875)) (node (lf 8121032761) (lf 1103496271203270726) (lf 8121032761) (lf 8121032761))) (node (node (lf 4228112411) (lf 981896878281670732) (lf 7674638258362913259556) (lf 4228112411)) (node (lf 13624729795) (lf 8486403088396713525292) (lf 13624729795) (lf 13624729795)) (node (lf 16711885013) (lf 9150621013826612281444) (lf 16711885013) (lf 16711885013)) (node (lf 3293467) (lf 675614717875765256) (lf 3293467) (lf 3293467))) (node (node (lf 7046733833) (lf 100059182235672) (lf 891809490222497840) (lf 7046733833)) (node (lf 48933166964745) (lf 8043735278220454035508) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074083391570215076) (lf 137999715434516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178833) (lf 936823496263729160) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 126453166161944) (lf 747687700647411732) (lf 1122313)) (node (lf 3959857203) (lf 1117012562409111576) (lf 3959857203) (lf 3959857203)) (node (lf 7449747535) (lf 116560715481146) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990128) (lf 1130517867088445482) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 47830836387863) (lf 1116991672963498036) (lf 6494019608349008805910) (lf 47830836387863)) (node (lf 136351858475188) (lf 14227767324) (lf 136351858475188) (lf 136351858475188)) (node (lf 1098997070630109380) (lf 13691076684) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007261) (lf 138002668781648) (lf 2007261) (lf 2007261))) (node (node (lf 12013887651) (lf 14228185172) (lf 6494019617145101828134) (lf 12013887651)) (node (lf 117111478853827) (lf 116559775957036) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832853205) (lf 134699301371912) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 8781388844198808289288) (lf 3309867) (lf 3309867))) (node (node (lf 102816082665643) (lf 963864884028997656) (lf 909828286778523704) (lf 102816082665643)) (node (lf 119310502125765) (lf 9150611980239078457396) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108012517094375590) (lf 138004682096660) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 76972793430028) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 7969732107153134878732) (lf 548899)) (node (lf 130303739125925) (lf 954863182198259736) (lf 1071965570348154950) (lf 130303739125925)) (node (lf 99739700883462732043010058) (lf 8486403093894271664182) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121098345) (lf 1130507970409906202) (lf 8121098345) (lf 8121098345))) (node (node (lf 1155085) (lf 116557561364508) (lf 1071950177184858132) (lf 1155085)) (node (lf 9002857885867424759972) (lf 954857684640038940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396576851988690042896) (lf 8043699260418551283784) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056419) (lf 1130507972423172152) (lf 2056419) (lf 2056419))) (node (node (lf 48929945329673) (lf 1116992772475125814) (lf 7305658335394219212826) (lf 48929945329673)) (node (lf 1432179320012783646) (lf 16107044892) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9076798002144061571270) (lf 14227947604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260681) (lf 7305541231908302716936) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113556504708) (lf 1080989264223535204) (lf 7305793449980110340134) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 136350985551916) (lf 56630687899719) (lf 56630687899719)) (node (lf 1810649) (lf 1130517864806744072) (lf 1810649) (lf 1810649)) (node (lf 3506491) (lf 7674638242969750470664) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3539321) (lf 792710507210866700) (lf 1597603)) (node (lf 7449485359) (lf 981894675969933336) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 8412679167994082541622) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1130512369127571492) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 819749699241558060) (lf 107759119400980) (lf 1695883)) (node (lf 105015777091751) (lf 12080021532) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107603027) (lf 8486529204579442917448) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 138001460822078) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868947) (lf 1080966174479351866) (lf 8781397866791225835556) (lf 120409073868947)) (node (lf 1548465) (lf 9150404810258172526636) (lf 1548465) (lf 1548465)) (node (lf 66526426767385) (lf 131955757547606) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227925) (lf 999873890375335944) (lf 3227925) (lf 3227925))) (node (node (lf 7046750245) (lf 1106026) (lf 7674674290458467172394) (lf 7046750245)) (node (lf 8486466154191170060422) (lf 8412616116499787612212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1603338648727339076) (lf 1130507969470382092) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3293511) (lf 7674728314962298044424) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 109960223064088) (lf 747680004065902612) (lf 13221601413)) (node (lf 16040583343) (lf 1026937269984591896) (lf 16040583343) (lf 16040583343)) (node (lf 121509793800333) (lf 9150666024534118629430) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 1130517866820010022) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 918833289358835764) (lf 6125057705276382412822) (lf 12013723795)) (node (lf 66524279136309) (lf 13422362652) (lf 66524279136309) (lf 66524279136309)) (node (lf 46734814781461) (lf 8412679180088710447180) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 1130525565549002822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375858207) (lf 1117004867103031372) (lf 7305739405685070168100) (lf 6375858207)) (node (lf 15235375299) (lf 109962706092076) (lf 15235375299) (lf 15235375299)) (node (lf 1794139) (lf 9150666049822886068324) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 7010456377123196321800) (lf 3490077) (lf 3490077))) (node (node (lf 7046897673) (lf 117653515763736) (lf 7674701319752812838968) (lf 7046897673)) (node (lf 44535120437257) (lf 8855392017465150701620) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616103) (lf 134701985955860) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 675616911396077580) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523928) (lf 855774093314916372) (lf 79791760533807327459983364)) (node (lf 12550840499) (lf 1117018059967332376) (lf 12550840499) (lf 12550840499)) (node (lf 6375989319) (lf 981886980462428218) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 1130534359763107882) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 837769595309211702) (lf 792716004769005590) (lf 84023517546404981246148614)) (node (lf 1414162721943142426) (lf 1080981565829988380) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232775721031) (lf 8043744303011894837332) (lf 52232775721031) (lf 52232775721031)) (node (lf 1810621) (lf 138003205652568) (lf 1810621) (lf 1810621))) (node (node (lf 55528894275619) (lf 1026938371845161046) (lf 765703203097755686) (lf 55528894275619)) (node (lf 125908377182403) (lf 8855401020266358947884) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832804045) (lf 1103472077786349576) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 7231871349203642138632) (lf 3457325) (lf 3457325))) (node (node (lf 783720904639398026) (lf 1116987273641295896) (lf 972878681561825336) (lf 783720904639398026)) (node (lf 119310502125705) (lf 1116991671688314932) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500755045) (lf 1130496975025029142) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 6272568601973985820684) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 7231871351402665394188) (lf 1204357)) (node (lf 103915460010125) (lf 1080963973643681816) (lf 999913473465630800) (lf 103915460010125)) (node (lf 113813212455107) (lf 8412634131997808754742) (lf 113813212455107) (lf 113813212455107)) (node (lf 58830516477995) (lf 1130517866014703642) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000833945388945089052676) (lf 119856096296988) (lf 855785088431357972) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 1080958476085461020) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 112163608428616) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 1130522266074546232) (lf 1859763) (lf 1859763))) (node (node (lf 10330573028832560988180) (lf 900822189384204346) (lf 6789167515727921758234) (lf 10330573028832560988180)) (node (lf 12819325103) (lf 7527082324569524437036) (lf 12819325103) (lf 12819325103)) (node (lf 9076798002144061472918) (lf 981902373625217110) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 675614712372822024) (lf 3244301) (lf 3244301))) (node (node (lf 6912663591) (lf 15301640203) (lf 7674737338654227218470) (lf 6912663591)) (node (lf 98531217821732469624815622) (lf 7822239241346715402292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 134699302060040) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 7010591485112017682440) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 7674674273965792755724) (lf 1409359877)) (node (lf 4228243495) (lf 1117002666804314136) (lf 4228243495) (lf 4228243495)) (node (lf 1495237412451287052) (lf 9150548930943806783542) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076833871) (lf 1130525563267301412) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 113261375733894) (lf 1026915282369413164) (lf 108858631045140) (lf 113261375733894)) (node (lf 135802102669463) (lf 1080963973643681820) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 8855473093253559795784) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 1103496271069052996) (lf 16712130743) (lf 16712130743))) (node (node (lf 981886983751221386) (lf 12483387450) (lf 7674611236765148987428) (lf 981886983751221386)) (node (lf 4765294659) (lf 8043618180232095678508) (lf 4765294659) (lf 4765294659)) (node (lf 12691900403601361141784) (lf 1035947768177016922) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3277079) (lf 6051207670890045292552) (lf 3277079) (lf 3277079))) (node (node (lf 3825524745) (lf 16107233392) (lf 936842187961401386) (lf 3825524745)) (node (lf 44535120453701) (lf 109963242962996) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603338648727093284) (lf 1130522263121756172) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195211) (lf 7674737322161552801800) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 116557292929048) (lf 855766396733407252) (lf 73735)) (node (lf 7583703057) (lf 1117009263874179096) (lf 7583703057) (lf 7583703057)) (node (lf 8707800064226900869260) (lf 8486403096093294919738) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210993) (lf 137999850209318) (lf 7584210993) (lf 7584210993))) (node (node (lf 945853788618670227) (lf 963869285364187188) (lf 7969732112650693017622) (lf 945853788618670227)) (node (lf 3825639449) (lf 13690830876) (lf 3825639449) (lf 3825639449)) (node (lf 12544182333624451366932) (lf 9150566957436944203852) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1121531563521802424) (lf 1130517869235929162) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6644097059) (lf 981901276059746388) (lf 882795693897973796) (lf 6644097059)) (node (lf 55530505183301) (lf 8412634126500250615852) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245001371) (lf 9150666050922397696102) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 6125057697579801018376) (lf 3260711) (lf 3260711))) (node (node (lf 10920940896786848186376) (lf 7113768984) (lf 7674728341350577111096) (lf 10920940896786848186376)) (node (lf 57730333810761) (lf 8486466143189543338036) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214755541699262988326) (lf 138001460477972) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 765688905285664780) (lf 3490133) (lf 3490133)))) (node (node (node (lf 109960357789828) (lf 98965106622492) (lf 972867685371379732) (lf 109960357789828)) (node (lf 12282388643) (lf 15435874328) (lf 12282388643) (lf 12282388643)) (node (lf 14027448519) (lf 9150611983537613340730) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 1103489672657010736) (lf 811059) (lf 811059))) (node (node (lf 100065692762246) (lf 918834388602028086) (lf 7969849206241004863510) (lf 100065692762246)) (node (lf 9224227824150620029082) (lf 1080983764853276700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103367511432038939215151126) (lf 9150548947436481200212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 1130534363252768862) (lf 3187075) (lf 3187075))) (node (node (lf 55528894341157) (lf 1117010364392734806) (lf 792724800862027814) (lf 55528894341157)) (node (lf 117111478853765) (lf 9150566939844758159404) (lf 117111478853765) (lf 117111478853765)) (node (lf 1576312102422429726) (lf 1130496974085505032) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3309873) (lf 7969741112153366380552) (lf 3309873) (lf 3309873))) (node (node (lf 1417261) (lf 900818886352863256) (lf 7674737355146901635140) (lf 1417261)) (node (lf 119311039013001) (lf 136351522422836) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454243913) (lf 1130512368188047382) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391845) (lf 7674521151578461880332) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 6493947545257412608012) (lf 286725)) (node (lf 1351106279510458404) (lf 98963160465432) (lf 936856481612562500) (lf 1351106279510458404)) (node (lf 972891882211819656) (lf 8486340043499488362550) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66528037642341) (lf 137998776467478) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 221195) (lf 100064886702108) (lf 972868784883023892) (lf 221195)) (node (lf 31339638464533) (lf 16107044888) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040714443) (lf 1080966172667363386) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 1130517867491098672) (lf 2007267) (lf 2007267))) (node (node (lf 13745439023113) (lf 963870384875814966) (lf 7674755344256643710998) (lf 13745439023113)) (node (lf 12685107373) (lf 15301640220) (lf 12685107373) (lf 12685107373)) (node (lf 122610110881943) (lf 8486529211176512684116) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260675) (lf 5682227753418909384712) (lf 3260675) (lf 3260675))) (node (node (lf 125906229502117) (lf 1080983766665396314) (lf 7674674288259443916838) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 9150620983040286703660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967038159) (lf 1130507969201946632) (lf 14967038159) (lf 14967038159)) (node (lf 3506485) (lf 7010528434717234380808) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3252619) (lf 7453250294686092181516) (lf 1335431)) (node (lf 8707709976289488486540) (lf 981886979388424216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 927853687049044106) (lf 7896161326730020814902) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177957) (lf 1130496975964553252) (lf 16175177957) (lf 16175177957))) (node (node (lf 112159649513604) (lf 131950724382748) (lf 972878680487821332) (lf 112159649513604)) (node (lf 34638307581975) (lf 918833285130780700) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027432137) (lf 9150539933640156676168) (lf 14027432137) (lf 14027432137)) (node (lf 2007253) (lf 1130511271360757822) (lf 2007253) (lf 2007253))) (node (node (lf 32437539397651) (lf 963872584167505978) (lf 972862188887408666) (lf 32437539397651)) (node (lf 12819341489) (lf 9150395803058917769260) (lf 12819341489) (lf 12819341489)) (node (lf 48934106603545) (lf 1026938369899003990) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211535) (lf 828737101985120264) (lf 3211535) (lf 3211535))) (node (node (lf 1035923583015338118) (lf 1080990363735162982) (lf 972868785957175334) (lf 1035923583015338118)) (node (lf 118211393167559) (lf 8855256909476329340980) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369789635) (lf 1130488178260787212) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 8191183105831576469512) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 9328361496) (lf 7969903243938975268876) (lf 4630618117)) (node (lf 12819243183) (lf 1035940071326973976) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 1026920777712959542) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 1130500274633703462) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957257) (lf 11543830572) (lf 118754235842580) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 1080966172666970140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134467) (lf 9150666034429723279432) (lf 14430134467) (lf 14430134467)) (node (lf 66528440295513) (lf 134703328591940) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1279038238836817932) (lf 1080973871060746312) (lf 7231916400593078714404) (lf 1279038238836817932)) (node (lf 13624713411) (lf 7822320301741961707564) (lf 13624713411) (lf 13624713411)) (node (lf 16711885015) (lf 131956025983066) (lf 16711885015) (lf 16711885015)) (node (lf 3162395) (lf 7305586267904576503816) (lf 3162395) (lf 3162395))) (node (node (lf 7046832165) (lf 16643981323) (lf 7305766433879904206896) (lf 7046832165)) (node (lf 57729796874311) (lf 9150503893848021368884) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008066820260036) (lf 134700240912404) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457357) (lf 909801898499457032) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 119856096296984) (lf 747682203089190932) (lf 1237127)) (node (lf 131953275027628) (lf 1080981565829988376) (lf 131953275027628) (lf 131953275027628)) (node (lf 5436465227) (lf 7896161328929044070458) (lf 5436465227) (lf 5436465227)) (node (lf 132507191877809) (lf 1130511270018580522) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83417800140907063963435012) (lf 1035926879402246196) (lf 7674593214670058078230) (lf 83417800140907063963435012)) (node (lf 136901614297269) (lf 116555346771996) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510599237829) (lf 126457528238156) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056413) (lf 1130522267685158992) (lf 2056413) (lf 2056413))) (node (node (lf 11476983971) (lf 1080980468130512980) (lf 936838889426518052) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 8412670155297269645356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224362949183415074970) (lf 136355548954736) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 7674584199774221926408) (lf 3195179) (lf 3195179))) (node (node (lf 90068884478223274941366282) (lf 900814488306286616) (lf 891813888269008952) (lf 90068884478223274941366282)) (node (lf 99135754527523827993837576) (lf 9150566944242804670516) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1108016365720846534) (lf 138003608223764) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342681) (lf 909804095509004300) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 6789140486433576091660) (lf 548875)) (node (lf 97318390292621) (lf 837769590141796376) (lf 936857581124190278) (lf 97318390292621)) (node (lf 58829979623499) (lf 7527172402059630149686) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032805) (lf 1130496975293464602) (lf 8121032805) (lf 8121032805))) (node (node (lf 1269899) (lf 112159514787868) (lf 828755793682972692) (lf 1269899)) (node (lf 1387137825643986964) (lf 837764092583575580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8781650092566125297862) (lf 136351925076026) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023651) (lf 134701986414640) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346057) (lf 100064887128118) (lf 6493992588950267789338) (lf 48929945346057)) (node (lf 1564735) (lf 136347495776284) (lf 1564735) (lf 1564735)) (node (lf 118211661586583) (lf 9150621005030519259220) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 6789032397843495747592) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682631049378) (lf 14630838362) (lf 8781478932684030279718) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 11543593004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967054545) (lf 1130512367248523272) (lf 14967054545) (lf 14967054545)) (node (lf 3391803) (lf 765686710423339016) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3449251) (lf 7010555458514021908492) (lf 1597579)) (node (lf 3288719403) (lf 918844280247222296) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 9150539923744552026166) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 1130504672546062372) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 1105948) (lf 891820483057057812) (lf 647199)) (node (lf 93696104703966975552176150) (lf 98963160465436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1080978823360118984) (lf 117661166649416) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8121147479) (lf 1130522266477199422) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 1035930177937129530) (lf 7305658340891777351716) (lf 85231410240267290920763402)) (node (lf 1564849) (lf 8043600165833586163756) (lf 1564849) (lf 1564849)) (node (lf 66526426865737) (lf 126458199326806) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 909801896485748744) (lf 3326223) (lf 3326223))) (node (node (lf 3288653861) (lf 131950724382826) (lf 7674638261661448142890) (lf 3288653861)) (node (lf 127008023109831) (lf 9150422829054728552500) (lf 127008023109831) (lf 127008023109831)) (node (lf 1035953273856082082) (lf 1103478675124649996) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 855758702970912776) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 100064618266648) (lf 1071933684510949388) (lf 11074084997)) (node (lf 16040452267) (lf 13690830872) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 126456051843126) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436039342) (lf 1130511269750145062) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1812111379) (lf 837768496066019380) (lf 7010456384819777716246) (lf 1812111379)) (node (lf 1515577) (lf 954873077803057180) (lf 1515577) (lf 1515577)) (node (lf 8043744303020015894674) (lf 8412670172889455689804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8120901689) (lf 1130517868967493702) (lf 8120901689) (lf 8120901689))) (node (node (lf 6375596059) (lf 1026932874555457612) (lf 7969786163542802956324) (lf 6375596059)) (node (lf 14161600707) (lf 900814490588217388) (lf 14161600707) (lf 14161600707)) (node (lf 136903762026697) (lf 126459138850916) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326235) (lf 6125012661583527231496) (lf 3326235) (lf 3326235))) (node (node (lf 3825606665) (lf 102258473926680) (lf 936845486496284720) (lf 3825606665)) (node (lf 57729259986953) (lf 8412670159695316156468) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099008066820014244) (lf 134701314785300) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211601) (lf 972852293282758664) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1677795333) (lf 9329000472) (lf 765702099425329172) (lf 1677795333)) (node (lf 3557187619) (lf 14630469656) (lf 3557187619) (lf 3557187619)) (node (lf 5302214727) (lf 8043744288718243676218) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919390896) (lf 1130522265135022122) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 47832447000599) (lf 12080701492) (lf 7453250300183650320406) (lf 47832447000599)) (node (lf 34638576050203) (lf 981902372551442460) (lf 34638576050203) (lf 34638576050203)) (node (lf 1098999269653364932) (lf 9150666036628746534988) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007229) (lf 1130534362313244752) (lf 2007229) (lf 2007229))) (node (node (lf 15235113123) (lf 14228217940) (lf 6789167522324991524902) (lf 15235113123)) (node (lf 125907571876035) (lf 8412679162496524402732) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832853197) (lf 137997836255240) (lf 14832853197) (lf 14832853197)) (node (lf 3375405) (lf 6272640657369000624136) (lf 3375405) (lf 3375405))) (node (node (lf 102815948431523) (lf 1026915279751708696) (lf 8191291218610912624696) (lf 102815948431523)) (node (lf 110514274869385) (lf 125356405981236) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720617126) (lf 1130488178931875862) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162463) (lf 5682272791614206427148) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 738667311682322444) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 963870381587218456) (lf 972888577166475338) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 9150485880549023481910) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161865) (lf 1130511268944838682) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740152582149) (lf 117656804573212) (lf 828759092217905172) (lf 24740152582149)) (node (lf 1098981675520925874) (lf 963864884028997660) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 101553901283135817486237712) (lf 8486421118188385828936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 1130512370469748792) (lf 2056403) (lf 2056403))) (node (node (lf 48932092846101) (lf 12214919222) (lf 7969741122048971030554) (lf 48932092846101)) (node (lf 1432179319744348190) (lf 16643981340) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 8191327264458147414166) (lf 9150666041026793046100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326217) (lf 7453115184498247565320) (lf 3326217) (lf 3326217))) (node (node (lf 1026919682631049348) (lf 1117018060974129252) (lf 7674728331454972461094) (lf 1026919682631049348)) (node (lf 56630687883331) (lf 6863008549512073887796) (lf 56630687883331) (lf 56630687883331)) (node (lf 1810641) (lf 1103500665089097736) (lf 1810641) (lf 1810641)) (node (lf 3211583) (lf 7969786148149640167432) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7231952416195958210572) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 1026930672914726936) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 8486466144289054965814) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 1130514568150859812) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 837764092583575559) (lf 936857579513495572) (lf 1433735)) (node (lf 105015777091735) (lf 954863182198259740) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704933443) (lf 8855464086054305038408) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 1130534361105285182) (lf 7986667575) (lf 7986667575))) (node (node (lf 102264984453258) (lf 1116994971229945914) (lf 6494019616045590200356) (lf 102264984453258)) (node (lf 1515697) (lf 100067101294636) (lf 1515697) (lf 1515697)) (node (lf 12691900403601495457864) (lf 136353804124246) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3162391) (lf 74773770174472) (lf 3162391) (lf 3162391))) (node (node (lf 3825606695) (lf 868363) (lf 828755796904312874) (lf 3825606695)) (node (lf 8486466157489772093574) (lf 8486403092794760036404) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1603338648727339044) (lf 1130512367516958732) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342663) (lf 7969876220142187741192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 109960491499544) (lf 765694402843820052) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 1035944469373550616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 131953610063926) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913489) (lf 1130522264866586662) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 954862086109429812) (lf 6272631657866327261206) (lf 14161207443)) (node (lf 3825655833) (lf 1026932871938015260) (lf 3825655833) (lf 3825655833)) (node (lf 48933972254741) (lf 8486466156383682871372) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437720) (lf 134703462809670) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1335331) (lf 13691347020) (lf 7674674287159932289060) (lf 1335331)) (node (lf 8338874188302428700867) (lf 7822338316140471222316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909840411) (lf 131956697071716) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 7305604282303086018568) (lf 3522845) (lf 3522845))) (node (node (lf 10920940896786848202788) (lf 119852807454744) (lf 7969849224932702535736) (lf 10920940896786848202788)) (node (lf 57730333745221) (lf 9150539922645040398388) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273252903) (lf 138000520839188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 693631310173995020) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9195012228) (lf 136348770959384) (lf 882795691481792532) (lf 9195012228)) (node (lf 12148170915) (lf 15301640216) (lf 12148170915) (lf 12148170915)) (node (lf 7449731143) (lf 8855419042361449857082) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 1103483075587145776) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279848181766) (lf 837769595577647158) (lf 7674674279463350894614) (lf 84023517546408279848181766)) (node (lf 105015911276699) (lf 1117010363385823260) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232775720983) (lf 8412679184486756958292) (lf 52232775720983) (lf 52232775720983)) (node (lf 1126034063100707004) (lf 1130534362850115672) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 3557138469) (lf 1035945571099918422) (lf 6789194543922755797030) (lf 3557138469)) (node (lf 117111747322053) (lf 9150548925446248644652) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 1130493675550572552) (lf 1826911) (lf 1826911)) (node (lf 3506477) (lf 7305658325498614562824) (lf 3506477) (lf 3506477))) (node (node (lf 837765199746654346) (lf 11543085080) (lf 999900279326097464) (lf 837765199746654346)) (node (lf 119311039013061) (lf 12080463924) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731273498697) (lf 1130500273559961622) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342687) (lf 6493929530858903093260) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 7453232280287582666764) (lf 1335429)) (node (lf 130303739076749) (lf 1116992771199516696) (lf 999917871512141912) (lf 130303739076749)) (node (lf 120410416455883) (lf 918834386655871030) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098570) (lf 1130525562596212762) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017446539126980612) (lf 125353654517788) (lf 882806686598234132) (lf 81000834017446539126980612)) (node (lf 34638441930791) (lf 1116987273641295900) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595533) (lf 7896161336625625464904) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 1130525564609478712) (lf 1728691) (lf 1728691))) (node (node (lf 84628054252196339615170568) (lf 918836587893719098) (lf 7010528444612839030810) (lf 84628054252196339615170568)) (node (lf 12819292335) (lf 7822230229749414133804) (lf 12819292335) (lf 12819292335)) (node (lf 9076798001593970114710) (lf 8855419057754612645974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260685) (lf 738665108095533064) (lf 3260685) (lf 3260685))) (node (node (lf 88859811120685952352403462) (lf 15301959780) (lf 7969885243834116915238) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 7896026217641687826484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040483) (lf 137997836943368) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 7231952413996934955016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 100064618266635) (lf 7969822179145682452492) (lf 2483101701)) (node (lf 7449468967) (lf 13422362648) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082885) (lf 117659958689846) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666798638) (lf 134701181108260) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1140957193) (lf 94567328989228) (lf 936859778536783892) (lf 1140957193)) (node (lf 105015642841255) (lf 1116992771199516700) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698586323) (lf 9150620998433449492552) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 1130517868833275972) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 918844284475113544) (lf 7969759141945038684196) (lf 15944730714125)) (node (lf 5033730115) (lf 837764095804915756) (lf 5033730115) (lf 5033730115)) (node (lf 14564384981) (lf 8855473103149164445786) (lf 14564384981) (lf 14564384981)) (node (lf 3326231) (lf 6124994647185017716744) (lf 3326231) (lf 3326231))) (node (node (lf 7046897703) (lf 16107044875) (lf 972870984980430890) (lf 7046897703)) (node (lf 48933166964805) (lf 7822338320538517733428) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307497681093) (lf 1130525561656688652) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244363) (lf 7969885227341442498568) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 116553869885451) (lf 891795194289242132) (lf 188423)) (node (lf 11216124826914795126800) (lf 14227767320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854109071898132620) (lf 900822187169611834) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856716849) (lf 1130534359494672422) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004497941) (lf 963869282075574283) (lf 6494001593950499291158) (lf 29139004497941)) (node (lf 8120639541) (lf 963886874261880860) (lf 8120639541) (lf 8120639541)) (node (lf 1531270608053633044) (lf 8855464088253328293964) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905573990584) (lf 1130522267282505802) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 11208532131) (lf 1026937272333533268) (lf 7674737337554715590692) (lf 11208532131)) (node (lf 55531042054213) (lf 8855355984270085161004) (lf 55531042054213) (lf 55531042054213)) (node (lf 120410684874907) (lf 131956831289446) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 6272631650169745866760) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 131948911755288) (lf 882806689014251576) (lf 1400875)) (node (lf 48933703852041) (lf 8855401024664405458996) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526599) (lf 138001997414420) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 792710503452540940) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13422895238) (lf 98959536390155) (lf 90166933094420) (lf 13422895238)) (node (lf 12282388627) (lf 131948912394264) (lf 12282388627) (lf 12282388627)) (node (lf 14966989007) (lf 125356808634426) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 1130511270421233712) (lf 679987) (lf 679987))) (node (node (lf 117657878806662) (lf 918834388870463542) (lf 8191210135125922136086) (lf 117657878806662)) (node (lf 9224227824150619963546) (lf 1117012562409111580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103367511405016791359471638) (lf 117661971955796) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 134706147213416) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499043) (lf 1117010364661170262) (lf 7010591501604692099110) (lf 99517413499043)) (node (lf 125907571875973) (lf 119858310889516) (lf 125907571875973) (lf 125907571875973)) (node (lf 1576312102153994270) (lf 1103478674856214536) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3375413) (lf 747672311913824264) (lf 3375413) (lf 3375413))) (node (node (lf 26941055131685) (lf 963869282075574296) (lf 7969885260326791331908) (lf 26941055131685)) (node (lf 972891882211819716) (lf 7379535399074901999670) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7584161895) (lf 1130514567211335702) (lf 7584161895) (lf 7584161895)) (node (lf 3424613) (lf 675616916899020812) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 6789095450437302304780) (lf 548869)) (node (lf 1351104630041640972) (lf 1080962874132037656) (lf 972885278631592004) (lf 1351104630041640972)) (node (lf 972891882211803272) (lf 837769593363054646) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129454227529) (lf 1130534358420930582) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 352267) (lf 102263909990428) (lf 91266444738580) (lf 352267)) (node (lf 1387139475112869924) (lf 16643981336) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14966972615) (lf 12483117114) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 1103500667773452336) (lf 2007251) (lf 2007251))) (node (node (lf 31337759301653) (lf 963870385144250422) (lf 936831192845123606) (lf 31337759301653)) (node (lf 1548469) (lf 126450951569436) (lf 1548469) (lf 1548469)) (node (lf 135804250415303) (lf 8855464092651374805076) (lf 135804250415303) (lf 135804250415303)) (node (lf 3318163) (lf 6051162634893771505672) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565637) (lf 1117012563415990362) (lf 7969822193439333613606) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 126455380754476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 122610177982670) (lf 1103489669972656136) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522869) (lf 7231889363602151653384) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3375481) (lf 7969759128750899150860) (lf 1597575)) (node (lf 8707709974640019669132) (lf 102261695397912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 981897982156300426) (lf 8412670160794827784246) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175177933) (lf 1103478676735262756) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891447050372) (lf 136347495137287) (lf 999900278654697492) (lf 918828891447050372)) (node (lf 65425170161703) (lf 963869282075574300) (lf 65425170161703) (lf 65425170161703)) (node (lf 132505178579145) (lf 116561655005256) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007221) (lf 1130512370872401982) (lf 2007221) (lf 2007221))) (node (node (lf 50029725442067) (lf 981886982408585274) (lf 6272640672762163413028) (lf 50029725442067)) (node (lf 1564861) (lf 98967589650476) (lf 1564861) (lf 1564861)) (node (lf 66526426882121) (lf 8855464093750886432854) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 855758700151996424) (lf 3244303) (lf 3244303))) (node (node (lf 1035927981061849222) (lf 1117019160754192486) (lf 1071947978162110502) (lf 1035927981061849222)) (node (lf 127007486189767) (lf 100067638165556) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789603) (lf 1130493675819008012) (lf 15369789603) (lf 15369789603)) (node (lf 3260741) (lf 828737105206640648) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 94567328481304) (lf 909804097522712588) (lf 2483200005)) (node (lf 16040468655) (lf 112157300195352) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849485) (lf 8855464076158700388406) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957436235982) (lf 1103483074916057126) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5436219409) (lf 11543863340) (lf 122052770775060) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1116994970222805020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134419) (lf 131954818023496) (lf 14430134419) (lf 14430134419)) (node (lf 66528440295481) (lf 1130534361507938372) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 156132597465100) (lf 13422878792) (lf 7305703376888051138596) (lf 156132597465100)) (node (lf 14161584323) (lf 7896107278036934131756) (lf 14161584323) (lf 14161584323)) (node (lf 136903762043081) (lf 136354072559706) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195163) (lf 7674521149379438624776) (lf 3195163) (lf 3195163))) (node (node (lf 3825508361) (lf 16644137080) (lf 882802290967740464) (lf 3825508361)) (node (lf 44535120453641) (lf 112162266251316) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099008066820260004) (lf 137999044263956) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490125) (lf 7969930263337716285448) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 125353386082328) (lf 828746997589819412) (lf 1368199)) (node (lf 1466419) (lf 1117010363385823256) (lf 1466419) (lf 1466419)) (node (lf 5436465223) (lf 8043735281518988918842) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 1130512369530224682) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83418980732527781374738436) (lf 1035926879670681652) (lf 7969741119849947774998) (lf 83418980732527781374738436)) (node (lf 16711622839) (lf 1080980466318344220) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 1080976068272013388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056381) (lf 1130525566220091472) (lf 2056381) (lf 2056381))) (node (node (lf 12013854883) (lf 1117009264881107028) (lf 972867686445547556) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 8855392013067104190508) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9224371956382669815962) (lf 1103458883646619656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244331) (lf 7969732104954111623176) (lf 3244331) (lf 3244331))) (node (node (lf 90068884532267570048622602) (lf 918828887084204056) (lf 8781541992974418231352) (lf 90068884532267570048622602)) (node (lf 99135754527527676485877768) (lf 119858847760436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1108016365720846502) (lf 16442523668) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 936825693675880460) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 7010501415318493364236) (lf 286739)) (node (lf 130304007577771) (lf 900819985864507416) (lf 972886378143219782) (lf 130304007577771)) (node (lf 58829979639883) (lf 7822320307239519846454) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047258185) (lf 1130500273828397082) (lf 7047258185) (lf 7047258185))) (node (node (lf 1400971) (lf 116557292929052) (lf 936842186350477332) (lf 1400971)) (node (lf 1387139475112755220) (lf 900814488306286620) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1712209) (lf 7822338331533634011208) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 138000521297968) (lf 2023635) (lf 2023635))) (node (node (lf 48932092846103) (lf 1080963975456096310) (lf 6272640667264605274138) (lf 48932092846103)) (node (lf 34638576148527) (lf 868380) (lf 34638576148527) (lf 34638576148527)) (node (lf 135804653068487) (lf 126458065109076) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211529) (lf 7010393326728413020168) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284114751620) (lf 14630871130) (lf 7969849215037097885734) (lf 1026915284114751620)) (node (lf 8412670172896167501956) (lf 9150666019036560490540) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1827033) (lf 1130514566271811592) (lf 1827033) (lf 1827033)) (node (lf 3440955) (lf 6789194527430081380360) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3473785) (lf 7674638245168773726220) (lf 1335443)) (node (lf 3288719399) (lf 954873077803057176) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 116560447045686) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 1130507971080994852) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590002182) (lf 1138716) (lf 909834881834975252) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 1080962874132037660) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 9150566955237920948296) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1130525565012131902) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 102263641948218) (lf 7969741127546529169444) (lf 85232590831888008332066826)) (node (lf 12685090993) (lf 8412535047308448284716) (lf 12685090993) (lf 12685090993)) (node (lf 48933972287513) (lf 14362165334) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178773) (lf 936823494652624904) (lf 3178773) (lf 3178773))) (node (node (lf 3825524773) (lf 136348502524010) (lf 7969786166841337839658) (lf 3825524773)) (node (lf 7896134315035445444742) (lf 102266661453876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 1130500272888872972) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 7305793433487435923464) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 100064886702104) (lf 693636807732150292) (lf 13221568645)) (node (lf 12819226791) (lf 963886874261880856) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301325) (lf 1116992771199942710) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080995317645164718) (lf 1130512369261789222) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 900818890580885556) (lf 8191048005539336503318) (lf 1812127763)) (node (lf 3825655861) (lf 963880277192015900) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 9150539935839179931724) (lf 1744981) (lf 1744981)) (node (lf 66527500640313) (lf 1103500669249847366) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228112407) (lf 1035940073810214988) (lf 792723701350400036) (lf 4228112407)) (node (lf 15235342531) (lf 8855337969871575646252) (lf 15235342531) (lf 15235342531)) (node (lf 16711885001) (lf 1117018059967381604) (lf 16711885001) (lf 16711885001)) (node (lf 3391773) (lf 6272586614173472079880) (lf 3391773) (lf 3391773))) (node (node (lf 7046897713) (lf 109955994845208) (lf 972874283515314224) (lf 7046897713)) (node (lf 48933703852101) (lf 8486457135990288580660) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 137999849668628) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 999873891047030792) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1677860873) (lf 131950455947288) (lf 792723697592205332) (lf 1677860873)) (node (lf 3959873587) (lf 1035953265466703896) (lf 3959873587) (lf 3959873587)) (node (lf 6375989323) (lf 117660227125306) (lf 6375989323) (lf 6375989323)) (node (lf 132507124760752) (lf 1130525563669954602) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 84022336846697872777953286) (lf 12080021515) (lf 6789194535126662774806) (lf 84022336846697872777953286)) (node (lf 1414164371814629418) (lf 1026938369496236060) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1098999269854716100) (lf 131955086458956) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1941725) (lf 1130525566756962392) (lf 1941725) (lf 1941725))) (node (node (lf 8338730055520019054755) (lf 981902375571374166) (lf 7010528451209908797478) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 8486466138791496826924) (lf 117111747289283) (lf 117111747289283)) (node (lf 1810645) (lf 1130485978969063432) (lf 1810645) (lf 1810645)) (node (lf 3391789) (lf 6494001586253917896712) (lf 3391789) (lf 3391789))) (node (node (lf 102816082649251) (lf 1035922479140667416) (lf 936849884542795832) (lf 102816082649251)) (node (lf 119311039013063) (lf 9150620987438333214772) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076870067985174806694) (lf 1130493676490096662) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211615) (lf 6051207673089068548108) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 6272640659568023879692) (lf 1106053)) (node (lf 130304007577765) (lf 1035927976698888216) (lf 1071967769371410506) (lf 130304007577765)) (node (lf 99740291233317385855918090) (lf 109963377180726) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121032777) (lf 1130512368456482842) (lf 8121032777) (lf 8121032777))) (node (node (lf 42334217805837) (lf 117653515763723) (lf 972874282441244692) (lf 42334217805837)) (node (lf 1098981675319574692) (lf 981879282806915100) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12396716465226540220432) (lf 918844282260521032) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056371) (lf 1130514569493037112) (lf 2056371) (lf 2056371))) (node (node (lf 48932092846089) (lf 12214255627) (lf 747682207518474266) (lf 48932092846089)) (node (lf 11732412989545260630046) (lf 6715425585324827770924) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076798002144061571222) (lf 131955623329876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 7674476113383164837896) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 1117018061242564708) (lf 7969876236634862157862) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 7379517383576880857140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1777873) (lf 1130522262853320712) (lf 1777873) (lf 1777873)) (node (lf 3244351) (lf 792708308187611144) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7305739392490930634764) (lf 1089541)) (node (lf 4228243499) (lf 109958276907032) (lf 4228243499) (lf 4228243499)) (node (lf 1495239061920104516) (lf 963870382929657910) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856897103) (lf 1130517866685792292) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695879) (lf 837764098019508268) (lf 972886377069330452) (lf 1695879)) (node (lf 101717107859607) (lf 963870381587218460) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933395) (lf 9150611991234194735176) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 1103490773510832196) (lf 16712130791) (lf 16712130791))) (node (node (lf 119857170497674) (lf 1116994971498381370) (lf 7231889378995314442276) (lf 119857170497674)) (node (lf 104466222612656) (lf 7379535393577343860780) (lf 104466222612656) (lf 104466222612656)) (node (lf 12691760790363645214744) (lf 9150612001129799385178) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211543) (lf 1071931485487005704) (lf 3211543) (lf 3211543))) (node (node (lf 3288653833) (lf 1138794) (lf 7453340383171314171946) (lf 3288653833)) (node (lf 8486466157489704943750) (lf 8855337974269622157364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134550210374361710628) (lf 1130514566540247052) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408201) (lf 882780300735184904) (lf 3408201) (lf 3408201)))) (node (node (node (lf 882795696314450053) (lf 112159246352408) (lf 792716001010696212) (lf 882795696314450053)) (node (lf 1450033) (lf 116555346771992) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 136351656640566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913457) (lf 1130525563401519142) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 954862082686615563) (lf 6493992586751244533782) (lf 12013756563)) (node (lf 8120639543) (lf 112157300195356) (lf 8120639543) (lf 8120639543)) (node (lf 1531272257522516036) (lf 9150548943038434689100) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437688) (lf 138001997692998) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2885984291) (lf 963886877550231636) (lf 7969822192339821985828) (lf 2885984291)) (node (lf 1613893) (lf 7896125292435443646508) (lf 1613893) (lf 1613893)) (node (lf 1558295504352788506) (lf 136354743648356) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 7969687068957837836296) (lf 3211559) (lf 3211559))) (node (node (lf 10920940896786177097736) (lf 125351036682264) (lf 855785091249979448) (lf 10920940896786177097736)) (node (lf 48933166948361) (lf 116560312827956) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 134702522892308) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 738667307118788620) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960357789828) (lf 1105944) (lf 891802890870751252) (lf 109960357789828)) (node (lf 12148170899) (lf 1080990361923141656) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 9150566947541339553850) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 1130504673351368752) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279781031942) (lf 900819990092513334) (lf 7969822184643240591382) (lf 84023517546408279781031942)) (node (lf 105015911211163) (lf 14362001436) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106488855) (lf 8486466160781729382484) (lf 48934106488855) (lf 48934106488855)) (node (lf 991345) (lf 134705073422430) (lf 991345) (lf 991345))) (node (node (lf 6778363941) (lf 1035945571368353878) (lf 7305703377987562766374) (lf 6778363941)) (node (lf 125907840344261) (lf 117659287601196) (lf 125907840344261) (lf 125907840344261)) (node (lf 1576312102422495310) (lf 1103473177297993736) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3522861) (lf 7453232278088559411208) (lf 3522861) (lf 3522861))) (node (node (lf 837764100167843978) (lf 819754091852234776) (lf 1071957873766760504) (lf 837764100167843978)) (node (lf 114912455598217) (lf 9150666023434607001652) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274597) (lf 1130504671606538262) (lf 7047274597) (lf 7047274597)) (node (lf 3514795) (lf 7231799293808627335180) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 6494019602851450667020) (lf 1597573)) (node (lf 6936768500368374268044) (lf 12214255640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410282221763) (lf 8855355989767643299894) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098538) (lf 137999044902938) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017453136398098442) (lf 126452897726492) (lf 891813885987192852) (lf 81000834017453136398098442)) (node (lf 34638441930775) (lf 11543085084) (lf 34638441930775) (lf 34638441930775)) (node (lf 14027448521) (lf 8412670170690432434248) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056518695862450) (lf 134702523285560) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330573028832560971784) (lf 954865384644313146) (lf 7674674281662374150170) (lf 10330573028832560971784)) (node (lf 105015911309487) (lf 7896017206044386557996) (lf 105015911309487) (lf 105015911309487)) (node (lf 1777753) (lf 9150566962934502342742) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 747672307484491784) (lf 3293453) (lf 3293453))) (node (node (lf 127005875298467) (lf 126452897759334) (lf 891803992664358950) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 8412535051706494795828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 1130534357481406472) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7305739390291907379208) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 117656804573195) (lf 828739304229896204) (lf 4630585349)) (node (lf 7449600047) (lf 954875276826345496) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323595) (lf 981884781439172662) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143398363182) (lf 1130534359360454692) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3288473613) (lf 1080958477897957420) (lf 111057654333460) (lf 3288473613)) (node (lf 105015642742935) (lf 12214255644) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916739) (lf 126457259802696) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 1103500669115629636) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279038238836817932) (lf 954873081225707592) (lf 765702103586127908) (lf 1279038238836817932)) (node (lf 5033746499) (lf 8855274919476792344620) (lf 5033746499) (lf 5033746499)) (node (lf 119311441764553) (lf 126458467762266) (lf 119311441764553) (lf 119311441764553)) (node (lf 3424537) (lf 6493929528659879837704) (lf 3424537) (lf 3424537))) (node (node (lf 7046750217) (lf 16107266160) (lf 7674674293757002055728) (lf 7046750217)) (node (lf 57729259987013) (lf 7896125296833490157620) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497681061) (lf 134699570495500) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342667) (lf 8191246156226359771144) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 116557561364504) (lf 936831191234035732) (lf 319495)) (node (lf 11879702701) (lf 981902372551442456) (lf 11879702701) (lf 11879702701)) (node (lf 8707854107422429315212) (lf 109963645616186) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 1130500274902138922) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190542357) (lf 963869285632622644) (lf 6789149499130388987926) (lf 46731190542357)) (node (lf 66524279119897) (lf 981901273039798300) (lf 66524279119897) (lf 66524279119897)) (node (lf 1531272257522401300) (lf 9150611993433217990732) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056411) (lf 1130525565817438282) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 1026937272601968724) (lf 7969885242734605287460) (lf 11476967587)) (node (lf 55531042086981) (lf 9150503889449974857772) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224371956933029675210) (lf 136354877866086) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408169) (lf 6493992579054663139336) (lf 3408169) (lf 3408169))) (node (node (lf 58827831877675) (lf 136347495137304) (lf 7674737348549831868472) (lf 58827831877675)) (node (lf 57729796874249) (lf 9150548929844295155764) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526567) (lf 138002265882644) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 828739301008375820) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13422895236) (lf 98965375057948) (lf 765703198936973332) (lf 13422895236)) (node (lf 12550824099) (lf 136347495776280) (lf 12550824099) (lf 12550824099)) (node (lf 16040730831) (lf 1035930175990972474) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 1130512369932877872) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 963870385950048390) (lf 954863185621057590) (lf 7453367393773962166294) (lf 963870385950048390)) (node (lf 9224218816401005428890) (lf 14630469660) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311441748167) (lf 8855419056655101018196) (lf 119311441748167) (lf 119311441748167)) (node (lf 3219847) (lf 138004682096744) (lf 3219847) (lf 3219847))) (node (node (lf 125905692565667) (lf 14362402902) (lf 7231952430489609371686) (lf 125905692565667)) (node (lf 125908377247941) (lf 8855464070661142249516) (lf 125908377247941) (lf 125908377247941)) (node (lf 12913148743045081579550) (lf 1130500272620437512) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391797) (lf 8781397851398063046664) (lf 3391797) (lf 3391797))) (node (node (lf 26941055131661) (lf 981883680853491736) (lf 891820485338775620) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 7527109351664846848054) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500755017) (lf 1130517865746268182) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457381) (lf 6051225687487578062860) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155655) (lf 3457383) (lf 7010456379322219577356) (lf 155655)) (node (lf 1351106279510409228) (lf 1116991671687872536) (lf 1071964470836527172) (lf 1351106279510409228)) (node (lf 1663051) (lf 9150422830154240180278) (lf 1663051) (lf 1663051)) (node (lf 7584161893) (lf 1130493676758532122) (lf 7584161893) (lf 7584161893))) (node (node (lf 614411) (lf 109960223064092) (lf 1071947978161569812) (lf 614411)) (node (lf 1387139475112869908) (lf 810742494416699420) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16040714439) (lf 9150666026733141884986) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 1130522265537675312) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346069) (lf 981884783653765174) (lf 972859989864153110) (lf 48929945346069)) (node (lf 1548461) (lf 1080990361923141660) (lf 1548461) (lf 1548461)) (node (lf 119311441649815) (lf 9150611997831264501844) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 6272523563778688778248) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436549) (lf 1117012563684425818) (lf 8191183122324250886182) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 1080958476085968940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967087313) (lf 1130511267736879112) (lf 14967087313) (lf 14967087313)) (node (lf 3359031) (lf 7305676339897124077576) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3408249) (lf 765688909446594572) (lf 1204363)) (node (lf 8707709976289488437388) (lf 1116994970222805016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981896882577490058) (lf 954863183674900534) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175177901) (lf 1130500274499485732) (lf 16175177901) (lf 16175177901))) (node (node (lf 112161729912970) (lf 136348502523932) (lf 101162049536020) (lf 112161729912970)) (node (lf 93696104730989123407855654) (lf 1026919677798285340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948557) (lf 8855401035659521736776) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 1130514569895690302) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 981886982677020730) (lf 6494001601647080685604) (lf 50031738724379)) (node (lf 12819308721) (lf 7379517379178834346028) (lf 12819308721) (lf 12819308721)) (node (lf 48934106505241) (lf 125358687682646) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 882780298318872584) (lf 3260687) (lf 3260687))) (node (node (lf 1035927981531652230) (lf 15436144742) (lf 7010555475006696325162) (lf 1035927981531652230)) (node (lf 127008023060679) (lf 7822257255745224917044) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007363) (lf 1130494775330652172) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 8781478916191355863048) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 98965106622488) (lf 936825695286984716) (lf 4630683653)) (node (lf 11745452199) (lf 1080976068271767576) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 9150611981338590085174) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436235950) (lf 1130504672680280102) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1204243) (lf 819754097288069172) (lf 130849266532372) (lf 1204243)) (node (lf 9076653869361651826838) (lf 12482723868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569923) (lf 136352864600136) (lf 14698569923) (lf 14698569923)) (node (lf 8121032793) (lf 1130514570432561222) (lf 8121032793) (lf 8121032793))) (node (node (lf 2080595991) (lf 963882479503720524) (lf 7453277329477995986980) (lf 2080595991)) (node (lf 15235326147) (lf 8043681230626878980140) (lf 15235326147) (lf 15235326147)) (node (lf 14564368585) (lf 8855473108646722584676) (lf 14564368585) (lf 14564368585)) (node (lf 3277083) (lf 7969669054559328321544) (lf 3277083) (lf 3277083))) (node (node (lf 7046897701) (lf 94560953008152) (lf 7969885249331675054128) (lf 7046897701)) (node (lf 57730333745223) (lf 7896161325630509187124) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099004218327990436) (lf 134701180551188) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539277) (lf 8191291192222633558024) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1630343) (lf 125353654517784) (lf 909811792090447892) (lf 1630343)) (node (lf 3691421747) (lf 14362001432) (lf 3691421747) (lf 3691421747)) (node (lf 6376005711) (lf 8855392020763685584954) (lf 6376005711) (lf 6376005711)) (node (lf 132507124990160) (lf 1130514568553513002) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 83418980840614172431630340) (lf 1080962875944468532) (lf 747680008495218710) (lf 83418980840614172431630340)) (node (lf 16711622837) (lf 1117009263874179100) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269854716114) (lf 1117004865827848268) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2007277) (lf 134704133898320) (lf 2007277) (lf 2007277))) (node (node (lf 15235080355) (lf 1117009265149542484) (lf 1071946878650482724) (lf 15235080355)) (node (lf 112713432342723) (lf 9150539918246993887276) (lf 112713432342723) (lf 112713432342723)) (node (lf 1810651) (lf 1130480481410842632) (lf 1810651) (lf 1810651)) (node (lf 3260715) (lf 738665112659066888) (lf 3260715) (lf 3260715))) (node (node (lf 90068884532267569981440010) (lf 954857684640038936) (lf 7674755362948341383224) (lf 90068884532267569981440010)) (node (lf 114912455614661) (lf 8855464075059188760628) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071983720075411622) (lf 16845176852) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473755) (lf 999876089398591500) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 7453223273088327909388) (lf 548883)) (node (lf 95119232770189) (lf 918834384642424856) (lf 999907975907491910) (lf 95119232770189)) (node (lf 58829979607107) (lf 7896107283534492270646) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642313) (lf 1130504671874973722) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1663115) (lf 116553869918219) (lf 972870983906312212) (lf 1663115)) (node (lf 101716973740197) (lf 918828887084204060) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 7896125307828606435400) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 1130534360165761072) (lf 2023603) (lf 2023603))) (node (node (lf 31337759285257) (lf 1116992772206690358) (lf 6789149501329412243482) (lf 31337759285257)) (node (lf 11732412989545260630046) (lf 1117024657037197340) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122609976533143) (lf 1117009263874359380) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 7231754255613330292744) (lf 3227913) (lf 3227913))) (node (node (lf 1026919682161262724) (lf 1035953267681312868) (lf 855775195645329446) (lf 1026919682161262724)) (node (lf 1630279) (lf 131952938975276) (lf 1630279) (lf 1630279)) (node (lf 1827025) (lf 1103496267042521096) (lf 1827025) (lf 1827025)) (node (lf 3473723) (lf 7305703361494888349704) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3506553) (lf 7969786150348663422988) (lf 1597587)) (node (lf 4228259887) (lf 963880277192015896) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 8043744286519220420662) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080994217999302828) (lf 1130511269615927332) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433739) (lf 810742499986800684) (lf 936856480001851412) (lf 1433739)) (node (lf 101717107957911) (lf 1116991671687872540) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167571) (lf 119860189937736) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 134702925938750) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 102263910383674) (lf 747687705076613156) (lf 85232590957989897410068490)) (node (lf 1548473) (lf 8855256905078282829868) (lf 1548473) (lf 1548473)) (node (lf 66526426865689) (lf 9150666042126304673878) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195157) (lf 972852292208459784) (lf 3195157) (lf 3195157))) (node (node (lf 2617548809) (lf 136348770959466) (lf 792726999885283370) (lf 2617548809)) (node (lf 8486430125394151096454) (lf 7822320306140008218676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 1130504670935449612) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 7453367386077380771848) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 102263909990424) (lf 738672804676943892) (lf 11074117765)) (node (lf 16040452263) (lf 981901273039798296) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323533) (lf 12214681654) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 1130514568285077542) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403111059) (lf 900818890849321012) (lf 693636812966674454) (lf 10403111059)) (node (lf 31339772813337) (lf 1117002666804314140) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972369477) (lf 116561923440716) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543862660726840) (lf 1130522267014070342) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6375596055) (lf 112159515033676) (lf 8781442902787499622436) (lf 6375596055)) (node (lf 14161633475) (lf 9150485875051465343020) (lf 14161633475) (lf 14161633475)) (node (lf 1117012018962530504) (lf 15301689444) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3440925) (lf 6789095448238279049224) (lf 3440925) (lf 3440925))) (node (node (lf 7046832137) (lf 116553869918232) (lf 1071953475720249392) (lf 7046832137)) (node (lf 57729796874309) (lf 954862084163272756) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 138000118136852) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342673) (lf 1071931485487693832) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4899151881) (lf 131950724382744) (lf 828752495148040212) (lf 4899151881)) (node (lf 12282405043) (lf 1080989262411497496) (lf 12282405043) (lf 12282405043)) (node (lf 7449731147) (lf 8486484160886587736122) (lf 7449731147) (lf 7449731147)) (node (lf 132506990543024) (lf 138000118644778) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 84023517438318590189256710) (lf 837769590141796359) (lf 7969786155846221561878) (lf 84023517438318590189256710)) (node (lf 1414164371814629402) (lf 1035945568885194780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1761367) (lf 136353133035596) (lf 1761367) (lf 1761367)) (node (lf 1941693) (lf 134704670769240) (lf 1941693) (lf 1941693))) (node (node (lf 1351717) (lf 981902375839809622) (lf 7453250308979743342630) (lf 1351717)) (node (lf 125907840311491) (lf 963864885371519020) (lf 125907840311491) (lf 125907840311491)) (node (lf 1810637) (lf 1130488177992351752) (lf 1810637) (lf 1810637)) (node (lf 3440941) (lf 6789149491433807593480) (lf 3440941) (lf 3440941))) (node (node (lf 6862972516324592599178) (lf 1080958476085461016) (lf 8781587028970692018232) (lf 6862972516324592599178)) (node (lf 114912455614601) (lf 126455917625396) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454243941) (lf 1130494776001740822) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277151) (lf 6124994649384040972300) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 6789149493632830849036) (lf 1138821)) (node (lf 130304007577741) (lf 100062672109592) (lf 972891875701358672) (lf 130304007577741)) (node (lf 99740291233317385788735498) (lf 7822338321638029361206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 1130514567479771162) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 117657073008668) (lf 96764002959380) (lf 80999653353768227677749252)) (node (lf 1098981675520925860) (lf 1026915279751708700) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12396716465226540187664) (lf 9150503904843137646664) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859795) (lf 1130517868027969592) (lf 1859795) (lf 1859795))) (node (node (lf 10330428896601853558792) (lf 12214951990) (lf 6494019610548032061466) (lf 10330428896601853558792)) (node (lf 12819325111) (lf 7379508371979579588652) (lf 12819325111) (lf 12819325111)) (node (lf 9076770979996205891734) (lf 136353669906516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 630578721601978376) (lf 3195149) (lf 3195149))) (node (node (lf 3691372583) (lf 15301927012) (lf 882796793409601574) (lf 3691372583)) (node (lf 98531217785703672605851654) (lf 7527091336166825705524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122060556402896) (lf 1130525561388253192) (lf 122060556402896) (lf 122060556402896)) (node (lf 3277119) (lf 8781442887394336833544) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 3416479) (lf 7453313345080875483148) (lf 872488965)) (node (lf 7449468971) (lf 1080973869248479256) (lf 7449468971) (lf 7449468971)) (node (lf 1495239061920104460) (lf 8855401025763917086774) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856897071) (lf 1130522264732368932) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695919) (lf 900814492802809900) (lf 999907975236206612) (lf 1695919)) (node (lf 135802102669479) (lf 1035927976698888220) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107619411) (lf 125357748158536) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 1130512371275055172) (lf 16712130775) (lf 16712130775))) (node (node (lf 119859250946186) (lf 12483354682) (lf 7453250307880231714852) (lf 119859250946186)) (node (lf 1597507) (lf 7527109346167288709164) (lf 1597507) (lf 1597507)) (node (lf 103972048106303450790821912) (lf 125358956118106) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227927) (lf 5682272789415183171592) (lf 3227927) (lf 3227927))) (node (node (lf 7046832167) (lf 1117024658312331376) (lf 882798992432857130) (lf 7046832167)) (node (lf 1646665) (lf 9150485879449511854132) (lf 1646665) (lf 1646665)) (node (lf 1603336999258325028) (lf 1130517865075179532) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 8781532959386884407304) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1105927) (lf 112159514787864) (lf 828744798566531092) (lf 1105927)) (node (lf 7583703085) (lf 1080980466318344216) (lf 7583703085) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 8043681238323460374586) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211025) (lf 134701315325990) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161240211) (lf 954862086377865268) (lf 6789140491931134230550) (lf 14161240211)) (node (lf 66524279136281) (lf 1117004865827602460) (lf 66524279136281) (lf 66524279136281)) (node (lf 1531272257522515988) (lf 117661435084876) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 1130534361642156102) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2886000675) (lf 963886877818667092) (lf 828752498369429540) (lf 2886000675)) (node (lf 46734412161093) (lf 8043699245025388494892) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066907) (lf 15435907174) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 693629116385280008) (lf 3227943) (lf 3227943))) (node (node (lf 10920940896786848202760) (lf 126450682527768) (lf 7453367412465659838520) (lf 10920940896786848202760)) (node (lf 57729259970569) (lf 8412679166894570913844) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798886) (lf 138001057775636) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473749) (lf 747674506507747340) (lf 3473749) (lf 3473749)))) (node (node (node (lf 109960357789828) (lf 1138712) (lf 936838887815544852) (lf 109960357789828)) (node (lf 12550856883) (lf 1117019159478976536) (lf 12550856883) (lf 12550856883)) (node (lf 14027448523) (lf 119859250413626) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 1130507971886301232) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 900819990360948790) (lf 828744801788035094) (lf 118209782145171)) (node (lf 9224227824150620029098) (lf 119853881704476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232641372183) (lf 8855401042256591503444) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 138003608305758) (lf 3162371) (lf 3162371))) (node (node (lf 6778429477) (lf 1080981567373705302) (lf 7969786164642314584102) (lf 6778429477)) (node (lf 125908377215173) (lf 8855419034664868462636) (lf 125908377215173) (lf 125908377215173)) (node (lf 12913148743045081579550) (lf 1130494775062216712) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178801) (lf 7674593206973476683784) (lf 3178801) (lf 3178801))) (node (node (lf 837765199679471754) (lf 837768490630152216) (lf 972881980096708670) (lf 837765199679471754)) (node (lf 119310502109321) (lf 131953475846196) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 1130507970141470742) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375461) (lf 7453160222693544607756) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138823) (lf 3473779) (lf 6789167508031340363788) (lf 1138823)) (node (lf 8707709976289488486564) (lf 954865381221548056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 981897982156300482) (lf 9150503894947532996662) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630363545428901930) (lf 1130534358689366042) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552835717) (lf 126453166161948) (lf 909828284765110292) (lf 112711552835717)) (node (lf 31339772698647) (lf 819754091852234780) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595529) (lf 8486457146985404858440) (lf 132505178595529) (lf 132505178595529)) (node (lf 2040053) (lf 138001058168888) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 954865384912748602) (lf 828747000811290650) (lf 1269787)) (node (lf 105015844192430) (lf 8412526040109193527340) (lf 105015844192430) (lf 105015844192430)) (node (lf 48934106603593) (lf 119861129461846) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326221) (lf 765686706262409224) (lf 3326221) (lf 3326221))) (node (node (lf 127005875364007) (lf 126453166194790) (lf 909818391173873702) (lf 127005875364007)) (node (lf 118210990497987) (lf 8486322028001467220020) (lf 118210990497987) (lf 118210990497987)) (node (lf 7181492323) (lf 134699569807372) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 7674674271766769500168) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 9059926040) (lf 7674728317161321299980) (lf 1409392645)) (node (lf 11879702699) (lf 963882476215304216) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082829) (lf 119858981978166) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 1130496976098770982) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957261) (lf 1116987274648551468) (lf 1071967769371164692) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 918836583665713180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916691) (lf 1117002666804592712) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 1130522266879852612) (lf 16577650871) (lf 16577650871))) (node (node (lf 156132597514260) (lf 963880280480464968) (lf 6789194542823244169252) (lf 156132597514260)) (node (lf 6644359235) (lf 9150422824656682041388) (lf 6644359235) (lf 6644359235)) (node (lf 136903762043093) (lf 1080983764853407834) (lf 136903762043093) (lf 136903762043093)) (node (lf 3490073) (lf 6789077433839769534472) (lf 3490073) (lf 3490073))) (node (node (lf 3825606693) (lf 16643981319) (lf 7969822198936891752496) (lf 3825606693)) (node (lf 40136939708425) (lf 8412634130898297126964) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 137998105378828) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375437) (lf 891787499989942280) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 117656804573208) (lf 972859988789870612) (lf 581639)) (node (lf 16174686383) (lf 1026938369496236056) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898083468) (lf 8043699252721969889338) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107217) (lf 1130504672948715562) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801155093) (lf 981883684142137396) (lf 7231871356900223533078) (lf 46732801155093)) (node (lf 8120639513) (lf 1026937269984591900) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 125358016593996) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056379) (lf 138002266128458) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 1035944471588290644) (lf 891802893152731172) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 112161729380396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224371956933029675162) (lf 16107044970) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457321) (lf 6789140484234552836104) (lf 3457321) (lf 3457321))) (node (node (lf 58827831894059) (lf 229400) (lf 7969885253729721565240) (lf 58827831894059)) (node (lf 57730333745161) (lf 117659824472116) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726941383) (lf 138002668584980) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178841) (lf 882782497342128140) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138699) (lf 100064618266652) (lf 792724797103849492) (lf 1138699)) (node (lf 12550824083) (lf 868376) (lf 12550824083) (lf 12550824083)) (node (lf 13893198023) (lf 8855473085556978401338) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 1130514568956166192) (lf 2023669) (lf 2023669))) (node (node (lf 117659959222406) (lf 954863182198259723) (lf 7674728322658879438870) (lf 117659959222406)) (node (lf 1548475) (lf 1080989262411497500) (lf 1548475) (lf 1548475)) (node (lf 119311441748119) (lf 9150566961834990714964) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 630578715964833800) (lf 3227907) (lf 3227907))) (node (node (lf 125906229436579) (lf 14362435670) (lf 7305739406784581795878) (lf 125906229436579)) (node (lf 125907840311429) (lf 9150611975841031946284) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070935) (lf 1103483072902791176) (lf 14967070935) (lf 14967070935)) (node (lf 3424565) (lf 6494019600652427411464) (lf 3424565) (lf 3424565))) (node (node (lf 24741897609229) (lf 1026919677798285336) (lf 909834883848290372) (lf 24741897609229)) (node (lf 936859236700815496) (lf 7896044233139708969014) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121032807) (lf 1130525562327777302) (lf 8121032807) (lf 8121032807)) (node (lf 3506533) (lf 6125012663782550487052) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p41109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bde0a7805b01da04146e946fd8e6a1cdc37e87010e8a1c9409680ad0aa602fc73f8e83011e11dc05c4ea1849a019497b815b25fa3a8298ad31501594c764118736a6371cdc4118724a62b1c9c93880eca6174c6c6c081cd1b353a8612692f702b6013c0448ea100ca01e436f831f01720af496d930b03f24c3c0d19315263a39d434886890bc63a341d281d100ee35f298ec46100ca1a4434485e308f20e9403b931300b64c6498dc1cb039e3a7a929c05b08c21b7434986891b1635e498c847708f6494c6c6851b1b2e185c27b8d18a63308c49868d910ef302b432d87058e52096c3828778a62f383c70681cb00e635ba98ad30900e64c4c0a38e0f039635ba989cdf5039635b2988c147029637fa987c083010a382a986c0c501823642985c15b009e1b9434a868105260622984ce0d028e37ca97cce0b028e37c2399c8330e654bde12686df063e0ac497c804925ed4c1e70781bf1c194c160328072a60702b4961d2c30e154c0627b80f4a5ff093403292fd856206823a3c8150e8d4bee0398d8ca5f3093403286df063e0ac403992f7a5ee389c71581cb1ae54bde97b8d7d038a39d297bc1c1037e3602977c21f01413a8636f92f680f31b9437086df00f24bbc0448ea125ea0934195821f25ef058c0fb52f59d4238f49778e5b035e3674979c04924ad4bc612682c49d434bbc03c82131d1e4bc46ce832903963a82978d2ef009e495a977c07906564baa976c8350e894bae37286e10dbe088c113808d04924b9a974c22725cf05740fb4079a59a39c41958e8f00f207f46e0808903f64b5471e524788561b7493e8443087e3b5c7628eeb00be119419c83b925c63be4240858509de491a972c8330f514b8e232805f02964b8605687210df21f2424852df8e8a4b7641a8722a5b71b7c36e92d9811604da96ac04f01412e1e39988330e1522be41a872e80f31b7c96c807905c22e1c96a831e80f34b641938e8f00f22e0436f818b1c7a05dc0d588af1cb64b54158831ea5b301e475092d9031638f40e38efca5b31b9496bc6950d020a4a96ac24d0486396c74781b50356367471e92d3809601ca968c0ff00ea0fbc28852cf9072206a966c6df170702345c152cb887e1092964c58f1dd5499e0479266a58f0124039480b906e202a962c6df0dba4b125c1c24903e5064e2c78ef88317062c00d819280f301e45c38b82a58b033c09c52c390661c8295ec6dd08e211b495cced724fa3b825c3c6df01660c7a5c1cb87049a090c72d8e8f036a2e0c6ce4b8780f21b7c18f4b8396ba01ca5a6c065049a1b360ad81a080f31b8434886810d9a2d346ce806116ba01e41fb85c2969b2d3434486811dfa1b5415881bd1cb52dde032824d02b6068a5aec6e10d221a04025804d0b912d3636686e10d221a042e18b5d17062ddc5a6866707e62d425bbc6111df92d3636e8b4d117a2e1c5bb837506d64ae45ad4b838c2a3bf25aec6910d021b842e285c300a63bf43448b5d169e4af491b86011b3a2e0c0e885e505623a8295ecb4f1dfa3bac1ee92491b392d7646086dd16f22e241ba836b16b91b3637086910d121a0477986cd257a17142e186d31dfa014c5a783d907be3bac91b8d9ca58300740188188a57f013491b52bd8dc21b7434886890d02170c369837506d62e245bc88c116bb2d7495cc42708163b82366cef325720acc36652bb8dbe1b740458138a5734ae434a868906520b1295ccef305621b3675086cd1df94ade2428596a56b1a8c1b9857109c94a9e953878882cf05940b3869ca5671a7c2a586d28e131c2441752b1824e04fa957c8270efb20dc3be52ad8d4a09bc14952ab8d721a7c17286d6a55349ac019478790721e1a953c8390ef54a9625884d6a54703ac1544f998e9e1f5641587d49f031a7c36a4f4f9f323e041758f4e8e7f1c2439f52a180de149c7a3529f894e199a3c8c7e90fea1e4294ec69f0da54a6e3e887dd90721f7294cc6df05f20bec13e81f0a52f094405c5295850e4a4e3a7877f90561dfa948c25f01714a3e0b5824b03e14a3612481eea517091c0f852898d42170c37684e4a50f147c942c4af09a94a0e00c802f07094a060af815d24f149fe17c9279011a057412481f0a4830d24920527d811e11fc1a48428a4f749ec7e283c31f7549ee93a8fc9078e3ee217ec6df06060bf293cc6df05f949de18386f2a4eb0f641e08fbea4e71ebc938c8150e7149be1808271052149b605880b5006549ae0af81610d39144e35d851300ce11fc1d7526980ce11fc1d65267890210a2932c0670da61ad435b83b4a4c701841fc8074a4c3199c337925f848a497624480b8a4b715bc22d46d98d6a1b6292cc4630929495e0308072a4ab01841fb8074a4a7163c91e47eb90661faa928c56f08bd493e36f8c8a8db7153436d524d8d3e1b6a925c6df190949260308076a48f0e54922c4910f52490e41987c88c9b09143265241811e11fc21045198a321a34289523f8b261bca91ecd8d0aa6365a91dc5890de548d60478343246948e623c806707ce0d041d7523780c20fd403a5235887611dc210523388f20fbc1d65231830e05fc019522f849607ca30fc40b0c3d48b641387f9906e1fe2915c6930d0a18b4914c56f0de5489e2058554a44b127405c522381ae04d2910c6970d1a17a42f1824f0341487e25e84bf006548760b182470351) (q (ReplayFast.packedGroup 6 0x8ac73b53cb8bc2193a9e4c059007a0f5c03853458dba4d129e3c23d1ce14f161df8396a78717340d152bd88ea4af29e0c1bd1d614efe73b82a31be54b7600980ad25ba1bea9dec72903c21da63f88768a5cf1b7c7138e5d011a4b9a9ddc2450c9d4ede9db8e1ea73705749cd53b98f5a0e529dbc2eb1ce14eb60a4808327591e8e41187a2a76b057411153b3847e38fa9d8c79b0f654ebe04486df041607ca9d6c30f02561e643f88748a7574abc9b653a9a64602b29d3c04f041e4e960ae8188a7471c8c05652df85d602b496f812aa48702b424b92430e414e861228666a73f39741758e76a73b02346e2539b8dbe023410481f4a5ff056c97f539980c603e29cbc0590176025c03893958e1e1c629c9c0cd01d94e4617581e08d9b0194366538f810a07829c6c6410d221a2437085e308f2199a9c5d2db15554e2637286e10dbe089c112937d847e07da6e2c6df26f91e2e41b878a95572aac6e2538786660b0a9c0c7cf26ff1e6c38f53779c1e074470e471d8ed21fc438e52c38112084c96a4bcf9c1206f470e4aaba6ee2aac703833326fd2aae5e78d6f026e4b0c555537d82c6091c0fb4aab9556495a5e7c13726ee29fc0818deb056a0ccc571ce09036a3832555c6e30d021a4c02984eb140727645018bcf01ba2aaa4ecc9d901b6037c57149d994aa03844ec5377826e4b0c34086891c1e4ddc16c82db0daa29f29bbce0f0d021a2450182df0daa2fc2961c6e50d021a541708292974309040d049b18f021d7e40c875e826f2e8409b92db1b8904de4da86dd0dbe04dc37186810d264b0c9be8d1109ce4ddc4d8537d94fe0374586537794fe1b9437186810d2a1a4c275853f0a7a0ba4660829500de014c9c049b194fe26c407f8d2d01d637aa961c6e50d021a541498e0f059a2fca613c0ad258601c25d0c90b0dba1b7c5d081371b892e8653f8ba10206043c9bb8333270a242c9be4ba19742242c36e86df026e35ba5d0c9b10dca1b8c34086950d2629fc039804b009a2d7414a84eb18862e84613817701be37229c2ce0d039e38729c1c6630c951c2638487d88d9b09043665381a4ae35ba9bec6dd26f94dfe70681c31c391f9641b87e4a6fb1b7c09b4829905620a29bdc72901594de67088daf1bed4dde6fa8daf1c1d1f4e41b87d2a6eb09a414353738cb6320a9b8c6e1094e19aa9b7c6f51abd4db61348284a6d73a9c2378eb2a6d300e46ec472f8e5e20d438653679c16185c70b46f984aa1be412d936704aa1be412d832926d11be619486f926ce4da672381ab036a38ac9b18d80a6cf06cc0df81cb1c4235dc9b1c04b24ad48f691e8d6e8df31b7c128831f0652095437082bd0df2191c327847d0cdd1be612a86890d2617849b2851b0df24d8c5ba84f71daa073474953658dc2163c244935ca6c73a6c0e68ef6a6c311f405c5301845608b471f48bb80b639b473288bb029e4c029a2c47108da4d129afc6df05660c7a9aec66f0c951c16323864f0ca21184382534b803201ca99fc269267d4cee9a5933b1b514d6e36e8e6724fa39929acc6dd084a4cf4215803701314d5e0ab85d503354d564118756a6a737c46e78d7926a3040c076534f818202f46b3534d835606d46b9534b840207f4711470f90461c3a9a4c6dd1b1a49f46c553478c2e393a9a2ce4f24fa39329a1c46908ea39442c78e54a683016c056931b01e94cfe14292a705dd1e2641c8788a61b030405e930d2596359a99ec6dd011e49f42128db3087e3b2a99dc1fb1b494ce636f86950d120ca4162831ea66f393c2ea8ec6a66b20d438b53339ca24b2c6d353318dba382470b85d524fa3852997c5070b2d4cb676592f91dc94cae6d992f91b754ca62d992cf8cfa4b3c3fb5327906a1d8a97cc48525f14c96056809926471c844198714a6430144052531f811201240504d3b8dbe320263fc6df0dba34ec63f8127160d4b2e23b92caa63311bc2398ec68e0f1ecc05687070e551c0638093178e4a02b2989c0ad072e1c94983c8230f594bf602e805f1c994b2e04486dd25954bee19e84f707394be636e9252a5ef00b40fb52c5853e0ca473a52538a1e1612750c6dd08de11cc74bce7f24fa39f26d7c08b25891bf693e8ed084b73a8497592cd049a01e436f832904b639746d48e5f0462020405e831f05320af46f888bb1b5e1bf496d92f88dfb016c05687250e021bf46dfc73701d936be23484751cd2163c73648bb818e033495d8e0a8dfb04146e7425b8dfa01e4750832925d64b3412686df063e0a6415e825b1b5e07346df4779818a11a43bc47058e0a02b212dc25b0df337d40329313037e4b4c6f6425b80ca4bdc0a380cd04b6072c0df86f88eef4c642348d908df302f40fe8237010a1be405c8017011e22ec30b92fa8df303340a3805b08c202b439287010e6e03b408286f924a611e498c46f980e6012c6e4425b80b602f40fe8237010a4bf405c8461015a1c8439286f90e021ddc39b825b01ea196c74b847b08f23a6c27b8e92a5fb023c45d86171d294bde97b92db1c1d4bde03292db03964c1c6b78e0700964c5a37ec0791d420ca412680650dbe36b418f8299057a1bf46f9805b1cea08dc042858f1d0602fc23492db1c1a4c2406680ad0e4a1c0439b80ed021a163474346fd9be639d411b80851d1211d437e92db1c191bf60a7805b019a4bdc37e813b1ba5) (ReplayFast.packedGroup 6 0x173423180c30106016411a80ad0e461c9441a88230e8a1d8c3d693f728ba517e76893cb1caa06f477b545d80b24c861e28396803f22d476e8ee50dbe02c42438ed129063ab418f8e391cda007c988935f28bd007e1e288b51dba0cf423180c3003e020c02c948d072e1734323865128ba118c05687210e4620cc41a87c90ec64c82a46cedd08c6030c04180590f5a208c39280ad28bb08aca2e5483916a121c76883c5067a02c423180c3003e020c02c81491c7239b411a80ad0e421c8c3928833106a208c3e487630f5a0e5c2e686470ca24c86249842b081610b421781e51d8236ec0fc93209c731b7c6e28e38a8f7073c75848b5a8f622d41278245045202dc05785530296020c36e948324fa1094965843b08520cdca4584a70c8a1734a3c948980b211c43809488a917030405d8daca91301643d68397077e392c0da8e7aa90f3974a42c1b51c7d520e127824528a151ee45a824f048a08a405b80af0aa61b74a28927d084a10aca3d54818f92124aa3dd47b28ff3944a3ec1b51d0551eea2094799c9a51b60da8e7ca8a339fca00c1b51c9d22d62a988b508fa192c3319401287f1b74a3648b58dba50fca36943f0c9622d42a98ea706561b84337543f916a50fc2a9814b01061b7c230848709063b1c75394511db20c7ca0f80c30532033427b93410456512a45ac5530dba22d423e946d28ef11f43258663280151ae0e78e6ea8cf1b7c046945b83ee008ca3848b58dba22d4a2bc08f28cd22d6a1f8235116a154c0a5801f01060164a0f8ed9019a030c23380ad0e421c8c3928833106a208c3e487450ec61eb43ab812b28ae192c32786510b9a51cc76393cb1c9e0a8c0ab819aa8af3b6423380c3016202d42438ec7078a4f0ca3581e0a87f154c36e945b287e023c2418025085122d62a9801f0dca1b8436f806328ae11f4325866328e251d47338e7f017202246da822303fa22d2a3ac08f017151c604680b8a8af018c00f943f046a515c2a9814b0106016476c80c308ce02b439088330f9251c4325865128e63b1c9e59458a8e7119c06193e8a8e3020c2a98ed90186052c02c8467015a1c9441187ad0e4620d43b187450e4220cc3e480630162121c76383c527860784a35812b018e003c1ca946f89de03ea9e1c05902a600440ab83972786393aa35c6e30dc207e4a3580a1014e014422a546b9db2119c6da8095092150fe2a9945b289a50fc9ad545b8dbe399ca1ec08d27cf3714a1e401f803e516c756832b06523a24971c1cb1d35007e09381290106016400f92e3091a51ac114824504a2092c9f78e6127ce39dc05d803703fa4ea404b546d811e5192a00ce7f039e3b7a971c01f01061b8c36e86e12802023c2418425085210ac1a1845f012251ac114825127de4b8ca0d546ba80251a604786dd28cf120ca32c42928c7009405c544983f61be2a00c01f0aa63a9c19583291cfe072c74a401f8aa61b7436f82eb2892008c00f8025016602d40fb9400a8c34d7c18f945f9d360af40dc8e54a8bb0cac744545b8dbe0bac736808d1b8a092c71cc1f71caa05740d78e38a8b33b7c0de8e4ea8af023c24180b8a8ab120ca29c0630171514636f8ea704a24d7c18f8e95057a06e4727544b865639faa24c5530dbe0baca249419011a371412581f702ba5134a25544f88f202e2a26c6df011a092c0fb80310dba120c214544ba876393aa24c2eb0aa6049c094808300b21b741c78471287e123423e94451cce50c40478425017600dc05c842b013208a49d4543f8aa61b74a23808f09061094215943f288202e41258e68a88f1b7c733808d1b8a092ca1e544588fa1a44344808d1b8a092ca21c5e90c9d510604192e381860f14971543f845202e2a1ec1f71c9e0574a1dc1af1c6550e632593cb1cfa198c765543789ee347aa1acdbb25963b92a19cdc125963baaa04d4091db94fbe7568ea91b62154c9f754319cda36a473485532596399aa17c4f718d550b672e86631cd150ae9ee8ea6a85337e47328ea5019a509e175812ea84b37dc6fd9423a7ee105aa10c2eb27f31b7c9fc541f9bfe154c6fd541d9c0a11bc6fd5417a82e08d411b8ea527963acaa0bd39d1cc239949e593c6a7d74f1ca0b52b98dba4ae276ac64b279619443318ed527d63b2aa0dc6dd1d4a3ab493e85531d4d50669ad85531cd9505e73082371d65505636e86df18ee0bac6f88e6d09ee15f2a09c42b084950462158490a81f040c077430f8b9a069c14c830ea81b006c0d1540b9bfe378c6dd80cd027604aaa04c6930ae61a241c7851b0dba1b7c63b8c6d0aa6501e27b8dfaa80b4e2c9b38e1e882f185c20b53c7846a4f1aa01c72510461eb419b803100b20efc9e18396a80310a473353ff846a490a9fec39b0f5220cc3e48496a7f71c3c3e653f98c2e32129fbc23505d6003c008812f081e079a9fad27d1db94fce27b93409b7f208c6df5319a6323b5c2358ee0a7e31c8405653efa5963a9a9f6d3cd045e39829f5c3dd092d4fa61e28496a7cf1b7423684711d4e4f9693e8ea4a7c74f8c11d823d1c914f8e72d82391d651bf637e8edca7c3154c2bc53df8dba399c2a98d3ca78b17549e253dd8c2e3502715ce5f273638aa9edc6171cc14f662e88eb0903b20dc40e867ca7af055c17581f903c14f560da81bd1d194f4e175830ea7a3173432753cf9ce24e6c71e53cd846a))) (q (ReplayFast.packedGroup 6 0xcac9975431813a007c9238eb3046e1b7445a927d011e4af40a5808300b202b439288230eae524ca3c94992862522aa4cd2bd0106052c759823700b202b439088330f92195ca395493803e4af4041814b013a491c759823700b202b439288230eae1b7445a927d287e5264041814b046e0164056949329295266a458ecaa927524ca20549586563922a49c7290fe2205c11b85d52931522e11b80590dbe394475481570baa0c7c14c819aa8830cac7525247803e1a2436e88b524fa1a442f6809d0296020c36f82eb046a5104640943f2916030c923548ba57a016405687210e4e20cc40a87c90f2e522c18a543f88ee50faa45c6df126e023c05c86df0d121b7493e86910bda320495e847729261754a458e50a9270664726548b8dbe321431993e8a883510405d80c32865510672d82350d121b7493e86910bda4af402c80ad0e4e20543cb9408a86311dca3254098dbe32040cc8314a6bf0e54380c491066e10ac213409d803e0274380939d29223982380c09d0e024d7c124823f27cf39240da8e76a6bf1c0400f809d1d6622d4a4a935f27c608c411d832b1c854d7e36e808f0dbe07dc0188427085610a423b815d03e607e4344927d0d2217b495e814b01060164056872110661c54a4b9409275e524a923ce510baa3b2a582c12716093ace03c8eb28e03027436e88b524fa007c95e814b010601647388e3f1cc208ec9af94950e02491a9afc09d1cc2090ca4352478e6e1b7c18f8299117606e46f8935f1cbd027645a808f003e4af40a5808300b21b9436e86e1248e02dc1148425085210ac018801d066e0d0c04e939d048250647318e5d288200f41df80c1286202b40488721044620cc38a879f01360d8499d85ad0319027645a808f0dba491c05b8429006208a436f93e7047e07d404e80c101864cbea4592cb1d0502760fc801f0d121b7445a927d0d2217b40478425257a052c36f949f29261234965809d190a320431984a7191102760418059015a1c844198715011e1b74212842b024e02749ac8da71b5a175499754938dc21b7c3359493024e321464086331911527e72d9403836a3a3a9f3c8b5011e1b7492380b7084a10ac114801f283239c4a2093e7017650c2923c8b5011e007c95e814b0106016436e9495248e01949ce9419278e02b4a4e923508ee398ca01842886234e749e38310a93b4e7473492bd0106052c02c93c7015a1ca43f888170e4e20543cb8e7129321734032949b834e0a6418954998cae18f2a4ac08f0dbe030405d80c3286207dc01180b908ee3a0c9d78db6a48f007c18593e30d121b7445a927d0d2217b404792bd0296020c02c86e10dbe02b439088330e2a491c9f381f303ee07e4018815d0852109c23b842b292a049c6428c810c66322433593af2812525e01b809aa92b10ac0fc8059015a1c8441987150d121a442f686e1013a50249d7866b29272c445868633161150266d381af1b494f9e00f92bd0106052c18593e300b202b439487f1102e1c8441987150d121b7445a927d0d2217b404786df283238fc2ea8c810c7a049c32b8e69286211dc01b94130131491e04780830dba1b7c73881f303ee07e4018815d084e38f421592470076026c6e048b58aa622d4a49855327ce399c45a8229003e4af40a5808300b20baca0482411cfe0304a47c0ad0e4e20543cb8310a813007c2a993e71cce0bac45a822901664af40a5808300b25024056944b8dbe01b451454098aa6393c175814b0e4e20543cb87ef062a0a64151941f0af613bc07f53e7803e4af4041814b116a08a402c8553047e39fc06080af1b8a393c770932f0ba23b7a997c0ad0e521fc440b86590c7922d600f85531dc24af40a5808300b24cbc7338237116a5024753944b015a1c9c40a879729224f9aa25c0c12895502673386df05d624e449b80b8916b007c2a98ee1265e399c11b88b5257a052c0418059281202b406080bb1cfe36d41958ea705d6523c1998e9504c6084c0e28e32a91f11e476386df271a3b7c2e78c80a813007c2a9932f1cce22d4a048ea728c2524472754098e4e20543cb84791d8e02d4770823702961a2434982eb062a502414c80ff0b2a1442a1ec5cf1dbd4cbe2a9943c916b007c2a992bd0296020c02c8ed9018622d411480ad0e4e20543cb948f1cce4cbca49cea7049a090ca28532f8166154c76c8ee10dc21b7c175932f0482517a997c5531dc20bac34886890dbe4cbc2f693371901523e0578dc5047e514245ac5531db2030c00f8ee1257a052c0418059116a50f47338237015a1c9c40a879727ce0194a478ea729230cac12d548f8dbe0bac49c80b8a8bf19ac73f865b19114f9e72793e728c23a9aa1ec6df287922d62a98ed90186007c77092bd0296020c02c86df09160e3c45a8e67046e02b439287271046205439b879728be506c18f829928c2393c15e82b1283e3a54066810901d951860dc81b51d2a0c9c73f545f8aa63b849f3c23702960bac188532f85d6052c11b83150532154c3718e4f0546507c99780fe916b02c42a986df27cd007e45a801f28be51a200fc8b528be007c23e88b50c96198c74481cf1ded007e45a801f28bf0914127948c803f22d477286df003e519c736945f02924c44a308eaca91b3a24a41c1b51ca9517e32785cd116a3b74a418ead291a517c990c46300b20cf499054838c9e) (q (ReplayFast.packedGroup 6 0x914a2154a9916a08d4041814900b202b439288230f5a1c8c41a87630e8a1c8441987c905d6007c36e93f72946500ca478585048a13bc77583950b16529e1e48ef2a947016436e83c5277e0e5420584ef03ce16140ab84891cb5523e02c86dd280616142778395073a0f242e6864f291d500e23d84891dd54efe1e28490916b052400f80830dba1b7c9df808f24fa12042148031116a392c6e2944d03ee08fca3c8473293d392e203935b08ca163c73448b58dba12042c284ef011e10a41a18337006249f418580590dbe22d46e2944d03ee4f8c11f80ad0e4a208c3d6949f28f201641ca839d077e175472548b58dba12040478429066e101c02c935b116a1eb44118725015a08a4a3493c6a77f007ca0193bf08d211bca4dc58f1db14efea01823d0292007c04180590dba02b439087250e4e20cc41188150f921eb439b8797277e4e74733947d1cca4be42428df10b0a0334277850101de042c735547da73a0cf445a847b28fa39a472e865b27d122d602c86dd0b0a13bc1ca83c9078a22d2a3ec241273a019411e847b1cd24c842e6949aa77f500c11e8149003e524c0a9947d003e052411e808300b202b439288230e6e4efc729c0590dba393497c84851bde161406684ef0a0203bc0858e52a77f08f402c80ad0e4a208c39b830b0dba528c05b858509de51b497c8501036a03ce02c93bf1d0e37cc08580f2a94b163c76554a3811a1b7c0fb8023293251b2a3ec23d02920c56a28808300b202b439288230f5a1b7419e83151c8651f405b858509de0e541e483c52943394c2c58e50a8fb023436f81f702ba10260e08e20862b0cf402c80ad0e4a208c3d686dd0baa4c841ce84ef0b0a11eca3e4153811a020c02c80ad003e1b7c11f939b266607cc0fb81f90046054c18a949908123b1aa4cc4850171102639188350df61c844198715010601647188db30076102218ac08300b202b439188350df61c844198715293200ec0d78e4f1b4e0cf418a54998e4620d437d872110661c5404180591c66369419e8037062b0c5404b5493847a020c0a48059015a1c9441187ad0dba399c71f94991cca4be424294931be1526602c86dd067a17541ce932109de39a423d8584a807007c4968e71011a371472d93cf2805524e2c280cd054613bc9a0549187920f14a47cef30b163baa9e7ce71011a371472d81af279d24b60a4808300b21224a47939d049e4f2c3258e6528ce19444968e6f0f521eb41e5883310461f243928497015a08bca16548f891218ec7609486a8cf50d47638e6508c651147655435871e11ac2328e67288a3b629f7c22f0472390a923c6dd09121614277814901064be47608e3f013a37c2760c24b28cd24b636e84890b0a13bc02c9447067a0e741ca85cd07920f14327824b116b39a42c58e6a8c771b74244858509de052404186910d120954122864b0c9e17a403392f9017202347338e3f285a37c411c8463013b03341519340803f007c04e863b116a0c44756924727dd0c46496808302920bac188492d8176030ca1a492b8dc21b7c246865b0cd63222188c6dd24fa3b0477c8ed108e608dc02c80ad0e4a208c3d6875712561c9c40a879706210c3e187945c92573be411b8ed108e6016434886890dbe39542f681570baa066c495839b05320a8c27780ff1bfd22d604e863b1cda023c6e28e55125a22d2760c6dd24fa3b441df83c51d8248d4772492d811e08fc71c463b803e027477c86910d121b7c76e863b018202ec0618e891b763b9419580891d5a4ccc736861705d624b4a478241017211e476885e31dee173c63e548f9df23954a4785d11ded523e34886890dbe179463e544b8bda4ebe2ea8c7ca66708fc9d7463b803e027476e863b1d5a4ccc9f7d4911ca94cce04e9247865622d231dc01f013a3be431d939d284239b231dc01f013a3be423780830292016411e80ad0e4620d43b18e550c7639b430b82eb02ae079a31dc09d1caa007c77c846f0106052402c823d015a18ec45ac1b51d1118ee0468723106a1bec39088330e2a027404180590dbe08fc9d781f303ee36ec0fc8153006e1026a4b809708120c560928012813b007c04e8315248e18ec05d80c329224fba31dc09d003e22d418a92471d6608dc04792bd0296020c02c86dd015a1c8439287291066208c3f887150f921eb440b944b04b639dca0d863b1d524ccc9f7532f83fa4cba31dc65b291618eaa25c01f257a027445a8315248e512c759548b878a1c0431984968e030f1404786dd0e01512e120943f0106052c11b944b29130cac754544b8dba49f4a208059282302b439088330f920f1432b8496a48f052c04182eb2896491a380c70128b95026a088426a48f4af411a9246a66707f423b932fa826525a923c059291d0c5604e88b5003e491c18a9333018202ec06193ef04864cba999c01f116a027492383151d66023c36e80b708520d0c19b822924fa4af40a5808300b202b439288230f5a4ccc1219479291217549e2ce430652072c7235333803e3acc02c941b1c924f1475143158dba02dc114868924fa1a442f692bd0296020c02c86df05d60c5405680bb01864cf4a198c810baa4cca18ac2290d121a442f6814b0dbe1c9c40a879728120c5464081991c9a50c62e78e58a8131c9c40a87970d121a442f694091cb5491e45a92472862030405d80c327de) (ReplayFast.packedGroup 6 0x3acc1e28c83083e11cc34486910bda020c11d8d3a883f11cc1c786dd0e421c9441988230f921eb42488395073610ac19b841f266d320e1e28125071e054ca258eb308e61b7400f858509de020c02c833d072a1ea43d6883310461f2439284910816492c11dc129015a08eca4a4153824a007c242848902a63a946418e7d04b651060da8e4c9907049400f84852882054e092801f091211ec0a98ea919063a0c12d933d836a3942641c125003e11eca448153824a007c2448eb3090211ec230808300b21b8436f83c502a608dc99e866b2936096c7538e770c2e196c64181292485526e00f8489267a04947598153046e1204230808300b21b7ca288617286602b40948c84a8671c9441187ad0e4220cc3e483c52642175472194118cb6125a99ec125003e120499e93f986563a9a99ed33d024a007c2448eb327f2054a99ec4610106049400f84891d66054c11b8059025250420a9c01f091204940a9933d273a096c730533d803e12240a981251d66120424284610d221a242f69487062a04a438bcd3b0baa24ac7214315862a079e118823b1c85054e0928153273a4cf20a9c125003e12247598481090a11ec34886890bda054c38b81e7286604941958db083cf1b8c3708091085e116c0f34717a66e34ea0f3c6df18c1054e0928461010604a4093871703ce054ca19d333267b0cac7304153824a007c2448eb3090211846d481531b4d1c5e092801f09123acc24084611cce393c0a9c23b02a5079e01b842f01321c5c41a87cb277d049600f8125018202ec06194a329360baca54808903ce22d475d933d0b1e22d418585730d2a1a2436f8ecb1db24cb4a3b8e5100ce0b241518edb180a185c77548b588f6121476541e7803e049405d80c32952022406094a329360bac03486dd0d221a2436f838f116a3aeca2581e7286617b496584251ca2110c2c685d5144a0ff462c4ebb80ca3aea45ac01f090222d2a54c58f1b6d079e1c7944b0b1e3b64775861703cd528e2c78e82a937163ca2fcdb7266639a2a25c6910d1252aa45ac125018602ec060801f08f6500c76c8e831b6e4ccca108e6883cf0e3c34886890dbe512c7284125803e1b740f3840724fa120409288b528be3b54a52947f8dc2123423492b928db093c9ae545f811e1b7400f8481085249f40128e4d28be3b6ca36545f8dba49f420392b908d2529245ac125003e079c2398465116a50f41279468a87b023c36e84810852009476d8ebf8b1e51fa512c3c9077e3afa45ad2c9003d049636e801f03ce12042c284ef011e10a41a18337084a10ac93e88b5046a05240418059015a1c84392883310461c543e487ad0e6e289475b803d024a394c76a8e7d26b24cf40fe809aa6b30f442484ed5811e1b7421480251d77090405c412583ce023c36e801f090210a41a1927d084a10ac19b858509de22d411a808302920164056872110661f2439288230f5a289475b803d0e4620d437d871502ae02740098df9024a140c9ac8ecf07b61242512c059277e0e541e483bf1d7e162c75d41e7916a0bac00f81e708c23b545128ec725f250f49e58ee108d2526a9e5c24f279550f66fd830b0d2a1a2436f8e4f05923b8e1518c08944b007c45a81e71daa0bac231840d0dba11842c285730dbe5294280858f144a51dc0858ee29de3129c3374edb8d221a24122864f293217a276ac46b08ca526a0f3c8b5046a052400f808300b21b74056872510461cdc77881e728423b1c97c84851bf6161406684ef0a0203bc0858eda83cf3bc445a82350106052402c80ad0e4a208c39b872110661f2400f86dd278616142778ef31daa394c0f3809d1d8e4be46fd4ed5849e3b549b24ef38dba4f0c2c284ef00b23b5ca2f8501019a03bc0858ef29dab090476a41e78dba007c9e1858509de22d411a808302920164056872510461cdc39188350ec60bac729815703ce102c04e945f287a4f52a48c58f28ef4cb46fe543d848a50f2a2fced725f2381204ec14901060272a1ed3c300b202b439088330f920c2c34a86890dbe50f4a2c8ed700ce4be4a4c82c91c0a0a8c47954598c96198c0de8ee8a87b1b749e1858524b2124432883db0c963bcc2808ed6a78712142448ed69de322d411a808302920164056872510461eb400f86dd1de250849e1858509de4fa4a1e839aa7d30f241e28edb0b163b629e1c8b5046a020c0a48059015a1c8c41a87631de250849f480650c621c9441187ad05d6007c37086df016e11ec76c83c5278607840fc945f078a020c0a48059015a1c8441987c9016e098ca06c651092d4fa677888b528425162778c01f0dc24fa4778940d1dc21224127864b28ee19baa06c8b5046a020c0a48059015a1c9441187ad0e4620d43b18745003e1b749fb940d016e093c2c284ef29220e52778d3e928a222d411a808302920164056872510461eb439188350ec61d1439088330f920bac00f86dd27ee528ca01858509de0e541e583c92952162c77854a98b1a3b8a9f4c8b5046a020c0a48059015a1c8441987c9003e52a4120940d1dc2122432594770ca24fa476c540d80ca22d411a808302920164056872510461eb439188350ec61d1439088330f920bac00f86dd0dbe4fdca4783c526424efc1ca85cd0856102c21784ef281a24bc0f2858503f212240528dc0a9530e3c00f86910d1252a477084892957)))) (q (q (ReplayFast.packedGroup 6 0x1d1434484890d2212142f68481016a007c6378ec71d6e4c242084c6f8106052402c80ad0e4a208c3d68723106a1d1400f86dd0dbe38ac175812f18de031c00780cd0baa0e54a378e049c57020c0a48059015a1c9441187ad279e524c2ea939b264250ea11dc23b1c7238ac9e08e489c731b7423384630df938ae0a48e390476007c041805927fe4f8c0568727102a1fbca0b8ec50106052402c8e2b01594f5e0378a6a9c571b7400f86df1c564f5ca23c2eb18ed4f5e36e927d0e4e20543f78723106a1ee40a4801f01064f5aa0bc6dd0dbe31dc4c582eb1cca505611f9470a7ff052404180592896091432580670ca251c49ff8149003e020c36e86df0472490c1ee8e6f281b0bac49380b8a487016492153ff9cb20f749ff8e3e9c7308ec00f808300b21b7405880b708c238e47568ea5029649f42438ea727c63acc05687210e4620cc41a87150f725024002940d27bb4f74730540d8dbe4ccc0f98db103f210bc04d5409882e1044730842f266636c29ebc5791dba39b42089333085e36ea71cc23b00b2007c9eb8461010605249f180ad07261c9c40a87ef1c7205242308ec58af2395271cc6dd24fa1c9c40a87ef0e4620d43dc814908c2007c7158ec50af2118405b80b1003e020c71c4ec58e4620d43dc84610162007c04192b9082210ac216842f1d8a370402880a29c7338e476e84171cd938ae39188350e8a052400f8083001e04bc0dc81af05d60ccc7154393803e1b7436f8e4d18ee0bac1c953d78292118405b80b101061b7c24184871d8e393411c80ad0e421c8c41988350e2a1d143b187b91d6e104400293f726ff399499981f31b6607e404d4eb7847202c4041842b085a10bc75b8db32666014473293d701494c260a4808327ee0e4e73281af273638c211dc01f0dba1a44344838f0476512c2f683931c92380c7594393871e08eca2593e3078a119400f808300b21b740a480ad0e4a1c9c41188150f5a1fbc6f684ef0726023c2148025005e02e411f80fb28290e4e39288230f5a1c8c41a87b90d120e3c34885ed08ca007c041839328ba4c2499b85d508224d7e20b842f1c7e4ccc6d353098e4a208c3d68465003e1a241c786910bda0e4ca2e8e5b258b174c77e43938dba0e4c69e4ded871e0e541cd8337067a526c99b8ee084770e3c00f86dd0d221a2411d8ead1c92052c6f68eb31d7f17b4701c5d51a7937b6232801f010601642418ea7067a37b499085d31d6137b63d587ad106a208c3dc8725082202b421782331b624ccc730423b878a11941c7848d010601640a4823b27c6122c056872110661f2470184ef1bda02d405886dd01f600bca044ded8106052402c80ad0e4e20543f780b70162007ca0a8e39273613dc6f681af1bdd380e39288230f5a1c8441987c901620f1423280590dba4d7a11dc149016e02d405884650106016436f823b09de380c05682350472395471f84f703ee37bc01680fa9c07120c05b83c508ca1c843918725106620d441187c90e8a1eb4092945d1a7717343d9d40d0c8d08ee2418149016e02c41e284650106016436f823b015a08d411c94471c7e0cf499981f3072a369c0fc87b3085e4dfca4b423b80b21c8c392883510461d143d681250729054e0a985d31caa13dc6f741539dee13dc70141258292007c041800f067a04bc1759446803f007c09281530182030c495832b2945054e00f81531a7608ec126936504b5054e0a9801f1d7e34ee0a9801f024a522211dc01f024a24ac0a9c23b02a6049469d92c51d6611a4984825b1cee08c4a5553099a760904195812502a608ec69d92c51d6611a4a0b94aaa58b1234370824f2796192c752832b0cdd34ee11d86dd003e054c2c284ef024a34ec7598469295a0cac0f3947925f24b149848147036a37ba984c46901060164056872510461cdc0da8e52a58b020c08f8e43261237cc06692c5268152b69f194ab8476007c36e81530b0a13bc092808300b252a675292f90a0237dc75580cd028e042ca21c0ad263603ba69dc01f024a054c395848d1a7650ce370935d84a24d7269dc12527cd1cae24686dd0b0a1b8c370944b048a019c93e94990c9e02241d3832b1b62116c7588ea7085e107e1ee893a8477007c092823b083e1cac69d825b125534ee00f824f26c91cae20f823b02a6049400f808300b21cac75984731906079c3d688230e4a02b4094858f0d120e3c34885ed1ca2175469d53fd866e0cf4a4d8ed88e57107c1c78153024a007c39582511257163c754472b8d221a24a21441f84761b7400f81530b0a13bc092808300b211941e2841f273a1c5c759825b1cc239dc11b865b092e1f3c3cd872b015a04a44954717849e4ff220fc3c508ca08ec36e801f02a61614277812501060164a508eb303ce1c5c09480ad2866107a38bc689071e1a442f68716a9430f1402c93fd04a24f9a11dc01f024a08eca4453f9857a0c7a11dc23b02a63b5409293f900b2054c00f86dd0b0a13bc11d83c508ca0cf41ca87a910661f24248840b136a3aea9fec4650c96193c32885cd27f908ee092801f047652262c79488990711cc1c786dd0b0a13bc02c8c83066e0cf4a4d933727d20e6aa4dc6dd292b023c2144c8388e61b742c284ef00b20e541ce83c90baa528211dc125071e054ca258eb304761754a4a423b80b2054c00f86dd0b0a13bc092838f2896) (q (ReplayFast.packedGroup 6 0x20c02c93ef072602b2080c01f0dba08ec03282410202118457b431188c21194234846325724f2c76a8ec6820304041888149065652243d9431186560c44080823b04824e74032801f1dd2394a984c6dd0dbe5032774cded1d9e3aa423c8ea49d9f1b7436f94469d7f320c77584791dad37b673484791cc9320e23e84871d950c461958101047609049ce801f010601646f68ecf27d602b43918725106a208c3dc87ad26123ba475f83111daa320c9f4833d0c76523a774c08300b208ec9ce8241020237b476793eb1de53b3e12a80590c96193c45a942d0b9a3aa49fe8ee9046a0f2c9894ded820208ec9ce808300b23b3c96493eb015a37b4754847b1d5937b639188350f720404964823b273a007c0418ded062211ec24094030c763b62964c48908fa3b92767c10104764e7400f8ecf27d64b22984ce611d523acca1f863b1d4d4b2604180591de702b439388150fde4d7a767c6dd0dbe11f475494471cd13afe39288230f5a1c8c41a87b90e8a08ec9ce801f0106016436e83110b0a13bc76a83951906003ca134311803e020c77c8e6d062218ec76e4717878a016436e858509de1c5a75bc42f1291040611d82410202019400f8e538dba2bde4c680b882030cac080463b867a105a2bcc395001e0cf407a8dfa820304042bc81490f6612147524579820208ec9ce863b003e1b742bc8e611d4a3acc93e942a8af308ec9ce863b27d6020c02c80ad0e4e20543f78101003e1b7436f8579288e0c3e73684851cc9040631d823b273a007c36e86df020205243d98e611d661204753861718e2048457b410184764e7431d93eb003e020c02c80ad02021c8c41a87b9061e3ab475984811d4e0cf4a04430f84764e7431d93eb010601640568727102a1e5c39288230f5a1c8c41a874502020904032801f1bda0bac097800f061d37b69ce8e6d0902320e39388150f2e1c9441187ad0e4220cc3e4939d279e51f47334101878a18ec11d824100ca007c0418059015a1c9441187ad190637b40808e911ca617340d1815b038a38b2729c059015a1c9441187ad0e4220cc38583c528ba0014038810f1bb137b62b9838f0dba1a24349851b286e37da641c01f0dba1b7ca23848d04760904a4e41018482019415a8ba1034e00b42e6810109de0e6a31dc23b273a007c36e86df0912121c3d9863b144b3a94a238e648f6705240a58eac8c77020c02c863b015a0ccc3d982351d2208d40e88eb08f6708ec9ce83331cbe0744737463b878a120c11d824107271c8409288330b9a1f243d941258e4a208c3d68723106a1d14990945d024a3a9a11dc32b003e1b7411d83931d5218ec23088b526d628949f2463b84760e4c31d892b1d5918ee11d83931d52007c36e814b0c7622d47598a251d4a019c93e8ea718de02e411f93dc98df1b7404693db130128967598ecf1c9122d612293828c7708ec1c98ea91c92020c02c847708f211f47538ea527c63acc19e85d5015a1c9441187ad072e0f2c75843938476007c36e86950d120e4c23088b50c762894a52927d25f20b24a0e92c92686315e1518c3e944b1b74230801f023e1b7c1c7847326323bac0478425287e48d42c584a3047e28949db8c56916b118436e88b5257a3be4239846f27ea505a45ac4610dba512c122864b24fa198c772846d1db10e4e0a4823b003e020c02c8393116a18ec9f180ad0e4a208c3d6873718de320c7298393047622d40a4808300b2007c31d93e3015a1c9441187ad0e6e31bc64186dd0b0a13bc2b9809d292131be36e858509de01647758ef30b16529c6f648b5803e1b74348868908f612142449403116a3afc7284393803e1b7436f839318de31dc4c5898d01720bac9d94c6f8292020c02c823b072631bc9f180ad0e4e20543f7801f0dba1b7c75b944700ce4c240a4935f803e15e275bc01f0dba1a4434485ed1d6e505a984d4151cd931be122864b0cc6516472843938476007c36e86df18de4c241c984791ca231dc1758e69273606bc71a5309803e1b743488689071e17b49848e5b286234f2984c01f0dba3ade701801f0dba1b7ca2393ce98df052411d808300b2120c23e84871db23944765833d047202b439288230f5a1cac1cb83cb1dd11cae2e98ee8847708ec6378eb708c2119423484630e564ae275bcc6f1c9208ec00f808300b21b7475b85850e5613bc9f18eb329523b3e36e86910d120e3c75f4eb7803e020c242848909023a947598ea70baa0cf499094090f5636ce41a87b898df08ec00f8c6f08c2119423484630c764ae2637c1490476007c04180590dba31bc2c284ef0c764f8c05687230e4a20d441187450ec61ee43d687371d6e36cc7798e5300ce49f497c809d284a5054a494db38dba1614277801f0c76020c0a48059015a1c9441187ad1d6e1c8c41a87b90ec61d1439088330f92393476b809d1bf2140c76783db092210ac6d98ec71d8b023c2124db3803e020c984842f082e36cc9998e649d6f01641e28dec8c771b7436f944b048a019c93e94990c7638ae175892698df052411d801f01060164242848909024f8c05687210e4620cc41a87c90f7231bc7268e4f1cb60cf49af93be98df020c0a48059015a1c8c41a87b90ec61c8441987150902121405b80b1003e1b7c63783c527863b1c75b84150822185c002937e98df020c0a48059015a1c8c41a87b90ec6) (ReplayFast.packedGroup 6 0x20cc38a801f0dba28947548eb30c763a9c04792cb08ee4cbc6d84a25924a007c767492591760494080823b273a007c36e86e11ce219a473786551a8522ee079870501060164092810104764e749f680ad0e4620d43a288bb28f6093c03280f3003e020c36e86df05d6249c09780cb26c2377a45dd39d28d515e69a38e5a847708ec080801f0dc210242bc8e5a8eaf02846e04409836a049211dc0f30e0a0494080823b279a102211dc0f30e0a08ec64181251d825212382c14912561eca11dc23b02024f340928409803e020c02c86dd0dbe02b439188350e8a1d8c0da8e4905d6249c097800d03c207e40fe81fb1b4e4b54710423b871e049411d9445290908ee09280f326790496080823b024a08ec07981011d0611f41288e8d081250e40de8e428813094423e864f0dbe0c7c74686910d120e3c2f482b103a239d211dc101003e020c02c8e7702921024747823d015a1c8c41a87450ec61ee411d81df0e0a4e74a118e5c8e0b3a3c00f86e10af319a436e8d410d221a246a186330bca34f211dc1010812007c11d939d0af1102607981011d0611f400f86dd0dbe3b0420440f38202007c36e86950d121b7c24680f308c2119423484631c724ae4a3f943303be1d5c93e92f91d4e393c382892c8eaf1194a204705859237ec1c9c2eb054630020efc6dd1d2d03ce080839301e6096c0ef8315839606d41948e4683bf04041c980f3024b096c0ef40f3891a040437083930cd6007c0798315072622ec9ce93eb0106016400f8125091a0404370866b01e61d5c0a480ad0e4620d43b18745023e1c123abc6dd1d663a94730865b24fa1d5a382ce71276e1c1245dc0f3003e0e4c24681010dc219ac45d40f382020e4c092801f0106016473b8e7d1d1e15e40a4823d011a37140568e430e4a208c39b892501e6289474440f38dba161428784ef0a0203ca512c1490106016411e8ef2924b04040468dc51c86076c05b8af68727049424681010dbe0e4c128831f124a28940f382b1090e072c7494a258202249468c9432924b39f42439432872704942468101003e1b7436f8393273a079c2438a248727049449286dd1a320e4c0a481470f663a949298df6872704944928393091a0404370866f010601640928925045e02b439188350ec61d1469d8125124a3464325824b290934662439440924b040473e84872796077e9ea8e42824b1234080801f0dba1a4434486e1071e049433581df04b64bd42f683151c06390a0efc48d02021b84092866b003e24949ce857903be052418a8eb283bf0494492939d27d6007c080848d0dc219ac2bc81df078a020c02c86dd015a1c843918833106a1f243dc8d191d66398432d863b1306124ca098ea69a330494492939d27d6020c02c80ad0e4620d43b187450e4220cc3e4801f02021234370866b0af20f1468c8d3b85d61c1268cd4111ce124960808125003e1234370866b047622ee69d83158cb60c5211dc38f0d121a442f686dd1c86380c747412583be123408086e126ba040424681df03ce1b7409281490f66161427794a083cf1b84a364125878a1234080808300b204949e680ad0e4620d43a2876303ce08ec1758393836a392211dc1010dc219bc38241e78106016408093cd015a1c9441187ad0e4620d43a281db003e1b7436f939f124a04bc063800f019a0e54a378df2824b04040f3812527de08b4724412583ce077c0418059015a5214a26824b27a204920f3c1011cee3974a26824b0475077e2468101003e1b7437081e7273a077c12d866b0af20e4c0a487b31d663984240865b0eaf3a9c30b8d3e8727007c08081e7273a077c12d848d0dc219ac2bc93eb078a020c02c80ad0e421c8c41988350f921d143b183930e0a0baca088eb28e0b007c04186dd0dbe04bc639800d04ae07822bcc6dd0dbe10269cf8c7687271234370866b0dba3974738865b1a85077e0f380b70dbe12240ef87b327f24c420efc4830912079c9ce80b7078a0e3c080801f00b21b7434486df0d260e4c18f829905620af428d84090af208ac3ab8d1903be31aa2bcc3c50202020c02c80ad0e4a208c3d687370af21d5c9718705280d1d5e74484f71be510261c78e6d1cce37c419e88bb09ee1cec9d883948727120c05b848d0202020c02c86e108124f341c944098906079c9ce80b7091a040404180590dc2398472e822f072702b409285cd0cde191a0f3c38f091a040400f86dd0d221a2437083930cd617b40f3814902963acc18a865b1c863a2476a85d5090234e430b9450862b1b746a141e782020e4c0f380b70106016436f80ad062a1c94411875708120c7c97a829926ae4f12204c1010726079c18a8101003e10240da8ecf1c9110267678e7683cf4f8c0f392f4862b040405b80b10dbe12341c9948703ee00c41c7808300b202b439088330f92394c204848b062a34ee0da8e5a88130f1436e84270856124c32d949e872704042448393029652321c9c1010812076c1c993010466390a1c9c0b70726120c38294611c9d1c160418059015a1c9441187ad0e4220cc3e483c51a764c82204c6df016e02c40808083290e07dc0ae870525ce08b420452e7816e04047294705816e02c436f948703e607e42418059015a1c9441187ad1daa1c142e681b52642393a76ac0b71ca7390c57bc1af25cd0e4e24180b702024f9c11dc3c50202))) (q (ReplayFast.packedGroup 6 0x37c437ec2a318950c46061846100224e2c02c8e1f047a0c449ce930f26ce120409280ad0e421c9441988230f921eb4a4543118022387c9c58e090dfa4d9c24083108dfb0044204d39b035e381a188c0111c3e38242ea838f0d121a442f6823d018612342308059024a122c4d48193815a1c84392883310461f243d687008203004436e86df048a105c20a81011c223aa40458139004202e400893791bb2040c9b4805908c2120c24484871d4e3ab4752833d0df9040620b824500221b7436f81010e5604040c984170022054c75d82450202192ca2580672521054e37186dd0dc2022c044808f1b46116c75b8e168203064c20b80110dba1a243498489090e0c440808e19259236bc0a98dfc862300442448125090e118405a80b1082e105412280590dba1b7c18a8e15010a08d46d78139015a37e406387251bb6208c081873701da1c1c1518e4c8203004424484870906064c36e86890d26040470b8edd1b5e37ec0a9c51b286d04060a9939d002212240928461016a02c420b8415048a016436e86df020236bc09c802d018e068c2e6932101e61ebc11a88151cda37c46e7873909ee503a080c153273a0044244812508c202c420b8415048a382c11a810101e610ac216842f0b9a384c6d1864700a20984052415380221224092848308c202c420b8415048a1b7436f81531c9e078c70b8edd0472021418841538022122409284610162091436e86df081236bc09c802d03ee054c11a8705847238fa0a9c33d010e0f1420b841500b203cc056872510461eb40a9839488130044244812508c2105c20a8e09047203cc2e98e1c8327105c20a824500221b7436f81931c223aa40458139004202e400893791bb2040c9b4938b00b211842418489090e3a9c75687051d49064e20b8415048a004436e86df0812064c395ce190e2f022c09c81e7804202e20c9c417082a1024008819303ce4f2c70a808b1d75079e00881e701162f3a0f3c6dd082e1054204944b24fa019c0c982450c9619440f38235010a004402c8edb024a38e4056872110661f2438b8edf07ba490a38bc651082e1054008938b081649620c9c245082e1054204864b0ca2079c11a80850022016436e838f08ca0f14a258717024a02b40c9872110661f24a3984931c363b74215808b0849105600880c325b63862204c01109120494243848308c202d405881e7046a021420b824500b21b7436f80ad0e4a208c39b84090e0e105470c92c91b5e04e46fe80c709ee503c6ef47078022016436e86df1c2a36bc09c8df9005a031c6ed810301da0a645d044158022016436e86df0326385c76e8daf027237ec06384f7281e3772204c1e7010a08d40088489024a118402c80ad0e4620d437d8487090602c420b82450e0e105472884091db11c1e04280112716016436e86df1c2a3934763813902ae103c06380130072376a20ac01109120494241846101621b7436f81931c2e3b7472783119b5e04e46fd80c705464fca0f3c417048a004420a81e7273a39a4705831101163aec0088e0b1b5e37c40458dcf020600e49c580590906122424381e31cda0c54382c40f0dfb0f1427b8071072a18ee972870a882f11f445a41df80221b7436f8e111cc2022c0ef41e7882a091400881e72896192c033838f0ca251c49ad8e691c1638fc737808708c6022c11c83dd2932049492141e7882a091400880b10906122424381e7062a078c09282390811105605d80c328bd10260438461048a004402c80ad0e4a208c3d681931c324b243958daf25f637f218ac0110dba1b7c70a81df1cc9079e00886dd0dbe38240ef8e3e83c7004436e86df1c2e399c0efd2f70271064e008938b08160402092c14d02a237fc6d78e1a8203021c1e2805901e602b42e687210c8e20cc328948081e7016404387072641007e7248eb30dba1a4434485ed1d4a175469c4011803e004436e806d14d500460808011024a03cc03c825b03c606d49a140f3824a004408080690dbe094418f80f328d2077c158858f2616064a0efc58f032606d49a28e54832739fc2368e8881e70404079801108c23a0c0f3933c824b007c36e86df024a511c0088193257a03cc36e936b1d663ab493e84732949064e092801108c2064c03293cb049e51a40ef8ea508d63a9a0efc461003e4c220c9c1df0b1e0c54a418192862b00440c981b5268908ee0fe8b3883bf0494008846101e6040400f86dd0d2a1a2436f8ea903ce0bac72881df1d9649f476c846d28ee4cb415182c91801077e080801108c2079c079846b08e23b64a1e8ee48327004423080f30202064c127943928d211ac73f4193820203cc74180110326077c236858f1d11064e00880f3020211ac2388e7f287a3a22092c011024a4af411d819308e611bc2c786dd0df908ee00892bd01e61b747758ee508e611bca52927d1db1078e7508e8e824b00440928e6103c64d6c203846d125a39b20f1c471286a392c736412588c23b02008c101024a00440f1825b0629078e008812500d21b7c128831f03c60ac498541e3824a10240e78e58802304940798101003e020c02c86dd0e0a08ec9ce93ed015a1c8c41a87630f7222ec492863b1d9e3acc752927d1d4e31bc30b8417082a004421581e303f207f40538db08c77249445d80f30e0a020c02c8125020208ec9ce93ed015a1c8c41a87b90e42) (q (ReplayFast.packedGroup 6 0x48f47158d82854b018c00886950d120a942048d6e854b122412d806302721b9434086950d121b7c21282a51d5a3954175833305823a6c07c829b018e282c9d68de30526036c5c9442580c6004434a86891b1a102619982c1269603e2152c46104b604e49878553054a20d43aa87ed081210542778576882b018c9a580fa8813154c24392fd08c2018c0088d771b16055c2bb84ef01fe0a640cd85d31b350a962a9848708c2105c03187b9061e0a947548ea5067a104421792c71b610c3e2a980110dba1b7ca238d82854b154c767425b80c604e498780111af2399c7058e3f00ba096c738846f061e0cdc05682a5002235e470580630dc639b41ce807b07de102219bce671ce211bc71f805d0dba1c943938823102a1eb43f78415066e39b220ace671ce211bc9f08e0a861f00446bc8e671ce211bc71f805d00c604e418780ad082a0a962c782a51cd110560088d791cce018c3718e6d0aa60e741c784791dd202fc6d4804900ea10261f88596873b1a443448e650bda1c049ef430f802235e4738846f1c7e017403187250e4e208c40a87ad0fde1024187833d0e020e5c1ce83b709de01d400c80fa881311bc9f04337a5f2161473284ef067a1c041ce407d809a01f212dc0111af2018c122825b2896193c05c8017004e01d41d380fa84b7399c20b8e6908c638fc02e80111af204e49878489090e096c05682a5817e4b1c6d4425b9cce399419e8e0b1cda154c23180111af24c3c39188350f7210442168e63009a01ca09cc139046a08cc72441398e0a3982080ce4f05363a5203cc1e1001a055c0978e4f0aa6395201dc4892895004601d801100f20cdc152825a80f3004404786dd0dbe040409c802f085202dc2044011a5b600ec03c86df049a0c7c158801126ed01e6008938b066e00ec0808409049209440f18079290e185ca0044099b5e4ce401d410182020cde195803a8623196c24942a580ca120c1279474854315e470241e39cfe397430b8e8e83bf022c05c4193895219ba01dd2db007600449c2410180222b8a079d3cd27da397201dc0112716016436e86df020200ec70893791d66022c09c9369005e376408180f3010a08dc30b8ea724fa10a4752846108ee120420a8ea91d5a0f140a78c2681e700ec0ef823f1cc100ee080803b03c64e74120819301e6023c75d41e38076004436e86df03c60a84047927d0852385401781388543078c080803b25b6004470a80f300ce50520f1c10127c600ec00880590dba1b7c188858509de078c203808f084a10a42158031005e0cdc1a192bb1c26387c7049331007a0efc239839d0f521eac3d88833106a1fc43cf86fb0eb60d841af937d00224e2c2ce8059261e382c0ab9357002606f40d782a5054212d499443158b1a145a188c68902021a441c785ed27c600ec00880590dba04940f18407011e10a4017833706864aec7098e1f26620efc239839713521eb44118725015a02ec20a92cb1b45078e080803b25b61a24348838f0bda004470f8e0901e61754046823f134e02e20c9c6dd0dbe1c5a079c011280900ee008938b0dba02dc01d80f3273a064c75f8ded0c2e0c5476384791db1064e05b80b502024e740c986dd0dbe02c409c802d03461a44344838f0bc5064e008938b1c32387ca1f936681e7004401d81e3024a02dc058810127161b7436f93e301e63afc1888daf027200b406381f71bda185c0c98315a4fa50fc76541938326105423c8ec68623386423c8e1483c702dc058801127161b7436f847b2806120470c8ed90272185c01681f71cd103ce34481010d220e3c2f6803b016e004434980f3287e3bac70c8e511dca17546d78dfd0a3613dc69540f382024b6c008938b1c3e382420493668077118405b80b50162040400880590dba1b7c06180f3062204940f1939d278e00ec6d78139005a031c0d18315080e49f49ad8df91bb6021408180ad17421c9414c8dbe862b17349ce93c700220494061848d08c24e2c02c848b074a0c5404280ad0e421ca441987f10e16205c37e86171dbe194c31e46fd818601647028de91dfa00e408183dd00e10c56370848d0cce39c4737865307ba33120f1c01101e60c44092810127c6078a188c0b7016a02c4008938b2786526424083150c2e3b1a0f1c0c308c202dc05880590dba1b7c01d8daf027200b406381f70326101c93e935b1c9a37e46ed80850546040c98a419388c200449c5805903260214056872510461cdc0f186171c9e37ec37e8ddc83c701647028de90dfa396a0c9c461016e02c402c806903c638fc6f88087054602b498d93528077030c23080b7016200449c580590dba1b7c70a8e1f24fa4d9c70b939b266607cc0438e071b4607e4056803b085e4c8c04d40f38d2a1a2408083111b5e03cc05a86dd0dbe02c409c802d270e2e82079c6df016e02c436e8139005a07dc0638daf00224e2c34a86890592064c24080f3029a38146fd85798c2e37c2079d3c701861184008938b00b203cc3808085015a1c9441187370af201642ea8e051bd21bf6151935081e70e3c34486910bda030c23080f31c9e1bf46fd41939b5e1a5434482c9071e1b7c05b80b10dba04e401681f7005e12342308011024a122c213842b278e0f14061805903261c0404292e08e0339c42ea8e3e83270e3c34486910bda4f1c06180590e0202140c947019c7e) (ReplayFast.packedGroup 6 0xa6496882a080f3020c3a28763073a01e2187c58f00220c3c6cb440f85d6007c9f7814901061b9436e86e10dbe088c11d840f03fa02f459c88b31676154c2068e55015a055c9de423b80221b7436f923d0476359a03ac2eb0dba163c00886e50dc21b7c3498d7d1d1201842a9892726c6087c7138b3903fe36b402480a500ea48dc93192b51ba639ec74384d318c91bf62c793ef029200446bc8e5d1c7e39b402e846d0aa64bcc0088d7900c2163c73680831b5202f40568727102a1fbc2ca85771cd613bc27984f11be2399407d802f246515e639380ac8273007c09c85791c7e0bac9798e431c7e394437286e30dc21b7c111845b1b4e10bc0fe8b368af3007c09c842925e6122436e858509de16342b9805d27de1b9437186e10dbe088c22d86fd05d615e47418db703fa2cec59c870188162cda2bcc05d0292020c23187011b5a36e406280ad013a1c946d088230af24caa380c46305d60174030814901061b7c05f842f015a2cdc39081fd03fe20cc71387c9009612441db80748dfb122436e858509de4fbc0a480831cba36a47348e6b017a118c05692470e4a39944118579867a0f049dc4429a5e60a921cec1f9263d0a9637286e30dba1b8436f822308b60a94175840f073a3a0c77281fd0aa62ce2207c6e50dc2088c36e86df1b5a36ec2a9825b16710e7636e86df085e2cdc62f81fd0aa63a22152c6e50dc2088c36e8e5d1b5239b47348553085e2d5c12dd363267504e69f78149010600446bb8d911af235f402e80c508c60bac0ab80ad0e4620d43b181e103f207f40fd8d671ae6049604492d48083004436e8d771ada48f462b403b873a39b200fc01f002204e46b7401f803e004409c8d82803f020c01d86df003e023411f81f7004607cc0fc933327360524092944f027200440208d8c827304e400f4041802236742378d7700ba0102092c08302920492094c6f51a85049601d931925fa1b7c00f808d047e07dc01181f303f24ccc9cd825b054a049409442a588f602e212dc03b0dbe007c046823f03ee04940a9c6890d2217b400886dd1aee36746c5923d1c0500ee36f801f011a08fc0fb8011007604946b7403b803e054c24386df011a08fc0fb8011007604946c141538dbe023411f945a8077020c01d8417003e023411f86df03e607e4999939b03b64bf4a33812902731b7c046823f024a07da094c01100823632092c0230203006c0394041802235dc6c88d731ace08e4020842f017e024e9d4809a803f1a4434486df012600eca028149028e1ecc7538e491cc23acc6fb92f90c2e17b4752801f0baa04a463e403b820238440a68125007637aa080c149028e1ecc6fb803ba5f200ea049c139261e1a54344825b05920404a028153054a024c7538e491d6637dc30b86fd019a055c02e838f0dba30f4a0d84850b0a13bc07a8739102a1d649ec819a81271a5434482c90dbe0bac0498e4f1dc637ea049c6950d120b2409c838f012615e415194211c090a862a9941f05463952049c2eb0dba1b7c47788f31802301420685530542185c20780cd1cb63be49e181570b0a13bc04e80f50e72205438187670026078401a809303f21d5a152c1530202501434486910dbe17b41528ea71c923a9475985d50c2e10a400f42a58d12040434885ed02a6501434a825b05921b7c17582a51c9e37ec77093370546300a152c1530202501434a868904b60b2417582a50d121a442f687011bde0a741998e468e031b7c1518df91c0a0a849d74579a842396a152c6890d2217b436f8c051806185c72d92c51dad054e08094050d2a1a2412d82c902721b747308e671c7e37c473882a308de054c1c782a5090a1614277809d0b1e00446bc80610dc61b8473480bf1b520124204845507d601da204c0490147022405142a58dba506461f41538d221a2473285ed0e02312a080c6950d12096c16480110dc61b84122841702022aac7088e171ade38246f58e1900c20a8c1528487017202242048152854b38246f582a30d121a4c01d8e150a36386c27b8c3a8203105c12286950d12096c16486e30dba1b84152857900ce0e3c243864f0e0a52642c280890a020e9c22d81011d4e24ac7588db11d5610bc1ec893a82031b7436f82eb11e6249c497891b08160ccc0804705882e091434a868905921b8c36e86e10172022422d87051d4e506c7548eb71b611c1636e86df05d623cc493892f1236507c20582a31c9d15e634a868905921b74349803b0a360e4c2bc8ea71c923a947568df709ee154c61786fd853e0ccc74845798d261a2401d851b082e1b7c17586fd283e15e47278ec71dba0a8c27b8bfe8dfb1b7436f8c0118d60ccc51180eb1bde0a6c6fa45798d261a2428d86e30dc21b7ca0f85531caa3b441518c0517fe102c27a8bfd1dda116c22a804924a90e4e34a86890592004436e86df1aee35b46c1923d07250a9620b82450d2a1a2416480110dc61b743708d791cc2399c71f8df100c20a8c15284870172022448589070813116c20588fa854b37c436e86890d2600ec732851b1cda13dc2a98c2e84b7096c1529405084a018c34a8689081110a65828c7c884b004436e86910d121b7c6bb8d831b1a3674175861718e248f497c85ed275e362a152c25b00c6004412282a52896193c05c92f9002e10a42128d6e8853018c20a83a700e9109600886dd0dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x19c1d64743880e02b201ac08d00691ce600893488e6f1ad494e472b8d4a49ba394c34924d11c9e02692548e4b019490e472380223672390c0111b291c5e0088d908e0f00446c647058022362a380c0111b0d1bf60088d808dab00446be46d3802235e2340c0111aed15f60088d72885300446b64425802235aa20bc0111acd103e0088d6e876b00446c1439d8022366a10cc2190de50e4e128936086271e04150c8190ee10a0e316825b860e087a11dc18d0c521bca0f1c62d043d07862a286b70da501ce024806300e5054e31684548273052402e82a32725028604480a081f3019c1da40ad8656007a03cc79b0f7901de4198742807700bc1c540358dbe4df200fd2db003e4e7403c8e17280a01dc70a805f08d600ec7068e110dca0cd40088d6f273a382c11a930f00ca4d8c0398e07003200d4024804d03f603e46d18e131bd602f4218814d012500ee03c801f002200ec6b7407980f2007c0568e770022360c9ce8e611d4e019437286e30dc24d8c0398e2d043e012402681fb1bb236c40a98ea2815b00446c1803ba73a019437286e1007501e6056825b05d6007c9ce813901e6052403286e50d021a5437086df066a4d8c03d8073043e006c024829500f2078c14c93d30f2620d40f08e7f1bba36d499d813b15150786a108e8f1c7a05540f041e380ca1a04348868905d2069436983f10bc503e603282b501f101e6056801f00ca04e4372833500e62d74024801b00f60edc370939d26c6087c12d82eb01e60524987824f00ee068c0d080790b9a0a6415a936527a61e543cc879710461fc440a87ad0e921d9ca0582a102924fdc2368553072e50a2056c25b05d604e400f939d015a007c37283350506006c11d40ad802235f46c686e11b3a02b42c7866b03c508ee9ce823b01121b94370828302b64bba141c01100ee362c12780650dba1a2436f869303420ad49b28d6d247a365c28d942e847700446be8d8d0dca1b8c36e86e10dbe088c6b3823b03fa163c59d8b3908b61c0212dc139003e01949ce80111af2399c72e86e50dc61b849b18073043e01240268dcf1b524cec731815388ba04ec2188a8e8273007c9ce80650dca1b8409c8153050600ee12d803b04820194189428380223634a108d9c82a7007c9ce8065002235e4963801f273a36a40088d791cce1b9437186810d2a1b841998e5f04b6388c1489305009a373c731845d02760a0c2188aa28273007c032801102720e4c6c64139803e019409c815307274b1c120939d00ca1b94370825b044a0c4e13193050036005c0d1938d0171096e03292d282a70bac0a982eb0112004434086dd0d121b7c1998d810daa3aec244923d18ea0b7c51141538022105c6c886e30dba1b8436f8d6708b610bc48d8c5f247a122475d4139882e007c9ce80110dc61b846bc8e690272012c0248b5d009a373c711845b1b52398c217813b1cde16bc569413980224e749828d788203056c0c640798dbe017c49488b302ea38c203bc487279500ee9638224803f00ec00f8e091c1a00446b793630356381a03ac08d245d00ee00f803b1c9239dc0088d8326c606ac716404180c2012c03b403b803e00ec7278e7f002201046c6403b803e04e401d858f0292020c03c815300ea096c03092c726c6018404686e50dc21b7c080425b811a004436f8d7700ba1ddc0fc81f502ba4d320a9d3ef0dca01e4370858f0cd61b7c0a981e326c6087c12d8e3f1c42394417581fb0cb62cf212dc58f03c64d8c030814901064b1c02e933b0ef206ac71a41e380221b7c6bc8d9105d6185c9b9415383c64e7c92540798022367403c8e8e815b00446bc923d1d9d00ee00f8011007636347278e7f00834d8c0d58e328077007c37283350272004436e803b04b601046bb8e5500c2154c4c492c70159010612d807500ba02b4979801102a648f418980410dba29ac033808d00221b9437186810d2a1b7c34980f901fe00b428381f51ad6139c1078d01052a0cde06f8be486270b849d3934c815b11bc03a808d27de052404186e50dc21b7c15280b3015a4d8c080c227020207d2056c011247a365c9a780ad0e4e20543cb87ef062615f414c84ef01fe010212dc0750022367403cd363072501d604680110dbe35f49b18075003601249c481f480eb004492b8d7c8077007c0088075007635dc71f8429081e01e4767403b803e04e403a839d08de1a54344825b00760b249798040807711bc12d80890272007c12986dd0dbe018c05c803b084a0bac30b842900f231c201dc0111af200ec23c842884b7017400f807502724fbc0a480830022096c2078da91af200ec05e842908f20cdc056439d80221b9436e86e10dbe367473893b71df24d8c2a9821f1c7a07ec59c4075802235f472e807508510e4e72d81ab1c790a9604686e50dc21b7c97481f283c30bac0418763284207840fe8dc08273007c09c808d04961b7c0fb802300360a9403986df049602340fb815d061f00449a68d76854b00440398d7c84b7007c12d840f072601d4152425b8dca1b8411186950d120b2400886dd1af2397471f8e6d1be2154c151825b165504e600f80110272363473382eb25e60a867338e7f0dca1b8436f82231b6a07f45a04139803e04e42c786fd00ea103c979830e80f30124175858f27de052403c88350f26498c030858f27de0524344869327a6) (q (ReplayFast.packedGroup 6 0xb5416d88c89ae71a946b94e51811e022c26085629c9f1adc36b4e4d848e058c0d14b87a7922e1c0764e4b82b61d8c0c48331255939261208e3c9c8701440524e3f82d205ac34e4e3d82b6068a71cc423292a15ac6ed4e35839e385c8c44e3184160292716c2f5026511062b784410de538ae24383b29c4f08fc0f84e21847e08240ae81ee9c370ccc19491c29c2f385c7ca81b922f1385e0e681b303963dea709c6f51ab5384637a8cc49c1b12742cb4dff80c637fa705c59d0b6d3816217842d1fbd380e35b8543253937fe03385189bfb00dc21780988e3b07f404b871d271d205602388149bf7023412480b88e5f0f5426980710e5e03926fcc05b288537de02980329beb169c6f9c6bd0d3937c606780fc9b8311fc6e04def8a7615041c24ded862e09dc17b4be797ce18443038be897cf2fd43058be6853b461414e90e49bd7166c2d94de98f421fda6f1c59b2651377e2b686f29bbb1ae47c04ddb8982157a6ecc6970b85374e2c084229b9f15246d04dc58a9a36826e0c349075d36fe2d88dbb8f8a20323b9c773027b1d4409e4db9851619e42db4db78c4619ba6b3c5a502fa17121c6cd6708710e0e1c1801d071936d602884431b630d0c1c24dafa53a1a2c2e24dad8f0a0a126d4c4770955369e3d684369b471eb421c4da18ad212ec2734d9d84e249e26cdc7d30ff216c433b84d49b2f12ec2754d9586fa13aa6c8c6bf0a35363635f82c29b170ddc6c3c4b909d1360e1bb84ec9b031f5426a4d7d8f6618826bcc6970b8a170c0298345070935de25c84e69ae70c143794d6f860a0a4a3b5c7a70ed535b61be85c89ad7123428e85969acf1e9c3df4d3f86ee4a2269dc5a5006534e61b08d198ee21f2a641c5a50b4600ca63ec4bb0ab931d618186f298e31d44637c0e1028531ae3ba820498cb09a41784c5f82ba07c262bc087010a312e2ce8620987b12c42aa4c2f84920bd418f4c27811202e2602c0190311300e2b5856298030d041f483ac97ff01440514bfd9d8a52541a19250979f2ff40a38bce97fb2ff4865814f22412ff60a6814902a243325e7c14b029243ea5d0d3350f552e4e06180bb018240b25aec6a50d42063a331c03d077e0e5c31d80708c930914331847d0c912cf606793989677033c09945578aae1d1259cc0d504e204ca595c14d054603b2582c4c10ace15fc2ae4af783160634139829295c70d04287882a813702fc021843301352a2e09992d901ae15722efc263016e12aa1fcc3f900f5176e2ed85df0d3928961a6834b0d39288e042823525bd282e2b784549353086c1c249a786621bca4c4c479075d24ee1f683b2925b09bc148492b890a03e2494c0272731249619686f2921700dc1e8843300e223be9ca80988ecb005c92b41398eca4c7409c48bb846e4c5a45ac53d09724ad2459c339072920e627780fa906f014c1c2483581f600bc1d6483384a24972415c48507590bb613482ec904710cc04c482188f20eb2009c0ef24e2004a40fc3410709206e018838690331a7c379472d81de1ccc39648178f3a520240ac4d301c9203e1a080f8901315c43794807890e0d041d748038e061dea3fec339072d1fee23c80f88443121c05c421d84421bbc10e47f5894a19ba1a3c3410711086e1a383450d39086610d82188fe71e1c3bd42c781f61afc16042bf857e1a3c16340938102024a289c5130a291fc604293908fdf030c9ac409d847202723f4c081272d1f8e34f92648fc31b7c93f47d98102525a008c01124791f3e1ed92748db71a7c36d407180b201c2095c0830255026e040809a825b020c096412f810604ba1ccc05f07310e5e02f8396812f020404b4413810e104a1cac05f07290e6e02f839a833701740cd40f580b603d2077c05b01dd03c602d80f081db016c0764411810e104204cc0810131079604281e483c31a7c0f0473d90561cf23e2c82b0ff51db641b876c8e9b20dc3a646ff90461bfa398c8230e611e7641993f08def20cc37b47858f3a1e123bac79d0ee91d863ce87608ea71e743a947418f3a1d023e1c7f50fd11ef63fa87d88f731fd43e247b78fea1eda3a8c7f50ea11ece40c880e8f63206440347ad90321f0a3d4c8190ff91c0e41c87028f4f20e440447a19072200a3cdc79b0fe51e663cd87e28f2f1e6c3e747958f361e9a3c9c7f1102d1de640a87ee8eef20543f046fb906a1bea3b8c8350f4119f6410867c8ecf207c33e4703903619f2009c70300251bfe37f80128df71bec00946f78dee004a3b1c06517411d6e35a92b28eb302349474757811a4a2a3aac08d25191b6634f86d88843023c21040a5811202922e2c6a10b890a563528294834301940d04423811e108a213c08f084d06a603281a8834b01940d241a380ca068a0d3c065034d07de04681f683df02340f741f1811a07c20f9c08d03e507d604681f485f31b7c17c44e78d46139a2afc6dd0abd158636e85608ac71b742b1455d8dba15721d7c067075d03fe03180fe80f7018403d40a78112029a07ec06301f903ee03180fa8b871a842e145cb8d42172a2e3c6a10b8d172635085c889db1a8c27644e98d4613a2272c6a309c913ae35184ea85271a9414942978d4a0a5a148c6a505211b5e34f86d685f71b7c17d42f78dbe0bda3a2c08b244504d604581348267022c09945658dba15921d8c06707610ece03383b2875b) (ReplayFast.packedGroup 6 0x26424cac6f5022e3e04057802903420aa446580b10c0e26544c1c5a10c9617924bfc59d12d716cc4b0cdad10012346044808d0c56060c1124877a36640f40fe91c0855324e448b82a9118a22b408b88d1015e21dc093831f12c207744da4961811a022c88c910d0536446a43bc11712c226342b388c9011e022c2b0856312fe21dc4b5496191ee26324abc0dd1ce90aa615489c4929f0c14148494982ea16e248cc9191ff210b47fa4919885e10c487f48fb8d6a3e02468c0af00520682464c5431c9d0aa61548916911715bc46442a99252213408b88c511f622b447b86a3055215b444586f285531bd447b82a91306049c46881dd13552346046808b129d0aa631282a891170c1444586f50112022c4d588c912a6025448c8e532009222e37a808d011607744ab88d105a24464093888b1192260a468c8e71192234247dc8c511f622b44b581171252023c0458e51129121de2b984ad09f221da4a4c961131a254c093894892c31bd4046808b1192260c4d5812703ba253e16a91188553253c4a482a903ba255a4a7c08d0116222c16a894f03ba44624a4c0af011200a40458095034225224abc089011a025416a901e91f723142b7856711f525268028feb053e3ffa47dc8ad11f62466093898c91f724a405780890052022c0d0831f12a6025447d467d8cfa241e3de84d48ecb188c3794117822e27143b289051189232631288c8920b1bd446589bc9203151c27248dd8b66235e3d4878091970c1c044808d04c23972450c26701b60a1a44cc267050d1d963b28938910715b429d8d768c7b18f43c9937a8ecb24a446588a1011a02bc01481a101121d94199832911ae159c2b788dd1116220c04a89191e0e06d480a4883811e02344418e6d113123ee7f58fff0546401a450c8cb03ba228446ec56705512286044808b114221ac2b6856f12c2253c06e80951fa5232e4948117138a07e4426801700520ccc92b88cb11ae077446e8e6316ba240246bc0af00520684046808b221a445c0da8f4c9197005c92b8333015e00a40d0808d05d21a9446588d711f624147b581c122d124160d781ab1efd23ee0578029034202348929133036a3d6a46bc8cb065e1bcc00b925706520ccc0578029034207e4044808d031a08ec2e08623120a052448381231232235c7ec8f07202a3fc4813902101820a8c0818b8691af0234045813b012a235c83e82a311f52466044808d203a04ec8444907811a228c3088257235d241604691a722da06d47c148cb86520ccc0fc808903ba0bac4828901119524160ff81fb2055240619786f3002e00a40c686230dea26aa445c88b024e252246fc77d26d92376044808b03fe07ec80148cba01a07f48a048c9811e0224253845a913f182c442c17510fb16742d9484d815e023c18f801e85df0224046808b024e0254731900303f64002154ce551141045e057802903420b9c494811705520bbc442887d109a036c464487d91ee005c173925710fa21244278863024e21844658549113d232e00b92570116432479b81bd219d227e00b9257059602c4015808b113e232c88984f50fc64442465c2a3035e4cfa44fc08b1e960a8c1948f50910b14fc479487d91ee022c06d88cb11be049c43e80eb020e040c46e853f1ea921f604590c91e6e066403788e50eb6233a177c017015e00a40d092571106210c43e854911e6225c075856d254222246c1875b1136063c44f817703324342154c11705ce0b2c494808d01160bbc4418885108621f413682870ef61e1c2a482a9112e23ce35b929c855309b415442ef822e23dc17380af00520684165892911e60bbc73d884e91ef023c04585691cc10bbe4798117002e02bc01481a124ae24a417785490ada35dc49180eb20a23c640da833320a90bbe47981171b9e0bba479c11705ce0b2c479884d119209a414387830e7e1d44480813f023a049c03789071b8a23da480c51d1b4204fc0938906822f0b9c1658891022e23cc464890104d20a1c3c187510f7a220c426808f011604fc09389070ace2c142b18905095a39c246bce7f06524162448c89111ae2124070885c91af037406d88d69123210c43e80df1121045e08b82e7059624a4047808d0116217448f889111ae09b4143877b0f0e0bbc582895705531acc0758e7f0551045e0578029034224a448c888504da0b2c173887d050e1e0c39f8843002e495c046808b0652045c03788890a9a25bc73e4919802e0b9c05780290342495c16589291cee213c4658267050e1e0c39f83330652045c03789190a9a25bc82881b520a925be4b7810b0546420a08bc1171e4a0a8c78e4e779cee0bbe49482cb05ce02bc01481a11cf6380c1774e7d9cfe41624b7cf25021642a2177c26d011a022c73e82870ef60bbc73f80eb054625bc09390629cff414c175904c9cfb022c46f88dd024e03ac82642ef84da1e1c3c482ef024e25bc35992a29cf709b4045884910c60a1c093877b209a418c3c482a305dd39de047808b0ace394672885610ac615cc256887709f225fa73ac4af1ce3148c26b44f98d6603ac29180dd09f24a6c26b4e6d83ba102c8da90eb054645ba735c59d03ba102c3104e6989ae399e1438e658f0a1f6a731c089011a022c7fe910903fa442a730c4bb0ac5397e30385b29cbb189c1114e5b82ea37aa72cc0af04c5395609389809ca7))) (q (ReplayFast.packedGroup 6 0x25542bf851881d3018403391171f7203a43e78fba847300fc09d80e48337009400a856d219903a60308067222e3ee40318f431f3a362438283b7004a005442a80eb01d216442c68fbd065e1bcc0cd862d0c560e1c886419b88ce019403380611ee621640cd822d0472386a0cdcf5100ca019c0308f730166015c011931726aa066c4364f518166019c0308023010a21b60f88f8690b3019c03080c506663e3a0cdc15704663d440cd485580c2019c88b8f9d0b2221642a4832f10a9216603380611f3a362438288711e620edc033806110b23eb437a8ffd10d921661aa910c90ab01840338d890e0a0edc42a856f221a41d4379485590b20edc0338061004a005442a838506ae3eb288cd29d0d1a139a88bc06100ce018c7a1858f0b2a3ef42798fbaa22b170c889c69709d54446355882d0d9d44360338061222244347d65111a0423ed41dc8fc8a21b3ee41e78fbea217019c03286bb0bd140861e19020a0fb41f48fc50b38c4636fa826c305052925ce82689732166442c1e585952181442e03085951e5942ce8268061078a0f0c799504d80ce0184885904d2165442e2ca8972a2131f6c3c2828ca19f3c8c84e83c521411e6e39d879b0af542d61e383d31f5940b605a802529360ca400f4f31865e1bca4b9c06700c225cc794902d1e5d25ce4b983cb0792430a4b9cf310ae637fc033806320b642d4279897292f3019c03090eb219d25de27b89770c1e25e282cd05923f60f7c8fe505987aa416287fc3bf07960f2490250fb851a235c2dc50eb87920f2c1e29216a1a302d42248ffd0955433e93d8fcb00ce018493d83c11f9143362b78384a1973efc1dd8fb4a193418c7dd50b7804a005435186a1071142ae02181fd012542a6a2486d29f831d0c3834f159f8210c478a507d87ba47f283ac025002a0e243148384a0c73ecc1de8fcaa0b30f5c9064eab8d7e3aaa7c1cf8307b60f749064f83a4120f7c9054f319e62019c7c190b300ce0184826cf2907ba42e27c1cf3100c2019c79490b721720f7c2c590b49e633cc41e283cb0792430c860858b21893cc60308f3100c23e0c816c3c71e653e0e0308f2f0b163e0c79648258d9e1c0c41247098e121b3a004c7af260e49c498b800901dd40ae3c0875f03a940861de8fb0a03f16842e2501d8d2e1a2c28b4ec19d823dea80ac7b7105d17ae3be828c8bcf17ac34585e6a01b15c46bb50078c5a49da801d00307be40161e491e2a007477c1e591f09b2b12e42b88d949ffb009400a86250c460e1a7fcc0b5004a3f627fac33d08213fae0bc85b89fb318942114fd380ce01847ce83c31f493e0e03380611e660f0c7944f5580ce018c0308f4907863d0a7a8c06700c218041c88fbe9e9b188c2e14f4b8b3616c279bc56b1ae53c960338f25078a0f448554f2580ce018479483b91e4d2e865d080989dfb1ae41728f809df30f141e18fcc9de70f148f04eed8c561bca775c0df09b93a8e35c82e31d453ba627a90d08cc70ce43314ee5a25607048ba4ecf8d6e3b3a771c80305093b860d581af1f253b764b08dea9db706d4088906c9db33cf40838f209dab019403180611daa3cec76bc11120a13b5603280610216041c78e4ed184ce05dc2cd8deb0d624b3a767c06700c612e428b4ecb92be066447e49738216217a481c9730332240a763c10f020643ca760c1ab1f293afe1e591049d6f019c03283cb037a466243cc1b71eb920fe43c883e9d67037c9ba87830f7a39d2758d0971e4206f483f4ead9cca4dd2755c27705913aa6130818c9d4f06d40d7913e9d4b3a9416982cd108d3a9642582d9118d3a8e032806304de0b12750c62b0b953a6e03380651d2f16842f44e95a4ae006c0d04e938e221ebc1e28395000a01c2748c30305f13a3e28380fa8ed30ce41dd83948e930124924471d8f461eea095c487075d00361a184208007059c0d0400185d607f4001812b0002003438e40038e921d1c3b4871b0fe2000c04b471d84561c7207ac147019a03d2744c05b029e4dea743c329065e0bda741c3510d3939fe2a085971bfe489273ec48306a2108a6f6c7b30c351f9e3d987e695bf03ec16449d585fe37b2469c8d31cfa275406f8ade9cfb036c0708a5091a727fc55380dd179520fe41f885901c2211a43cc8d310f2037c44648d381ba036c4694e7ba0ea41e427a904e9cef018c07d8027017139c604a890c9cdb1b7c17f86f29cd312e4731c6bf0d391fee20087fb080939861ad84dd0fae1f6c3d487850b6e19e41444e5d86b639562ce85b09ca319cc33a8e689b8b0d6430485b09b7f16842e14db18f721ffa6d6c5c50b86014c6d84b878b3a36fc30d499584ea0a524c1c7f70f4e186a4bac6330b3e186a494c36b06f600ca486c1451f32136a01dc019007521a648b890d022e23244948117132a21a4169898312ea03ac87b49a59ede45f41df917e932b06640578939130600a40d0831f011a022c8b8911505d6463a488d16b2302185c8c5490d930602bc01481a10552232c08b8911121a268c4ca89b692231bd4488499585aa06648c44911930602bc01481a1022e2694488819923120b4c439498393060aa44658117132a268c2ff8601136e1b6c4a149958c22260c08b86130bf6269436d894093070aa446589830d6a26f430889c4930702bc01481a10552232c08b80b11f0226544db860b1306) (q (ReplayFast.packedGroup 6 0x314c68a8d63162209a463282d101c21e343bf8286a4874dbc6b04e2d8dba15ac18186f30cfe1a7c2ad841b011e38b403180670a36490c4dcc9b90dea2702921c4a704c2165c3fa854ea47b129c099802d004207dca0a921d849619aa6bec56b0dba49dc6be88eb0d421a7c90e841d247a490c91b52478dea2fda921c4a704c21fd41c4845ea47b15ac36e927708361a7c105843f184e092c335923797ee48ce37a8bf89afb106c04788eb1c591e3e6328d7d0f1d48be88484dca447058c12381f6a43b00640994d819b022032716c1e90171079e12481e71c594836414874ea3fb092c32550ff8d5a2e92000c22f000138d60348e3494470524511502d808e40b2749c0c31d253d462468f508473032c11c4ea783723a9a74ac2411d2940861e59020a0b343fc82c4e698d4639a2411c0bf1045478612180b889f312bc27c47f58c4a1fd2485c0bf12151fc611a87f08fd300dc3f449018ada24027fec1651ff925de23189769d1f033c74747d981761f628efc0b300c6009436e80b5292a019499c801ea19b09c48664ecf8a7e3b3a468c30911a1213636f884ca38f189c31280a6a387466405251b5809e02928b7d16f03e1469e1a184eaa333006c00e918f83e202dc211516f849608fc336516d8abe1a6c93c51698dda44828a0c489049602e2899c4850a023002895c267059e050406d9294a24b05e410251218a8e165a88dc15b0341445e2ce8e5e98d731ac409510d84ee0b02885c0df1ce9397e0bb8e5ea1d714f427250d189ca1a3494e50cd86020bda72dc5f51cb542de12081a6a0fb17d40ba906383aa37ac3fc875ca05b134c0735003805a00640c74ffd855a06927e9c15b03493f1e34d82c49f7b09c418082f887330ce41cc4fa9a3d247d430b91b29f0f0d7470548618ada139a42ec87310ba14844304f838d5e1aac6ae411382263c627aaca6f148e0d7452b4f538d7e1af41d84f51878a1cb27a1ccbd0c66330278bc6bd0b42178a788c6110bf632ea772cee524f51f3e7728fc90f9e3f2a772d0eb1f053b1e309861119693afe65e835919c53ade0ae818c9d5701bc5424e9b8ace12ec2af4093817e11a40494e1b8d3a086c6ffc5a9006534661a08820952f287450482d1150925de19d842d082125ce18f82ff24f11d5e0b18756845b3b940da822c92bf257c5438177152d257e0b98175154d191e2b381348c8b191405b8646928f09040d1489d80a2028242fcf2f0212417a074c3cd086602fc232833901d249143b448558f9a1242074c3cd0866010c05f852306be3464248405780c603a402b885510be0f241e5910690bf018c0308f47078e3d2242ac59500c6018402b88551eaa3d1242ac0e900ae018c1e28ebe80af03a442a83bf078a0f2c02b92030b2a217a42ac85f0b2a2152446c6850cfe146a42ac0572219113625884d480af015c42f888d01d225cc43a8103076e21542a4844d00c222747fe90d1110616344bb8fc6913b0edc85b810310aa138c8168f3090ab009400a838910aa168474d910b0da2153a42ac06500c2113442a85d30b2a3dda42ac95f01ba2272226c0610b2a3f2202bc05710be22341db80e907860f1485b80611e2e40b442a405781d2217c4b980c9111a00fc6ff8e1b1106163402b83c3078a01847e18ef9085e13dc4a340578b1a02fc0488081078611941e2848d0166019403080570046496c31681f11ef63f0c7c58ef9067a08cc226814f2745386e44683b7216e02d40128423004a02d4a4d8e1a9bff0edc85b8025016a02446ff949b002a0e1470dc32f088137fe1db9075004a00541c2848d24b525e62ac813492db06242e449598ad604d2490c3bf24052476265869c90bf03a44bc80e9123a25cc081858f1bfe217c27b80e907960f2490d491d81d225e44b9891d020e03a427a806700c6217c2c78518923b0184074906301d20edc446897900c2364c39090d103363cc2446c97300c2223448e89210206041c7d04921923a03a403180611e7e0f2487a491d92e6223403080e900c6247479f83c50b2a3b1a48ec061111a25cc081859512412236030888d123a24867e98f9e923b223407480610b2a163c7d08dff1f4613c442f488d81d20f2c1e28067200616548f6483b829e13dc07740e9911a03a4033883b23c60f742ca91dc911b03a40339003107703a40338333107622348e383df2391223641d80e900ce019444683df112706d48ce488d80ce01940da919a90db10ec91a88599b420e1241dc0e90b2a20ea42ac0150142028c2c8845324ed20ee199806700ca20ec41ed19d036a472241dc3dd1d6d1cb683e83d107ae482a37dc3d71d6908b60d7914481d3019c03089731f3a03a4116444d810a055c37d422d80ce01842268fbb00c63d0c064806500ce01847b980631e8600842c68fbd06660ca42ca814f1f1e3ea47dc822d018a0a8c233809d26823d4c41d883d1d5604ca226c06100ce0edc0128015089a13342698fad070a15bc83a806100ce36243828f30889b0184033802110aa113409a8f52889b018403380631e86041c42a872d1e2214746c48705002a028c050862d10b21134436896d024e31d4490486d8c5a40344ac812718ea2472226c06700c211342288fb9079a3eb242cc893201a2232396c06100ce018c7a180c910b23d4c0a3872d04712166010813490ab147403380631b42) (ReplayFast.packedGroup 6 0x3846748d4f13aa0d746d147bf813e36043df528b859a48ba6cfd01f0bce19b478b86cc8f7f159c9518407013e05ac3df8d9f254e025494587c71aaa0d5c65b92538952494a953d1a719dd4a8e2b3809f02d61efc2038d9f01c21b7c4ea82ff10322cc48b68267023e0b3414391c38f061d4409f51a78d3e39b23e3c0e108721f043e387d50ea6136c63784ad023e157a6cfc0e11b3e469c04a928b0ace470a945c17906ba4b3a8e1c0e113aa0bfc624916d1c5a31c608f8c710f05469e66f89d50b3a05e498487810f52463e30585b29b3f03845c08b5f13aa16741ae8b331c5a1e043c187a90f7a4a2a3dfc09f0f7e36064b6842318d711dc241866692db00c400e896c8f7f159c3df809f0dbe101c17f881917d22f0c5918b1986ba025421c87c10f8a05d47c34b0b812a10e23dfc09f080e2fac2ce8b25178a02541ae84390f821efc3e287a71b8a186c5dc8631071b12a4333416b871a2ba4203809f03b6463c0b5838d0eb32f546888ccf16d231ac684438d813e463c0b581db0dbe101c17f838d0eb22c6458f8b0a96330bfc36f8b19163e2b5c58092a315352c6617f86df163e2aba3acc38d013e463c0b587571c122c340ed84070eb22a7456c92a316051d660ed8d81154e469c2f88aa90bce1aec3ac85e8871b0bfc04f918f02d6470c0ed86df16320e3407092a70ace367a6d1cb8b260a02546d187809b3f0bfc36f88191cda2e246cf8ce6a60b2e2c9828c4ea6171e1414552a781c2101c2b392a6a6132d7c610930582f24bde133828aa54f076c73692f70d0a312c2af8813023e4a9a97bc2ff0dbe20647368b7f19ba367e04a8d9e871b0e3458f8bf0871b101c1c68b1f8ace20621c6cb2317d20e345e14b19a386076c2038b1901c24bdc5c58b1f19d14c0617f8277062e0be297bc0e103b64bdc62588130ea6159c73686850abe4bf608f813ea5ef2e0466f8b1f8ace02546cf8e6c96332fcc58c8bc517d60e3604a835d071a312a58ccb1f16320d74625880d0f8a182c72a52a38b3a0d7462581791b7616da635c179012a31ac625518f805a00bc8c7526d8f7210e20b5d19902d600c44b6c351068625b20b5c42302d649b204fc303013e4a8c97b52fb8ffe20043c287bd25c34b8414552f988ee165a97bc26125eb087c11192e3809e028a970c67b09b54b56318848d0ccd4b463de84dca59f3e1c95acdb1087116ae1a885aaa54707a404f92a29ad713746b58434a54f1d4c09f52a3811e0984934946308454a2e2d886c709b949a623b9268a4eb1324098855e9b032a8c5538aa506ba312c25785211b01469e5518aa706ba4a2a70fc6bb0bc5385636f82771be938261a4847f084531fe6258bea83cf0fec0268402813f079c63f81e70ad62c24350809e98ff0c0c36f8261043e088c937844504325254343802f026a0bf204fc56b08360c0c36f808f24ee0984343821f04460bdc04f83190172008c0c74c7582d607da632c571087611dc27284bd09765252584c6df18e92aaea4a847708bd1f0e04791a70065196618388188bf320343e28e5483cf079c93e927524464b5496c92b50bf24bbc2b78ae91a0231a4093830710321a243488e151c12387c2f685d51a1917e695a927503b6101c2fc923725a21bd46458d4518ca2c4a2fcd2750ade495434f92d925aa488c05a927d03b6101c18392cf24561a2434892e30bda31fc55585f91afa492497086570cb21c5c36a8477282917e695192a70f862c2456885f916051f0e07087c318f6349c65b8d4b024e0e4470a47c38962312c40688110faa1f0c26d8c3d06b6049c62e52a79a6e34f42fc8caea5472fac5f785ef25452aae6428b0d1556350263fd27525aa4ad434f92cf0d22488c93e86890bda15bc92a92d903b6101c9538d7d24924b8420786810e0a175463f4aab824e2aaa953cd5f254e33146ad85f31aa54b465888d4318ca32223c8c79105e14ad696892758dbe0c0c95a92750ade2064977cd150dea345a95ac3030dbe076c93a927d080e15bc9158819259e48dc921867f0d4215bc97786f51a8a2c4c6aa84b101c2312c40687d509b6135c1ad851d256a331a977cb111ac6350c6a980e10962312c40687d509ae147429085111a614ba616f8a08a5cf00740c740b5804a02d4a4a52e38a861adc28852e18d424b3c34887231afa4922632c127187a1e4463252d1a5aa19a4333823f08ee4b4296fc7bd0ffd4b56241824b25a14b4e1a883430b8505ae0b5815d0b894b460fb803129294b3e2b79276a5971a5c3458510a5930dd46df52c7819e04d2962c8270efa1f4c14392bd8cf6135a95cc4830c954ad62518596a537168494d52a7998a39746a952a397d62f5472e8bb8a5371ad42f145f98bf2397294ac0eb25414a3e07080df13bd498e019827f1dcb131434e4e5d8b3a498c72e47cf9dca1f3a946d10909b54a2e2ce92630b614a2626280f71b21205e0628816a4ff129c5fe527b8cfe1bca93ac1e9011e0984a32926f893649a6241866aa4cb3194953936ca4c736ec310525d8c66343292cc35b250d079e0f3856b0abe15ac36e868524ed495625192538a9a165a91ec3750b9138b616888989afb0dfc3c7c1850b911e3633c828683cf047c2b5841b0dba076c04784071afa38b459d9223247a079c93b869f0d0e19fc35082c924861e3437a8d55191616743c7478d9912)))) (q (q (ReplayFast.packedGroup 6 0x2544b09169177125861ac92b51b89182604f89610ad21a8c73686250c462c0c56c859d22d23684568851d0a7618246e289df15ea1ea416e911092c3027c25d85690abe1a8c73686250c463fe4313811f24ea101c8b48da10a3a338c63f8fd70b3a25847f38b5113e62ccc6e280db11ae38b27f3c569097602540bc8fe1087125862ce8b5f1932292c0bc860901b625842d94fd799be2e045398c49012a036c7168ebfa526050a671cfd70b3a338c75f8b8516a227cc35485f11b8a0b7491686ce9d7f167404a817908720d6475f8a3b0d5217c416e86cf1fce209a671cce316be292c2f8817901b625846f54fd799be352c5c08cb714e61aa404a85fd01b60b747eb86cea2d312a48b4478d8f1a186a8b6c6bb0d393f9e2b484bb1fcd443658f8e0a9fcf1fe47058fe186aa13aa7efc8dd05193f5e90681429fa3120c3364e958ad212ec733c05309d525b6311896c9b4f18c412a866a9b371ea472d49079caa241c3ff4d3b86ba35aa638c4af1a3931ae313866682831a3c7c0409f813e05043128ec508ee189c05b8427005e120c377808f026a4a64195866c9327037c26b493d859a0a123e3c4770f8d204600e80a0886f014c1c4443586ba366a04fc09f028210dc21a47c7894e3b1221bc2ff011e15bc21b8e6d016e49bc343832b25320bdc09a802d03e11d6606e8a08886f525400e80a124fd10d66358ec482d715bc90e4141886a344421a8ae90f8e05ac3138625086a382437692750c46471c2038141086e16743ac81791022025421c8359132624f451680db03163f524c9cca30952165c2a08a5919f203ec06d8fd11fc213dc7f348118c4a333a3acc62716d110de31286230c4e332c5b18d07012a31c449e8c250706327452888d304ce0b3c7ef8fe1050e0ee46d3878082831f1c21a816b0c4a188c31386ef0dda101c6678d0916d202542ce81790eb245b44ea811f185a099c1688141050a186c3c0863105421eb421b475983b61d623e3cbd5086b05ac20387c7161a18943768bf31022264c21a8ce89327188c6a748118c4e2e2a3e3c811132634ec3e3817906ba3e1c3ff88010f7a1e1494792e08f8f05ac31187c71605385673384dc8f8f34ec203816b0dda20444c980950f8e0d5c3118cb7238e18940708e0924ea12a42cb8fe11fce150407d8d2709ee3f4269dc16b0c4a2b64408899302d6038431286230c4e337c0bc8d3b19de35ac1ad893d193135ae07092fb1c1534ee2ce8407231e25863fb88010f4e1e14625896126112c6696887fe932705ac408862713262c6454e835d0dda101c0708d3b0ffe1ee43de8d6a9a7705dc7c34c7184ee275418b86b905ca1d5c1604b198c4a189c5af49938c46189c5c048119562101c0b58627238e188c3128c71102234ec58c89929a770a645df8aa7012a062c4698fd51fd207240e181b11dfe3f6c74a8fd698ff1af436f808f260227542ad91991c7e3854019481198e220445d24c7182d6189c592481182d6101c40849938c4a2f12408c6250c4627540ed8c7f178a2fac558881106ba0254936493d8dda494a3b5c2670d621c0a0b5c16b0ad6264c3b548bf8b9617141bf8d3a8f7f015c49e476b917e05ac2b5841b013e129c047840717aa34444b48b691a124a440bc859d0cd61efc3b54c4d84ce0a1258fc8d7051926b69d0866e932f4eec33748bf82d615ac45f89938d4239b245fc16b0ad6106c04788bf094e0bfc73688ab2545260e06f89cc8ed71674705835508be199c33780910c62095430d876b040d22fe0b5856b0836027c04792d501c222fc4cb8993254e05e44d691a70ad6313473682670d0a260c14549ad8ad6469c4d68b1e932f265c5c58179094e165c28e92fd05ba29fa461c757221922fe04f816b25aa03842b5841b011e230c4c988bf02f2129c2cb851d260a137426b8355095a19ec22f855f0516024463848bfa34e129c45f82ff254639b2982c7d70fb61ea43a993051c154bf6070828d245e1e0c1aa875108be02440a249938ad6106c04791a713254b3e733910a9327264c96748c381c215ac20d808f080e265c2ce88c325fa05e494f86310c364c4440652fd8ad62ccc7368e2d0d0a260e3c1855f0ea24bf2461c59d0836023c461817913064c463bf87c5051a1b242d94983880e20344c148c391862c7a4cbc997259d4c3e3ed874102394c160a283550122117a96ac56b0836023c47592cf85fe39b425392a38d0e02e494883190cd6092c17b521d894e165a6d8c0eb1b471f6c3a081189b031aec1d38510963f27542539415243a02e24c1cc4b12c3076c4ea4813894a199a3dfc631130510e621c8db10b6d10d61ae80950f8d0c2e2a6929c82d710d4688809f1b0205aa0a0c8130ea605020b5c435080e027c704816b06161b7c9518d16886f10dc3df820686171b7c4ea82ff0ace2f545b48d09185a1bcc2ce817904ce1ab416886870cfe1a0c14282f70f021dec18587a90f661e1c15385b30c3606542e886310bda34323dfc48d04aa19b221ac7bf161a027c6c0809f02d61efc55886df080e25846d182ff259e2c7c2ce817906ba3e1c3fb87ff0f4e1ee430d92d508692c7e58f8b00a59f2c7c56b4da38dbe4a8c54d496193aa2a7456c8b03157a05e413382d112c23e1a3dfc09f1b02027c0b587bf17e6101c6d152a78dbe2e24951c2ff163d3a0e1a78e829b47) (q (ReplayFast.packedGroup 6 0x49e245bd00f228e07f489b4845908a01bc45b5025811e507a7e8c49b1fa1404680891ad205e07fc8a55011a02207ec1009024a02340440fe913aa1531b5400f90a90af94c563469314a85b179c9e78728a59308fc0f94e638982398a8dfd3cf259125b64b68422a077455481d8201237d50ae31185c4a59b4b3437c81fd0da5208e0218822a85305740fa53338d32057c999542784e20a4a7a3d30106523ef4174485f90be043c0828f469af335e434e542588663262a11c1dd24c930160168c04a843014c2e1541f868600ca974c2db25d1507621385a306861722a0dc0c901dd50661308226a82f1a8437994138d221712a08c051070a168c2e24249849207da5f8cbf1164542a65c190a8a81f526c00f540d81f60b12998c6a1280e1a849fa9330a81709340d1540984a2193aa03c26f1cc50b1e16382bea7272624095866c98e34e4c6388cfea80b49a476254038d7a4f9c34e5401807201c29ffc5ff19793e361a093f09d4f3e347af8ea722514ff60b981d2a7f305cc9b65219858a483e069869c97e32eac0ee8bf09df3483c77c9218a7ef0f0c1ee8f9ca7eb1afc77253f38b8a1a6414853f184e609d401953e784f24fc27c6d3e71f194fc613d8032a7df3d2427b8fbea7db093c0d146738ce613529f5d18522aa06bc7d053e9932a0a541398032a7cf07040d58f6ea7cb3e948e081b523114f8e35f84c504f61a729f0c69b05813e368b98ea71f194f7602b89449c2f385c0e881cd03763db2788d3dd22e606f47c64cb99e2232e42ff8cc2a7bf1aa469553dd836e073c7b753db863202e29ecca6b0a5a32ba678ccf127b214b428f8a6699e333ec52d85271949297667885210a5e29729ecccab0a4628ea9eac48508054f362948a5699e3293c2948cf0a7974f349e5852d0a4632a220cc41924b54f4e6898a810a4634ba20ccbfd0832499a52aca550a5614bc4f14a55968614c44f34a3594aa14ac2978a3494ab32842988a54a7a314ac2988a4c968b4f445a2853113d14f46292852913c52d865b0852b0a422d125b0cb610a4a2d0a9e7c6bb0bc94f3667c8a590a4e328a9e5ca390a3e29929e3cba505ae28229e2c2d914354f0e9cc8516a7831aac69853bf8d5a314a6e9cdd30ac54ef61a083b08c37167430d53bb8952100a9dcc8270d9d4de60ba93790d9d346e25884af1a354ede254937ca7670e9c2a08400a75f15042cb53ad84ce4d3a9bec54126f94e9e35e85e4a72b0d749ca53a180de3d92730c0df1cc14e7e0ba8b1aa73736cc3e553978d6a0c2a483d36b177118161ad8605120d4e561ad8c96a72712c425b8cf8a7230b6c5ce82d713fd4e3e33d921ca6cb4d94142538d8752178a9c5c6bb0d3a37fe2d38dfea71339a4019436d86da13aa9c2c053070e4e0e018818ca6ff14f46bb537d874e0fea9bdc62508bd3e1e1ae8b191f0d17e62fc93529dc7099c1688ee2a6f348b443e53558ff24d5443e480390060a2a9bbc17926b14dce6808a6b26d7099c16792cea6d34b7c7c353678fe60a1a9b2c8d71c154d7e2bc87790aed4d7613382cf01be0a1a9adc7b70ffd4d660bb8b24a6af0d6c66742e38d720b8c7c0535582de0a52877c10321dd4d4e2ce861ca6a30c4c146534f82f225fa9a6c19920f94d2e2cf86b10c6630f60cc85d68fcf30f43f3861a8443019c110534989b64b7c72a45f38be637aa9a3c17918994d1610d8386a6874d8c1ff533f944a03e299ed2df0b714cee06f922ea673093c001533781be3852999c5c300a6062233ec4af0cf94cc62619230a65f11dc762532d880e0d5422a532b915e1eaa49ec26702e624f2994c9290b854c8e3ab82b185620bda98ec40b12e94c6e1bd85c6a59f037c96753198902108a98ac4c124194c262d09308a6270e9c20153118b42171a984c3a71c3d4c16311901ea5fb188c2e552e181be28e296ac01b00620e126f9c6a10b4237ca969c25704054b4613386ad054d214602b8850919b015c466427d84fa0bda964c3ad0bcd4ad611f8262a54f0be417d808d04f909fe045808d05f509f613e827f00654a8e05b826295572aac22e47658d421d9293fc343084543462a590d0952f0b7454b527584ca0a12937c75715bd49b625684eaa4a7188c40c4adf862e09dc56f521d82e60a12906c5e90bca471e24383aca34f093c2f4518f8c524b228b4c24f0c95386e36f803304fa386a461c9d5062e230a75fc343084d02d608f9300813f027c05a809f1b9e027c3518569222212ec2af811f069e2fcc5868b8b19c61a8c2b48e6d0c46353c0bc8d6119d229fc04a80db05ba3afc1464e2d81b638b2888c62716113fe63118fe788ee3f5e969842298ff235c6f54c658dbe31fa1a7c09f069e15b42a4859708ee31943e3842309760d0c27447c38dda199a304c2410cd10d3e04f8609016b02d46718427006200bc00e834f0f8539a635e85a90d39258634b868d12c1371693c82f9049207c23e1c56d0f85338e35186250ae239b263fc2771cd125860ce85ec8c13027c3518407097615a473686270c461894304896117d22abc5e18b230b3a025463f835506b213942a38bb698ff05d421c49618c122c4c304809f0ad21a8c73686250c46189c2b484bb080e2e446778d5502f202542ce843906aa0d642728547198d18263048ab10c12027c2b486a31cda188c2038beb0b3a18943138bc5164a) (ReplayFast.packedGroup 6 0x53ae2a0857f0b2d53a64fa89c9942203844e454e791960aa2a70c69f0d46153a1a3c3471da54e7e1e28ed29cff03240a780ee9a170d745e140f1819203c25f6d39f179529de33c82848a2f4b943ef447b8a3a539c23d8d0b0a5e145c5f686a10dd61a8c37386a529d24bcc9b1807b29c2234c53b8e7f016e53aca268226a9d71a8435186a512be036c9cf54e9a9ce11ec0888d98a9c34d8c71d4d0ba9c2342a503ca59140e03844ee54e78d4a2824a7386a314b5539e07089de8c7718eca344da9887e36a228bc6a30a2e255273fc6e91cfe02e2a70c69f0d4a14bc06f80dd155d29de35186a529c229dc2978adb01b62f1a1a3cec300a60d1aa72d2e50f3d538e232924528d1513e2258bfea5c30534a0d4cf98186513a53bc69f0d4a2f7434f86a314ee33e21a3c6a10d460d1a73fc5831cfd469e2fb8a6e9a171a7c35186a517a6296406d8ae6993b2b9c06f8aae97db1a8c35288908a2f19fc342806300ce145a4adc487080511ee23d895b0d3e1a8ca718cf892b71a8434f86a512b62f7453bc0df14c9256e30585118a5e297a23dc51d12b61a8434f86a508f617d4305860d0c0e342c53b851117ce037c54045118cfe1a0c1d385e30d0a144424485170c86327253bc69f0d4a29dc06f8bec9a171a7c35292e1176d341632193609a07190c334447b8a3a256c350869f08f614b42958a7088f714744ad86a10d3e1a9423d8be901be29c223dc51d12b61a84297847b146614744ad852f0bfe1a841d38a6c88f71a8451986850cfe147428885170d06257423d8c9d234e1a8434f84a91a8d327603186a30d4a224405c495d8806079c92b495b8d421a0c33f869f0d461a14685895d1a0e256c2ff86150c22340c64e94e51a09342e341867f0d3e1a8c34285f50c1618343038d0b12ca259c6518d13074e53962f185110912190c05c4c9d8d421a8c64e83a71a05538e35086a30c1633caa70c6a30d4a27ee4fd89d101c22932a31c04728c5537e35e82c885e309a40ee82f0987b1ac461e53fd93624ff2a6ec7a10ef5536e0bb82cd29b3099c4bf4165849a2d340d08165129d535e0b185eca9ab1404394515b849a000a7b1cf630792456a8d3d1a70bc5206e00d881aa9a709cc14854d18c56060c80f54cf8c5617128bcc57106fa1392760d1791d823d9a8bcd179036a06bc8a65179a25e07048bc54cd8d461b742b486f28e3b0cec209871d06c1532e02480a4a993503c1a1801ea98f18a42e550eb897243aa505c4a714155316046824b26c14f8634693e0a98709340d054c1886207f45af54bf83fe10c45af513f849607da0e6c479076506ce0e6913f036647040d59188a27f44fc0e181b122e544fe89f81b722510736a5f81cd038e06ec89354bf836606b40df9178a97b385c75341b3a29a44bc0d99156a97715c42764d598a924a726a8c01d2491351e6a38d50965b05cc0ba8be8962b2c545ce817316592c560bb81751629351e2ff860b0c22351a6a8cd591aa217ec6a44d598bea181c6ac54b98c1a3542a5bcc51059a2fd2a5ac2510c9552ce0158386a96300dc04b54af8dea2a0aa56c6f5162152ae06680eea95338fc0f752af8a4a1aac30a82db0d9e4abc90e54a789020032830d061218a13dc85c54a58aa204d2a51c2e7249934661f38d18872f0cf42358396a94300dc0384c0f8d5a1aac60750678816419aa4fc47724fd527604a89f0a937006401783868f2b1e5438f42478c56170a0b1c163048e0682a4cc0cf01f5525e23f834901f1524e0c5949184de0b846b7548f83923c7231fc4750c7d096e313825aa91b1bbc337548b849e069a97cc58125f21572a44c0e11131521e13382d1259d52162318492a90706740c4548186020a52a3fc56d09524482a3ec5a7075217a2a3dc6970abe158c1a89318a8f34c3c26e5477890210826fac69b0d1e14523f6c6a51be915de2bb812d25da1fb2a39c30528e551d617092aca8e70b84496545d8b3a1ea43d9945d0b653cde36e8f36a8e3014c81245d58baa17448f1546f8ade269a99fc16703493ff67fe80f9267e00c415b81a4a8db053c279941aa8d711c43b440e78e6a22bc073546988d60cf41ca5467819e25e2397c0390e5d519619286f2a8c70ce41dd84d306bd1ed63e987b4a3a70a8c8e9546186ee18ac6df545f8f5e49c40774de99bd217629b3c26726ce0aaaa2ed35302de076c10f545b8c4e098433454598c460ddc6df54519d8a18943e38bfca84f17849f652558ade4952749c4651d2535f63168d7c9adb18a46b651ad8ace46b26b3c62b1acd3b6e180942684770cbc11d496f820625ba004c05b001111660d78eda88af11643768456a89f0f4401e8070a553012c954544d84ba02e2a25c0db26e951263fc85b8a88f03849ba544386121bcaa20c27505254ac6958929326e93e6625880dd09ae3e649584997932e199a7d0c85f21463e8408190f4a87f089c112825d03ed1176044808f08b9432682c90c8a87b03dc162543b8c8619b2a1cc24f0cd150de2d183710b85000605e8000a86b12c426d54338d7a17a2a18cc75044950be213801ea83f3b1400f53df8b4a50aa7c1cf8327bd4b368b28fcb035e468a6fac26f1be90ae615c869c8407077410151ad8afe376a8a3d157207a07fc8d9513b8daa4b3420b51378f0a20c4367502f86e212f42754ee58d763b92807c08b011a))) (q (ReplayFast.packedGroup 6 0x4b43a5874700f21c6c2088005013142ee85d91af03fe453285dc20103fa44f284cc2410d9a056c7248263292642cc0298f6a9fd309c4a404fdb82b637da77fc3410759071e77f81c721313bfe7ed8eff1fd142be21d84aa9fcb058c3668224844309141104eff838e3bfc0e88fe4a13f059c0d14839a60e20e41ca47fd88ca0ee43fe50999dfe073c7f4496184f22584734508f88d208f498b42b984f6034c15c506788c61242832c24526c1002600483948ef30ee4459457b89e251ac2bd87790f5d414e2b684eaa087121c07c4fdd829a08d27eac1a1005a03f2760c4630676104a0e3cfe91faa3f740e38ec09fab3fa49b18fd503860ccc7ed48178cb6205a807c0d1241d08d60428235262d37de10d8df69eb301347ac5001803249227f9c06101713f961998fdc9fc7013492b4f6d818a197424b4f59876e4922795c43b293d3c7e2ac927c9e130134771c3eb24913b069b18fd4862b0c5428d4eb19d623ecc1e292009d630ee41df8fc49ca729cc5818d0918f63e6469b4e05839e07048b24d838a0a13f434e4a91952207fc0fd8ff295233fb40fe90d4950f226c52d49e7a7ce36324e3c9c713ce2a4406f8a8693cf036c06e8b1a938f279c4e380e113c12b8670290ae95532aa485d84311fc92aa6219842d1fc51c76216871c937b121c4de49d78d421a940ad818e937b509c2f0803101f1268e00d80a29323014c1c54973885a52124b1c0c307b6125c4a9d3fb00e125369c084929297393472482249287006c96e4941894e0e0a497cdf90012249e007839491cf23948ab9189035e3e92472c8e5037a06c47af48e5a25207247b748e191c244bc0e88f5891c307140e38f7a919f275c57080df1551231670b8f1127c9226e947875915612246999818a911306c40de8f6890d73ac44358f33036a421243cc0d5026521ae46281b71e390c4e760886b062621e2437c4d3077628b2435cec1038607240d88f6c90cf0f141dc8fb490c736b41c1485d803600c41c445f7928217dc4a648578816025482144b9897245b2429c6ad1dc5213e37a89bc908b12bc29084d6883f18a420f460f8962037426b45fd811e0224046808b012a408c800840b024e24ba2fbc4a512a511761bb8dd91201107e2b8837d08b906464b9885d0322107c2fb886710de0b7442286290c1e250c2fe85311346168480f94f302de0d541be933b12c5183e25189528bef25cc47386030c1e17dc47088cf231e239220fc19110ba25cc20f861111cd210e1bb90ea883f217420f8973011e0234045884510a6226c72982dd13aa210c427886310ae21ac093906690a721740c88973112222f4493860f10a6036c444492790de036c45148bd8ada151c6c1489b802e21740c889730d820234045925711363d1c19783331e1222f484481cf1e3d226e00b9257083e3c8c44d832b039e424a44dc08f213e0234845808b20ca0bec84c82eb124e246c205892e908b064443388451321219e37a897285df005c014818e83233cac42e80170052022c465819110ce0bbc17d93010652226a45cc54710c1226e05780170052495c0d094bc85df232c7958017005221740c888671116107c177486790ba232c795888b12e60224199860b11c2219c44d894b11720b7406d80951fb93cae42e80b10056005c01486a10c46232c795832b0662503c0c4923f203e265a795c623016202bc00b80290cd2193c45bc189260921761829475126225cc15488cb11a221143088990908b182c4b9441f811e022c2b385630d36403c20f830528ea045c149441f8116023c2b385630d0a009c8d680fb0dba02c4057841f24ee232c183862b0c963c24465869b0d1a0cac19982c32981107e47b88910116023c2b385630d36403c34686850ac2163c2c68027235a03ec00b86dd005600a4154923b10ba222c31181910716107c1959386883f023c0448017011a495c2028f2b083e072445b884490bb022c04785670ac61a6c80788f7112215842c691ad002e25cc360925710ba22f645e897290bb009c07d808d211e414c42e8f1ea47748eca32832f058522f630888bc90bb042c42e54c18d2e1a344b986c1015e00a40d085e51a8d254e047808906ea115a409c625102523160de81cf20fd107e00b9249011e022422b8953118a107c79554bf83fe07f4836500f85fe403a96ec1a10bc9449e34786990bc51cb61e5872c92e725cc4e24f09811202341118089002e0234014862b031e08724b9cefd12e6045c47d886892e702bc77e808d01160bec4b9868f1e110c4e0de81cf0392449a091d3f90626080a090c12102464b724c0c92703ba26027bfc277201d0bf6046808b04ee0bf27b5d49103113d7618292ac9e130ca47c04f059efe3d7478281fb1e113d760fe81ff1eb93cae0478089011a3c7c7958f211dfe5304793495381123814462c08f0112115c0468f6a915b159c2b142ef927226344a988c505de22b27b5d077211a3f94a5f90ae90f321e47ac4d9d815e02c432749ab9ed6185c7be42fb811a022c17f82fa9263023404583011b3922f645e89ab03ba24c27bfcf071eb608047bf48bf8c5222fa815d02b051153ce31485c2a9e3189c40c54ef860a2652889c57106fa444c6b64c03805e131c0998c028f1f18ac1c0878e8f871f0c2cb539f9b324e7c77354ed85b22962685cd0b17a50d1e1e283d1068d) (q (ReplayFast.packedGroup 6 0x154c36f832b1d1a1b9404486e1298a088c37c89811cdd4aa603092a8a43309ec90c5419860e50fa4b7c06912dd4c562639314a6ef0a049bb4e3584aa38d2854c6df2151398e36e8e62a7970c1ca0c4a2f945e4f2a968c2d125a143461bb90d09cd309e4734548586820d2c27552a785fe4a9a8fdc147295547e60fe94b0a15f01441a18443070d3f1e23b90ae86470c8c3794fbb8d1a3f1a31ec1510c79367e24f86230c820e946cf4eb19f763ac41e483c107763ec27ddcfbb23f20f541e68fb8a3f347e41ed8fac9f773eec8fd4ff38d161a643488ff2a903068c72485a50b892386313826111c25062a21c6b525363a5c80f824f2235509e1508206901f10144078402a7a3168474b85e3049e4f42a03c19d02d94fd6132881ca7cb152427353d18912192a584c62d16114e362cd8c3ca413129c2b78a0b8c4a282c44e845a9bbf1a8c6ef519d8c0206648ce4fbb9f7648228d7c307235d4e2607084dca70f038409f53819a86049c588534b9aba358c3198d60a1a70b1c9cc4ff18952153a64dccfb0a5e299a517ca2f0a4a4f42517ca2f0a5214bc64d4a2f945a14845174a91a1a62a447f853498bf64d2a998c26905152c7e0bb8b1f1cbd37ae2fa8dea98ff17d463f828c849b0b0c162824d213d05061738141129d4c862a4924c82cf059c9f6475d8eba075298dc26d10394b7623284928f2b010c1af879501314a3e0bc87f90efa29de53b85b2a477037c5b1522582261792470c18b031e189c9da41ad91c206b2330c6610de5483e34c827b04f224a47a651ab86ea531a76ec5f11db93e360338f8ca1fb3ec42178faea1d3246487e50d381222a44869820121d12e8605f803717424c82500ca250759233e46791ab01ba038450051ab94a6036c5e651a981c248ba3f8c5170a691cbe23b842082af032c397413982ae04e43f8514986ba4d228a1c4790a311fb613787ed271144d61838627299944c66418183225d42ee184818327d13fce51283b09fbf05dc3058fde91cf182c65b48e191ce06ec47041ad91ce23840dc81ad1ecd3df633f8689200d16d60bb85b50519386e0168019031937de64185c69b1b0d442134c7787c61b3a4c6c6252451222644491a522ce06bc7e7488991123df40e4913093174c044ea8317019e3934164496b8c4e098433747098d66182c290884505aa1c223dbc30927d117762e385cb0d321bbc14a45b186ba16c2262c5a126350f8e26286750ce2177469b83e317ca182c0bb82db12d516d646b85b487c71ab461f94730d56347c3548d3d0bba34dc535816f1316182c9e785e70d2e0e3c1d38d41195e21f4298806f226a1ffc3db83e29317262c3558d1f0d5a30fc3548d3d131a29ac16f8d370c1605bc0ca819f1a8221f4400876103aa01a40378caf0a82489498946c38b4e4e322eec6a91a7a1ab461f86ab1a3e1a9c2ee86c317c931962e286ef12591b0e2d0898d1316178c1d38caf0c2a04a49829363073a36322eec5dd0d5a30fc3548d3d0b421a844c686ab1a3e262c35382db14d6178c1d583a7195e185403786f51a864c1485993631bee3e922eec6a91a7a168435593cf1a3d13162ee8be50c6204a43548d3d0c8619046a0914305b64c14859805302de1684350898d0d5a30fc3558d1f131619d43538671098a1b0c6578615050a1e043d98df71d2e51f49f38ff3006605f45bd861d03ba31dc36f8c651c3626a46c1850902d53fce9fa8e99a4920e726fbc2ad033a4bfca6491a88d8715042548ff3262513162ee8be502521aa469e8d4122860b6c98290b300a61684350898d0d5a30fc3558d1f13161a9c85d86c30c2a32bc1d3854106d63a5c74c940327ce06742628df6a17717745f281290d5234f46a0914305b64c1485980530b421a844c686ad187e1aac68f898b0d4e3a7c85d819d229246a69fa8df6a29309dc13d82bb18ee44fc09991d523660bac88f50bb931a1aa469e86ad187e1aac68f898b0d4e3a5ca3e93e72175450e5f28d3705b619d4305913982ee25fa89ac35506b6340429d84e8a1771aac68f86a91a7a0e9c65786ad187e1a9c1628a6b0a0e0b7429891f08d8b0e9c74b45dd8bba1b143088d428d8b177436286c3131a1aa469e86ad187e1aac68f898b0c82182c30a8d37195e188c8598d8d0a82064ca6483271d3117763568c3f05c217726c6c26f0b424cc498245dd8d56347c2ee88831a01177635386ab1a3e1ab461f86a91a7a1bd46a186430c8209bc535852f05be17744c6898b1066514c16285e1217614642a08cae8bbb09bc3528d8d058217748f88e9f09fe501a85dc3b714d601ec82ec06f1f492f463ab94de9793150428c4add95ba037406f8aac95bb2b9406d8bd0866f0cdc56e80db179140c604784810171409e81381fd03fe450c2199148a04f409c10091a9086646aa813d135086644e20fdd0bb2062404c0fd90269e8b1bbc19a410f89464942082c10520ba43cc0878f44820b041479681092141041608281031f3d3e867d0810d241e415c0888f3ea41f042c0838f229ddb1a8477651af84c20cd27ddceb107a23eea7edc0651fb545b636e856b229b1a94a21513d86e652ea897c62b0b9143ae39880e490bf07748dd474b84ce4b3a3a3ce951fd104560c0829482271a6434582c0821b217c086811502251c6e23381510f3901e62218ebe800b119c05f842f0aa6) (ReplayFast.packedGroup 6 0x1d6e4a280570596477c032806300c21d6c4dc887512264aac75182bf0a9223ac4b480df0b2a16441928105103241d479247bf85a621c23adc05705a621d23a5c4af0c09081e12a8067812a081a02bc057128a019c4dc874b0a8e4bb23a5c067138222ac3a5932710ea25f44b4884501ba1f6c3a08753023204fc075811f12264c04a4889371d6623aa3a5c06727ba15049dd40678e9623243a586db10a21d6c3df8057127e1d2c0338ea311ea03ac02b806320ae037444340678f7e015c49f806700c601844668fa101be1634852474b8eb6015c17282e71c06211c49f87bf11ea23343a58850908f380c3ad82e705ca15349cb887511fa211c46c88e3118e066443248fd9d96255443288fc908f0b947018875272e153403080df108e240c2918f2f066606d494c484780ca3b54841475ba7ba1b6c9ee856d21a2152c95593cd0eb60b9c42389a11212263c471860729b62672423c2e727ba15b4868854b25564fbc76789130332211c43289711da22362432c06500c603ac76a90e4908f211c7688864a7df12b47f953cd8a964bb2768c5f51da14eee97689b8a1df1a6c4304d978ad2365a84ad0ef21294eae79d81ab1e71436e0d790daa7473c14808810b15214d666ac85490d1a2182210c55108414ce634d84eaa64f21d4294897ca5db019c03093baa53301940308f9322ee06f48e640a9815201c2943c4f71f39429682b909d09ee42926c8c06700ca018c7dd8d90a3ff1a6c14951ef8c4e4532890c56d224145c62b685969be307047bc4d4989761d1259dcb3b019e2b7c6f84921924235243068cba924318042fa8cb490cf219c7e489212415449e8b881b91f153d4634c868f0d2a1a6c2f49339224d219e7a888671f7d4456314837d0ae244528e8c37529e546f694e868b0b8d34fe345868d0a9634fa422c0dd108946e68db81a48fe71fcc15551b78b4a056c2e247d9885e1f62763c409263e15bc0a944cb8ace15b42654cc38eea080a659ccc30c163b1c30a8cb2998746dca5c8cc2a36f181c7634e65812a071a497d38901c23992005c43300860ee419c87fd29ca0d82004c92f00160022760c6171d8146c6675860719b945063559298a23b151c881c56d09d943ce90f84eaa1d3093c0d0436389a6011c1b150998dea33b27fbc6dd0d3a13242638032923324648748ff70866440a848c45117fd3e46298852514c5196e7c88f950cb63f227c8c6530caa3e42846d3ef1f99409e29093cc90f302348a042f385e621e27f2d3ab0d9d2026351880898730bfc17b4c23a40e46dc30b91fe9657016c02e90e6902f05d49ac420f919e071c0979027041e3382331c89b25dd08ae56e89db01c22812107d0892122196c84641e583ca083c50d85211425083e291852f187107965088c230a5230aa09cc469102d04bea5f81c6824b46e482381fd23950356182829304ea4ab49cc8edb214243cc02d80c901aa2cac8de8305255a0a5c149812502be09d40fc820f10f246c488e80850456051c9798f9f020a00e40608fe502720bac8c180651fa606842e6824f23de04bc3868735274601c4077847308de0edc27791dd0e52479a097d32725da079409786170aa2479c93e947123ba476423986629fcb47445a681b523052cae06a92c30ea9035606a8755860a0a5a06ad0a1207200fc87980c91db60a0406a81f906120a4c13a8133223a04ec3aa91bd017a51f23aacedb01aa0c2414982750266447495681f921e608541048fe5250e46c48c1832b0272474206ad0a1207200fc87980c9050203548de909923064a1c19591d116561cd445780e30276527c88e40d59db6095406a815d0eaa0c1419a549f967235ba06ad03921423b6c14091b1293e04ec88e813301aa35baa4fc1fd017a428401f90f3019251f604b87190e62038c943d363020926c64d881d8963315bc253845a8b630d7458c85b0913b1a3c34c85e488b7116c44e84548f6b147c94387b507c151b6241800ca88f28042f65387a53a14749c38f80a26f44dc9ba5329802e52ca61ec59f18794bc6574852b15a132760d18e4d04820872543c89b150e2ba406d8bd4974f049c64e9446949f359c99449e7815e4f9c4f349fd8106154c236935e800304ec00049e78d7e4bc44f34337866e293c07089fc93ef11bc9a049cb974e272c4fb4ba781b603745d3538785963ab675692a4993b1e0c3a89386940f281c64e80dd01b62f4a89cc269227151ae34c827b2651319e10e8e4d0625272e6338ac101be272a633c0e101b6287a5d4cc67158603845d44513960a15fc2cb84a30a25515e2bf816a8a2713046ed8b3b0a2550fe1f9923920393996732828aa7cb04cc8d653cb8d321a3c34a869b1c7e488c89f85e4a62b04cc2b152998d5a30ea601c6b318a909fe13f9298931709ec4c548678786219a25cc6a30971107620e8c02a5f3159c97c516d8d2e4c52000c149000138d60da8e349feb11ac7fa4ec1885a3b027f9c56d27c91a0e3418ff29efb15bc7be477988ca1de289dc62d22d9082e10592b48d871aec3614115861204521b6c57106d93e0e975913a9def02eca50425b84c2096a76fc6bb28f93a36083946c9b1713c4a35453d8a7a362a737c6c11f05387631393ca98fb15a463e49818d121a4432285e9090e1b7493e94b5003d1be636e825128ae477c1c981911dbe022c70e858f1dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e201dd065007605b425288e682db419401d8625032226b43338641017100ee01d90650952239a04fc191214a516a01dd49120ca25ac01d8277062e4c044ea875729be526404f857f17a1027e04f8b0506d100ee832803b21de239a01dc8e703ce41940b688e100763ab41fd48e183221f0c44dc641214905b6364816d0a3a079ca4888e083cf079c582857f1c124a249f241e7a0ca079ca48896b031605b436081910a9e226c1f883a5119a19b44de8312913741940f386c102da153c01d896b29220ffc97989851136071c305848b96062e0404a8cde807741940b686bd070643bc01d81e709162574756c3a50b09122e0f3848b0f86190c26341e78322159c2cb858101722334a1d403ba0ca05b41c190ef007625aca48851d07d2079c1b486c911c3182c46989851a6e31ec7568bea898f064405c41e78b1a159c4b586bd03ce49bc4ea41e78266157ca3d81e7098d12e618388e086d309dc18b8bd083cf19042f1416d91ce447483284a903224484a48906512d6062c2a3816d065620cc336416d86e63684a53819106d20de447c801f03ce483c0b641e7874e12e40f3901c97a34c044ea92c717a1448689084a920c939de35e8e769b1b0c6c6c64e7785820b0c0cf8e7682db1af40c8836906f223e48ef819d0eb605b4164807529324c0290cc2df05b627fa907c6971171479e35186dd09761a728f0cfc11f05477e35188ab12c9475e1bc84ec9b1b127c05c448b8c820e942458d8d0bc5122e32083a5091526163058d0883cf0e9c0c880f70a06079c4c2431d863a02e28b6c60b170145361838224a2631b9c33744c7898e132421181330ac143f6a4c8fbca1e712a44ae50ef89520e9c2a0895ca1db087c786822291cf185447350d18c4a4a7a85dc5070589429632180b8a0ff14c46554c9b993614842948a5aa0eb19041d285e6940311e450050658c16409282bc56722da4c5281bc5290a422942819c6970bc940c635e8243048a4892812c6f51aa5403ea4c82c89fef0674a194fbba432503279fc6ed09c90b76261897c85af0b5c16e427d921209f2792ccc7113f3b5444f4ef18c4a3bc278ac53b1b0d227e60a8f0f1e2a227c792888319553c962948a3a913f220c44f8cb719563c946d08cae9e4b3cfc62e489f98ba32dc356853b19563cfc657913516a23c943fc889f19813cfe35684b71e4a4c6c2ce8cc09e2b329465b8f151e6f14bc51d4f1595a232943568f250efa1f4ca448bb90d4a0c1451d860f01ba32bc26e86dd06ba3c52792c8270c161b3a78ac98d19313c4e3128f3690ff15bc43f4f0f9c22331a2aac26d03ba1552786c04f031d3c1e71f81f49e074b1c1644cb18862312a4fcc6271bbd0b5e16b82d113f11e462ff8cb08aab102c25b81270f22155216ecb9505ba283276ac2d505be2832768c7f70f4e4d4a767c30909d6019425f84bd030205ec0194bb182e605d45d84ea984d24d3a084c919064a04247548ecb9d9610bc21690329d97475c2199036864b0c9478a842d08663c4a754d03923ce10c48ec4ea585b20b4c5ca4ea3a1da435c0e08f3e9c2f3f2c08491069bff14a46474dfb8d2e1a6ca234df7833242124c1c8871305364605084569a0b04d4661ce1b1fd1005600a90f290f3005443c41df802a077a641c0151fed309e00a92a693cf00544f34a4f802a293a5c3c01528d50e4e00a83929383005485d49b9802a37da4d0c015241d1ede00a87b6933b0054898498f802a40c24c2c0151bfd25f600a938a8fdb00543f64971802a41924b4c015252d259600a940292ab00546414945802a498a49fc0151a0924de00a94c484fb005413e4933802a5132494c01524bd244e00a9360921f00548124909802a4f6a481c01527e123f600a93e891f300549f348bf802a22fa47ac015125123c600a941491d700546fd48e3802a478246cc015184d20ce00a8832919b005494848c7802a4982458c015246102e600a80b88067005401948ab802a487a453c015244120164058804910f038406e89f890ff18b48a642b3856603fa43ac59d263510d621a93b88cb318b432c487191ae396a432c2dd05a22832428c4a712d5212e2b784a70c4a05ac20c80a108b60074933484790fa330c400484588162e1a41fcca3272a32d240cc62924a11efe31292508eb706749d345b1a01e03ea192d0fd1e1d0c360c1862b27e5066e31481978ade35ca082c625101102ce133828880cb4ce414a406384da065c18682a680c343bc14a40578a5e03742d84025a0fe3c840d7906c80470374828401580c2019402b8e17002a015c16586db00c60094011406380460b5402b402380ae0b2c03280631226008619582be802b015c3ad8021002a0b54059401585320b2c7528305020a0b2c0328061002a008c70b8ea9035904168ef92531f02066c3458f4c81670084012c7bf00ad008640c875b128a015c16591df01660184010801500460094487884b0d3e3a94182806f131a23e476d831f11e246bc43f8133014622c40f780951e1a3c0c1758f06804b009477e8870804b018c02b82cb00ca0afc192949100c6015c1658065057e0c5c3ad894523be009477e86230eca24cc4538ddf0ace25944c2852d1f3100963ad894500ae0b2c03180651f76477c0308025002a04342c685950b22364408294e1131a0e1c79284eb107d206602b82df10e9) (q (ReplayFast.packedGroup 6 0x29ca681cd0d0a5e29e264cc031003a063414a45199c121462473c5e71c12239a261c02f09864f0a5e8c69b04ea4f0a473c55d0d1a40ca44dc2d505be287231ec4750c791d561398294840f079c0c884a9040e1b2644d866c840f079c01d8191040e1b3483a88cc840f081c199875485af19dc2db427d85fe09f2103c1e711ce51648c790b3260a0d541bd816f0312056c362803b040e2ccc16a8b2516d22a7413382d6840f188c0f386c905aa1b1c1038ab1178a2f545ef8193012a4a1412a94270fad081e49e87810f060a843de820715d24a1457a4207a352333c10381928d9300ec36486c7185a2af48d48ba48d8b1aec36248e7a2da062c0f3803b0d821b24363860b17d605cc17491550a8e234c837489f823e44aa16bc6c7054b038470a41e797a20b5c15281e70076185436094d1113e384431383090dbe377a16bc03b03ce185415288e70c561684a6786a30d8215b416b927705d2010437e4b51a41a0eb4320c0b703410eae1c0837100650a9630a8e1103ce239c1d5803b05490eae01d861511ce079c64c90b3260a05bc60a86230d4615b47368883075619044b6838105aa0624602815b20ae31745688b5119822ee465781dd024e4992404c62d101133ce9c08c88993316842ff472d8e5a40847d683cf1f7125f69fb8f9f07964772152c56d0c464c14859817f1ae60a943448883117d2566205883783ba0254811455586ae46a20f3c1e70c2a38421d5c6690d9a20da0f3c1e711ce1b0401d94d105d233ca0f3c8e7260a42cc0c886230b421a8401d81e71cda25f44ac817f054a20dc32088cd0b2636da0f3c03b11ce188c98283ab02fe0a9430a90b303ce22fc3448d73182a065c2b38cab16a233045688c5d195e155464c48378cce34642f343ab91ce16843119305258220dc85980530312056c35083ab117e1a24a378ef08757239c98290b300a606240ad85a1075645a24acc6230d4239b417f8c0526664b043f08959106d2c662b393149353164c6b942a58d9a340c0d041e791ce4c1485980530322188c2d086a100761aec0f38d67060e0984a2d896b0c86513c88d82231dbe31d4152894483cf239c98290b30c4600ec0f3897d8dbe1aec02985a10d4206444be817f2212086c4a2497d85fe1b7c3508191180a4e94999897d24f213043a2492f84d224ba0f3c8e70b421aec0f393052166014c0c886a1007645a40bf910919062c644d4838529922d3476f4b198c460dbca4a8b18a2d3188c60292c1106e2c649f29494a24314c42958a50875719041d585e6a2131a940c88f510752240a759c17f030e22ac4804d9f8ada00526a5c36f29e534ae7268eb2917f168474b83412419184631488be898f0dc426345ff86fa53ca2d8c6c125dd027e47a85c6807700ec04f88bd2241136678b849d99021274325409fa922027c30885ff1ab6027c01d86c11b3e45a437086ef0c5648dc30a8611013e1b0466292ef0076027c69584d902de34c454180df2212442a26cc09f007634ac6a585a10d42064498884c506aa0dac54188f912ca037c2d884ad033a136447a87db01ae1e146e29375191145a604f861117ee00ec80f85a102de027c6cf86150c221b046628d2b25de170c1aa8d4b26762a0a695c6bd074e34ac78b8e97093a45a2890c611013e185466250d18a822c1497c84228b63168435e86a11d2e17941d285b09a9714842978d4aa14b17fc6ad4f3f8b8e172c34b8f3e949f18ac5274eb38346090410f4b858d522e12756c24104c5367e30882df05b628126a5c61114c516c635e94b50b62537a695c5a10d7a06441d38e97033a320447a93d1251132069a185c686430c8437944c78b420e048ef449f833e192a0b6cf83003d027e04f816d08bb12a44b542c38a824c4a0b6d491093e00ec311809f095205b426389ad08ba317c4ea82c31901127e01d809f0c4605b422e85c51a96127c345898b19031b242ff8d0d19022fbc6958eb314f10d16254801906f64d0c6a5416d8c46367c0b6409f80760d1404f86230cce19bc2b686a1203a131c2418fc1134d131e31189ad098d0d1601d8bd1094206442d08ead0171027e1a2885117a200ec85985a1106e0d0478b8641013d0d1601d90a517a21a840c890b3260a014c868802f06de0d141a192c11c861fb49b190eea1a342cc98280530b421af431186a10322483441b88f9033a43447788b19190619049619450a1df478400f50a580762f442d08ead0d7e079c2634d8d832223d44aa85c289ff121c4ae449f8c4643bc85242c3893e0e8c4ae86bf0c4625ac3338c0525824d8c24182c3206e13fc6c650ef893e06441d188c7251118260d193ed0c113636350819124d64aa447a83fe9a97188c0c885cb27be23d2161c1911342188c6a582c31b1a0c9c6db50a58c4606442e585c506f625544cb80f7287d40de7e08db69d5b1af4321819f0bc920de3118f4d106e17126a5c1911a963d3402988f91d5a0b226a5c6230d32352a80ec04100fa172a6ecc37d1bb245e2756c623236e4fb4a2d81889a97169416493ed1c9219a245fc1910b960dbc45f4cf383220e4ea2d896b072646ba161c2c5058646dca05449b893602e25e8c61527fd144681b851119e526f62b386f2930b00c400e818c807700ec470c60b0bfe352a3c8c60b0c2a1e42252cf450cd1079e32083ab0bc505b60c888cd1a06) (ReplayFast.packedGroup 6 0x3f3a00ac6d7252e15b400a851d02da04942764611a0b2432a092c51d05c245b4182856d1e0221a4a27812529de24b465986110c262704587492d86660c4c0b1821d03f627c42938b7290d3165c3e784851dfd05b60b6851d0ada0c14950897d0dfa35cc43484e90d3612f425f82911162208465990591f4921a618292a11a3221a465990051f4905b6439852712f5005636b9297125a00540b6856d0b2a13b208bc2e11262045a0b6d44f024a05b41b8838111f9319e7e58e05239905b61708d19060a15b47808cb3073a35cc224862f103605b441ec8e1052905b664e8c670c924d2c44441259e560c142b68f01024a0df42e081830bbe05b46b9412580a60c142b68f0119660e746b9844910364ca4455859509cd005618286d7252e15b44968f0105c2049400a886700ca196e27594850d1a1a5c1d883ad241a02dc88d4015832232cc2ee817f030e0052092c3050ada3c0417081250d261a24348869525b60e7438b884d19660f0c14a83710e0a22c41d883ad241a036405b8fd4824b0c142b68f0105c21a946b98125277a0d041d691c7016e408419982950b8232cc6b18eab0cb63f3a092c56d1ae604941b883810b8223f2092c3050ada3c043e784df05c21a9409282950d1e238499f844186660c4a092ccb3060a15b47808d7305c21a941478053024a21fc108817b2936243c07e87cf0b1a3a1c0998ef918fa3aac68e412580a618bc70d8eb70202114c22080fd0f9e1634743813318fa1f3c199858d1df2347441e9105024a482c27b8b729a3b3f0c8468f570aa6347241ec3c510793c06020807d00c9314638b870107721c12587ca81161e34bc5c68c5119d601bc04a80eb1e014aa65408b8d1f3f01bc782492d8ada25f449688211a3212f42ca84e4925b0c14950892d0b2a4322496c30525421bf42b68d7310d232cc2ca91f090d30c142e083710702253c496872b12062384434497d860a4a8437e897d25523e6e7cf931507ba0f3c7cd53159f4a0f448ed52a98d4a4ef41a083ad238e02dc14992ad204123f6170830511fa3fa408b52a180820a5a94bc5492945428e18286cd29a61d8a4bec97d1f4a47b41e291e294cb1a6414946d7860a299428e8a2f05ce4a5c36b4a65a53e3c3c94f854f14ca0b8454280ff1a663154075807b25412996851929f0a9e4aa23a5ca650e9629c2954c61323e1428e94f854f15022c3c6978d1301ba255c3ed874121460b8495450a39a262a0458780dd21454aa662880eb25511816257860514e54c4e0ba8846a3d702dc18f4ef39de647aa976d1e52316174c8fa525986b64cf492c51d9a53e490a7cfd1ed1f3e0f5c8ec52a980de046a953c48f0f6b0d5c3da529f85ce0c1494ccf81252f1a3c149529185ce23ea944c4a302d61894463526f93e614a45ba461b8ff2202c72a932d0c351066253841902d5498e070828ca4c319dc26d525f8d9e209c2ce93f526a9494e8d68b050afe1462408c81108ad429688e90a502f601826e9c4bb1ba63a6a4e7c9cf0a422742928c18306ee2652267c4cf1ca948c651f8525145527364e88525139948960bb8c4ca4430a1433a86cea43f0dc448151f9969a058c8664ded881637b43eb4add81b60a32115c22b15ba295a818c68f17a13f7e1df8fa49307221c4c18aa0933b03fc8834995861226544ce912f0d3204524e0c8d10c5650dc2e583811381248612090308f231e444904c038d56300a343c6872795228605d91f8868f0edc1a3475b8b521d6a167c2cf11411efe25387be9a97168c6a5436d897a0db2664c6e50dc2089c01a82248243020c09049458dbe2512631c2db1fbd1fb635287ec827308c409c4577829615da60bc24129012e862178ba082af04440ab457b88e215ea002c14b00090d1e1ee8346933b23444ce4a2181fa09d46b74a1f943e14842978a20943f287c2948c62947b0d6c1ac8c17147a03ac66450e98d761a648748902a41f1a9408a9344a3c3429448051dd8a5614c452d51798206441a874c3a90bd93f860b78fe10b7142961bc9075915622e27a8c8e10525079e37a81e6990316849978c809b0315b49bf4ae58a823602453c6c521d24c2228ccb3d0a31084e10980a4869700c41a588a683cf079c0c88ae520ea3d44759c3771d6617727a8cf5116223d44852907522f22b947a881e70d82463c88494d1014a4bbc6768b8f01ba39928bccf51150545b607e84bf10c145a62a38da0a2ab30a42978a18a213061c26250f38742240a572cf5115ca491a82bc35526f92b9637a8f5115ca079c45e905695e334c425b8d4295cb1bd401d82db0d820ba40f38f5118a643cc57289db045614bca4390a30a822bc2879c03b03ce3d4436082e905b6314c9df90f314ae2b7445087830d8e1cfc851854119ee03ac08d81bd26cd43ce01d81e71ea21b0417482db18a608ac36390a30a8243ca6c0c4c10afe3602813d02719ee14bc53150f39a2a34c4a438a829bb318a46ec5023a6121b141279022a0eb3d4482bc60b1aa540de13382a4a0671aac3568c309c3f0e9c6b385a10d8a43a470f502388fa192a810c69b0d1e000c44e430d86120c327a8c1e708ba081a470c6871ea10d1634c827304ea23d47a6420783ce081c25488e10c460e344cb8487068a12a46db8623071a265c24384830d4243cc92b90371f7316444d348e1840e23827d6cd090a5e))) (q (ReplayFast.packedGroup 6 0x43441e8353022e132c02988ab09c60b9c5198cb3073a289c147818d0c5a483c353851d05960054528c6cf104e1fe47f09024907b0d4c41e82e1147920f61a982e1060a20f400e82950d1e1a645a888e0907b0c141a9811729de132c1708033068220f2320c6990d1e23849068641180128f60d28440946728cc0f380149467132c086835306e20e0408b88fd0b8222ac1ce8a2b90c2289e08684e31ae528867f48f248cb744141e891008c2f3d241518f7a8997132c032c10d060a15b403244cb86a6045c0868d9f0032007430b84e9099613b230bc35305ce0434170856d0cb6185a50bc56d0cb61654396401586a60b2c00a4353860a4a841a942bfa9320afa506c68f0d3628340d64353942e0d4c0d64a1786a6253c34d86950d1e51cc506c3050d4a428c8ad83348e971d2c7b747ed9daa1fb451c48b18e5a471c33641b99f3604260dc81088f8f1d941b8839d032222c21a9c353021a0c145068053292226743e38353141a014c1828af6941b04342b683051419267649882a88fdb3b541698c128213042416a82d314f91f1e1b8890286a70c1414b810d06a6060c35293210f220e7449b82151e8a2ddc4624353821a2674047872906a644d41308627235e49a43e389690cd50d4e0c0830502f6023c481802f0d4a0d0c45584e90a9229940c18cb3073a24dc3f682151e8a1814a16825106a5240e4818292933b06040bd8183021a0c144ce8a170dc218b4994949b070e22ac3f683411ea1285e08683050d4a4b5c49b499d821a0c144ce86ed141b47fc27549a98c0a23124cec99d02f6043418286a50ada24dc19a8e6d0d26092427492f50b2a11524cec183021a1a94130821511f632cc1ce89378ada49da473cf7307763dc22e7c5cf0ba2174c8f245cfa2fe173c8c5489d913a3ddc1ea9192913b0f6c1e68f7090cf522c189474ba2fe0f148c146178b2a185a30cc2b321f90a6e51b86f51471043603d829b1fd204320a0c623247e36da086c10d053651cc182875502821d2c4338313021a0a6ca3983050eaa05043a588670666186431193f290cf07d4517854f0ec606949828f251de2029c808881d0c1a081c5bf474b84b644fca2d461985360504a39810d060a1d540fa8a2f0a9e18647924665a40a48041ee8fb28c334b34306820718f235345bf8a7103ba01bc7c445a78b4e3b847b281b52295169e8bb8df122590d2e7b29161078a457214dc041021a0c14510861929460a6c170828f06660d2c3368db71932471c3e78f251d0e12960ae916e86971864a518a2f0e42043418286a5094a288430c94a3145e1a94182810d0e420a6c2d3828f0cca432417082cb1c363c948fc87e11d0e48fc6828647126e18942c788e70f22430c7e5834b142d19964108479076642cc64c45a780a60e24252c623247d0a6e51086192946043418284a505361bb4311829304e209cc137818d1e4a00744ce87ce853712942d38a210c32528c517810d060a26b4337866718be0cac8668665030e392c15f829b10ce1f3c6098a0d040e1d2a433d1c71c560d048594665852609cc137818d1e4a00748e387ce894b1864a518a2f0e42043418286a51352188c312865f0cca0a4c1c184a50d361a3c138826f22b63c9444e886693531864a518a2f0e4226a2510c10d060a1a944b5862707260b9c2a78a2f0e4248fa50bca2f147228cc5168a2b181e10d24ced2b7075921a643481b5212921a6841810321c9219e0e690c88727232c1c9485f8e523f0214fcf79232a0f448d041ffa252405c0ff916a853b066464941bb83763de214dc29d0536474c87a429b853e0a6c87c429d853a463240ecfcb22ca4b340e087632399043608691d88e97169c70b91f08daf29f437a8a7a8c330c142a782e72531042650b810918350e269c183888c0b1b345a68334821b01ec086434b82062672086c305021a1b0451781e70a9e3f2c1a59165052e070419991cc86970d2c08686c1145e079c2a78fcb0e42061c0c186050b7e1704a4880ff0336441c4318385014a484c86183412092040c4d492170f9e10bc5154605869604343608a2f03ce153c390819b1e1e48147e590c907a2485c23c84aa86970434360854f145e1c84708834b0706065c2b7844910d10d2e08686c1145e153c0f383050c0a51cc07f9107228238447e5920521920f44394921724260734410834b005e0a5c14a8fe921860b2c13286871632040c36791bb104e186437a881d1a36295a302c10d0d82153c51787210c0a014c1c1838910fe4e0a302c10d0d82153c0f38a2f240a3f2c39094911c2203fc86483d1220e485c4108031003a0634861887f020628f47aa8a510c0a297a0e8d12f0c56074493b430d8dea2e3a0e8d091283106ee8ca83bf2335043618286d705960a5c0dd86d705960c142a78a2f0b4e07441868edb254250a40868a39150227c4513861310bd074602081bb03a21b5c16585a7145e153c6598e168b4f0c149568a2083a328bc0e88a3886a7169c2f392b906a5185e3968f0e83a32a043a58a5883771b5c18282cb253106e60dc81250376219a0dcc1d10372449c8d28617233d2a3e59b8b57151e2d4c7cc89e4961f00e401b81c693573d0c662486793563dd2396c72d10cd27067c28fb70c2e3eba4becf83066924b6029829682db05b41e883dd208105b682383d7207d04967e18f8b0c2e) (q (ReplayFast.packedGroup 6 0xef41ce40d98482000a062c5a3025502762c188cc80030b9c1708015020a036404e86df0d224b6c20786d5084a0ca400f83b5018a060c6ca94f3285236d43698001082d03162038739073a1b8436f8f2519660ef43378f2b0e01027606c819b06520364082828f022e0b9c17080150d4a05fc659809d2236058c7e991f9049e02dc35d8f250d86220c43f8e1b02023f6c099804f235a525422b859509c6113c1be409d85ce05fc659832901b20414147811705c2005427786a5013a220c2b7887f0b1a165414d8e1b27322cac062816100a6013c396845302da115c5c984fd08fe02042038dc124fa02e42ed85510452094c0ed819702061b5ca5792ef1cba29c20cbd0c52182053c233935e82c30e2411d872d02c2360a062cfab1f2a3ccc7e48f490c2e3f3411780c5029a0324233891526810276173817f1966036408282e1002a403414d8207032e21fc70d809d00ca014c1c4409da7320ca427784490b1e10f45828135013a0f548cb81b52389081e1738cb306520b847d58f331f9621fc70d93991e92185c0838a190dea286a0bfcef101b102767e591cd23ee468c909921b220e448c060846d0139036600a8883065203640bf86e10d2236b400f417f820a03640bf8187002a220c147811705ce0b8418286a505ba3f4c0a0820706a616446b985c10b7a0acc6c1872c86a70acc108c7cf103e019626f806507be0f4c1ec8fb0840f165491f84ab0b8211e41598125a192416485a861081b30ca417380d90dc21b741ce801f280a32ca06cc105002a220c1c1828f022e0b9c17086a5024a081c659829b0e5a137c282859109fa35cc935862f144a141c0c082110066382474380d9160a4b6214dcf2523f20a6a103c329022e0b9c170896b130a0d4c79284a521990496082801511060e0c971832905ce0b8418286a50b2a48fc0928cb3075612ac9cc8b3d08f2386c7a382111e4a184427141258d4a0c1491f85930b2a041400a888307064b8c19482e705c212848f7865f24a63b1470d81351e8e3c94a148641024a0f4c10383df0c1a27046a64125870604948ee8a7114fa29649ca8c22824b01bc2968531024a343a320c4e3040e18345388b011a6a31e47cc8d0689c7473489191bb23ee430c000904888a7196c7a4429d853a302a227c52d0a62345a1bec6d718460f54092429b853638444358ca301ba2b3a16ec5a103a10ace32289ab1972473c7e781b52349074677282dd0065039e06480e7283504365548ae1215904161828105021a066c34a8294821b041417382e1002a13bc18286a511060a547f485dd0eaa1a6c34a868f0d3209d40e8942b03ea390c194939902660c548d68e09056614742c68595089e19040fd8a8f021a0df4037848f13dd0ace0828305002a0b8417382951fd2220c3aa86a50d2a1a640e8942b0bba390c0fa82b3089f079c663861325510ace0fa81fb103a0acc52a8cc6870f3c6c0d58f1c86fb2d1c5a18b3513c63e64546410585ce0b8400a84ef060a0e1c659839d09c6065c43f844f0eaa0a547f4869b0d1e09d479281f5065216349cc859502660c549f2927d0c8204141be845303f601bc4f786f513e119065e78f951eae3f0c7d58fc91e923f34062822f0c8104161e88104889f0b9c1c38cb3073a138c43f819705c2005418288831fd21d54792866508a6113c26f46659e4a07d40fd82b31039138e173838719660e74170801509de0c1435284e30a760e0c14a8fe90d361a3c13a8f25065216349cc859502660c545e793e524820c4c001837d045204341e88f951eae3f0c7a48fcd018a190602d89fc89c70b9c1c38cb305c200541828883052a3fa41c182751e4a4e641d584df80ca137c1ea83cd1f91137e7da83db24050eae2c7914309550e1e08b82e1070e165433686c910cd0e1e182811705c2005414a8275273237d42c1858f017219b4127831285672954159437d9f6a45640e091c486a71cb4364939285672d9c29689f0821b3f24082d1630382472a032c66500ca0f3c1e88fca80cb3f141eb9216802b0c1408680150ada3c0200ac353021a0c1400a806507560a3c08284e309be0e1c311837d0f8e1d94a668ebf25b6007c15980d8870f0d4c03283ab002a0e1c4b593850c330ccc7784387821a019408284e307560054182944f1a32129c9c2945b04c2189c8f794450445041603283ab00a6005408683050c32139c34984bd020a1d941c343ab80ca0d4c170830507560a541398a3d11c20d0432043ab821a0c140304065802a0d4c08b82e705c204341828065051e15b427584ed1d9e1a4c25e83ab0eca3c942ca833311611a9e199866c8c3315b408644cb9d7e007c97192ea87570c146a487e0802b00541a982e71e1d00560868353075600c417384cb02fe05840ad8cb3073a186440d8571002a139c346920d277a1f3c2248196802b04341d584cb02fe186440d857106a60b9c659839d05961a9428e84df24d600543538a508c330434881810d06a6132c1708a1689970d4c1d5801b006223f21d5c35305ce0b84265883d075628846598f250536384430c91f9182632a40758f4921ce06d419990f0944304341a98117099620f41d5805311560b9c1be81830b82029451592db081e105c212839d03ce04ec56743ab821a0d4c08b82e705c253bc1d58a20907b04341a984cb022e20f402988ab10c2) (ReplayFast.packedGroup 6 0x1134259c2611c3a10242ed444d8d82029c5e28b2517de02540cc82e9202d10f60ac82c3013e079c259844d0d5a1b3c413877d29121f4c5688ad906ae10f2226c1e70d5a1b3c413877d29121f4c31184a928564bf44b5838d06aa39f422692850bbe2c1457a44b38a3a12cc97884b5a60a188c25489ad071a193c25484fe89671484295851d04ce1ab498281e729121e043bd87b109f633043c385210a5e14ac13386ad197a06642cf8c3d0ed6176496882ab0c7212cc25a8395029a517a27dd3050c4612a4a15838d0b321c0c2588697132e121c24492f92596347a0acc2c3013e079c37a815918522e8c55c80e1277e455436788270efa1f4c27d4159858616c404f86f517ee1bd458881e70d5a52243c2883102b21b3a308c62b203d18160cc8173012a40222efc93d1529176e1748ea68b57509c3c0454f85aa2e5a161c2c306ee151c79f42c38ada0b0c183862b28263bb2161c2c3013e130a1d4c2df05b627d2161c6f5013e079c36080a700f6153c98293bf05d20b0c3c288310d9e220c1d442c3858616ac0b9893d051a2ae406d8a188b572ab45e08bb5140a0254302454f8a9e1b0404f90b705d206b22a7c09f03ce1b04174807b22ae47040e08fa489f7226414392bd1851130e3608a97278d10f64ef8ab11dd62ba2129c47d04a50ff637a83a99f22329c2948a3687131aec4a242c396422a645978e2d13dd027e04f82c313290d167818e90867f2ffca0c42c3813e2344000837b06d61eda13ed4af0a5e16c20f6c1ed04f90ac681182c2813f51cc04f42419c9a0ac2090c54f145e319a084d1dd1e6e329204fcfe9133a1b0403191ab0001018e44d8063013e000408481e7024209045af8ccf02ea1504525852f22c909060f38121060a00041208273957a30b450e805780ae14bc3388434848315043aa86ad037212a413986bb074e09049be84c3075109ce35681a504e6340c19f8ae90a5e277a19fc59b067e27cc02b8b68867f06642cd8175012a10f483e9009071e01a472183fc84e710d4367922d0b5506e637a92ef0cb605662978a82824331242458b031a121ab47d68a730d9e209c06e874d0fa6050c307811f235a34da084c88300c5027e0f380630002027c0848c21157a2ccc6168541012a2874053852f20910426031809f02120c140008755034a1bd4826834525de2a0c6ad8b110a8214bc06e819921050426182800107120a5204fc53d000101b62b3855e80d7333404a8b6680c7027c826827500c603f405385de80c7027c5898cef17220254645904d04ca06e46998d17095e315435989bf16262a1410482d3021203744ab85230fa21f6c3c387dd0e061d043a98063055613ec19f811b02860564238806b00da04820dcd04d0d3606e4829409fa09a027c139889b04ea03f42ed91411936182c30886cf104e1f4c3204611814e184232dc6f51a2a10d484c45db9a1229cc6938b03095e03742ed4641886a2b6466b8957149509ce82680010d3609cc8f0409fa09a1a6413a8273013e00022d5cd0d0b563422308ca5b15d2333c67d8c2d1a122da404a80eb0c163fea2efcb1319de2e4410485df0c21185e37a8c888c2302547f6460580de3c2a2efcd5502ea2e422edc1e72282326c36788270fa6135c6348d091a2221d461645ab9cb62da2282c62f1ae513f64aa8c8289c7188c0c944df845a3dcc0d58f8e894b3b4443e446d84e20c046828dc488a71d146e2444f84e20c04682927886df0dbca6344399a0e181c6894213809e084a14dc40b087109b6136829a887b1ac40cc85f51bd2396a1d5c4b124bd0ea64c8829486a7102c1a94389a21243cc470437d84c2189c0c9800086a725d44029348866b06947e994d2864b12c42578aea822b04541848902863f2dcc04a8cd4804706640758022862b4f544074181830220fa16ecb67199a025457342c586aa240215fc12f20d5086e10d891c8567398c2d58b04853f0afc17c429d8d5a10d214dc52f09622092129c4890b2d09461cf8bc884831a3c1d38bd0847704341928103123108be81393d2835302dc0d442159522040c78242099a662a140758c5483730e0490f41979a2a497468841818302341c1ab835b19b906061ac835b1999059646081dd126905862f78a8082831b744de41099a66345c27c8b1281ab1cbc92083fa800301ec00040158a160b12000c30500024b5ca488001060a1a9406a810902820e4c18280010212094c19a816502c200544c282930d361a3c34c8271062a0c7c8f583af04a246fa084c6a5060a03544c68001002a098412f80a7133a428c46681610b0604240c087650b2237d4149418189420584352898d11924e14149869b0d1e09c459c831529523c948d69241090e06e2084c00104750356000830504a61814462825301aa060c0c0887f0d4a082410a89371ae6000400a88c9060a1a94195923f0b2243341088f2481ab0c1400080d51352094a06ac99d060a000414982750d321a3c34d82531db6388400a92c30d9a2324099826302c246b41228315032e49f4117819b030e177c874810901aa3e6c1208ecb053908be9e7822e84a70004506894e8483405ca12917c8477253c0d682730ec508be9518985075d081e1d488e0832f24b47c6417f941e0664521416d913a0a7a0b0d441273104ae86191791f9504161868b9080030ccc00041018e02)))) (q (q (ReplayFast.packedGroup 6 0xec40b8b25014e0cfc809445388a600ec2458ccf15b213ec2978a4a891700ec9bb848b09c21e043d484b489c32a1c14644b5929222141ae8d1089172da454e835d01c243ea229c03b17aa2c945e2835d12921ffc3de844d06ba19cc21a444d8a5e2822178cd0914e63eb417843fd80aa097c01d848b170251cc5f58173014e404a196cfad09f5097e0f3825e8643235c7f5425f86421b04196899d04bd0dc604a9012853b27cc5998b5f16d214bc14e432d80aa1b04174832d102e2a1c837436986ba0d64652434586ba16e2190c32100aa1b04174832d102e455a19fcab1012a2f12196cbeb170229cc58180db064705cc8374321860a0004030c54700c10be629592ee8583006c0d242b791a605d44e3425f9fd2018a126c4a90ace53aa120c0f7049905a613b900f05f105660ac85290a4a28ea0acd07f14cd048619b89d280ab015445e8055024209f428e84b48243015445e8169065604840b481590c464c14a1593df0d321a2c3048333058105a602a84e30243027c0f381f680ab048402a862b0b962ffc18386a1048224dc36f816880ab090409080550a3a056412f8e5925463aec195833327c2218212fc07b02b215b405380550a3a1a84311930504be35dc31c8b450bbe025420b83228243056415b862b203e048215bc0550482220c1fe80550482220c5a286390bbe02542b680a70c4601ec190832f0d9640a478581c120150906084805482d318ac12e943080ab01540ac81690b4209048978bff00fa0cb43158307044a02342d0912f0d7a1a843c78371056e23e4a0c922323ce50747e08e3f09c21902120c32d02b205a42d080550d42090496481f3260a027c35085a10482396403d850b1e2a14ec39084c6865b079c04f8169260a07de97484b282d301540ac8169065a18ac183825d0b962ffc1c094cf1ace089434581f7011a262c4aa432d86d20cb402a8e59254601ec75d81ac853f09dc17f831713aa1d5c14f432d82d20154198832b08990c8e191942b182e044a12fc327065a11320b4c05502b21a840b4862b060e097419f82251296533c63a86990d160c5c0a0834482d301541b481692592029c12f830d013e079c974914686d30ccc02a425fa5fa0154199836900aa0ccc19892d5013e1a84311825f028201f40d18ebf1f821d942c892e927d50da602a81692592027c05381e70d8248dc18682db228d05a602a815913aa389c96a85a50b8d015602a85a102d218ac183822717fe44ba15bc6df03d6477a0b4c2b70d42056402a85a104824c140b48f15013e142a0b4c15900aa0da415b86a10b420904721807b02d21b944be416982b24c142d086a102d207cc22943698d42056402a85a104820adc04f930506d21b840b484fd1e2a142e36086f5246e0c347878d31191209a495744fd82b216840f986e1260a114e42784c686d315b42d085c900fa0cbc190c6a10de60504a0e90a885e3037c29042b782b21a8402a85a104820adc98841f384f2501a0b4c6bd17061d5c0fa81f300ea3c1c0b480b712c2537c2858dfa856f027c0f392d51c8601f40fa81fb138e41ec84b81c11e65090635e8277062e275498083690eae398c59d94de80ab05640908055013e09040f3807b0dea4ba4541905d1989015604f92e900aa090404f88830c461a842b68e6d1cde079c3678453104e1df4302865b0c46029c81d807b0d4215b473685950cd601d47cf42418596015404f81e70d42220c73782410dde1b9417f85cb0b8a390c34b868b1e0e07ec2ed424183ce0b2c04f8055110639bc36788270f160c843608241056e176c37a9243246e322467982f0856f056402a856d282e23dc25d902f09d616ec03e838111f2479c15b83128483056413b824100f60c4a229cb850bb50c86311809f00aa15b435084fd00f642a419084528cb72ee462e944b15a1176e36788270efa27cc54e8b4128962c9227ec62324d225b2229c055065e11363118ddf299a507400f41218c560c1c0908226867f50442e54249862e0922090c33f02421a2ca67433f8c56172c6b3833e824327540f5862b13160bfc7bf831704ee1a84695834509fa01442e5405582b2048422680550b8e1a2c35086e10c561a5c7838623014e079c32f40558dde18ac7bf80a70b8e01ec3458055131626e2226c5cb0243048431585da8243079c360844d00fa0482226ce430cb64a0c96a815903ce1a8435f844d0dc21bbc2dd86a90cca09dc229869c8d534f9413b8e62889b1a84941865b1c864b540ac81e7089a19960fa865f83f60c3232dc62325aa01f430483128c830c8c49282c08c73273429885291599181650493f91451177e91885311bfd176e1838bff044d12ce36086f5246e4bbc1158520889b39b43239300887b0ba437e43a98dea314a161c377262105661618159013e0ea2161c2d502b30b0c21e8c2d02b212cc70e840904c24c149ef81a5013e1132259c2c302b24c149ef81a5087a12cc0538ccf15d22da43028d0c8967027c161843d17a9113636085da887b1134295851d087a056425a8c14889b056498293df034a027c36084b3089913ee0708520889b113421e8159260a079c27d835525f9148672892c50d9d13ee27d88270d9e19d435482a5156d13ee3be87d3271213549c78a88889b10f404f8ba4887b10f4226809f1561113604f8159087a4f7c98281a50d82) (q (ReplayFast.packedGroup 6 0xdce18d80b8861f0fcc8f842f18d1249ea154c30f1d9909ce01892e684db062c02b41b9913606e212dc41d0ad6144a0dcc60b0372096c3528001060a09cc316826d0d5a2af43569141116a30b42b78e6d0282287460483e30a5e3e62136c1b904e618b412d80010d4a15bc43f82f10dea09b41b9837c84db167431686a50ade39b4182814100020aa422e8c891a2a2a0c1368d4285e32c341d4924a84e7096c00081b904e60bc413e83ab0dea4efa1d5c6c125de0c34a57852f26f10bc618280010d4a1894789898d05e21efc20c83f707390bc698f839c855330b450e8c3f0a5e0eaa139c25b000206e418286a517162c34627817504e6344413ec373223909ce53f86c10a5e037438492431a5a26342a0872126c638da12dc1b904e615c4351827d0d820aa43168307126e2c240a0841b07fa099c31e86ad12fe05bc351862d126e15c42ce826105e24dc412d87670c62076c93683550bf10ff6351862d126e4b6c18381410ae22c246048abd07fa30fa20dd2db0d822ac45d68be507fb049c1748e0e85530aa4139827d03721bd41fe8ce318a64eb45c743fda9b62ccc7548c08855306e4139827d0d822c9491b862519c6129c5d681dd102e211c6d384a484e70aa4139827d29b630b2154c27304fa0aa4a6d8abc85530aa421a427397aa06e413e90ff0d8209cc91b82f1105a113436742738d8248dc22684a70c4a15bc20d86cf17ca209c13986310c350aa613386ad0b3a522427d87810ef61ea4267870284fb06e4360827d0c5a0aa42b88b0d07fa338c92143fd8d4632141d4c30724ee050409b81271a810aa65f98d11161a0384290852f14fd09f69b7827d0372129c5f98ce3055218942b883a902d6116c240898f119a19ac6278b8b0c86099c0bc8edd1aad0ea628e853b22820ea43678827251e2d045ba860913e509f61fe84c3061a4a3c37a8827277e09f436744c387fa491a21acc2d09f614bc50e441b97aa1b3c41387d3150e4a921fec1b917e6276462786ad11321e1441886cf0a3a176c51a43a9953a2ac4563914102f23f921bec30724562402178c3070c5a098425383fc853b07a405c4273894e222c2b786250cd6116c20d88cc837316b430581b904e60b7c16a8a0e84e706e4031816f18421ab46748a4b10fa1ea441686cf0a5e14a4667888319ad06e6305889b05e2000403181b90ada151c8eb827302f6241483a427383720bc413986ad00c615b4000854723ae3adc0b7911d06aa16e43fb88010f521e9c3ba882d0d9e3684227829d110649bc1be80950a52081453f81dd14510df66968b751a3e39ac636429d961a2bf454e8e6b158d06e6178829d06fa06e214ec1b900c60bc44c2899104e61ab4000816f053a0ea46888ae910fa025440087a90eea20b410286cf03b6077428e8c9b18d2494c22743a98d5a10d464d93b706ba14bc0318fd3236a0a7453c89df012a066480c42738752226c178800100c61174261854704e5130e0b78c4f10fa20043ba8917157a0c145998095040a076c0ee8c0904e21f8422790cd04e6352497c890885e3079c178854f09860bc4031816f1842099c4bf8ce889872f14178c1e7098618e403182f1099618f637a86c118a6536c92144cb83160c1c13091350c4e377c34984cb20a50bc6031816f05e230b4a6d8d108c73018c0b786c1031618e45f9887d0f5220b491b830700c6098487f8627226a1b3c6ef851d0d26132c27446398d8248dc87f8bd5086a11745dc852b17a9185e1ae84da8c13036c29486ab226d153e16d854e86e318c4a2d406380c6015ca3992e8852f05e41b8406380c6015c1658307052e130a302c0170171018e02b82cb09861b044ce872b00c5177e2fa938c8bb7222c94445bb8ad2374a2abc2cd24491496137903083e716a40f944eb9a7e4aca14ad25725e6012c00d8cc90dca1a5414a86e30d2601342758dc9138e1b7c0fa8e231c5e1b7400e86e11556109c7198da508624b6c703813b15aa077455f450b84f639da276c4c121a1138668292d8896b052c4fe448b847a18f213cc279170d114e5438de0861f0efc75e425f8a5613ea030c2e91e89015e0f3805704be0184229848b0d8205dc187861704d225fc921448b8ada1a8c88886c10dea490c588859d18c6036c541445380c2015c2298ad9199e33a4070859d18c5114e0bb828105e234442ce8a8718c50bc6140835d0b7220043c284e080c3015c12f805505e21a8c2b686f51aa64444187405780ae000412f805500c21174832406180ae000412f830700c2097c02b845306fa51cc0dcc6c10dea4efc0dc445380aa409402b837d04bd0ff6635863128b9015e5e28ab100aa2fac305825f0d82282402b8bd507fa48dc187c3070c4e098412d8e1d1bbe488c204830f0da90ff65f5860b1562282402b8bd50ada1a8c3609111246d097e12f947300760ff4229848b26ee12d45af928f104e13b44008785050a19d4367888319ae14a452544ed90fa33a225ac25f28e60ff4229856d09164ddc01d84b5251e209c37a850b0ffe20043dc878526da0a1414686750d9e14742768da109ce0d5429285571622350c585840b1abd155ea3f855726022b1c06d86048a4b220c0ac450b807616e42d983550ce21b3c28e910289fb34c42948a82896b4ddc01d8a9d096a20043c2828d01b627ca25ac87d1715122e12f947307fa) (ReplayFast.packedGroup 6 0xa416fc2df1542221c5d742df93062b2c06d8a2c844b0ed4112816f005245c40b582df0b5a06041d483fb15ae33346b58ce687f70ea48b8816b00520b7c2d68181044a05bc50383fb082e185c33b92fb0b6d105e20b88010f0a0a3414584a504ce30aa20bce0b1a1d0fee3eb87db0f521e146dc43a985be08940b785970ace45c40b58be317862f4c1fd84b107522fca16fc2250052165c2b3917102d60b7c5f48aaf17c62f0c5e98bb709620d5c1fd8e71082e2c8a1fdd171140d0b7e8b8822502de00a42cb856702d60b7c503822502de00a48b8816b08e605ac0148493044a05bc1fd8c97159e106414687830ea20514048843315524284194870887f705ac8b885970ace00a424984db044a0d5c1fd87db254a14b452444db99fe33641ab8cac8927089401485970ace45c42498cff15f632b407083fb0fb613742968a68892745c4112802902d6281c0b783fb0fb650d4239cae7194653b414687830ea205140358417830a010410843fb82de1e14146828b094a099c9e242df83022c0469a8d070962038426d87db0f0a0a3414584a504ce311a112c0290b2e159c37886ed22e205ac31882df076a06041fd8b0119ba2fa469a8d070962038448684db1ce202443eb8b7f044a1ecc0ed861f1a990fee0b591710b2e00a416f83b507f606042b38631082e2f8c5e1860d108a2fca20bc16b22e200a416f83b503020e0c8b88a0702ee41ca1fdcbb7196a325c5678ca302ee34ec65f43b58b2e1bb43378333249908b611685a685bf165c3768daf02d645c401485970ace1bb4982863125fa17141aa807d100e166496587cf18e22edc64b8acf194632b465f80e11bda136a014c59700520b7c3768193048a1014302925685bf121c1fd402989fe165c376819302d62ffc0148063048a25741a087e3017223c4199845d03220b7c8a388c080530ed420b805326c6100c1228487017211740148188806f00dc01f8f32882f4d8c20243b58b2e1bb40c943278ab251da18ace030a9a49542518314857f08540e5c1cb057d065601d81b8810b021445d41378ca6124a080c41d164500d601a8b2d02ee2c8a079d257062500d65968b7e8057007401586df249200d40798101003e3f048f589690dc219a2080c01d005e00c4203810081e700d400e9249005e00c40798fc10e86040648781010e7103ce00e924901e61b5434081b7073903ce01a801d24921b740178031273a1d8ca6181a10da61b5407983b5003e02dc127930d080e49f448792bb1d8a1c8c39c8c510e02103c215805f08e636a40a490ab082d00d600e9249006200d466286910d120e7409b89810e4617947a141378ec6068436a824f0caa1c8a01ac01d24921a2401a86fd1f021fb201ac7b9003a492436f80310f8e1a0401a81950f6d00d600e924900621ee43e386810dba1a4434487d1064e00d47e08743076a1b4c93e873905d617a42e98261026e07745a447d18f72007492481b70da91f1e3708763287206820cac6910d1206540db8edf0bd2217c36a47b9803a3a623dbcbfb033231623d3c36f00a9081e015820703a11066252886508311e3e13381990fe624f235ac5a10d6a483488d80b7049e0eb494d476f8efa1f4c3b7478b8306027a36bc6d7235d1dd62fd825703324ff449e476f850e19ec4c9476b904e05bc46f412384ae048a3b3c17725a61dbc3bf87c5243a19e472f412382e6048a3a9c3c50e590d2e1a58f6307b60f047b0474d8a4e4e82397c465092d1cb65878070867f0cfc59247098c463fe43338e7d09063d340068db72992188c3508567134d1c0e38187091f7e06dc7b94709839e224a381d1c91f1e06f48ba46d780020ba2365c42d12e60cec69c46c996c605cc5e546c380a60ddc75b446d82ba50a471384e308d91aee314923c88ab1ca40e693bd08a918e635086388d534d24a6e88988bb317d42cd85d88ceb19cc9cd89768ce7118c21687ee89bf0ee496e423b8e664b9427b8471124e20ea116c23b045a19cc0d584df09ea3cea339cf6109ea3ce2116c22d038206d47744459822211640859050847708ec27a90d521b63cf2332c065277a1f3a32fc86b0cb6197c08381111e7a06dc79d465f90d23de40db8f928cb704ac08381111e91190e0b190b7043913a6274868d1ab1190609a8dc48c7b18a46d746398c5248a211dc4df2289008e11d8c0b159232346498023191d186e0cc80eb20a1182e6a883b08bf352141d845f3a06a3c2c1e290388bb7016402f8f9c8ae328ec53c839114cd153e7798fa287c71a341f14521a95a2c4a289d17f08e2461a0b2c165135d113600b8029119622da16fc44d05be0b6c42444a5a9221292265c4cb098624020f5c1eb03e5106e974841a899f1914391424186f60dac26788f480671a8434b86910b461afc47c82410065133e07b827b13ce068a265c62b0b4a05f42e444c38d2e1e3c455427b8d7e09ea252d2e91dfa106e20d8bf889371af48599305117e014ca4141c589364dea0dfc1bf0389113647482d910e510d69498144883b2d9c0708a9a88370b64542441985b228e20e5c1c7025e080484441c5a0da072c78d41bf837e071479043fd82ea05dc4f0429f91861afc14f427b84f650f2124ce83084d088e111822702ba09221f1c6970d363eea1d5c7f90be50ea69b4861686d30da49ab437d8c4a126c05c8fd108b5))) (q (ReplayFast.packedGroup 6 0x46141ed9183246a15648d64077a10204ec065870b0e1a01dc99a84810259142e840910f02763dbc05d800522fa242c0ab853323051206840813b029605248c3917b090223ac471850a87eb0d0c02683f510d915ee2a892348aef032427b879b10750c7623b808f0b2a15dc0a8814f22f643740678133063a4e622bbd1850af63cac8be4471a10204ec23885338b2a4612238d081019611c400284f10aee154491a917d1b164cac40a42458a663c242998341230642040028f6f0072030c12283ad08c2462424bc3dd12a60882122d1831ede030c8408039000a0edc03891890e2606443cb822108c211a405c918b048a2312110c191092e3db432991730442462a302c58d230d14ce299917d230616348c384670c0a3dbc30fc3f100f518160028cf90b5e1c4c8c087970fde17c62158e088bcf248446245af99f24fec3394533a2fa461484084d3000a462492681e714b1086620282188927124c8c5451780fa3dba285d16b114245ca239d1831ede0f6c3a58507230910562c79186878f3bdc05d88ee85d73dbc00282ea85f73dbc002870f05d73bdc80b88c5258606b211fd3c9231108660028cf90e261e5c38887770a6a19cc277821882a7115c0a9931e82c305848d38a7082c317c40b042198e52460210bc5170a6d04de1e3918880170f2427a863b1ded00160058f6f026e00140d9c5952305002e002918307f201ec8c2800523064afc8be908109a6163c8c383b707de46248bf84f11b161ebc3bb86c70a650016002800b25e63dba005c00b0b2204de23991848017002c8bf8465000a12347228e4700863dbc3a580c3026e029c0509081085600640288103092245f486e87cd067220e209bce471c8a0014021821924ee085ca5e40438812401c98f400b800a4bcc8408f6f001645f41e880c30206044486e91850a0e03eca4c802f221e4624021892b292e410c8c391812316154c2168977273604da021cf6f0206437408891850a0e03fc005917d01f6010c0028089074a142c04bc8e31189010ea4c910f0e5220d48c08485230e154c33a400b9c8a391c1a090810206044486e91850a0e0fa489980ff29320f8c3948f53230e443c2b291810aa6462401d83dd1f0232b2002c00521ba002c8c281072101009e195917a8017002c8be800521ba1c9c7b78103210100160218097082a3dbc11f8005091a1d2c8bf9081202e5264887813b01f6009c2f4803f01fe462401d81b32302098c2e785e71bba32ea11fc3b7000a45fc04b9081202e5264887813b008603ec01385e9007e03fc8c4803b0366460413185cf0bce1b6c6ae41b3885e2e842fd8016800b025c84090172932443c09d80fb018e002c8be800507d20fac1759184800b2b8c3949187000a460204bc00b22fa06cc9cc80192102025c283918502223b8c7b74097a02e06cc0219399004e17a405f917f00be420401f8b3d221e04ec9cc80c7005e0064016832b22f60524511916b047e309c04b42eb82223dba131c24528a906ce84088c911065244503803b2311026e1ee918880874624005917d1fc63c4200bc0bf129a0262005c00b076e0f4403d8f6e8017405c2198355091a002c00b809b0656010a04dc5e91ede10cc0d981f901361c7c3cb87ee83670cac8bd85e91ede016421980bf01021fbc3e587c91b6606cc1318229047e09143ce871b22d6462c0a68149230e3b0486e910f28ce46020d9c3310bd202fc040848d1c8a391c46681b3231608f43ce871b029a05248c390dd221e160496341b3925219842c88064808745ec045808d011e0bec887916b08ae0bac48d401780163dbc71a91728017405c92b80170032012c8949081231216bc03d81b30866010c2f4800b0c0a45fc3d183f106ca134c8c24605886602fc42a400b8866010c1c7833900160d842e7879f12524b948c3877909ee13bc2ffc0fb21b917a62348467231624a48c341ef88661e5204bc08103de44fc0fc918b012e08f49d445ab8b1a46122ccc727230913fe2778778826f11a409b44dba0ce4602249c653231111ce088908087b30f648c444199ede45fc1e59188882f0f5c8c4440d8a0643721fdcde71bca1bca0d7c4a503724e420c1c5e50bd2121c8fe401180220c1c31c4079a0f63ccc0d7908480231a446be92db0dba1b7c3158d4b299e17fc2e1816f03060d541ba83fb258601e422587491b6e1b5438b839d0cba33141e183d90e0a1c84899801119fa31cc57c892f17c10fee92486dd0d221a241ce90ef080e49f421d94950e721c5c24183c30cce178c4d58722876b129437e43a9a83e1bca177c257127a05cc2d542258b6e08463de9260818b463c7eb406580ca000401440658b2e1bb433780290b2e1bc422e833312ba121c46692ad133900de1db8000805301941d482250422165c2b3816b0052120c7624029844a00a40f380368053165c37683b5044a00a424382ef216603142e142ef8b2e1bb44d6816b00c60bbc05c403782d6165c2b38029044a018c02092e300ca0ea41da8651038e42c408690bd21823ccc01b90b91922325420680e912c50ed603283a902d6165c112806325c600a4020856722e21944029946d070a071c1a0821103ce42e485e90c11e6600dc232842f12c614bc646421183ce430a032c02902d60894031804122e20194029821080cb05ac112802900c6010403243a9a2e2) (q (ReplayFast.packedGroup 6 0x40b203bc077003a4c6203bc0130146405a036cbff202d005e04d8013202e101c00b9183007e15cc20484450b2d00fe7b780c30019005e009901708ee10fc051801d0845004e8c2808f210200140098f6f017600fc8bf83c91dee005c887813b02ae01dc003857b22f9005e0098407002e461c2c784070026005c8c3803f22fe460ca338098807f101c0098017230e3dbc8c2803f1e3e443a01fc3490176420409d8157092a04b48be4013802600fc026c3ef00f500fe009847f230a42048c180070276443c03690dd007e3c7c8c3403f817e119c279863a8027004c8be83f5019d004e8bf9185007e013486e83bb00264622026d185210200149248019009a03ec8be8d8710dd00fe8bf9185210200141db80cf07ea45f48c484d3002643742c7918709e2362c3d587af115e1ddc11c8537221e00ec59e4013a2fe0ce484084d300be00fc0408005019213d4071918701ca1da41cc80ab0b9e506c073801310f21cd439d826b22d61dc43cc815506c63b7429b40e589a61fc2071ce8d24e6362a067d17f2102460c003813b221e01b404cd0dd2102001404c809ba30e15644bc802f24cd0266232814f0aed01b6a3380cf0c8e165a00bcf6f01760032007ce45087e003c1f791891ede03048b9821311c9003e21f9241069211fc6d48fd902820c1c053400da30a46048408f6f00720014007918307b6119c03889630e164b9400b800d22fa134c6c5821922fd005e8c08483092500368c2800f23063dbc1ed8467000a420401c80710e261e5c248842b001a15447b7918523060f6c8408005007201c438587130f2e1fac233801722fe13c42ba401784424622007d18521023dbc002800f094610eca5d917d07aa134c516400f88ee3dbc00b92351b42003c7e388c5035a0f9c109917f202e0c74238910e802f46148408039000a45f41ea80710e164b946c58e0922fd003e1a184a91fb2218c1c185bf0359001e07188c501c6420403680c921ba003c00b809903f2001c1db874b08e60d0495183ac800f038c7b7800f0136014c840806d0196443c04580c921ba001c0639183017e00fc00283c71dee10ac217870f23020d0c487832702ba461c8b5846704c60cac8c5917b02a2021204dc00f1fc6005c0b880999ede420403680c921ba031c00287e908e603ea036c00f002e460c840803f000a01b48c280990686026c0718f6f078e3bdc3f4842b0e1a22bc07284cd03de05c40298403070907be840803f000a460c007806d230a026404d80e31ede17c41e3417183f20244a5e92b503fd038e7f1800e81370f04096917e813301b48c2800f2306420401f8005230210bc04d8f6f1eb2420401f9183230210bc05f80990e3e1e5c833409b87b60f1a036d183210200fc00280e31ede01b48c0842f01360f1a036c0e31ede003c8c180bf210200fc048800503660e548bf874b0ea60f1c385842b0e6616348c3883b21ba03eca4c80d300da3afa071c727001f460c840803f000a45f448588231ede1c649838731001e0ee41e6917f230a12040f780e5099a0912007d18322fa208c38c8731260e00144858f6f210200fc1889185001e133426881ef01c605c48bf8481048905c641187190f464c1c38a84330102017c1fb83390ef21ff41b086f70d5e05c42f7826b1bc507be84080c9019643748878e8f293213fc8bf400f90461c6439880bf007e07bc00780e48623208c38c8731017e134c40a800f03dd005e8c180bf210200fc0028311230a005c8be83cd09a6208c0f78719001e43aa00bc311230a19448c19081007e0e6c8c0842f08c60f6400b439b87360d0418891850ca2460c840803f000a04b4281918708ce005c4b1842b1ede490402683eb10b1140e1cd812d068212547848f6e892b023c840803f000a3bdc1e3842b24820c9c2a88077221d0e6e1889081007e460c8bf8465230a194400289631fc63dba188c6512306420401f8311073612048bf83f70e4e45f21fbc46507ed120605f9081007e00141f885010a0e461c86e82fb01921cd499a88af10460264072917d08561334026881e87370c443289183017e420401f839b22fe0fc43949181085e118c04c871f0f2e12521cdc6512306420401f8465073645f41fbc4330772005a1cdc727062319448c180bf210200fc0028f6f121645f41888ef7078e1c4c2178797230206cc1ca872f22fd0e561f487288623460c04d8f6e85f7420400284ef0a0e39fc86e41b3868613bc0478005010206cc1db83e907ee0fcc8bf8f6f0bb6460c8c480c31dee119417d870b0f9a4b941ca839b001e173c188848321ba140c8c3865328a506ce2779081000a06cc09694d50a0e461c86e814f283649c43888ef70e4e3dba0d9c1b30a2e13bc1a1917f090202fc0029081007e01c4389879708ca1c2c9728395001e0c4486e8503230e017c040808f0b32120c05c865392d208a438d917a8b3345fc23284ef000a420401f80bf00e21c2c972839b0b9e4622188c0051d2649c4232808f210247ec970883b221e45ec8c3898f064e20cc121842b23160c448b94481891a45fc1e085990e9504b61db8481025a145a240c3b7230e194c03e84808ca738241db872909de11fc21d84432306405c05f84670c76437403e84728c77020484080050192053c6fc822903bd12067b7812d076e0d0c23f8e390e5104b61db872929aa) (ReplayFast.packedGroup 6 0x1754976400b801617eca5b400ba34a481c8259215033210c460f40078bf6344a002c0050856005c8be800b001a0f9c8c18007007e4602002c00500263dbc00683b7210200e4005801722fa0f9c8c180c300e21c4c3cb800709b5005e00683b70026005c38682ea802f420400b918509a6004c7b7800723020cec0068039076e46240e491290ee20d7c215843125c6405a00bc00d00263dbc0058007230200141f683e9230616bc8be400d802e00348be8013082e3dba00bc005147500360058341001a13bc1d68485230e34648c191c7277a004c7b78007230200147228e47002e526407f83e3221e15942a9918907ba28c200bc00b090a461c00984ef1a32460c23085cd21ba009c00b88c4804f004c7b780c32316001c8c0808722d6244411b8e890f2618fa00bc00b090a461c86e814f00263dbc061918b00b2001c8c08087002e1c3c8478026802f002c242918721ba053c0098f6f01861734840803900b2001c8c08087000a5004195917b047a122c328848f2546082c0fc8093202d003e1838eec801b004c7b79189002e460c00690dd289e405c00783df0a65003e84080c900263dbc0028ef70e161ccc077814f0829003600592391a3211e48c481910682004c7b7800d001e393c021804512e22312022d1bf0b42044c66381b9196d010e0058479231206440098096802f462484080131ede00e400580072302001423180c3092d004e0058f09002e46140099183000e4604840800522fa011c19d83cd085a134c1af87a50eee46240f38538802f187c0054013809a002e0059183002645fc00391811c8a391c00b8043202e02fc21794e307864622021c4090086114476340178016460c003918122fe11ac7b7874b0089002e00585950b1e164c8c38017000e4604840800501fe4e6459e8d77160a03448878d6f0aa6048200bc595001639147238017292216542c990811aee2a1a009c01309de002c7228e4701fe005e1f18016808b001c8c09081000a00e406185af00e245f43898797092210ac01fc42f00d9005e4309185000e420400280ff29324c049559491221e22b450389cf14ba049c50f401389de002c00391812102001407d94990032034c068858d221e35bc8c385650b2a495c2a9874b1462274c2a38336801745fc86e8013002e002c86e8007230245fc0249469007e1cd46d98ff50aa201148c38553221e0edc8008134808b45fc003918121ba002c02494690b1e16348c183c1230900fe003918122fe4374005804928d20edc19e846b002e4204064805f010e0014078883b23f64b8414c9187221e45ec0209129008a00fc20987bb0dfe0554617916a807f022c4198007007d012684080c9000e460419e846b000a1eac3d78db324e2104c078883b23f64b8414c9187221e45ec0458833007f30bc4884017a1ba45fc0039181210200147b78039002e106401f9468802f43748bf801389ee461c27a85aa8017420486e80c9000e46048bf846b000a10ac0099183001645f421890170812269400b8414807f1ebc9d892710e2602a4a0d400ba1ba004c8c1917f007e405c2c79187029e002c7b78727230a13d4840800723020014a0d873b276204dca34400b800e460400285950016461201fc013289e460a009c42b000e4604217842d202e2ffc8be400f87be0f2c8c2917f001b141c68c4007801a16540479183000e45fc23f80b9000a023c8c1803f0026001c8bf847f292e012486e800f22fa3dbc67c870f0186016446285e9048623c48bd8fdd22d5012607f85e728a5001e002800f22fa004c7b78cf90e261e5c38592e50e1e030c02c803f000e405c00687fd0092437407d94990032443c041805102961812028c465001e45f40479317045202e4241918b010a18dc118916b09be45cc2158e308093003401f8049000a003c8be80131ede33e4385873310761812024d081018e03242ff403f801e45f4002803f0e1633e40098f6e807f13bc007917d001a4b94399877922fe140417d91868027001c9799016800f003c8be800d000e13bc009803f22fe0fe48c180bf08661de423283b9248900fe009861f0019004e0038091001e45f400680051ede02ec0098501230e0bec9388711047d004e7b784ef001e45f40069081000a45fc4d2872d0e164b9439988b30156144ca0d840c800f003400790810026443c09d800707f2142a009c013001a526486e858d230e053c84080c900b60204007917d000a460c05f803f08ce45fc23f872903be0edc1f8822926060baa01fc3b908ca005e41d84f70e764ec4459400f801a4204002800f202e06cc1ca917f0026460c00380bf0276443c3938f6f0e961cb4385949921ba08ec30240138b2a0032007c0510886028a006c00f0026405c0068049002e461c8c29081000a028c21f84432976460c8be83cd09a600fc29a84ef048900fe84087df0e663a34039400f8026405c0068049002e461c8c2908122fe13c4051842b087e110c8c1917d0ef25394a31400d802e461c0099017230a101c7b7800d007e03048c19173087e003c109917f079213c48408005289e018c8be84d3042e362a039c07321b9005e03b8013202e005c22384451c8a391c93b4017a102004c80b8077088645f421f91830856005c88780cb014242048c284d3008e0f340028049009e3dbc8948cf90e1a1dc4457836502ee))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc14685b504221e0a047c0010c22023c07241558d263fca0a8d2db024e01ec2074137a3564d8c09b414b8d1647420a4c0e5262103be2a380ee81cf463c073413b859a1dd209bd397062904b69b1901e817f02fc6fe41219fa6190a089c377099503d6351893681a301943e1409781a2025a078c5a91fed02be05781ec81df0c2485240e7a4fa3202047c6df0b421a843158d67011e0e240e88277040d00ae36e802b285d039635a8d4b258218aca1b805081c7183492c40cf876e1804037901d1ef502f61b58dbe808f05e42ce826903ba4db493293650f021dec02382a10f661e2489282030c3a188417680bd027610c411e846f02924c92066c25702e626c490e40cb82ee0eaa064c8710aad02ee18f8af28163366476983bf1d8502b650381b911a502ae1ba881881530a3499884a5180d026e6b68054813315bc5844097855e03f2049c2df119e0e444fd40918fae1f6c3d987850f19023ea1085c480eb01d49608988805300a431180930b2a19bc2c886a10656269c384801e8053023c31180930b2a199c4d6866f0b2200a435089a7258602440e2408f8c46024c2ca866f0b221a8404740938c461a84049858f0b12231c337808f811e02b44d340938c4602642c986a102d63f9c04986e528ca025a049c6230d4248fc04986f9015a19a204cc0650ccd025e19786230de2165c25484a100521a840208331000239b4334809729ce02e412788c4812f0e4c3118c0511220b1c0ad93ed089a24fa048c32b003e120ca6440298c4600a46d785950cde1a84a1586911f7101d64c49239069a1722014c075066601d4311832b0662024c9f986670052505a03ad3050c461a84271809700f601d402a800d1116129c736866b012250248f583b528c902468d7809106f9025e27180010c461a84194832f0282024c33580290eca1a4400f85c91d7e110c9348bfc81271a843118141094e12842c983a880eb138c000841b00f64c1431186a100ea19ac25384a10b1e164c73686fd001e51944b68a8b297a39346458cc71d563d3a03ac4e300f601d4048c24f297901d698284e300f601d4a4594bc80eb4c146ce89130d42188c2718001005239b4327848924d2165c243807b094a1bf40078a0b014e01d4048853b140e010a048d4bd034600b407d8091008628e410a8b4e812308742a785f3219e024410a806f1d464a1c5b94091949252744ee40298b221624014404f809e3fa2043c817170205cc5f54085806a38a200ac3fd002901fe04a877300cd01ce252805d143a01cc02e82cd150a017416586db0002282203bca07038d017602e8e0300ed017602e807785a6129462a8073894a226a038d1ff1171017625282cb0db60004169805d05b22a7a02ec4a505964c8436d800105a601b447d805d05b22e7c5cd8601072201bc85c860b1e6501b606e80db1731017600084a51d49016e2ad874480a336fc80f944300a6207a026cdbf00930fa4a21403381d61e3a010c175163900564f5817313fd00362b78062800f008400384a5000a0784362803b1aba174c2e8800d00161bf435f80170d4223140de8f9d1f4e0e8c00a82410c9a19244d090bb0809005635f815f002a49aa010c021000e002c462800d04f600cc4d0832b21a500ce252949103c214f433190a68043001c00580211189003600384a5000a0a6400584ef0116023403f8089011e064481e8fa5236647a488f80bb0466003402490f723ea051c06689f6801b0edc00580070d8a12940198005011a06448d982331f4a022481e80bb0116447c04791e900ba13bc024800d0a1e12d48f94049816202bc00386c50c9d00ce047819123d2022481e80b1011a267c4628fa90c9a19242fb842f23d9001e00b800b09de0edc0ad80070b9a0e9c4538299094a176c019808b011a02240478191207a3e948d991e923c6447c05d839708d61ebc983927101ea43dc15e91d5008b052411a40338d42001c2d0801702b6229c00584a50dfa4f8c47a93b2800f005c7e98e3d015e056c1208b771c92001c7a285c2800f005c7e984a51c7a02bca48815b1c9a39240f085bd0066013c0c2853d008a012401d8d5d0bf6001c5fa8a81171a037c0e3908b03fa424a024c4a5214e21dc4e34045a7da19a200bd1ab002e4bf41bd930506d6188c00584a91bde0e344ad8996808706fc837909303823c8a00bc01700160ac201fc9650005009e18981670071005e8d5805503c24d2c00580170c8a00e200bd1ab00aa0784013801700164a8c3268ebb111100e601c803f1f9e07048b3403f839e070c7b44039a39e3e5c0e4914e804f07848d5800b0c56359c18394cf0b4234ac02a934b0c8a222200bc08d0112004c315914c80270644044808d1cb207ec460400b9fc64d8c2e586ed108646ac75094cb03c2015437785c70b4a1a6400582cb24ae00642ee83290666005c5038012802f00640fa9199004d004e34c82f7039604cc5918b6715362cfca3d8ba716f1002e00b9363235601540f086a1002612947f185c70b964c4475086970d221a6434585a30dde4cfc148868b0d2e129492b80192732002c70493190a35002ea6586451aba12940054027960a1902009d36300263f8c2e385cb262216944a3940b1e89004e9b191ab00aa07840098fe30b961bb442185dd140e41bc0d890a6802f4d8c97e837b24ad002e9a5800a801b) (q (ReplayFast.packedGroup 6 0x36420d0c1fd03de4aac926800909de03fc1738207038a02dc24c807b066608b40b181a1003602840ea821102ee005458a9295196d084673d834b1476036c54641d582e64e8c1a58a3a838b081c0fe81ef2556493400484ef0ade03fc17382cb0d3e075403d84a703f63cc422484e9038a021c73d41c584560b7c30981c483ab081c0fe81ef2556493400484ef0ade03fc17385970ae601ec2c28dcf0416075473d420b82ee257c00a8b1509f21b22103c56f001213bc39482070b2e12144158eff1021081e00484ef0e6e07320fec63d03df4934173818b180a07ba0fdc721085213d438241ef801213bc95580fd249a04dc020800909de18a42b7873708aa4aac7e982e70d3e4a746ec8689124a024e381886b0cbe024a0f6c0eb00d9078651d82df10d23cba0ebc163216e087a0e2c8d300da280c0bb94d882ab05cc0bb923b0029052e24287e2825f062c82f907901d62c52064c321268d002639b80088167331412b8b1680572a1c19f81c6804301ec2124009a49a0b9c16592ab03c204bc010816f1fa6400c07e80c9029606640048a0917ae0ca419981d312de3b5c434400981924aac92682cb05ce0784097802102de052c0cc9363200603f47e980b30012071419981d6801302cc926812f05ce00840c5820703c200ac1db82cb2556274400480e1097229341bc84e881670324955924d05960b9c0f0812f004205bc0a5819900560edc9b1900301fa062c7e980b31e3a420c828878102161ec452f800906e2177a0a5cb9b1426055463f8c30819300849b181e1249a0b9c0108a6117b22bbc06d92ab1fa60ccc4354021a556493416582e70056078410380c9025e052c07f832903f607b45cd8bbd17ae06642fa820b03de008410b81fd020643620f7d2ab024207ba105caa5038e025458e8121210907b6955924d05ce078410380c9025e03fc165802b02960ca40fd832f0666082c5768c3119a2036c0cc82cf038e1e0404a87b116d604841138dcd0dda07b2105c1770bea082c55a819903a607f48b2420b8bea05dc06d907a83f72bbc5ec8c3319a6348406d8177038e413c838809505462db4090906883a717d4831414b876e28244e88a61147e297c00485f51c3a0a5c4f4412f83c24aac07f802b253a1a2c097942b2556493417381e1299e052c8de837b040e0ccc92b81710e4a4e8c5ba414b9412074c530412f83c2299c92692ab1fa6078419980ff26c6197a064c02b0192052c94e40c9a49a078495582e70192400c07e802b0596081c10883b706664d8c10540c9840e078401583b7249a0b9c16592ab042601a410a8217227a0ccc3fa81fb019234a469088cf025e1d9a10bcb9b17b22c749a68bd6842b493410383070c5a0ccc1134213a49a0ccc95581e101fe4aac92682cb05ce00ac1db81e10fea081c1088171001108461db948b0e4a06947e990b70242204c00d802d001203f492b93a303f72db40fd8b1c840f00ac9558211040e1c940d28fd3216e006c05182830141084694e868b23a2029c97194ce840f493497982e7040e400c96192e3249a078495580fd00560edc17382cb04171fd432f800994c2297c2fa800882e30ccc0b84207a49a4bcc22040099412284c5308a5f0012298a0f0c1e10055080e0bb817316b1078e5048177148100960128725034a04840f189a283af0444434402b91e600aa036d4e900da2acc06f8a9e83ab0d2c16f417f821a115c0bf402b94ce32ac1018601249a0b9c955806f005605540cc807b255607140d2802d01fa196a0e2cf79020e03fc79d41559736036c55a402ba49a0b9c5ef8cab00de080c300924d05964aac0158ab50332099c815817702e62bb4549862b00f63cbc212852d01ea2b6a015c07b195601bc0158cf11e5d00ae655806f0406180492682cb255600ac0aa8b2902e6075414680290f02366c61841558ada493416592ab186a071414687810f5221f40aa41c58ada4aac0bb815598620554007402ba55649342b68cab00de080c30082cb0332099c167832920561e040b781770ebe1ec40eb8255065e07140f686930dc21a44015801f09ca089c6b690ae83db3bb40f68d23269234920e2c267195618040378199205605cc0e2802916e21aa45b742039956493417382cb25562984619806f040615b4655924d05ce4aac61982cb14c201bc88c820397b2298457782cf0f061cfc06d8cab19ea14b408e41ff82ee0d7414487810f061ea411241fd82160444827417182e2169a0e2c177038907560b9828d0f021d7c0ea81d90332095c61b40c983f607f461b80c91a4907f609d8c3a83f72dc45948b6b0bf600220e9ca63142604ec4f440098332099c358859b02ee397c3fb88010f0e1e843b08785054e0aac2eb85d903a6075497b814d047a18d412c8103001107e613989910ff507d69799363044d07be8d190e7020e42120f6c30729e106ee0dd88e707aa0f248c841a987620ecc01881a883bf095c03341c582e62daa0acc6f502b106fea398bde82b313f40ac8c9b037e51fc2c2848502b212a428e895c837f326c28e8da08367164400741ad8ada220ca3f88b90a8e094c25d858482c3058453a8a6d0c0635720b8c02508b205c408393aa804b00941c381c1036a41a20d1cb5513ca148c5a9417188b23b620b5c6230c4e13820b3c0eb1e81057e5f981e710f9057619a800482af) (ReplayFast.packedGroup 6 0x4f6499b40f9853204a46a2929101f2066469e4129853204960dc81219a6e041e014812881f30c14173929102b903ce1a483510bd903a6503803b0159035635d80548167494475988f71262107c46088a9130e25440b285fc809f013c052409397862abc04a8b2281072fcc5e18aaf17c62eac4ac8b22810302cc4cc808103ce024c04189b2812702cc040809302de51cc06a817711d902ce01480b281c30ab499140d5816600a44cc40b381021bd44dd409383722662041c87d1b76315a040c9c30012153400085490106020404988d510b6223c77e912b11fd024e004854d0002150c28e809310f6002428e85430a9a00040498841001214742a1854d0002024c05987db0f0a4d7477e88808167002406f85431cea2252049c0930e9e1dfc3ea80b301c2135c33d8073050d02ce504895711b5024e041808118de1d640a140918076129436792210ce22372034d3b5044d00e6020839c80571cfc08d402586f60dac47c86a1074e168407881d0804737546eb86f2803b300c699401b82b63c3200ac13525010026004856d2231002600484ef255603fc39b924d05ce0054059800909de0b2c955801b00f61ca40d493bd0762073400e80a3004a008c5048a3b02da06644e4817e804713bc011802b252a01b2012c8cf004a00ac01c401ba49a0b9c00a80b300120b2c955801b119e009401c807b005500e65d98c9f26d63042015c06f0a4e3cba012c8cf141228ec5218a1514a6099c1ab851f1c29006e00a80b300124aac012848d003628ec01c83910c024b5401581a52339006e004924d002a01ec17384ef25560ccc00d8fd30125006e92682e7002a009403d8333003602cc00492ab02e2058c0d38121057e02dc59289c7095639ec01481548073005403d81251475006e926807b091a02cc00492ab25c6513c051801b034a05c451d83910c0206ec0cc802b941e1ed45084025a49a0b9c00a80b3255600ac9798bff1d620b7c199832f25c60094053402b802a02cc00484ef255600ac03e92d5034a00e43328a3a8073493403e83330cbd00ae92682e7002a00249558039005601ec75881710666058c09082bf00d22c92015d24d05ce002495580411fa63ac4015861b0666303429181e080d32d0c9b58b268073005451d807b1d6100ae03688cf033203ac87290e121be3fbc07490e2802b00ac37680911b5e4aac00484ef249a00e407f92f300d20b9c2b68567272e02cc16580150ae6161c7f19257003a24aca3b815301aa28240f1817711a6043206ac0d502ee03cc08681ed123103ce5518bbb09f22e5a06ac8d3021a306456984f919950056015859300561bb40488daf25560024277924d007203fc97982e70ada159c378939701660b2c06883290666495c1138fe312ba006c00c801d01aa03e48218647016e09fc0f8801501e6072c8088107152103ce27789c7021a068c097401594120054514936d0f021ea4079820f13d903ce6f58a7281234d8c01cc03900561b8c9cb800909de4934955869f0b2603cc048895c81e711049264039a49a0b9c015856d272e4aac7e98333150e21aa019c1b1291d00ae9cb800909de493417392ab0d3e0ccc1978033253a1a2477680390056052c04892c1062500ae9268033007202cc197929d0d123bb405382f100520ccc955800909de03fc9cb840106d600aa01ccfe326c646f2015c645249a0b9c27580b3001213bc95587fb0b8208b401c8163150e065c0e5802b16664dac4f94033a49a0ccc955800909de03fc9cb80b305ce03cc0d080330356069400d93970ff64d641c54033a55649341738009272e13bc07f80f30066282416580691fc64d8c881895d0952163c0a9817711a629bc53685fb20c106ae955924d001213bc07f833301e608b49ac81aa834300c400e8273034a495c11640f3a49a0b9c1998329272e002427792ab0d3e525c00f80910296007413980f282974e5c00484ef029500ce92683292556002427780ff272e1a7c0199497003e02440d0814b8296383407c41a1a49a0b9c00e827324ae05c2048c1a7016e3ff2019d24d06664aac00484ef01fe4e5c059803325e64b8c05182c1045900ce9ac9397249a4aac01981210666002427780ff05ce0b2c0d5822d012201a40a98ba501d62a1c0d041aba49a0024277939701660b9c9b181f88123493495581210166002417382cb1c3a08b4034815302ee234c0e381a101d630646128c4118863114291910b28f218cc2188090834341540d5905082a739ec03688cf11a606640e94033a49a0ccc955800909de03fc9cb80b305ce0b2c053818b26b2054c0aa8e7b138e01b446786b30065055658a8155041603ac09784f120b5054e0c581531cf601b446788d301d606640e9811121b1054e58a80eb056e071c09790550a46080458d40b3801213bc92682e72556068450481c50ade07bc07f80b31fc652ec09b807b272e4954251857302a6525c0ea895f162a13e45f641d5950e39ea09bc13700f502ce955924d001213bc2b780ff065e02cc39b81370c5218e422a81fa8167493417381a114124aac00484ef01fe0cbc19981c503de05c40b1869f01664e5c0d28b25003602849d140b383aa15f44c680b30e9a2e52059c0eb252a02cc86a41d5962a4a545d88b16834306840e2cf7d2539068600484ef03424e5c92a84a312ba525c495801d06ce))) (q (ReplayFast.packedGroup 6 0x56402382fd12464a1448f404782b200ec315812d073a168405e80d5008e02042528045104e1df40b7936d000e1a844b28a4f0572035c01d839d260228a40d9812a8103012c032c00105c2001a02fd32302d1012e0149246808f06146be8054804b00946df4045808a1bd401d84a50106011437a8a83008e3d7437a80451506017c02286f5248e00ec252804b1505011e02280470dea00ec25282e1248e0194025c6cf0102012a032c6f50d8214bc2988d151e1e14f445a826c808f011437a803b094a011c0328083a78213f436740658dea00ec36084a511062a0c977852f0965011e1839474808b129402280471196220c3138307010646bc18d80b90942160c63580650a8216440008a870045020e18386271106232c01484a505c2214402b827312d612a4250810906e6503c91f859508a5011e01480450076011c29d85410002021c0c58a8720f5011e022804700521294a48826c808f515c425404582b2020c252803b008a1b3c3558089008e2f7a044c2e10725020e252803b008a00a40ac86cf0d562dd40419493037d020e0bc8090808b00a4693804514e5020606f8e5080bf14bc025c8831a29011e0bb8090808b1aac29486ce807f0204023403d810204e2009c0810af1001e0098007032200f40cf803f074a02e201fc19f0b423d3426c403d8b42004c7a685c30d7a3a5c2f283a5296a192c4908f4480271af47c0803d06f603c40098f6b06d6001c0c8837b11f200f4078803b002612949b186fd1be617046c681b3011900f625286bd00264d8c37e836b000e06441bd88f91be6009401d85a10d420fa436c808d1fb63eea009c007007606442d086a10d7a50ac47d9311203e13141b586e112ca004c1f483eb011a23d40ce818303e5004e00381912622407c370836b0d421684262896511f21bbca678c65058623ec01d918f0d7a1294078943311ea320c3ab80d704923714052808300262a6c0808b7925622cfa009c4a5140e0c8a003d18f0b421a8435e84a51d3e00f402580f12866001ca1588fb2622407c26282c318ca533c1b586ef0eae004c47a88f912ca035c2648dc5214e02941248083228e1072003c04b000e12948f1803f007a463c1db85cd26c63e94022847d00be0ddc1f9830f24fe1b648f4839727621c4c05f808912f6259c81e85231ded02fe252804b23c60edc2e6803f008a11f48c7805f24fe47a41cb87af24e20dec1b585a126c63e940788e9f0d4223d4063896480bf16847a6815c808b1684025943326c612948f180f1007e100c02283fe809700fc2f083a50b42012c1f483f11e9a017a025c04b07d600fc2f083a50052017e46289210c95012e36c84a5007a00fc8c78e0923d2017c8f685e1074e0e8474f85a10d421af498891db080a10b4025895111f23eea02fc5e1231e16841f683ef07ce1b64988824723b646d481e8431118a25444b8403f807a12948c785a10d7a179478b875b033e382401f83ed07ce1b6498882471e9a3ab48da875710ee3ea45c4403fa3da0e842d085e5231e382402f83e907d600fa02fd1e9231e168412391db0eae10b47d488fb19cd00fe2d085e51d3e1a8436c840506f6017c01f88f5011b034c7d08a8480bf02347d489ae807b00f49848170807b00f42d080d5094a03c4a1991e3033e05b48f880451e9a1272022c4a526c63e941f985c123da01148f48483018901160618465000e017c1db85cd094a0e5c19e87ab0f5e4c1c6d9933524e202fc13b82790d0e0aec04591b323aa011488f40bf86ee129474f85a10d421af46f980c711ea086c0448551207a10443ec8095017d031e2528299018e034c06b90f7223e429c0a3810301d905b60038158807b001c252918f074a0e840b691ed02b20edc2d684a523e20fa41f891db1f4a108c01e80c323d21bd436541718b4203548c783b70b5a1af425291f50bca3c5c9b183a5074205b47d291ed08d205648f883e9048e476c3ab8423007a3ea438e91e882db0fb40ac91f082cb00040b281771771059601d8001094a05944138bb901220564441810882cb1fe43be815f10fa4db494785eb18b62d2c06f86df060627e4650415d8d7a50cc24f85e282ab476c7ef91e282a707442d0818c825f0d740bb807303fe19e433d85b725be185a094cfd303ad04960b9942282435254789842281c705dc071410782e6077a07cc0731cc1032e2a68008806f032c6a2800901f22f940838c3f0196351401b8caf0a8a152c9b98d1e820f032c6a286b9006e0c2c65740f9819635141718c3f01f20b4c53540cb81962f940838d37019f52440dc40cb819600ec09240cb824205dc16d80cb104e29ac63b852f0a5234044418d1e81971fe40a94037825e032c6a28615019e31dc41387f9025234dc01b8be502ee054e43e8d408253032c0838d44819f032c6a284a505aa30fa065c073019e29ac03783b700023bf45f28c3f04ce032c311862b1a862dec30980cc81970edc0008be5019e032c77e8c3f04ce00246df901f06aa039429f81291a01033e69b8a6b025e0edc000800917ca01cc0bb8e610a923402065d3d7019e34dc69e8efd187e00dc5f282cd0332180406581770eb904ee03981d8819f00a46a180cf1dfa30fa067ca6b1a7a0edc067862b16f604ec0008be4819f066414c91b9019d052e06f876e825f29ac29885271a8a380c68f412994d6) (q (ReplayFast.packedGroup 6 0x20c6a7902504c2189c0a080370136018c66f940502de102c04c80f500821c1a04dc0130c4e0c1c0a08037160601644c6815118f502666248b031a12337c168852b0aa9023e00081b917d502161aa8359223a020a034c35b01050166009809880a718ac07a884d02260104974843c80931834041403d86ba0b5c30b403582ee03e2011c62b001236fc024808e8027004c9b1802300a61a7c35186a5140d008e37380230dd600f411380530d421a7c352803480a7004c9b1801300461a8437586e70d4a07d404380bc807b4bcc009c013004644c4052803d00d2020c02983c907aa0f6c0098059094e3b2201ec0690106014c009803d07be0302029c0690a3a020c0298d85018a3662029c05300261a84351894080d301a40568d9280d3008c35086a3016202140568e851d7a0d0421b8068810b014c04183d7010a162c777405981061a843518383013602142c58058816302c40568ecc8163020c04283cb0b1a3bba04dc2a907aa0f2475a4085815a026c04280530026129c04186a10d460e0c06180be80d3073c03440ad8b2a014a052c4a90025026e00984a900a5021602980130cfe1a1404d80a51b26145404240a580a6004c34f86a31fe2147404d8053091a004c350869f0d461a94446838f07da020c2538383014a36146bf818105d200ec022901507c9026e02980130d3e1a8c0568d931fe2141c00986a10d4612a425380830706026c6cc40ad80260214277847b1ad1021634f86a3095228ba02cceb51d720f146c24053802600f6011913080372a0c06f8d148027004c011801b1c820214745401b8026006c0e780d28037004c6ba80851b31004e01186a10d3e004c6a38e4d1b323a2c03480230d421bac37386a502b6031a009c0d7016202b400986a10d4a17846cc8ee71df6016403981c11d3a38ec1a3805300364bfc06a8ec31b7a3abc01e8e0081af02b406b8d98807b10cc0a6803c81af02c40568013273e020c1ff805300d102c605680231d1502b600980230dd21a8437586e70d4a02c474080d702b6014c00d818b1cf2117c6d580ad21d9035e01180b101d235ea029c05313ad02c60e780131b1e008c37486a10dd61b9c35281c31ae2056c4eb801b0316014c22f8d6521da3614056c163086600ec05640138046004c05880d71af6070c6b840d78162004c01180d701d3072471240d7839e02c2062c3d307ae364a060c4790dd21bac373808301863bfc277847b07f502c600980231b323a2c034c1c11c75004e0348012810b008c0de81b71af5004e04280130b2a1002042c0b1010a004c1f68de10d421a7c35186a501d102c60428013018a1a8434f86a30d4a147420080b101d235a2058c0c10222042c6e180d7016203fa06bc6a10d3e0e9c6a340c18d421a7c3518161150a0e9c0ca8510810b1ba437586e707f6004c06083ed1dde11ec2778d9902221a7c35180848183004c1db80c500461ba437586e71b32100474583fb0182380406980d580461a8437586e70d4a056c15a8163018f43b40c540c180463a2c0608ed302065004385823b0b163bd2058c0231ba20ad40da8dca8027020c058808300461a843528479018e366474580c3017e09cc1d783ad09de14042838ef51c02004c2f080d3836a395a009c14f00463a2c06080590dd21bac3738efb046211d400983fb24e2040ca0d40c78d421a7c659406980a6008c35086eb0d461b9c352818b04e62d741c5844b00d103160528d7f1d3a008c0e78e7281870f7c1ea8ec2817f3af41eb8eee816302c404dc09b0df6362204dc3bd07963612042c22f0dea2a12011c33300461a7c352841b1d3a00ec04d40238d3e2a14352841b0dd21a8437586a30dce021413083331d3a2f9c0118438810b1a7c352841b0666021205ec69f0d4a106c71d8e2900760ba2056c6a10d3e46c2042c6a10d3e1a940c5808481371ba435086eb0d3e1a8c37386a50135008e06f8022814b1a7c352841a806b00d46e3409b815a008a048c0df25150236072901e810728ec0418009000202342a18549195632944838c14811b3bf4041ccc71c22020c65b8cc70372020c6638cb702ca28ea041c0291e1d0206181829d05ed011e0d7826c80734b0460281330b75001e01c86df0d42168435e82770d3a001c04082fd008e130a003c00701031af401c808d1185001e01c83030dbe18e4003404782fa07aa003c6bd0b4200e435082770dbe001c3158d78807300e40408281008a209c3be84a5010601540b7936d008d020e01c80070102020c048817300222d82048c0810072020c0b7930501221bd40b9801116c9024631485a1010605bc2e4837f06aa1e9c0408045104e1f4c01d84a509f6168435084d5250a12b419288970dba2592041c0390102129402288270efa4db41408047851a1bd40148ba88073001c04082810b42026c01c849b008a209c3be816f094a0a349b686f51586036c51440398102129402288270efa168404d816f26da24e435086bd02fa130c01c86e324ea1a7201cc5a1013605f4003803b098600e42d086a10d7a131c99c869c800f22f402385a101aa001c04086bd0106023613b831705fe017a041c4a5008a209c3be816f26da287c2528045104e1df40b7936d0fa60a14514867b132605bc140936d051a272c56040478102129402288270efa168406a816f26da1f4ca30824706aa) (ReplayFast.packedGroup 6 0xbe0068029006a450403981e702b21b3c41387d30dea2c446988d1512ae2a0a003c0050ace003436e800f00aa05bc01481e700e64b04003802f02b2450436788270eda1df46268abd1666041c629402f89da0262003c04b00190016006805502de00a43608037000a1e2c0be800700a600bc923800d0f16003401481e700e61b0437a924325de02b462984b10106214c453859f1c2500be02a86c10f16014c03981e702b21e2c01484b2800f0034002878b006e01540b78029008a209c405802f000e42640188bf717e64c745f74031806e011441387e50efa01cc9b686f51abe2bc464480b5244d00be0068055000a05bc0068883008a209c3be878b005201cc36086f5246e4bbc9318b10800b003402a816f00521b040028045104e1bd484c830d24861db45888095040a076c0ee89d51911001601b800d00aa46d401480730d820c3437a909924862c44629840b012a00c47098fd30332001480d8ec5084e02dc01792c118be04d4182828f1ffe49e46794031801a00a40f38055061a00dc37a8b11213202543609243081646d401d8031084e411201dc037001a00a40f380730d821bd484c92431622314c205809500761f045858355008e020c00080410159011e073904480774efc00681e700e61dfc414893d0d9e2fdc0ac88a7000100d600688bd0001005631483750142043a006c03b160600344418015006a011c02288270efa0004039803b14e6021c56e8bea806b0564006801504fa018c4c28089006a16ea044c03b04fa018c8da8037084e353c5c08cdf0a8e215a01ac015001a09f40318e1b0316022c09980af09c1003637a80cf03ce00ec00a8035013e2c0c0448b811a9e354c126803701aa15bc0068cdf236a2614236840b084e113c41b8c7a81ab00ec6a984a9049a15044cd8fad0b2e13842c18e5312123ef2067c1e7007601cc04f8b03065a2faa04fc03b1a1100d601a815903ce01cc01d8b031a1213eca488bea806b01cc0f38159007640cc36788270fa62c0c684809f1a4d00560f3807300762c0c00a8d09006a056469386ab0d9e209c3e9809f92ae29ca01ac1e700762c0c00a8d09011200d404f40898076020c000808917d500d602288270fa600ec6848b0303ce01cc5398fad0c1e13ec01b8beb15ca00d413780d4813f00ec00a8d091606079c039804718921ab45398fad09f61b3c5f588270fa6183c01b913b01e1005601d899b013e2fac53980cf060e0052067c03b1606036c0398083008e01bc2988045105e1cfc08e4015807629cc4cd809f17d615b458181e700e636042a3827d1a4e018c30491d72006063c63d8da10029027e0778000811301cc12f4057830e027a01dc03b094a06e201dc1b90076011441387f9019e018c0b7887d00ae022425e869b021603e44da82e1022903e60dc803b008a209c3fc80cf00c605bc07c40898372033c0318045104e1fe401d808902de16e41aa805706b2240404140f98efa03e2044c6f501110446733818e81bf365c01b408980ae042c04483030dbe033c0dc803b00c605bc02288270ff221f44fc8ce48113033c0dc8063007601140b788270ff221f467281b9019e042c0448c61019e2f1406781b900c61dac02240578372037c02288270ff200ec0678057068a05bc031405780ae033c84c40df8b62015e0678057008a209c3fc803b02de21f4688816f02160224067803b008a209ca24835d0ff221f40af85eb01be2912067c111019e06e402288270efa04ac0bb936c8257033c0bb81b90076011441387f910fa3212089cae5006d044602c810a819f033c0dc8045105a00ec085862d17e60444923826106e25172088c3070217042c5c581b9292206e4085803b094a0114413928f17e5042e0dc8045104e1fe401d85ad10fa04260b79473010d040e2ae803682033a6c01b40f994ee057a07ac357010502be25d800123c21d1c2a3803125f202bc05c40f1a35a15fc076c4ed167a0942071c0dd12ae148c6d8408f8c5a15bc05f4035861205ec3aa401b8a9a020c2a4851d00e603c4047803500522a0c00d80ec806b14742a6808301e21524047854301ea00d40718a6681eb01cc2a680830a3a29cc03780df28f1023e041808f06ae33b40148cde81e31534041854301e20d5c66b8a4b26d63bf461040f180e6153404185430a9214740788a4b14ce184c9538571150e055c9178a7302de05cc30889f281e301cc06f854d01061474076c06f28f103a60bc828c8027004c0a940278026009a06cc0131401035e009909e81ab004c15940d380260362063c0131e0d0316009898c8187004c73440c18026249205fc01324ed02f60098e6c8007004c00140b197ba036c57940a582ee1b2204cc0a5008302c402081e7017e02c404c8001008e1b0417480c12582030c2e08381017a004c2b686fd134e2312061c0831f363c54410815481831b0400080b100a6011a05fd115008d02f636691b702c6062418392f48163011c02a9113014b079c05280990002020c056c6c105f212ca052c029008d026e2b5803681330004974408f86d2020a023c083000206e40479219008e44846248a731a121ab40a5882703ce1b3a023c1b90106011c2988a72808f06e400080990136409431280468137004c0dc8c490d5a29cc2b680012432023c7368c7b1606036c0f391368133004c183808f0372)))) (q (q (ReplayFast.packedGroup 6 0x1160338062804f0004065839f02da121401f802725e60fac3df8421021a02d2013c99d013a00041cf83a70a1214342428121032619b490484050dc218c44c88026807300e402282ff029e017401f9491053e2754070804103b603b45588173051a01dc3c0852101e20a843d98029040a0014658910c8073053c02e803f00720ba406d8045017500e60228001007212a429040398072012a05dc0290a4100e6000827d0071012e000804b00a705a405d4039933a05a401c80bc809701140a7804b00a6011c075805d007e01fe73a85231b45011602082ff029e017401f804529220a7c98080e1023e01dc06e80e3005201fa071c0050212038c024887c81bb4c0408f9491029e017401f80dd0052001408480e31c160d5488e815481c71ffc40087510f0a050c146809281bb053c02e807f80fe48dc0b9810480ff03745e2805517ee095c03f40dd851a1e0c046813c80ef4c0409882ff02c600fc0628639000a042403b8cb31a8e2f9c25186bd221a415c56f40778b3a00d4058802e808b0bfc0b1814f00ba00fc022863900ee0ba406dc18b010e41ba03bc04502d200042518077017705b49d74077808a000413e82ff02c603140a780770ae64bbc01884f9015901de02280011db6128c0b4803f0b2e3d1c28e811f029e017409f874f0e7a04e408c404582d202f40a7805d008a01dc04980db0002267401c81510166038c05d40b382d205b40b285410206146401b4077808a00bc01f804f809e071a01cc001016600e43174045829e017401f828105d202b444c87830ea201140b680ff028a0a0402e808d017600a4075818b033e435a022c14f015a0a040b480450502053c44f8076808b036c0468045069e047c0be4077820201da06dc08b012a042a058c17911ba03a2046c105012a02d2044c18701ea1372042d0a7010a426c9de909d032a01f47914085831e063485081cd213900fe01f80850196028404280cb029e03740314085800200fc5434083800218ac04640718002234c024839c80bf00041158181073900fe9ac8883029e017c01f911d0a8e22e425f80fb1fc63e8202fd359029e01c40148117000a220c044848d0952000405880db030a021402f814d0f22060c7a5935b0105017e02f8070811301c4044803fa6b2053c03881530052220c2b680010162021c0c5803f0f2205342fc818322bd00fe0389359029e000401f4117a6b201c40a98029110615b413e8625094e116c394811704fa000403884a70c4a054c014856d00f6021c0c5857d01830314060948c822f000420d815300f6021c0c591511ebe06648a940db978a036c07840718256000418280710ada04ac000811704fa22f445c80ef0d261412095d3590342053a02fd359029e017c01fc03f01b64d640174089835a1a9a01fc05f007e2ac202fc001060a12a40d686a700e100fe9ac815301da04ac01480050082053c02e888302f200fc04482ff19c603c4042936504ca099c02586bd053e0c5c02f41a1805e036c031416b82d6040a0cfc00502ee056c0434147978a00a40028085028d01de053807681070f84041419d877e020a0ccc3c50105065e1e88082832b0f2c041406f80de020a0c8c6010105063e1e78082831b0ef4041418987ae020a0c3c52d01050616293808283070e4404141818c26020a0bfc5511d8900de2af803682fb158401b417b8ac600da0b8c581006d05b62bf8036826304c401b416b8ad200da0b4c567006d0596260803682c71b7401b40239dfa008a0b0c073163d057e0399138824701cc091415d88f224ea059c4eb0165033603980cc804b18ac0128e1e82b7054c91b41599e3606f4834409984d2099c04c4157a5f650d42db87db0cf24c2a0aac0b5005e04bc05041538c4e0c1c465826112d6516c77892f50942092c05c401f88ba05542529135060e098431389f9003e054c1114155860e05544fc401f803e5014934836d281d055622e800108361b5c13092eb02a71d2419486fc800b00146aa40b1800a02c2049c005012502ce00280b282a3001416e414f800a2a1200ec005003902a600280a88177001405d4077800a01da0a6c0051ab901ae002806a829700145f84147800a342a0a0c005030104e60028208826b00149a54133800a493a096c00511d104ae00288a4824b00144db411d800a271208ac0051a5d043e0028bdc8217001460f40f9800a33aa078c00515ad03b60028a9a81cf001461540d5800a2d9a067c0051ac502d60028cee815f001464540ad800a3152050c0051a2d027e0028c8681330014603408b800a2cc2044c0051589018e0028b1280af00145b94055800a2c8a029c00515e5012e0028aba808f00145734045859e036c8e14041800a358201dd169006d00e600082ff0dbe02bc6ef911d089e05ac3618f470e5500d60028b9080630014699402f800a2fe200ac4bb006d00362b780bc800f229c0ad86c4800b00140069115000e00142b7800d0c5200a40f380730d821bd41869243017a322400a92370966049428e815904b64e0200ac00100ae0052003c00500220032002c00d000a159c36e800f000e524400680290d8248dc0038045104e1df4006805502de01cc146802f02b2001c002800d00aa00a40f381f71d2a00e49d289d4805f220c5434007801a00a40178007213100be0028567000200bc2bf80ed1bb5) (q (ReplayFast.packedGroup 6 0x4432006c013001a00040ad803f00c602bc03992b08027001c00680410002056c0a9856d007e1b7c00780050b3a0584067400d806a001c01f8001001a00a4002801319c601042ce8087017a005c0a3809305362f12009c00d000200a400984b7007e0104043802f005200142ce80071106005c252801d0132200a00bc029000a1674003910d01620d5488e8048801b005c05a8019094a00fc00f8173001a0a3200cc019003f000491b4019803200fc0b980bf001b1e043af80cf02e6001c13e82570302003200cc01700022f1407880f9021602341774017800248dc2908095007e05cc21a80be8027001c44180308017004c00b80290015005e0058007117a002c0a68001000e220c0c880170c8a04d48b380190d064ef42e34019829a064400388832422060c087817300ad005e0a681910002001c44192c1076200640c1810f002e045200cc03f2171005e0a68191007e05bc01a807304ae0a343c0875f001b006409d400b80ee00140a685f50002001c00f8087029a00142cd85b310021e14017803f017d00060038001023a03bc0038063000209f405a803f014e399401a4007804e00840058001006a028412b8073001a17ec303814d000a463c05a803f029e01940038031027239d429187d70fb60a843a0811b03920112006c0a1029e00340188523004a04e4039803f009d00360058025015a00040138651001a053403b802d016a01041a980b2801b009c0058021006a0034057802504ae0004003801700090096a48800a802f4c4c0204007800e005a005c00b2466009a010c0250042028405a800b02b6534400280270c0e000401f803d2292010201ec4b1095e044c0184025804e194403340218042002c0ad8059015e018c00084070c5a023c04e84a325b6049c92d92f3081d008602080a100c6002c0ad8059015e18b400080270ca200b4047809d0946001496d81270b3a386432b87e68017002c0138133007e02bc17f8021016a18e400280410b3a0582010c0bd004e194401081050a4200fc0b99351020d00860058027026600fc140865100ce023c0aa92ef000a01cc315803c801709a414080270ca2053c543805d25de0a1c29092cf0f06047401887bd008e00d40338021016a05540448005001610940124021811e010c010404785022a1c0a7805d004e194413482870f020a8497792cf0062148408380b5008601bc0c080cc804f033c01f8027005200140238153010e062c0258155095200fc31280528097033c014802702a6011c0c58087007e012c31284a700a715bc6e480c08097033c014802702a6062c043803f02820e0c8394047804e033c0a98047031600a4067404780e6009c0678029007e067c8374027808e033c0a9804b000215042548029060a0a4c13a826f0a4a009c9cc8df48097033c0238029000a0c14050804b029e0a4c34a8265018a02d41ae8041053200742ce80310a4619f2025d4910159011e05080cf008e053c165803f009600c4075807e809f368c73a404b808200a4002803f05c20c140a9808b02ea07947c3810b018a0a54212404782a600041708541095200a4068802712b9010e2518ba700a500b6000819b005a463c9798135099d00f604e84b1203e36fc0b78355251900de0208123246d00b625180aa803301bc0a7401382a6019a001c3030006097418c81e913aa4334030821e80071b7c0b4800f1fd2000c02080050b3a054c01f808f02b6004c4ea831703b602040b88019002a05ac2738547080e32cc625880d0f8a05dc2d94019800a012c05a40139fd2000c0098169013a018400c802d02f6040c17a817111b20872016c6df007e023c203802d043a10241948042805b1b7c0b4800f08360104002803f02b6076c625880d015a1dfc44c40199fd2000c0a986df02d2003c03b8303011e1a3434b80192572016c70494d724f100667f4809d0006004c0308169007e0064419817d05ea0ca410e92f30085006604e806102a61b7c0b4800f00ee023c05c86970d1a05a40b8817d05ea08744a180a280270274106832b1871000e0a986df02d2003c03b808f0d361a3c34c8277000624cc069817102064ae470485ec800709dc347869b02a61b7c0b4800f00ee0274047800300c20bcc009817b257203ca009c17b263200da006c019002618940064013803200b40098039016a00fc0148005110600f409780d4807b00fc002888302f200f413380e706ba055a01ec00502f200fc441803d0516011c0358434807b0d7414592fb0f061ef401e4019819e0064016c2770d7e4c044ea83170eae0b2401c80f72949006600986df05fe00fc01a80730ca202b4290804111321e043d4865105de445c04686390009004e0278055060209c405d86df00723fa43f0802d00260064a52404f80aa0c0436f80d70a4201dc01f8639011a013a06bc055005200e4180827105263d1c66194a480ab1b7c441805515622f5417f9237007e031401c8bc5028e50d43eb87ad1616102c020402d805a529494040bf80e60a3205ec05d029d02ee498812c816f4b041b7406780ce01dc315809d002200fc32280b5008205fc09a840b217d02760b18169017d019e01f809d26c602dc71e81350c8a421c79a81bd00cd027605b80770c5604d432294cf0d2e1a4434580d70b963f8c44440779a8e019e01f81350c8a431a025c12f25dd) (ReplayFast.packedGroup 5 0x4c002818b000e0024012800f031e062478d83f920ed0096002818b007e41ea009c001000a005c0c5800705ca00241658003004a00ac393885d002641ec03688d30192271a009c001004e005c002800705ca003c00981cf0ec641b2015c005000e41cc0079158804f00140038f1b001e3d9a012c001002e0b941658003001214740028b15003e40dc4af4021807e002400b8e0300320b9416580030a3a001c52b8c2919ee01bc44c80eb00561e0a00dc619002d006600d800714b60004065803f00f6006200fc003000a001c052401b800200240068003000a00fc065801b011e007c043818b030241ea00fc0010012003400280030036023c00f80cb007e04dc00c401f807e27cc000801700120b2c001851d02e60a343c187bd09ae12bc7018a66803b000400b82e5000e0144000801705ca01340044019830201bc79940178002032c00088fb00023e0435b803f00e60212005cc1d025e3112001c001019600040058003000a001c504803f00320b9400b807d07064a0c01480fd00de3ccc78c818117b603ac5d14017800a00fc504806f002e01ec793401780020014504806f0012006400682e50da2000c01f807b1e6606340c78f291e5a057406c80970292005a00cc005007e2824039806f00f63c8a00bc00b00060014003804900de2efc5eb8bcb173a03d40b3400b8002032c0008019002e000c002800b003a18a477e901f016e1ad200ec00517d5002e00c80030016000477e8082801715bc00540198002005c0018005000e00645e38bcb179a18a40c1803f0ade04dc504845500de3ca200cc00500062f7c0398a0900de2fbc00080030ade00fc0028a09002e060c00c8957154e04dc31484551e510066000803f0012147498740178002032c0248007000a005c0348bd48017000432c807b0015005e0008007001200fc002851d17e639543ff87bd09ba2f5200ac079002700cc0ac400f83020124115802911a5003600080090a9a01ec003800b084a00a402f400b800e01c42124007a6b20002002d29f0001000e7018001800a0bfc003800d02c615b4000800b1012003c00980df000e0054994881b0222000a009c00d0076001a005c005001a00e2002c007001a00540b1803f0016000400b8019008201cc00e82990d7a030c0638005024a2fdc00984c701bd00160038015117200a4043818b000a053c003801f00fa037a00fc041009201bc43e8f5b1002052c3c280a8803b00040398019002e00fc17480cf0052036a00cc001002e19440828037015d005e003800d002a058c2b6803f0002054c0ad800f0082001405e859d02c2004e0028007013e057c0bb8cb3058a))) (q (q (ReplayFast.packedGroup 3 0x3e0008019002e0b9400180090a3a003c01480130036007c54c8ab902e602444ed401f8002006400b82e50596000c004851d054a46a41338173165d006e01080008027000400c8005001e00a4003801704560b9400482cb00061474009828d0f061cfc00d8a57185201bc08d80eb1c0633da00dc355000a001c00c800f005208ac07a801b00de065c0ce8189148e42e486086291b7e01d200dc001000a001c00c8017001e00a4115801305ca380c03d80271e664b04072818d07623ca2009c355001e00a400c8003000e05bc0b994c716ca03d45ad400f8032000c009800f02ee007c0b980f516fa006c101400f8002) (ReplayFast.packedGroup 2 0x1474006800b04ce0a9407a806919b5002e0008005000e006400b822b05ca002c001400d801e003404740138002006400b800905ca000c28e89db1572004c57f817700d20242009c0010032005c4ed806f11460014003822b001e0c1c004800d0da2000c3158eed203a3ccc0c88b07003a008c04d93871585)) (q (ReplayFast.packedGroup 1 0x24007862b203a004c0028007003208ac18382e50596000c28e801d025200540b791a901ea307467081911bed002e00080130032005c16580030012) (ReplayFast.packedGroup 0 0x80cb001e000c0a9801a8007003c0a9800f0016004400080170016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41109 : (runProg 6 (evenMask 217) (s41109,get4 s41109 0) p41109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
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
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h63 h64 h74 h76 h80 h84 h96 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s41109 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,Z6920,(R u1 Z5 1)⟩,⟨Z1088,(R Z4794 u76 76),Z7808,Z1088⟩,⟨(R Z1868 u116 116),Z5423,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u20 Z2676 20),(R Z6226 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4063 u78 78),(R Z7097 u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1288,(R Z4901 u76 76),Z1288,Z1288⟩,⟨(R u71 Z2018 71),(R (R Z5580 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2950 121),Z6514,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4332,(R Z7270 u116 116),(R Z545 u79 79)⟩,⟨(R u126 Z1533 126),(R Z5045 u78 78),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2220,(R (R Z5767 u63 63) u127 127),Z2220,Z2220⟩,⟨Z3322,Z6714,Z3322,Z3322⟩⟩,⟨⟨Z907,(R Z4636 u117 117),Z7591,Z907⟩,⟨Z1758,(R (R Z5302 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u112 Z2429 112),Z5992,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3568,Z6819,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3840,Z6974,(R u65 Z25 65)⟩,⟨Z1125,(R Z4817 u76 76),Z1125,Z1125⟩,⟨Z1919,(R (R Z5463 u63 63) u127 127),Z1919,Z1919⟩,⟨(R (R Z2744 u54 54) u61 61),Z6352,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4108 u78 78) u117 117),(R Z7132 u74 74),(R (R Z294 u72 72) u78 78)⟩,⟨Z1352,(R Z4940 u78 78),Z1352,Z1352⟩,⟨(R u112 Z2064 112),(R Z5668 u117 117),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6568,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z602,Z4386,Z7367,Z602⟩,⟨(R u96 Z1633 96),Z5205,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2245,Z5802,Z2245,Z2245⟩,⟨Z3382,(R Z6737 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R Z964 u84 84),Z4698,Z7623,(R Z964 u84 84)⟩,⟨Z1794,(R Z5323 u117 117),Z1794,Z1794⟩,⟨(R u121 Z2535 121),Z6036,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,Z6844,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3975 u76 76) u78 78),(R Z7014 u116 116),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),(R Z4853 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1956,Z5494,Z1956,Z1956⟩,⟨Z2857,Z6406,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z340 7),Z4248,(R (R Z7165 u74 74) u116 116),(R u7 Z340 7)⟩,⟨Z1389,(R Z4969 u78 78),Z1389,Z1389⟩,⟨(R u121 Z2121 121),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,Z6620,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4496,Z7513,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5234 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2273 112),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3439,Z6756,Z3439,Z3439⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z4730 u63 63) u127 127),(R Z7695 u116 116),(R u20 Z982 20)⟩,⟨Z1823,Z5370,Z1823,Z1823⟩,⟨Z2605,Z6100,Z2605,Z2605⟩,⟨Z3674,Z6869,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4016 u76 76),(R (R Z7051 u74 74) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z1223 96),(R Z4871 u76 76),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1977,(R (R Z5541 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2908,Z6460,Z2908,Z2908⟩⟩,⟨⟨Z459,Z4292,Z7220,Z459⟩,⟨(R u96 Z1421 96),(R Z5016 u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2167,Z5744,Z2167,Z2167⟩,⟨(R u126 Z3197 126),Z6672,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4576 u117 117),Z7557,(R u65 Z847 65)⟩,⟨Z1735,Z5268,Z1735,Z1735⟩,⟨Z2345,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2345,Z2345⟩,⟨Z3515,Z6799,Z3515,Z3515⟩⟩,⟨⟨Z1044,(R Z4768 u76 76),Z7751,Z1044⟩,⟨Z1839,Z5394,Z1839,Z1839⟩,⟨Z2658,(R Z6154 u74 74),Z2658,Z2658⟩,⟨Z3729,(R Z6894 u74 74),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,Z6946,(R u1 Z12 1)⟩,⟨Z1103,(R (R (R Z4798 u63 63) u76 76) u127 127),Z7823,Z1103⟩,⟨Z1876,(R (R Z5430 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2680,Z6244,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4076 u78 78),(R Z7107 u74 74),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1312 u58 58),(R Z4922 u78 78),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u71 Z2023 71),(R (R Z5585 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),Z6524,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z554,Z4350,Z7308,Z554⟩,⟨(R u126 Z1544 126),(R (R (R Z5050 u63 63) u78 78) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2226,(R (R Z5778 u63 63) u127 127),Z2226,Z2226⟩,⟨Z3337,Z6720,Z3337,Z3337⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4645 u63 63) u127 127),(R Z7595 u116 116),(R Z911 u84 84)⟩,⟨Z1762,(R Z5308 u117 117),Z1762,Z1762⟩,⟨(R u112 (R u80 Z2484 80) 112),Z6002,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3589,Z6825,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,Z6982,(R u65 Z29 65)⟩,⟨Z1129,(R (R (R Z4825 u63 63) u76 76) u127 127),Z1129,Z1129⟩,⟨(R Z1923 u117 117),Z5470,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2815 126),Z6362,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4116 u78 78),(R Z7141 u74 74),(R u7 Z304 7)⟩,⟨Z1364,(R Z4947 u78 78),Z1364,Z1364⟩,⟨(R u112 Z2073 112),Z5678,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3020 57),Z6584,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,Z4397,Z7491,Z615⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5213,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2252,Z5808,Z2252,Z2252⟩,⟨Z3388,(R Z6741 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z969,(R (R Z4707 u63 63) u127 127),Z7635,Z969⟩,⟨Z1805,Z5337,Z1805,Z1805⟩,⟨(R u121 Z2548 121),Z6056,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z6849,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3988 u76 76),(R Z7032 u116 116),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),(R Z4857 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1962,(R (R Z5498 u63 63) u127 127),Z1962,Z1962⟩,⟨(R Z2874 u117 117),Z6416,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4256,Z7175,(R u1 Z389 1)⟩,⟨Z1393,(R Z4991 u78 78),Z1393,Z1393⟩,⟨(R u121 Z2128 121),Z5708,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3089 64),Z6634,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4524,Z7517,(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z5253,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2280 112),Z5855,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3447,(R Z6762 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z4736 u76 76) u78 78),(R Z7716 u116 116),(R u20 Z986 20)⟩,⟨Z1827,Z5374,Z1827,Z1827⟩,⟨Z2611,(R Z6116 u74 74),Z2611,Z2611⟩,⟨Z3689,(R Z6876 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z4032 u76 76),(R Z7082 u74 74),Z141⟩,⟨(R u57 Z1242 57),(R Z4881 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1987 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6476,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z500,Z4308,Z7227,Z500⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5020 u63 63) u78 78) u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2186 u74 74),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u126 Z3205 126),(R Z6684 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4586 u63 63) u127 127),Z7567,(R u65 Z854 65)⟩,⟨Z1740,(R (R Z5276 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u126 Z2380 126),(R Z5958 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,Z6805,Z3524,Z3524⟩⟩,⟨⟨Z1051,(R Z4775 u76 76),(R Z7757 u116 116),Z1051⟩,⟨Z1846,Z5406,Z1846,Z1846⟩,⟨(R Z2663 u116 116),(R Z6168 u74 74),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3739,(R (R Z6899 u74 74) u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,Z6955,(R u1 Z17 1)⟩,⟨Z1109,(R Z4803 u76 76),(R Z7832 u116 116),Z1109⟩,⟨Z1893,Z5449,Z1893,Z1893⟩,⟨(R u20 Z2684 20),Z6260,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z247,(R Z4084 u78 78),(R Z7117 u74 74),Z247⟩,⟨Z1336,(R Z4927 u78 78),Z1336,Z1336⟩,⟨(R Z2052 u48 48),Z5655,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2958 121),Z6536,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z561,Z4364,Z7325,Z561⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R (R Z5055 u63 63) u78 78) u127 127),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2236,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2236,Z2236⟩,⟨Z3355,Z6724,Z3355,Z3355⟩⟩,⟨⟨Z915,Z4684,Z7605,Z915⟩,⟨Z1773,(R (R Z5312 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6012,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3595,Z6834,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R Z6990 u116 116),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z4841 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z5475,Z1931,Z1931⟩,⟨Z2825,Z6376,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4194,(R (R Z7150 u74 74) u116 116),(R u71 Z326 71)⟩,⟨Z1372,(R (R (R Z4951 u63 63) u78 78) u127 127),Z1372,Z1372⟩,⟨(R u57 Z2089 57),Z5693,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z6596 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z644,Z4412,Z7500,Z644⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5220,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2262,(R (R Z5815 u63 63) u127 127),Z2262,Z2262⟩,⟨Z3415,(R Z6745 u74 74),Z3415,Z3415⟩⟩,⟨⟨(R u20 Z974 20),(R (R (R Z4718 u63 63) u117 117) u127 127),Z7647,(R u20 Z974 20)⟩,⟨Z1815,Z5357,Z1815,Z1815⟩,⟨(R (R Z2581 u54 54) u58 58),Z6068,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3649,Z6858,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4002 u76 76),(R Z7040 u74 74),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),(R Z4862 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1968,Z5506,Z1968,Z1968⟩,⟨Z2878,Z6432,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),Z4272,Z7202,(R u65 Z427 65)⟩,⟨Z1398,(R (R (R Z5001 u63 63) u78 78) u127 127),Z1398,Z1398⟩,⟨Z2145,Z5719,Z2145,Z2145⟩,⟨Z3107,Z6644,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z725 7),Z4548,Z7524,(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R (R Z5257 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2295,Z5860,Z2295,Z2295⟩,⟨Z3456,Z6770,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4742 u76 76) u78 78),Z7736,(R u20 Z990 20)⟩,⟨Z1831,Z5379,Z1831,Z1831⟩,⟨Z2620,(R Z6126 u74 74),Z2620,Z2620⟩,⟨Z3707,(R Z6884 u74 74),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z163,(R Z4042 u76 76),(R Z7086 u74 74),Z163⟩,⟨(R u121 Z1268 121),(R Z4892 u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1995 7),(R Z5562 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6492,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z517,Z4314,(R Z7246 u116 116),Z517⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5026 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2194,Z5753,Z2194,Z2194⟩,⟨(R u126 Z3209 126),(R Z6696 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z873,Z4598,(R Z7576 u116 116),Z873⟩,⟨Z1746,Z5282,Z1746,Z1746⟩,⟨(R u126 Z2391 126),Z5974,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,Z6810,Z3531,Z3531⟩⟩,⟨⟨(R Z1072 u117 117),(R Z4782 u76 76),(R Z7764 u116 116),(R Z1072 u117 117)⟩,⟨Z1853,(R Z5413 u117 117),Z1853,Z1853⟩,⟨Z2668,Z6188,Z2668,Z2668⟩,⟨Z3756,Z6905,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z6963,(R u65 Z21 65)⟩,⟨Z1119,(R Z4810 u76 76),(R Z7846 u116 116),Z1119⟩,⟨Z1898,Z5458,Z1898,Z1898⟩,⟨Z2738,Z6276,Z2738,Z2738⟩⟩,⟨⟨Z269,(R Z4092 u78 78),(R Z7128 u74 74),Z269⟩,⟨Z1341,(R Z4934 u78 78),Z1341,Z1341⟩,⟨(R u112 Z2058 112),(R (R Z5662 u63 63) u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2962 121),Z6556,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z569 u16 16),Z4376,Z7333,(R Z569 u16 16)⟩,⟨(R u96 Z1581 96),Z5197,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2240,(R Z5792 u117 117),Z2240,Z2240⟩,⟨Z3375,(R Z6731 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4691 u63 63) u127 127),Z7613,(R u20 Z926 20)⟩,⟨Z1789,Z5317,Z1789,Z1789⟩,⟨Z2507,(R Z6022 u116 116),Z2507,Z2507⟩,⟨Z3611,Z6839,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z6996,(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),(R Z4847 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5479,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2837,Z6392,Z2837,Z2837⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4232,(R (R Z7156 u74 74) u116 116),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1377,(R Z4963 u78 78),Z1377,Z1377⟩,⟨(R u121 Z2112 121),Z5699,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z6610,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4420 u63 63) u127 127),Z7507,(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),Z5227,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2268 u48 48),(R Z5828 u117 117),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3427,Z6750,Z3427,Z3427⟩⟩,⟨⟨(R u20 Z978 20),(R (R Z4726 u63 63) u127 127),(R Z7680 u116 116),(R u20 Z978 20)⟩,⟨Z1819,(R (R Z5362 u63 63) u127 127),Z1819,Z1819⟩,⟨(R (R Z2586 u54 54) u58 58),Z6088,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3663,Z6864,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4010 u76 76),(R Z7044 u74 74),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1201 20),(R Z4866 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1973,Z5527,Z1973,Z1973⟩,⟨(R u64 Z2887 64),(R Z6444 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z436 u74 74),Z4278,Z7211,(R Z436 u74 74)⟩,⟨(R u20 Z1408 20),(R (R (R Z5011 u63 63) u78 78) u127 127),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2160 u58 58),Z5730,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3121 u116 116),Z6656,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u1 Z827 1),Z4558,(R Z7544 u116 116),(R u1 Z827 1)⟩,⟨Z1724,Z5262,Z1724,Z1724⟩,⟨Z2336,Z5866,Z2336,Z2336⟩,⟨Z3503,Z6793,Z3503,Z3503⟩⟩,⟨⟨(R u20 Z996 20),(R (R (R Z4747 u76 76) u78 78) u117 117),Z7743,(R u20 Z996 20)⟩,⟨Z1835,Z5385,Z1835,Z1835⟩,⟨Z2637,(R Z6136 u74 74),Z2637,Z2637⟩,⟨Z3713,(R Z6889 u74 74),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4058 u78 78),(R Z7091 u74 74),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2010 71),Z5575,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z6502,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4326,Z7261,(R (R Z540 u76 76) u79 79)⟩,⟨Z1496,(R Z5033 u78 78),Z1496,Z1496⟩,⟨Z2212,Z5759,Z2212,Z2212⟩,⟨Z3318,Z6708,Z3318,Z3318⟩⟩,⟨⟨Z882,Z4614,(R Z7586 u116 116),Z882⟩,⟨Z1753,Z5290,Z1753,Z1753⟩,⟨(R (R Z2425 u48 48) u63 63),Z5984,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3550,Z6814,Z3550,Z3550⟩⟩,⟨⟨Z1076,(R Z4787 u76 76),Z7798,Z1076⟩,⟨Z1862,(R (R Z5417 u63 63) u127 127),Z1862,Z1862⟩,⟨Z2672,Z6208,Z2672,Z2672⟩,⟨Z3776,Z6912,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,Z6921,(R u1 Z6 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4795 u76 76) u117 117),(R Z7810 u116 116),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1869 u116 116),Z5426,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2677,(R Z6228 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4064 u78 78),(R Z7103 u74 74),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1302,(R (R (R Z4902 u63 63) u76 76) u127 127),Z1302,Z1302⟩,⟨(R u71 Z2019 71),(R Z5581 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z6516,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z548,Z4334,Z7278,Z548⟩,⟨(R u126 Z1535 126),(R (R (R Z5046 u63 63) u78 78) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2222,Z5774,Z2222,Z2222⟩,⟨Z3323,Z6715,Z3323,Z3323⟩⟩,⟨⟨Z908,Z4640,Z7592,Z908⟩,⟨Z1759,Z5305,Z1759,Z1759⟩,⟨(R u112 Z2432 112),Z5996,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3569,Z6820,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,Z6976,(R u65 Z26 65)⟩,⟨Z1126,(R Z4818 u76 76),Z1126,Z1126⟩,⟨(R Z1920 u117 117),Z5464,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2809 126),Z6356,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4112 u78 78),(R Z7133 u74 74),(R (R Z295 u72 72) u78 78)⟩,⟨Z1358,(R Z4941 u78 78),Z1358,Z1358⟩,⟨(R u112 Z2067 112),Z5670,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6572,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z605,Z4388,(R Z7393 u116 116),Z605⟩,⟨(R u96 Z1634 96),Z5206,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2246,(R Z5803 u117 117),Z2246,Z2246⟩,⟨Z3384,(R Z6738 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R Z966 u84 84),Z4700,(R Z7628 u116 116),(R Z966 u84 84)⟩,⟨Z1796,Z5324,Z1796,Z1796⟩,⟨(R u121 Z2541 121),Z6040,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,Z6845,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3976 u76 76) u78 78),Z7023,(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),(R Z4854 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,(R Z5495 u117 117),Z1957,Z1957⟩,⟨Z2858,Z6408,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4250 u63 63) u127 127),(R (R Z7168 u74 74) u116 116),(R u7 Z341 7)⟩,⟨Z1390,(R Z4976 u78 78),Z1390,Z1390⟩,⟨(R u121 Z2123 121),Z5705,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3079,(R Z6622 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4504,Z7514,(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5248,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2274 112),(R (R Z5836 u63 63) u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3441,Z6757,Z3441,Z3441⟩⟩,⟨⟨(R u20 Z983 20),(R (R Z4731 u63 63) u127 127),Z7698,(R u20 Z983 20)⟩,⟨Z1824,Z5371,Z1824,Z1824⟩,⟨(R Z2607 u116 116),(R Z6102 u74 74),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3675,(R Z6872 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4020 u76 76),(R Z7055 u74 74),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z4873 u76 76),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u7 Z1981 7),Z5542,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2914,Z6464,Z2914,Z2914⟩⟩,⟨⟨Z461,Z4294,Z7222,Z461⟩,⟨Z1424,(R (R Z5017 u78 78) u117 117),Z1424,Z1424⟩,⟨Z2173,(R (R Z5746 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u126 Z3198 126),Z6676,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4580,(R Z7559 u116 116),(R u65 Z849 65)⟩,⟨Z1736,Z5271,Z1736,Z1736⟩,⟨Z2346,(R (R Z5872 u63 63) u127 127),Z2346,Z2346⟩,⟨Z3519,Z6801,Z3519,Z3519⟩⟩,⟨⟨Z1046,(R Z4772 u76 76),(R Z7752 u116 116),Z1046⟩,⟨Z1842,Z5395,Z1842,Z1842⟩,⟨(R Z2660 u116 116),(R Z6160 u74 74),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3732,(R Z6895 u74 74),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,Z6949,(R u1 Z14 1)⟩,⟨Z1105,(R Z4799 u76 76),(R Z7825 u116 116),Z1105⟩,⟨Z1879,Z5443,Z1879,Z1879⟩,⟨(R u20 Z2681 20),Z6248,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4080 u78 78),(R Z7108 u74 74),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z4923 u78 78),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2024,(R (R Z5586 u63 63) u127 127),Z2024,Z2024⟩,⟨(R u121 Z2955 121),(R Z6526 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z555,(R Z4356 u117 117),Z7309,Z555⟩,⟨Z1553,(R (R Z5052 u78 78) u117 117),Z1553,Z1553⟩,⟨Z2230,Z5781,Z2230,Z2230⟩,⟨Z3351,Z6721,Z3351,Z3351⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z4646 u63 63) u127 127),Z7596,(R Z912 u84 84)⟩,⟨Z1763,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1763,Z1763⟩,⟨(R u112 Z2485 112),Z6004,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3591,(R Z6827 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,Z6983,(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),(R Z4838 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z5471,Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z6364,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4118 u63 63) u78 78) u127 127),(R Z7145 u74 74),(R u7 Z315 7)⟩,⟨Z1365,(R (R Z4948 u78 78) u117 117),Z1365,Z1365⟩,⟨(R Z2079 u72 72),(R (R Z5679 u63 63) u127 127),(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u57 Z3021 57),Z6588,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z620,Z4402,Z7494,Z620⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5214,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2256,(R (R Z5810 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3390,(R Z6742 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u20 Z971 20),(R Z4712 u117 117),Z7638,(R u20 Z971 20)⟩,⟨Z1808,Z5338,Z1808,Z1808⟩,⟨(R Z2556 u117 117),Z6058,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,(R Z6854 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3990 u76 76),(R Z7036 u116 116),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,(R (R Z5502 u63 63) u127 127),Z1963,Z1963⟩,⟨(R (R Z2875 u117 117) u127 127),Z6420,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4260,Z7179,(R u1 Z392 1)⟩,⟨Z1394,(R Z4992 u78 78),Z1394,Z1394⟩,⟨Z2131,Z5711,Z2131,Z2131⟩,⟨(R u64 Z3090 64),Z6636,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4532,Z7518,(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z5254 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2282,(R (R Z5856 u63 63) u127 127),Z2282,Z2282⟩,⟨Z3449,Z6766,Z3449,Z3449⟩⟩,⟨⟨(R u20 Z987 20),(R (R Z4737 u76 76) u78 78),(R Z7725 u116 116),(R u20 Z987 20)⟩,⟨Z1828,Z5376,Z1828,Z1828⟩,⟨(R Z2612 u116 116),(R Z6118 u74 74),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3690,(R Z6879 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4036 u76 76) u117 117),(R Z7083 u74 74),(R u20 Z155 20)⟩,⟨(R u57 Z1244 57),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1990 7),Z5551,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2928 u128 128),Z6480,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z503,(R (R Z4310 u63 63) u127 127),Z7232,Z503⟩,⟨Z1461,(R Z5021 u78 78),Z1461,Z1461⟩,⟨(R Z2187 u74 74),Z5750,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u126 Z3206 126),Z6688,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4588 u63 63) u127 127),Z7568,(R u65 Z856 65)⟩,⟨Z1741,Z5279,Z1741,Z1741⟩,⟨(R u126 Z2382 126),(R Z5960 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3527,Z6806,Z3527,Z3527⟩⟩,⟨⟨Z1054,(R Z4778 u76 76),Z7760,Z1054⟩,⟨Z1848,(R (R Z5407 u63 63) u127 127),Z1848,Z1848⟩,⟨(R Z2664 u116 116),Z6172,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3750,Z6901,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R Z6957 u116 116),(R u1 Z18 1)⟩,⟨Z1114,(R Z4804 u76 76),(R Z7838 u116 116),Z1114⟩,⟨Z1894,Z5452,Z1894,Z1894⟩,⟨(R u20 Z2685 20),Z6264,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z259,(R Z4086 u78 78),(R Z7118 u74 74),Z259⟩,⟨(R Z1337 u74 74),(R Z4928 u78 78),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2053,Z5658,Z2053,Z2053⟩,⟨(R u121 Z2959 121),Z6544,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z562,(R (R Z4366 u63 63) u127 127),Z7328,Z562⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R (R Z5056 u63 63) u78 78) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2237,Z5786,Z2237,Z2237⟩,⟨Z3359,Z6725,Z3359,Z3359⟩⟩,⟨⟨(R Z916 u84 84),Z4686,Z7607,(R Z916 u84 84)⟩,⟨Z1779,Z5313,Z1779,Z1779⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6014,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3608,Z6835,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,Z6993,(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),(R Z4843 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z5476,Z1937,Z1937⟩,⟨Z2826,Z6380,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),Z4197,(R Z7153 u74 74),(R u71 Z328 71)⟩,⟨Z1373,(R Z4956 u78 78),Z1373,Z1373⟩,⟨(R u57 Z2091 57),Z5695,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3034 57),Z6600,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4414,Z7501,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R Z5221 u63 63) u127 127),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R Z2263 u48 48),(R (R Z5816 u63 63) u127 127),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3422,(R (R Z6746 u74 74) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z975 20),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7650 u116 116),(R u20 Z975 20)⟩,⟨Z1816,Z5358,Z1816,Z1816⟩,⟨(R (R Z2582 u54 54) u58 58),Z6076,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3651,Z6859,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4004 u76 76),(R Z7041 u74 74),(R u65 Z71 65)⟩,⟨Z1177,(R Z4863 u76 76),Z1177,Z1177⟩,⟨Z1969,(R (R Z5507 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2884,Z6436,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z428 65),Z4274,Z7203,(R u65 Z428 65)⟩,⟨(R u20 Z1402 20),(R Z5006 u78 78),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2151,Z5720,Z2151,Z2151⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6646 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z811,(R (R Z4552 u63 63) u127 127),Z7526,Z811⟩,⟨Z1706,Z5258,Z1706,Z1706⟩,⟨Z2310,(R (R Z5861 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3458,Z6772,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4743 u76 76) u78 78),Z7737,(R u20 Z992 20)⟩,⟨Z1832,Z5380,Z1832,Z1832⟩,⟨Z2623,(R Z6128 u74 74),Z2623,Z2623⟩,⟨Z3708,(R Z6885 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4044 u76 76),(R Z7087 u74 74),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1270 121),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1996 7),Z5563,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6494,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z518,Z4316,Z7252,Z518⟩,⟨Z1485,(R Z5027 u78 78),Z1485,Z1485⟩,⟨Z2196,Z5755,Z2196,Z2196⟩,⟨(R (R u126 Z3210 126) u128 128),Z6700,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u20 Z875 20),Z4602,Z7578,(R u20 Z875 20)⟩,⟨Z1749,Z5283,Z1749,Z1749⟩,⟨Z2401,Z5976,Z2401,Z2401⟩,⟨Z3533,Z6811,Z3533,Z3533⟩⟩,⟨⟨(R Z1073 u117 117),(R (R (R Z4783 u63 63) u76 76) u127 127),(R Z7766 u116 116),(R Z1073 u117 117)⟩,⟨Z1855,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1855,Z1855⟩,⟨Z2669,Z6192,Z2669,Z2669⟩,⟨Z3757,Z6906,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,Z6965,(R u65 Z22 65)⟩,⟨Z1121,(R Z4811 u76 76),(R Z7849 u116 116),Z1121⟩,⟨Z1899,(R Z5460 u117 117),Z1899,Z1899⟩,⟨(R (R Z2740 u54 54) u61 61),Z6284,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4100 u78 78),(R Z7129 u74 74),Z270⟩,⟨Z1346,(R Z4935 u78 78),Z1346,Z1346⟩,⟨Z2059,Z5663,Z2059,Z2059⟩,⟨(R u121 Z2963 121),Z6560,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z570,Z4380,Z7334,Z570⟩,⟨(R u96 Z1584 96),Z5198,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2241,Z5793,Z2241,Z2241⟩,⟨Z3376,(R Z6734 u74 74),Z3376,Z3376⟩⟩,⟨⟨Z943,(R (R Z4692 u63 63) u127 127),Z7614,Z943⟩,⟨Z1790,Z5318,Z1790,Z1790⟩,⟨(R u57 Z2509 57),(R Z6024 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z6840,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3915,Z6997,(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1951,(R (R Z5480 u63 63) u127 127),Z1951,Z1951⟩,⟨(R Z2849 u63 63),(R Z6394 u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4240 u117 117),(R Z7158 u74 74),(R u7 Z335 7)⟩,⟨Z1378,(R Z4964 u78 78),Z1378,Z1378⟩,⟨(R u121 Z2115 121),Z5700,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),Z6612,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z657,Z4472,Z7508,Z657⟩,⟨(R u1 Z1666 1),(R Z5231 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u112 Z2269 112),Z5829,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3430,Z6751,Z3430,Z3430⟩⟩,⟨⟨(R u20 Z979 20),(R (R Z4727 u63 63) u127 127),(R Z7683 u116 116),(R u20 Z979 20)⟩,⟨Z1820,Z5363,Z1820,Z1820⟩,⟨Z2592,Z6092,Z2592,Z2592⟩,⟨Z3665,Z6865,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4011 u76 76),(R Z7046 u74 74),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1206 u32 32),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1974,(R Z5528 u117 117),Z1974,Z1974⟩,⟨Z2888,Z6448,Z2888,Z2888⟩⟩,⟨⟨Z452,Z4279,Z7216,Z452⟩,⟨(R u20 Z1409 20),(R Z5012 u78 78),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5740,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6660,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4566,Z7547,(R u65 Z840 65)⟩,⟨Z1726,Z5265,Z1726,Z1726⟩,⟨Z2339,(R (R Z5867 u63 63) u127 127),Z2339,Z2339⟩,⟨Z3505,Z6794,Z3505,Z3505⟩⟩,⟨⟨Z1023,(R (R Z4748 u76 76) u78 78),(R Z7746 u116 116),Z1023⟩,⟨Z1836,Z5387,Z1836,Z1836⟩,⟨Z2651,(R Z6144 u74 74),Z2651,Z2651⟩,⟨Z3715,(R Z6890 u74 74),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4059 u78 78),(R (R Z7093 u74 74) u116 116),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R (R Z4898 u76 76) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2012 71),(R (R Z5576 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z6504,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4328,Z7262,(R (R Z541 u76 76) u79 79)⟩,⟨Z1497,(R Z5034 u78 78),Z1497,Z1497⟩,⟨Z2213,(R (R Z5760 u63 63) u127 127),Z2213,Z2213⟩,⟨Z3319,(R Z6710 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z895,Z4616,Z7588,Z895⟩,⟨Z1754,(R (R Z5291 u63 63) u127 127),Z1754,Z1754⟩,⟨(R (R Z2426 u48 48) u63 63),Z5986,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3563,(R Z6816 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z1077,(R Z4790 u76 76),Z7799,Z1077⟩,⟨(R Z1865 u116 116),Z5419,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u20 Z2673 20),Z6212,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3778,(R Z6915 u116 116),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,Z6922,(R u1 Z7 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4796 u76 76),(R Z7813 u116 116),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1870 u116 116),(R Z5427 u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2678,Z6232,Z2678,Z2678⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4068 u78 78),(R (R Z7105 u74 74) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2021 71),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z6518,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z549,Z4336,(R Z7285 u116 116),Z549⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5047 u78 78) u117 117),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2223,Z5776,Z2223,Z2223⟩,⟨Z3326,Z6717,Z3326,Z3326⟩⟩,⟨⟨Z909,Z4642,Z7593,Z909⟩,⟨Z1760,(R (R Z5306 u63 63) u127 127),Z1760,Z1760⟩,⟨(R (R Z2453 u79 79) u127 127),Z5998,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3570,Z6821,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,Z6978,(R u65 Z27 65)⟩,⟨Z1127,(R (R Z4822 u76 76) u117 117),Z1127,Z1127⟩,⟨(R Z1921 u117 117),Z5467,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2812 126),Z6358,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4113 u78 78),(R Z7134 u74 74),(R Z296 u72 72)⟩,⟨Z1359,(R Z4943 u78 78),Z1359,Z1359⟩,⟨Z2068,(R (R Z5671 u63 63) u127 127),Z2068,Z2068⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6576,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z606,Z4390,Z7489,Z606⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R Z5207 u63 63) u127 127),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2250,Z5804,Z2250,Z2250⟩,⟨Z3385,(R Z6739 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R Z967 u84 84),Z4704,(R Z7632 u116 116),(R Z967 u84 84)⟩,⟨Z1797,(R (R Z5326 u63 63) u127 127),Z1797,Z1797⟩,⟨(R u121 Z2542 121),Z6048,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3637,(R Z6846 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3984 u76 76),(R Z7025 u116 116),(R u1 Z43 1)⟩,⟨(R u71 Z1165 71),(R (R Z4855 u76 76) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1959,Z5496,Z1959,Z1959⟩,⟨(R (R Z2872 u117 117) u127 127),Z6410,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4252 u63 63) u127 127),(R (R Z7170 u74 74) u116 116),(R u7 Z344 7)⟩,⟨Z1391,(R Z4977 u78 78),Z1391,Z1391⟩,⟨(R u121 Z2125 121),(R (R Z5706 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3080,Z6628,Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4510 u63 63) u127 127),Z7515,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5249,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2276,(R (R Z5837 u63 63) u127 127),Z2276,Z2276⟩,⟨Z3443,Z6759,Z3443,Z3443⟩⟩,⟨⟨(R u20 Z984 20),(R (R Z4732 u63 63) u127 127),(R Z7710 u116 116),(R u20 Z984 20)⟩,⟨Z1825,(R (R Z5372 u63 63) u127 127),Z1825,Z1825⟩,⟨(R Z2608 u116 116),(R Z6108 u74 74),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3677,Z6874,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u76 76),(R Z7058 u74 74),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R Z4874 u76 76),Z1235,Z1235⟩,⟨(R u7 Z1984 7),Z5543,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2920,Z6468,Z2920,Z2920⟩⟩,⟨⟨Z462,Z4296,Z7223,Z462⟩,⟨(R u96 Z1427 96),(R Z5018 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2183,(R Z5747 u117 117),Z2183,Z2183⟩,⟨(R u126 Z3199 126),Z6680,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4582,(R Z7562 u116 116),(R u65 Z851 65)⟩,⟨Z1738,Z5274,Z1738,Z1738⟩,⟨Z2347,Z5954,Z2347,Z2347⟩,⟨Z3521,Z6802,Z3521,Z3521⟩⟩,⟨⟨Z1047,(R Z4773 u76 76),Z7753,Z1047⟩,⟨Z1843,(R (R Z5396 u63 63) u127 127),Z1843,Z1843⟩,⟨(R Z2661 u116 116),(R (R Z6162 u74 74) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,(R Z6896 u74 74),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z6950,(R u1 Z15 1)⟩,⟨Z1106,(R Z4801 u76 76),(R Z7828 u116 116),Z1106⟩,⟨Z1885,Z5444,Z1885,Z1885⟩,⟨(R u20 Z2682 20),Z6252,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4082 u78 78),(R Z7113 u74 74),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z4925 u78 78),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2030,Z5653,Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z6528 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z556,Z4360,Z7320,Z556⟩,⟨Z1564,(R (R (R (R Z5053 u63 63) u78 78) u117 117) u127 127),Z1564,Z1564⟩,⟨Z2232,(R (R Z5782 u63 63) u127 127),Z2232,Z2232⟩,⟨Z3352,Z6722,Z3352,Z3352⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4648 u63 63) u127 127),Z7601,(R Z913 u84 84)⟩,⟨Z1764,Z5310,Z1764,Z1764⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6008,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3593,Z6829,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,Z6987,(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R Z4839 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,(R (R Z5472 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z6368,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4120 u63 63) u78 78) u127 127),(R Z7146 u74 74),(R u7 Z317 7)⟩,⟨Z1369,(R Z4949 u78 78),Z1369,Z1369⟩,⟨Z2083,Z5685,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6592,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,(R Z4406 u117 117),Z7497,Z621⟩,⟨(R u96 Z1643 96),Z5216,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2257,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2257,Z2257⟩,⟨Z3412,(R Z6743 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u20 Z972 20),(R Z4714 u117 117),Z7639,(R u20 Z972 20)⟩,⟨Z1813,(R (R Z5339 u63 63) u127 127),Z1813,Z1813⟩,⟨Z2560,Z6060,Z2560,Z2560⟩,⟨Z3645,Z6856,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3992 u76 76),(R Z7037 u74 74),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),(R Z4859 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1965,(R Z5504 u117 117),Z1965,Z1965⟩,⟨(R Z2876 u127 127),Z6424,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4266,Z7185,(R u1 Z398 1)⟩,⟨(R u20 Z1396 20),(R Z4993 u78 78),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2136,Z5715,Z2136,Z2136⟩,⟨Z3091,Z6638,Z3091,Z3091⟩⟩,⟨⟨(R u7 Z722 7),Z4536,(R Z7520 u116 116),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z5255,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 Z2285 112),(R Z5858 u117 117),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3452,Z6767,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z988 20),(R (R Z4739 u76 76) u78 78),(R Z7728 u116 116),(R u20 Z988 20)⟩,⟨Z1829,Z5377,Z1829,Z1829⟩,⟨Z2613,(R Z6120 u74 74),Z2613,Z2613⟩,⟨Z3691,(R Z6881 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4038 u76 76),(R Z7084 u74 74),(R u20 Z158 20)⟩,⟨(R u57 Z1248 57),(R Z4889 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1992 7),(R (R Z5558 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6484,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z514,(R (R Z4311 u63 63) u127 127),Z7238,Z514⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5023 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2188 u74 74),(R (R Z5751 u63 63) u127 127),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u126 Z3207 126),Z6692,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z859,Z4590,Z7569,Z859⟩,⟨Z1743,Z5280,Z1743,Z1743⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5964,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3528,Z6807,Z3528,Z3528⟩⟩,⟨⟨Z1060,(R Z4779 u76 76),(R Z7761 u116 116),Z1060⟩,⟨Z1849,Z5410,Z1849,Z1849⟩,⟨Z2665,Z6180,Z2665,Z2665⟩,⟨Z3752,Z6903,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z6959,(R u65 Z19 65)⟩,⟨Z1115,(R Z4808 u76 76),(R Z7842 u116 116),Z1115⟩,⟨Z1895,(R (R Z5453 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u20 Z2686 20),Z6268,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z267,(R Z4087 u78 78),(R Z7124 u74 74),Z267⟩,⟨(R Z1339 u74 74),(R Z4929 u78 78),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R Z2054 u48 48),(R Z5659 u117 117),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2960 121),Z6548,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z566,(R (R Z4367 u63 63) u127 127),(R Z7330 u116 116),Z566⟩,⟨(R Z1579 u63 63),Z5193,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2238,(R (R Z5787 u63 63) u127 127),Z2238,Z2238⟩,⟨Z3372,Z6726,Z3372,Z3372⟩⟩,⟨⟨Z917,Z4688,Z7608,Z917⟩,⟨Z1787,Z5315,Z1787,Z1787⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6016,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3609,(R Z6837 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z6994,Z35⟩,⟨(R u7 Z1143 7),(R (R Z4845 u76 76) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5477 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2831,Z6384,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z329 71),Z4200,(R Z7154 u74 74),(R u71 Z329 71)⟩,⟨Z1375,(R Z4957 u78 78),Z1375,Z1375⟩,⟨(R u57 Z2093 57),Z5696,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),Z6602,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4416,Z7504,(R (R Z647 u78 78) u79 79)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5223,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2264 u48 48),Z5826,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3424,(R Z6747 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R u20 Z976 20),(R (R (R Z4720 u63 63) u117 117) u127 127),Z7654,(R u20 Z976 20)⟩,⟨Z1817,Z5360,Z1817,Z1817⟩,⟨(R Z2584 u58 58),Z6080,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3653,(R Z6861 u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4006 u76 76),(R Z7042 u74 74),(R Z87 u74 74)⟩,⟨Z1182,(R (R Z4864 u76 76) u117 117),Z1182,Z1182⟩,⟨Z1971,(R (R Z5508 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2885,Z6440,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z430 65),Z4275,Z7204,(R u65 Z430 65)⟩,⟨(R u20 Z1403 20),(R (R Z5008 u78 78) u117 117),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5723,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6648 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4554,Z7527,(R u1 Z817 1)⟩,⟨Z1712,Z5259,Z1712,Z1712⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5862 u63 63) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,Z6775,Z3500,Z3500⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4745 u76 76) u78 78),(R Z7739 u116 116),(R u20 Z994 20)⟩,⟨Z1833,(R (R Z5381 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2632,(R Z6130 u74 74),Z2632,Z2632⟩,⟨Z3710,(R Z6887 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7088 u74 74),(R (R Z189 u72 72) u76 76)⟩,⟨(R u121 Z1271 121),(R Z4895 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),Z5564,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6496,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z519,Z4322,Z7253,Z519⟩,⟨Z1487,(R (R (R Z5028 u63 63) u78 78) u127 127),Z1487,Z1487⟩,⟨Z2198,Z5756,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6702 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u20 Z877 20),Z4604,Z7581,(R u20 Z877 20)⟩,⟨Z1750,(R (R Z5284 u63 63) u127 127),Z1750,Z1750⟩,⟨(R (R Z2422 u48 48) u63 63),Z5978,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩,⟨Z3534,Z6812,Z3534,Z3534⟩⟩,⟨⟨(R Z1074 u117 117),(R Z4784 u76 76),(R Z7768 u116 116),(R Z1074 u117 117)⟩,⟨Z1857,Z5415,Z1857,Z1857⟩,⟨(R u20 Z2670 20),Z6196,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3763,Z6909,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,Z6971,(R u65 Z23 65)⟩,⟨Z1123,(R (R (R Z4812 u63 63) u76 76) u127 127),Z1123,Z1123⟩,⟨Z1902,Z5461,Z1902,Z1902⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6288 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z271,(R Z4102 u78 78),(R Z7130 u74 74),Z271⟩,⟨Z1347,(R (R (R Z4936 u63 63) u78 78) u127 127),Z1347,Z1347⟩,⟨(R u112 Z2061 112),Z5666,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2964 121),(R Z6562 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z572 u16 16),Z4382,Z7357,(R Z572 u16 16)⟩,⟨Z1590,Z5199,Z1590,Z1590⟩,⟨Z2242,Z5794,Z2242,Z2242⟩,⟨Z3378,(R Z6735 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z958,(R Z4694 u117 117),(R Z7616 u116 116),Z958⟩,⟨Z1791,Z5321,Z1791,Z1791⟩,⟨(R u57 Z2512 57),Z6028,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z6841,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3939,(R Z6999 u116 116),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),(R Z4849 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1953,(R Z5484 u117 117),Z1953,Z1953⟩,⟨(R Z2850 u63 63),Z6400,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4244,(R (R Z7161 u74 74) u116 116),(R u7 Z337 7)⟩,⟨Z1384,(R (R (R Z4965 u63 63) u78 78) u127 127),Z1384,Z1384⟩,⟨(R u121 Z2117 121),(R (R Z5701 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z6614,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4474,(R Z7510 u116 116),(R (R Z673 u16 16) u30 30)⟩,⟨(R u1 Z1672 1),Z5232,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2270,(R (R Z5831 u63 63) u127 127),Z2270,Z2270⟩,⟨Z3434,Z6753,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z4728 u63 63) u127 127),Z7692,(R u20 Z980 20)⟩,⟨Z1821,Z5364,Z1821,Z1821⟩,⟨Z2593,(R Z6094 u116 116),Z2593,Z2593⟩,⟨Z3670,Z6866,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4012 u76 76),(R Z7048 u74 74),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z1210 96),(R Z4868 u76 76),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1975,(R (R Z5531 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2897,Z6452,Z2897,Z2897⟩⟩,⟨⟨Z453,Z4280,Z7217,Z453⟩,⟨Z1410,(R Z5013 u78 78),Z1410,Z1410⟩,⟨(R (R Z2162 u46 46) u58 58),Z5741,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6664,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4568,Z7548,(R u65 Z843 65)⟩,⟨Z1729,Z5266,Z1729,Z1729⟩,⟨Z2342,(R (R Z5868 u63 63) u127 127),Z2342,Z2342⟩,⟨Z3509,Z6795,Z3509,Z3509⟩⟩,⟨⟨Z1032,(R (R Z4749 u76 76) u78 78),Z7749,Z1032⟩,⟨Z1837,Z5388,Z1837,Z1837⟩,⟨Z2652,(R Z6148 u74 74),Z2652,Z2652⟩,⟨Z3716,(R Z6891 u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4060 u78 78),(R Z7095 u74 74),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1279 121),(R (R Z4899 u76 76) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2013 71),(R Z5577 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6508,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z543 u76 76),Z4330,Z7266,(R Z543 u76 76)⟩,⟨Z1498,(R (R (R Z5035 u63 63) u78 78) u127 127),Z1498,Z1498⟩,⟨Z2217,Z5765,Z2217,Z2217⟩,⟨Z3320,(R Z6712 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z897,(R (R Z4618 u63 63) u127 127),Z7589,Z897⟩,⟨Z1755,Z5300,Z1755,Z1755⟩,⟨(R Z2427 u63 63),Z5988,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3564,Z6817,Z3564,Z3564⟩⟩,⟨⟨Z1079,(R Z4791 u76 76),(R Z7801 u116 116),Z1079⟩,⟨Z1866,Z5420,Z1866,Z1866⟩,⟨Z2674,Z6216,Z2674,Z2674⟩,⟨Z3780,Z6918,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,Z6923,(R u1 Z9 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4797 u76 76),(R Z7817 u116 116),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,Z5429,Z1871,Z1871⟩,⟨(R u20 Z2679 20),Z6240,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4074 u78 78),(R Z7106 u74 74),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4921 u78 78),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u71 Z2022 71),Z5584,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z6520,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z550,Z4340,(R Z7288 u116 116),Z550⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5048 u78 78),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2224,Z5777,Z2224,Z2224⟩,⟨Z3328,Z6719,Z3328,Z3328⟩⟩,⟨⟨Z910,Z4644,Z7594,Z910⟩,⟨Z1761,(R Z5307 u117 117),Z1761,Z1761⟩,⟨(R u112 Z2482 112),Z6000,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3572,Z6822,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R Z6980 u116 116),(R u65 Z28 65)⟩,⟨Z1128,(R Z4824 u76 76),Z1128,Z1128⟩,⟨(R Z1922 u117 117),(R Z5469 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2813 126),Z6360,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4114 u78 78),(R (R Z7135 u74 74) u116 116),(R (R Z297 u72 72) u78 78)⟩,⟨Z1363,(R Z4946 u78 78),Z1363,Z1363⟩,⟨(R u112 Z2070 112),Z5677,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨Z609,Z4392,Z7490,Z609⟩,⟨(R u96 Z1637 96),Z5210,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2251,(R (R Z5806 u63 63) u127 127),Z2251,Z2251⟩,⟨Z3386,(R Z6740 u74 74),Z3386,Z3386⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4706 u63 63) u127 127),Z7634,(R Z968 u84 84)⟩,⟨Z1799,Z5330,Z1799,Z1799⟩,⟨(R u121 Z2547 121),Z6052,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,Z6847,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3986 u76 76),(R Z7029 u116 116),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),(R Z4856 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1960,Z5497,Z1960,Z1960⟩,⟨(R (R Z2873 u117 117) u127 127),Z6412,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z387,Z4254,(R (R Z7172 u74 74) u116 116),Z387⟩,⟨Z1392,(R (R (R Z4978 u63 63) u78 78) u127 127),Z1392,Z1392⟩,⟨(R u121 Z2126 121),(R (R Z5707 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3088 64),Z6632,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4518,Z7516,(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z5250,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 Z2279 112),Z5854,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3446,Z6760,Z3446,Z3446⟩⟩,⟨⟨(R u20 Z985 20),(R (R Z4734 u76 76) u78 78),Z7714,(R u20 Z985 20)⟩,⟨Z1826,Z5373,Z1826,Z1826⟩,⟨(R Z2610 u116 116),(R Z6114 u74 74),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3679,Z6875,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4028 u76 76),(R Z7062 u74 74),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1986 7),Z5548,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6472,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z464,Z4304,(R Z7225 u116 116),Z464⟩,⟨(R u96 Z1433 96),(R Z5019 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2185 u74 74),(R Z5748 u117 117),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u126 Z3204 126),(R Z6682 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4584,(R Z7566 u116 116),(R u65 Z853 65)⟩,⟨Z1739,Z5275,Z1739,Z1739⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5956,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3522,(R Z6804 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z1049,(R Z4774 u76 76),Z7754,Z1049⟩,⟨Z1845,Z5405,Z1845,Z1845⟩,⟨(R Z2662 u116 116),(R (R Z6164 u74 74) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3738,(R Z6898 u74 74),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z6953,(R u1 Z16 1)⟩,⟨Z1108,(R Z4802 u76 76),(R Z7830 u116 116),Z1108⟩,⟨Z1888,Z5445,Z1888,Z1888⟩,⟨Z2683,Z6256,Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4083 u78 78),(R Z7114 u74 74),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1316,(R Z4926 u78 78),Z1316,Z1316⟩,⟨Z2042,Z5654,Z2042,Z2042⟩,⟨(R u121 Z2957 121),Z6532,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z560,Z4362,Z7322,Z560⟩,⟨(R Z1574 u32 32),(R Z5054 u78 78),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2233,(R Z5784 u117 117),Z2233,Z2233⟩,⟨Z3353,Z6723,Z3353,Z3353⟩⟩,⟨⟨(R Z914 u84 84),Z4674,(R Z7603 u116 116),(R Z914 u84 84)⟩,⟨Z1765,(R (R Z5311 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6010,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3594,Z6832,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,Z6988,(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R Z4840 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,Z5473,Z1928,Z1928⟩,⟨(R Z2821 u117 117),Z6372,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4190,(R Z7147 u74 74),(R u71 Z325 71)⟩,⟨Z1370,(R Z4950 u78 78),Z1370,Z1370⟩,⟨(R u57 Z2086 57),(R (R Z5686 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z6594 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,(R Z4408 u117 117),(R Z7499 u116 116),Z625⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5219,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2258,Z5814,Z2258,Z2258⟩,⟨Z3413,(R Z6744 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R u20 Z973 20),(R Z4716 u117 117),(R Z7641 u116 116),(R u20 Z973 20)⟩,⟨Z1814,Z5353,Z1814,Z1814⟩,⟨Z2576,Z6064,Z2576,Z2576⟩,⟨Z3647,Z6857,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3996 u76 76),(R Z7039 u74 74),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R Z4860 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1966,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1966,Z1966⟩,⟨(R (R Z2877 u117 117) u127 127),Z6428,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4268,(R Z7186 u116 116),(R u65 Z424 65)⟩,⟨Z1397,(R Z5000 u78 78),Z1397,Z1397⟩,⟨Z2138,(R (R Z5716 u63 63) u127 127),Z2138,Z2138⟩,⟨(R Z3095 u58 58),Z6640,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4540 u117 117),Z7521,(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5256,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2292 u76 76),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3454,Z6769,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z4741 u76 76) u78 78),(R Z7732 u116 116),(R u20 Z989 20)⟩,⟨Z1830,(R Z5378 u117 117),Z1830,Z1830⟩,⟨Z2619,(R Z6124 u74 74),Z2619,Z2619⟩,⟨Z3696,(R Z6883 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4040 u76 76),(R Z7085 u74 74),(R u20 Z161 20)⟩,⟨(R u121 Z1265 121),(R Z4891 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1993 7),Z5561,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6488 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z515,Z4313,Z7244,Z515⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5024 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2189,(R (R Z5752 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u126 Z3208 126),(R Z6694 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z864,Z4592,Z7572,Z864⟩,⟨Z1744,(R Z5281 u117 117),Z1744,Z1744⟩,⟨(R u126 (R u112 Z2388 112) 126),Z5968,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3530,Z6808,Z3530,Z3530⟩⟩,⟨⟨Z1070,(R Z4781 u76 76),Z7762,Z1070⟩,⟨Z1851,(R (R Z5411 u63 63) u127 127),Z1851,Z1851⟩,⟨Z2667,Z6184,Z2667,Z2667⟩,⟨Z3754,Z6904,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,Z6961,(R u65 Z20 65)⟩,⟨Z1118,(R (R Z4809 u76 76) u117 117),(R Z7844 u116 116),Z1118⟩,⟨Z1897,Z5454,Z1897,Z1897⟩,⟨Z2735,Z6272,Z2735,Z2735⟩⟩,⟨⟨Z268,(R Z4088 u78 78),(R (R Z7126 u74 74) u116 116),Z268⟩,⟨(R Z1340 u74 74),(R Z4931 u78 78),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R Z2055 u48 48),Z5661,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2961 121),Z6552,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z567 u16 16),(R (R Z4368 u63 63) u127 127),Z7332,(R Z567 u16 16)⟩,⟨(R u96 Z1580 96),Z5196,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2239,(R (R Z5788 u63 63) u127 127),Z2239,Z2239⟩,⟨Z3373,(R Z6729 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4690 u63 63) u127 127),(R Z7610 u116 116),(R u20 Z922 20)⟩,⟨Z1788,Z5316,Z1788,Z1788⟩,⟨(R (R u112 Z2501 112) u128 128),Z6020,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3610,Z6838,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z6995,(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R Z4846 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5478,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2832,Z6388,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z332 71),Z4208,(R Z7155 u74 74),(R u71 Z332 71)⟩,⟨Z1376,(R Z4961 u78 78),Z1376,Z1376⟩,⟨(R u57 Z2095 57),(R (R Z5697 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6604,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4418 u63 63) u127 127),Z7506,(R (R Z649 u78 78) u79 79)⟩,⟨Z1659,Z5224,Z1659,Z1659⟩,⟨Z2266,(R (R Z5827 u63 63) u127 127),Z2266,Z2266⟩,⟨Z3425,Z6748,Z3425,Z3425⟩⟩,⟨⟨(R u20 Z977 20),Z4724,(R Z7665 u116 116),(R u20 Z977 20)⟩,⟨Z1818,Z5361,Z1818,Z1818⟩,⟨(R (R Z2585 u54 54) u58 58),Z6084,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3658,Z6862,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z88,(R Z4008 u76 76),(R Z7043 u74 74),Z88⟩,⟨(R u20 Z1195 20),(R Z4865 u76 76),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z1972,Z5524,Z1972,Z1972⟩,⟨(R u64 Z2886 64),(R Z6442 u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4276,Z7205,(R u65 Z431 65)⟩,⟨Z1404,(R Z5010 u78 78),Z1404,Z1404⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5724 u63 63) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6652,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4556,(R Z7529 u116 116),(R u1 Z823 1)⟩,⟨Z1723,Z5260,Z1723,Z1723⟩,⟨Z2334,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2334,Z2334⟩,⟨Z3501,(R Z6777 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4746 u76 76) u78 78),Z7742,(R u20 Z995 20)⟩,⟨Z1834,Z5384,Z1834,Z1834⟩,⟨Z2635,(R Z6132 u74 74),Z2635,Z2635⟩,⟨Z3712,(R Z6888 u74 74),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7090 u74 74),(R (R Z190 u72 72) u84 84)⟩,⟨(R u121 Z1274 121),(R Z4896 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2007 71),(R (R Z5565 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z6500,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,Z4324,(R Z7255 u116 116),Z535⟩,⟨Z1495,(R (R Z5032 u78 78) u117 117),Z1495,Z1495⟩,⟨Z2207,Z5758,Z2207,Z2207⟩,⟨Z3317,(R Z6704 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z879 20),Z4610,Z7584,(R u20 Z879 20)⟩,⟨Z1752,Z5289,Z1752,Z1752⟩,⟨(R Z2423 u48 48),Z5980,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3545,Z6813,Z3545,Z3545⟩⟩,⟨⟨(R Z1075 u117 117),(R Z4785 u76 76),(R Z7792 u116 116),(R Z1075 u117 117)⟩,⟨Z1859,(R (R Z5416 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2671,Z6200,Z2671,Z2671⟩,⟨Z3775,Z6911,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3839,Z6972,(R u65 Z24 65)⟩,⟨Z1124,(R Z4816 u76 76),Z1124,Z1124⟩,⟨(R Z1918 u117 117),Z5462,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6292,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z292,(R Z4104 u78 78),(R Z7131 u74 74),Z292⟩,⟨Z1349,(R Z4937 u78 78),Z1349,Z1349⟩,⟨Z2062,Z5667,Z2062,Z2062⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6564 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,Z4384,(R Z7360 u116 116),Z599⟩,⟨(R (R Z1605 u79 79) u127 127),Z5202,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2244,(R (R Z5795 u63 63) u127 127),Z2244,Z2244⟩,⟨Z3380,(R Z6736 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z961,(R Z4696 u117 117),(R Z7621 u116 116),Z961⟩,⟨Z1793,Z5322,Z1793,Z1793⟩,⟨(R u57 Z2518 57),(R Z6030 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,Z6843,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3974 u76 76) u78 78),Z7011,(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),(R Z4850 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1954,(R (R Z5487 u63 63) u127 127),Z1954,Z1954⟩,⟨(R Z2851 u63 63),Z6404,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4246,(R Z7162 u74 74),(R u7 Z338 7)⟩,⟨Z1388,(R Z4968 u78 78),Z1388,Z1388⟩,⟨(R u121 Z2119 121),(R Z5703 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z6616,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4478,Z7512,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1675 1),Z5233,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2271,(R Z5832 u117 117),Z2271,Z2271⟩,⟨Z3437,Z6754,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z981 20),(R (R Z4729 u63 63) u127 127),Z7693,(R u20 Z981 20)⟩,⟨Z1822,Z5367,Z1822,Z1822⟩,⟨Z2596,(R Z6096 u116 116),Z2596,Z2596⟩,⟨Z3671,(R Z6867 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4014 u76 76),(R Z7049 u74 74),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z1217 96),(R Z4870 u76 76),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1976,Z5534,Z1976,Z1976⟩,⟨Z2907,Z6456,Z2907,Z2907⟩⟩,⟨⟨Z456,Z4284,Z7219,Z456⟩,⟨(R u20 Z1414 20),(R Z5015 u78 78),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2164,(R (R Z5742 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6668 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4570,(R Z7550 u116 116),(R u65 Z845 65)⟩,⟨Z1734,(R (R Z5267 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2344,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2344,Z2344⟩,⟨Z3512,Z6796,Z3512,Z3512⟩⟩,⟨⟨Z1038,(R (R (R (R Z4750 u63 63) u76 76) u78 78) u127 127),Z7750,Z1038⟩,⟨Z1838,(R (R Z5389 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2656,(R Z6152 u74 74),Z2656,Z2656⟩,⟨Z3725,(R Z6893 u74 74),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z194,(R Z4062 u78 78),(R Z7096 u74 74),Z194⟩,⟨(R u121 Z1280 121),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2016 71),Z5578,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z6512,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4331,Z7267,(R (R Z544 u76 76) u79 79)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5044 u78 78),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2219,Z5766,Z2219,Z2219⟩,⟨Z3321,(R Z6713 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z899,(R (R Z4620 u63 63) u127 127),Z7590,Z899⟩,⟨Z1757,Z5301,Z1757,Z1757⟩,⟨(R u112 Z2428 112),Z5990,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3566,Z6818,Z3566,Z3566⟩⟩,⟨⟨Z1082,(R Z4793 u76 76),(R Z7806 u116 116),Z1082⟩,⟨(R Z1867 u116 116),Z5422,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u20 Z2675 20),Z6224,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3782,Z6919,Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41109 ok41109)
