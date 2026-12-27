import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s34204 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 111061009776666) (lf 155653)) (node (lf 3288653833) (lf 8855446045267516456984) (lf 3288653833) (lf 3288653833)) (node (lf 5302214727) (lf 8486466144289054965814) (lf 5302214727) (lf 5302214727)) (node (lf 7584194661) (lf 9371954915616207143002) (lf 7584194661) (lf 7584194661))) (node (node (lf 647185) (lf 954846693215076376) (lf 909828290939273254) (lf 647185)) (node (lf 3691405347) (lf 14227767368) (lf 3691405347) (lf 3691405347)) (node (lf 12544308438262509879364) (lf 1080987063388209210) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 679987) (lf 792714901499052040) (lf 679987) (lf 679987))) (node (node (lf 30238247673875) (lf 963870384875814966) (lf 1071978769453793374) (lf 30238247673875)) (node (lf 69823216705591) (lf 100059853537324) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 1144050653250650176) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 999903577189629960) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 1035947767908483116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772459235) (lf 8265123241897275113548) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 909828289731313684) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3309935) (lf 104464342564896) (lf 1597579)) (node (lf 128654337392778) (lf 14630469676) (lf 128654337392778) (lf 128654337392778)) (node (lf 1712209) (lf 9371981917422762115126) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 9372063005305799114848) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695903) (lf 12214951990) (lf 111061815083046) (lf 1695903)) (node (lf 1499191) (lf 128656551526476) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 119852807815232) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 10066509832) (lf 8121147447) (lf 8121147447))) (node (node (lf 7896026202252887867526) (lf 116553870278667) (lf 8191246189211708604484) (lf 7896026202252887867526)) (node (lf 1441187619047604256) (lf 131948912001068) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701915) (lf 1053958868151468104) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 88521290481808) (lf 1143997876691894296) (lf 88521290481808) (lf 88521290481808)) (node (lf 1477224663142154308) (lf 1080992560946429996) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15369781444) (lf 9371981929517390020684) (lf 15369781444) (lf 15369781444)) (node (lf 3473729) (lf 828750302432985110) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 7453232293481722200100) (lf 13221798021)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 112155286896698) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407411994799) (lf 111058929401864) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940557) (lf 15033491552) (lf 12349472816) (lf 14026940557)) (node (lf 135802102669463) (lf 131955757547606) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 981901273039798336) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 101166075904008) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 1008922874092453972) (lf 130855440597066) (lf 12416393365)) (node (lf 15235375299) (lf 116553870278700) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 1080983764853276744) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162391) (lf 855785093665898508) (lf 3162391) (lf 3162391))) (node (node (lf 15235063971) (lf 918817891968090136) (lf 15235063971) (lf 15235063971)) (node (lf 129207314800843) (lf 100060390490166) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805726941383) (lf 8634085149367948017748) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178833) (lf 999900282413105174) (lf 3178833) (lf 3178833)))) (node (node (node (lf 221195) (lf 3506559) (lf 7305793448880598712356) (lf 221195)) (node (lf 7583703087) (lf 16107044922) (lf 7583703087) (lf 7583703087)) (node (lf 6107586627) (lf 1144026463994478650) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 909831586185822270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 3892674567) (lf 12752191550) (lf 14161207443)) (node (lf 16711622809) (lf 126459138850916) (lf 16711622809) (lf 16711622809)) (node (lf 136354475983000) (lf 1117015860944044096) (lf 136354475983000) (lf 136354475983000)) (node (lf 893021) (lf 855780690384781320) (lf 893021) (lf 893021))) (node (node (lf 1302559) (lf 1117019160485757030) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 1080976068271767596) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348640) (lf 1144040757645852744) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227943) (lf 7453178241490100633620) (lf 3227943) (lf 3227943))) (node (node (lf 3691307043) (lf 1143997876692123672) (lf 3691307043) (lf 3691307043)) (node (lf 44535388872717) (lf 1008906378532159542) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261609034) (lf 9371927891819419615318) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440987) (lf 7674755344256643710998) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 91270202834976) (lf 548883)) (node (lf 162730942431240) (lf 8634112137980363456536) (lf 162730942431240) (lf 162730942431240)) (node (lf 7449731143) (lf 8855419040162426601526) (lf 7449731143) (lf 7449731143)) (node (lf 7315693613) (lf 8855491117547673960538) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187979) (lf 1008889888475185176) (lf 7453340380972290916390) (lf 1187979)) (node (lf 1466515) (lf 15301640264) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509764628) (lf 1117018059967332410) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023603) (lf 909808493555515400) (lf 2023603) (lf 2023603))) (node (node (lf 47832447000599) (lf 9328721978) (lf 107764890763326) (lf 47832447000599)) (node (lf 140200551833775) (lf 1026920777309929516) (lf 140200551833775) (lf 140200551833775)) (node (lf 120410617757850) (lf 1008918473160097864) (lf 120410617757850) (lf 120410617757850)) (node (lf 3252619) (lf 13153894408) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 139648178307096) (lf 14966841503) (lf 14966841503)) (node (lf 118211393151171) (lf 1144034160575987756) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504007363) (lf 8855419052257054507084) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 8191210134026410508308) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 107762877497376) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 15704342572) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 9372062982216054931510) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361574202983892762670) (lf 9371999957110039068772) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1140957193) (lf 524299) (lf 7010555475006696325162) (lf 1140957193)) (node (lf 11437260579116744491030) (lf 117661971955796) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14430134423) (lf 128649974579264) (lf 14430134423) (lf 14430134423)) (node (lf 7986798679) (lf 936833390257324040) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768341) (lf 123154362794056) (lf 114362363281476) (lf 18143619768341)) (node (lf 4765294659) (lf 112155286831148) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 981902372551442504) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 82472767504396) (lf 3244301) (lf 3244301))) (node (node (lf 1008894837821472912) (lf 8412535036313332006936) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 50033081294923) (lf 1144046255204073516) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369535652) (lf 9150666036628746534988) (lf 15369535652) (lf 15369535652)) (node (lf 3211591) (lf 6125057705276382412822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3219847) (lf 93469494558756) (lf 188423)) (node (lf 7449600047) (lf 136351656640566) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 123151745351738) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773452463) (lf 909809596355919894) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 15301640203) (lf 7305793455477668479024) (lf 1204243)) (node (lf 135802505322663) (lf 125358956118106) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430150809) (lf 1117009263874179136) (lf 14430150809) (lf 14430150809)) (node (lf 206716307161204) (lf 11006148616) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50031738740763) (lf 1008923973335646294) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505150531) (lf 126450682888236) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202699579551) (lf 1035951066443415624) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293463) (lf 7231979437793722482700) (lf 3293463) (lf 3293463))) (node (node (lf 12013887651) (lf 1053925882802470936) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478226456714) (lf 981884780365217846) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1108016365720846534) (lf 9150611997831264501844) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391829) (lf 7305766419586253045782) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1269899) (lf 117656804573195) (lf 111061680865316) (lf 1269899)) (node (lf 4362477585) (lf 13690830912) (lf 4362477585) (lf 4362477585)) (node (lf 14295916739) (lf 1080980466318344250) (lf 14295916739) (lf 14295916739)) (node (lf 132507124760752) (lf 13288562758) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1220629) (lf 9328721964) (lf 13154844740) (lf 1220629)) (node (lf 34638576050203) (lf 139653278580836) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398278171) (lf 1080989262411497536) (lf 51133398278171) (lf 51133398278171)) (node (lf 14093884496544902529118) (lf 11811553288) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375612447) (lf 1144050654123114616) (lf 6375612447) (lf 6375612447)) (node (lf 954875284410613892) (lf 1008922871206674476) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101321377) (lf 1117024657037197384) (lf 15101321377) (lf 15101321377)) (node (lf 3408169) (lf 7305631310497920057364) (lf 3408169) (lf 3408169))) (node (node (lf 56628003266595) (lf 8855355973274968883224) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912724082885) (lf 1080963973643829302) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962059) (lf 9150593984532266614870) (lf 131407411962059) (lf 131407411962059)) (node (lf 3211615) (lf 114359276273686) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 96767761055776) (lf 1204357)) (node (lf 58827831861283) (lf 9372026936926361485336) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966989007) (lf 9150593966940080570422) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574827) (lf 9372026973210245202010) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695889) (lf 1080947482513244184) (lf 8191237165519779430438) (lf 1695889)) (node (lf 12416606373) (lf 16643981384) (lf 12416606373) (lf 12416606373)) (node (lf 14295802005) (lf 1117021358502264890) (lf 14295802005) (lf 14295802005)) (node (lf 135255098540210) (lf 792716001010696200) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 84023517546408279781031942) (lf 9060286528) (lf 108864402407486) (lf 84023517546408279781031942)) (node (lf 139650796011678) (lf 1144014369366392876) (lf 139650796011678) (lf 139650796011678)) (node (lf 6241869901) (lf 1080976068271767624) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 936859778536783880) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293663) (lf 918817891967926296) (lf 53330676293663) (lf 53330676293663)) (node (lf 1035941177349128326) (lf 1053967664244621356) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8634112179769926238370) (lf 9150593979034708475980) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506491) (lf 7674755343157132083220) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 8191264183819008819232) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 12214288438) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62127843418129) (lf 117653516058682) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090799) (lf 9150666050922397696102) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731785) (lf 589835) (lf 7231979454286396899370) (lf 2214731785)) (node (lf 11437512784544503480342) (lf 126458065109076) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577650887) (lf 954875276826345536) (lf 16577650887) (lf 16577650887)) (node (lf 16712130791) (lf 101165807435784) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261021641035644936) (lf 139647037456456) (lf 8191264204709729747014) (lf 1261021641035644936)) (node (lf 13356277955) (lf 123151745286188) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 1053959967663112264) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211535) (lf 90169349013516) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 9150404799263056248856) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 963870381587251254) (lf 113813212455107) (lf 113813212455107)) (node (lf 65427854647335) (lf 8265123246295321624660) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408201) (lf 7453232285785140805654) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1368199) (lf 3441021) (lf 96768029491236) (lf 1368199)) (node (lf 16040468655) (lf 13690830906) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360118928) (lf 131948912115770) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9372026984762365821102) (lf 792724801734443046) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5570224147) (lf 15704612970) (lf 8191246178216592326704) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 136354072559706) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950549) (lf 1080981565829988416) (lf 16711950549) (lf 16711950549)) (node (lf 16712122552) (lf 891803990382395400) (lf 16712122552) (lf 16712122552))) (node (node (lf 10404369013426501148682) (lf 1144034161180262490) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 55531042054213) (lf 139646433034284) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371954918371161129118) (lf 1035953265466703944) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195163) (lf 130851279847436) (lf 3195163) (lf 3195163))) (node (node (lf 3020202019) (lf 954846689523990552) (lf 3020202019) (lf 3020202019)) (node (lf 44535388921925) (lf 1053942375476887606) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108016365720617126) (lf 9150666041026793046100) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539285) (lf 7305793441184017317910) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9887652990688889487364) (lf 10201686040) (lf 7010528451209908797478) (lf 9887652990688889487364)) (node (lf 11879694480) (lf 15033172032) (lf 11879694480) (lf 11879694480)) (node (lf 14430134419) (lf 1117010363385823290) (lf 14430134419) (lf 14430134419)) (node (lf 1007735) (lf 765688905285599240) (lf 1007735) (lf 1007735))) (node (node (lf 1243039678253408260) (lf 128652189450284) (lf 13289062470) (lf 1243039678253408260)) (node (lf 11585104751532957843482) (lf 139653412798566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909840411) (lf 1080990361923141696) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388927) (lf 111063023042568) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112407) (lf 10201071640) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839556) (lf 1080980466318344236) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1859683) (lf 8265096220299510841420) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 90169885884436) (lf 3162411) (lf 3162411))) (node (node (lf 127005875364007) (lf 8043744270026546003992) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260804) (lf 9150503894947532996662) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857656139946) (lf 9150666042126304673878) (lf 130857656139946) (lf 130857656139946)) (node (lf 3375457) (lf 7453223280784909303834) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3457387) (lf 12349341728) (lf 1335431)) (node (lf 129204361715875) (lf 589868) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714443) (lf 9150611981338590085174) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324327) (lf 9150621011627589025888) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302663) (lf 360459) (lf 8191246172719034187814) (lf 1302663)) (node (lf 1515669) (lf 119860458373196) (lf 1515669) (lf 1515669)) (node (lf 47834326425623) (lf 1144050653250650170) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 891795194289242120) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 112159246352456) (lf 8191291221909447508030) (lf 118209782145171)) (node (lf 35738356162593) (lf 116553870164012) (lf 35738356162593) (lf 35738356162593)) (node (lf 12839366271999406669900) (lf 981901273039798344) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3547567) (lf 999913472794427400) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884619280) (lf 1035911484024389656) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535120453701) (lf 1053968763756265516) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604253569890156580) (lf 9150611993433217990732) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3350935) (lf 130851816718356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 122056528871456) (lf 11074117765)) (node (lf 3288719399) (lf 116560447045686) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 126450682822714) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203907735759) (lf 9372063014101892137072) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436088337) (lf 14228185172) (lf 114360618450986) (lf 5436088337)) (node (lf 105015777091735) (lf 139652204838996) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 1080976068271767616) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783959) (lf 909815090625380360) (lf 17114783959) (lf 17114783959))) (node (node (lf 101715631349911) (lf 1026932874555457612) (lf 122059079008326) (lf 101715631349911)) (node (lf 13624729795) (lf 131948912050220) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862871) (lf 1008926169741606984) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223))) (node (node (lf 3422904355) (lf 981868287690752024) (lf 3422904355) (lf 3422904355)) (node (lf 129206375243971) (lf 1035927976698921014) (lf 129206375243971) (lf 129206375243971)) (node (lf 13208400242012120989734) (lf 9150566961834990714964) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342667) (lf 96767089967126) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899086345) (lf 3359103) (lf 12349374500) (lf 4899086345)) (node (lf 12819226791) (lf 15033172026) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1026932871938015290) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171728) (lf 11812167728) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12013707411) (lf 16643981323) (lf 130853695766576) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 128657893703776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354475983060) (lf 1035947767908483136) (lf 136354475983060) (lf 136354475983060)) (node (lf 1007675) (lf 882798990016725000) (lf 1007675) (lf 1007675))) (node (node (lf 981871590588432522) (lf 1117015861950873696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 1008918473160097836) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690051105) (lf 1144039658134208584) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178785) (lf 7305586274501646270484) (lf 3178785) (lf 3178785))) (node (node (lf 15369281699) (lf 1026904284635660312) (lf 15369281699) (lf 15369281699)) (node (lf 59928551710789) (lf 918834384642572342) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030211084331) (lf 8486484176279750525014) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490135) (lf 7453376400973216923670) (lf 3490135) (lf 3490135)))) (node (node (node (lf 918813498284261508) (lf 83571943997464) (lf 7305703377987562766374) (lf 918813498284261508)) (node (lf 131953275027600) (lf 16107044928) (lf 131953275027600) (lf 131953275027600)) (node (lf 1744981) (lf 1053962166686400570) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 909804095508938760) (lf 1007715) (lf 1007715))) (node (node (lf 14295441557) (lf 139646432804875) (lf 13557497930) (lf 14295441557)) (node (lf 35738356244527) (lf 136355548954736) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584816600607743361050) (lf 1117021358502264896) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204243140798) (lf 882809985133166600) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805829783) (lf 117657945423896) (lf 10805829783) (lf 10805829783)) (node (lf 47834058006599) (lf 1026938369496236076) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181492323) (lf 8855392030659290234956) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 7453250299084138692628) (lf 3309867) (lf 3309867))) (node (node (lf 1035927981531652230) (lf 9371909843336049639448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 9150539923744552026166) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 8486511200076538052698) (lf 7584194667) (lf 7584194667)) (node (lf 3514795) (lf 999900282681540634) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 7453223284083444187168) (lf 286725)) (node (lf 3288637449) (lf 9371954879332323426328) (lf 3288637449) (lf 3288637449)) (node (lf 6375989323) (lf 9150548930943806783542) (lf 6375989323) (lf 6375989323)) (node (lf 7584194637) (lf 9371972930014716657754) (lf 7584194637) (lf 7584194637))) (node (node (lf 647199) (lf 963853892201398296) (lf 999900283486847014) (lf 647199)) (node (lf 3691405331) (lf 14362001480) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262509879316) (lf 1117015860944044090) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111830139851395718072385586) (lf 101165002031112) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 47830433718291) (lf 1008906381149601846) (lf 15973417070) (lf 47830433718291)) (node (lf 69823216672815) (lf 100060390408236) (lf 69823216672815) (lf 69823216672815)) (node (lf 122060489244874) (lf 954875276826345544) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195139) (lf 12751192072) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 1053962166686400556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789635) (lf 8412697194487219961932) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 936849887495585812) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3342703) (lf 7305793446681575456800) (lf 1335443)) (node (lf 26941055131685) (lf 15033172012) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 8855491097756464660534) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291503) (lf 9150621013826612281444) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695919) (lf 475143) (lf 114360350015526) (lf 1695919)) (node (lf 30239992635415) (lf 131955086458956) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419007622332438) (lf 123151745351744) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800679) (lf 101165404733448) (lf 8523800679) (lf 8523800679))) (node (node (lf 7896026205551489900678) (lf 116557561364552) (lf 108864805060676) (lf 7896026205551489900678)) (node (lf 1441187619047604256) (lf 136347495383084) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701911) (lf 1080980466318344264) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 81373255860236) (lf 3260681) (lf 3260681))) (node (node (lf 1008894837821472912) (lf 819738698957897752) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1477220814650114056) (lf 1117021358502264876) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15369781412) (lf 8855491109851092566092) (lf 15369781412) (lf 15369781412)) (node (lf 3506497) (lf 7305631311597431685142) (lf 3506497) (lf 3506497)))) (node (node (node (lf 882795696851353733) (lf 3506553) (lf 91270471270436) (lf 882795696851353733)) (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 116553870278714) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 958472) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879587985) (lf 15033171979) (lf 7231979457584931782704) (lf 11879587985)) (node (lf 105015642841255) (lf 136353804124246) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 1008922871206674496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957162926262) (lf 891802890870751240) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12416458905) (lf 1035944471588290644) (lf 122059750096976) (lf 12416458905)) (node (lf 8338874188302428700867) (lf 117653516124204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612367) (lf 1117012562409111624) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211543) (lf 909828289194442764) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 981868287690801176) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 918834384642506806) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805726941351) (lf 8855446078252865290324) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342673) (lf 12349259798) (lf 3342673) (lf 3342673)))) (node (node (node (lf 352267) (lf 3539327) (lf 7674737337554715590692) (lf 352267)) (node (lf 4362477613) (lf 16643981370) (lf 4362477613) (lf 4362477613)) (node (lf 102157552558725185994768402) (lf 981901273039798330) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175186128) (lf 909831586588475454) (lf 16175186128) (lf 16175186128))) (node (node (lf 12013756563) (lf 3892674571) (lf 891820490707484740) (lf 12013756563)) (node (lf 136351858475160) (lf 128658162139236) (lf 136351858475160) (lf 136351858475160)) (node (lf 136354475966616) (lf 1144037459110920256) (lf 136354475966616) (lf 136354475966616)) (node (lf 1711434936395595868) (lf 882802288551657480) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214846491) (lf 1144040758250029158) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 1117004865827602476) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457250336) (lf 1080992560946430024) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 6493974571253223391252) (lf 3260711) (lf 3260711))) (node (node (lf 3691372583) (lf 7896125281440327368728) (lf 3691372583) (lf 3691372583)) (node (lf 51132727140365) (lf 1026920777310076982) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288176133265261609002) (lf 8412724221582542372950) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473755) (lf 8191264178321450680342) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 7453250305681208459296) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8855473066865280729112) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 9150566945342316298294) (lf 7449862223) (lf 7449862223)) (node (lf 7315497005) (lf 9150639022727563657306) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187975) (lf 1026904286984699928) (lf 104464745218086) (lf 1187975)) (node (lf 12282388643) (lf 15435874376) (lf 12282388643) (lf 12282388643)) (node (lf 14295916741) (lf 1144039658134208570) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 936830091722391560) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 112155286781963) (lf 7453376422963449479230) (lf 84022336846697872777953286)) (node (lf 140200551833759) (lf 1035927976698888236) (lf 140200551833759) (lf 140200551833759)) (node (lf 999919527894007962) (lf 1026932871938015304) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260675) (lf 909835981346619400) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 819738698689380376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023044291) (lf 1053965465221333036) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007331) (lf 9150566957436944203852) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 104463537258516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3482023) (lf 7453376406470775062560) (lf 872488965)) (node (lf 59926403964941) (lf 16107044908) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 4832362554) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090855) (lf 9150666049822886068324) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731789) (lf 1138752) (lf 96768432144426) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 119860995244116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967038151) (lf 131948912115776) (lf 14967038151) (lf 14967038151)) (node (lf 7986798647) (lf 10334978056) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 125353386082376) (lf 122058944790596) (lf 13745439023113)) (node (lf 5033746499) (lf 116553870213164) (lf 5033746499) (lf 5033746499)) (node (lf 105784551419033653416149022) (lf 1008923970718318664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260685) (lf 7453178237092054122508) (lf 3260685) (lf 3260685))) (node (node (lf 123156108083344) (lf 8486322012608304431128) (lf 123156108083344) (lf 123156108083344)) (node (lf 58829979623499) (lf 1144050653250650156) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 9372062994310682837068) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 6493992586751244533782) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3375485) (lf 828759099465662500) (lf 319495)) (node (lf 11879702699) (lf 139650191573046) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 125351037042746) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017742) (lf 855771897982861344) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1543675923) (lf 15435874315) (lf 7674728336952530599984) (lf 1543675923)) (node (lf 135802505322647) (lf 126458467762266) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950551) (lf 1144030862041055296) (lf 16711950551) (lf 16711950551)) (node (lf 206716307161204) (lf 792724797103849480) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50031738707987) (lf 1035945571099918422) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042021443) (lf 128649974579244) (lf 55531042021443) (lf 55531042021443)) (node (lf 9371954918371161194702) (lf 1053965465221333064) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326231) (lf 104463000387596) (lf 3326231) (lf 3326231))) (node (node (lf 15235113123) (lf 1080947480969347096) (lf 15235113123) (lf 15235113123)) (node (lf 8634058123378647646346) (lf 1008906378532094006) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1108016365720846502) (lf 9150621005030519259220) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424597) (lf 7453340372176197894166) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1400971) (lf 126452897726475) (lf 114360215797796) (lf 1400971)) (node (lf 7583834161) (lf 14227767360) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 1117009263874179130) (lf 14295916691) (lf 14295916691)) (node (lf 16174940336) (lf 936859781019861066) (lf 16174940336) (lf 16174940336))) (node (node (lf 1243006692703223812) (lf 112159514787884) (lf 909835988728627270) (lf 1243006692703223812)) (node (lf 32439015923739) (lf 128658296356966) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 1117018059967332416) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902529086) (lf 104465953177608) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2080595991) (lf 10200907800) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878448541828) (lf 1026937269984591916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025113761) (lf 1144046255204073544) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424553) (lf 7453205263087864905748) (lf 3424553) (lf 3424553))) (node (node (lf 88859811120685952352403462) (lf 9150503878454858579992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 1116992771199664182) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 9150621006130030886998) (lf 131407411962027) (lf 131407411962027)) (node (lf 3277151) (lf 122055857782806) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 882806692772347936) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 12214255660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 9371954895824997842998) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929871) (lf 9372063002007264231514) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302667) (lf 1116976279532273688) (lf 107763280150566) (lf 1302667)) (node (lf 12416606357) (lf 17046683720) (lf 12416606357) (lf 12416606357)) (node (lf 117112082825364) (lf 1144042956669141050) (lf 117112082825364) (lf 117112082825364)) (node (lf 991349) (lf 101165136265224) (lf 991349) (lf 991349))) (node (node (lf 100615582834835) (lf 117656804573248) (lf 7674755366246876266558) (lf 100615582834835)) (node (lf 139650795946142) (lf 4295442476) (lf 139650795946142) (lf 139650795946142)) (node (lf 6510321749) (lf 1117004865827602504) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 999910174259494920) (lf 3449251) (lf 3449251))) (node (node (lf 35736342700049) (lf 963853888912719896) (lf 35736342700049) (lf 35736342700049)) (node (lf 1035945575395639430) (lf 1080989262411497516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 8486529206778466173004) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 111060607123476) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3506547) (lf 111061412429856) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 12214337590) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62128917192777) (lf 119852807749690) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 9372063008604333998182) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288473609) (lf 1138760) (lf 7453340383171314171946) (lf 3288473609)) (node (lf 101717107957927) (lf 128657088397396) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430036119) (lf 963882476215304256) (lf 14430036119) (lf 14430036119)) (node (lf 16712130775) (lf 855771894291628040) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520954929301) (lf 139647305891912) (lf 8781560015069509140550) (lf 88520954929301)) (node (lf 13624713411) (lf 125351036977196) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862875) (lf 1080981565829988424) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 7453232280287582666764) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 9371765728147973521432) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 981884780365168694) (lf 120410416455883) (lf 120410416455883)) (node (lf 13208400242012121219142) (lf 8412697198885266473044) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457353) (lf 91269531746326) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1630343) (lf 3473789) (lf 855785095276511268) (lf 1630343)) (node (lf 11745452199) (lf 14227767354) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 136347495497786) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9372026984762097385646) (lf 101166881873968) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5570256915) (lf 16107233392) (lf 108863462883376) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 139652607492186) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101239449) (lf 1117010363385823296) (lf 15101239449) (lf 15101239449)) (node (lf 1040507) (lf 909818389160312840) (lf 1040507) (lf 1040507))) (node (node (lf 85232590957989897410068490) (lf 1144034161448697946) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 954875276826345516) (lf 55531042086981) (lf 55531042086981)) (node (lf 9371954918370892693662) (lf 1053967664244621384) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3244315) (lf 6493929535256949604372) (lf 3244315) (lf 3244315))) (node (node (lf 6778298403) (lf 963853888912949272) (lf 6778298403) (lf 6778298403)) (node (lf 51132727140427) (lf 1080963973643763766) (lf 51132727140427) (lf 51132727140427)) (node (lf 9076870067985174806694) (lf 9372026969911710318676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 7674728322658879438870) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9887797105876965343236) (lf 83572212203544) (lf 7453250308979743342630) (lf 9887797105876965343236)) (node (lf 16107577518) (lf 15301640256) (lf 16107577518) (lf 16107577518)) (node (lf 14698569923) (lf 1144031961552699450) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 792710503452475400) (lf 974947) (lf 974947))) (node (node (lf 10268876947) (lf 131950455947308) (lf 1071965575314260038) (lf 10268876947)) (node (lf 11585104749883086422042) (lf 131957099724906) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961290) (lf 1117019159478976576) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140203773386943) (lf 114361557975048) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375596055) (lf 10201137176) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1117009263874179116) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 8412670172889455689804) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 7305658332095684329492) (lf 3195179) (lf 3195179))) (node (node (lf 819750800901554310) (lf 8265105198911463276568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114362968260748) (lf 8265096208204882935862) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857655943338) (lf 9372026971011221946454) (lf 130857655943338) (lf 130857655943338)) (node (lf 3408225) (lf 90170288537626) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3539307) (lf 7231979448788838760480) (lf 1597575)) (node (lf 95668988559498) (lf 13690830892) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972615) (lf 9371972910223507357750) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833871) (lf 9371981940512506298464) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433735) (lf 1138732) (lf 108862791794726) (lf 1433735)) (node (lf 12416491669) (lf 123158993305676) (lf 12416491669) (lf 12416491669)) (node (lf 52232641372183) (lf 112155286896704) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 909809593067159560) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782210711) (lf 112159514787912) (lf 114361960628286) (lf 118209782210711)) (node (lf 1441187619047604256) (lf 119852807700524) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1826911) (lf 1008922871206674504) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 13959299080) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972919787536) (lf 1053925882802307096) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 40136939708425) (lf 1080990361923141676) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076771388835266596) (lf 9371972922318135263308) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 84672461881366) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 130852622024736) (lf 13221601413)) (node (lf 4228259887) (lf 117659958689846) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 128649974513722) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203907735727) (lf 12348989448) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5436219409) (lf 14227767307) (lf 130853293113386) (lf 5436219409)) (node (lf 135802505339063) (lf 119861129461846) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 1117004865827602496) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 936836688792256520) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805780631) (lf 1053954472319729740) (lf 8191291228506517274698) (lf 10805780631)) (node (lf 14161600707) (lf 136347495432236) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862863) (lf 1026940568519524424) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178773) (lf 93467883945996) (lf 3178773) (lf 3178773))) (node (node (lf 11208532131) (lf 1116976278525132824) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 1053942375476838454) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407143526599) (lf 9371927890719907987540) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391821) (lf 855785094336987158) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4899151881) (lf 3383707) (lf 7231979450987862016036) (lf 4899151881)) (node (lf 16040452263) (lf 15301640250) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1053954470104891450) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662171696) (lf 111063023394890) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161191059) (lf 16644137080) (lf 882809992917844030) (lf 14161191059)) (node (lf 12416639129) (lf 131956428636256) (lf 12416639129) (lf 12416639129)) (node (lf 123159665344664) (lf 1080983764853276736) (lf 123159665344664) (lf 123159665344664)) (node (lf 1007725) (lf 909820588183601160) (lf 1007725) (lf 1007725))) (node (node (lf 119857371897994) (lf 1144037459715145824) (lf 119857371897994) (lf 119857371897994)) (node (lf 125907840311491) (lf 1026932871938015276) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 1053968763756265544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 7453160227091591118868) (lf 3211553) (lf 3211553))) (node (node (lf 15369281669) (lf 1035911484024619032) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 954863182198407222) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930565173291) (lf 8634058128869695373398) (lf 59930565173291) (lf 59930565173291)) (node (lf 3539287) (lf 7674737329858134196246) (lf 3539287) (lf 3539287)))) (node (node (node (lf 112159850864778) (lf 83572212432920) (lf 96768163708966) (lf 112159850864778)) (node (lf 16107577488) (lf 16643981376) (lf 16107577488) (lf 16107577488)) (node (lf 51132995625029) (lf 1080983764853276730) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007699) (lf 936825693675814920) (lf 1007699) (lf 1007699))) (node (node (lf 14295408773) (lf 100064618348598) (lf 999913478834339920) (lf 14295408773)) (node (lf 35738356244511) (lf 139654083887216) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066955) (lf 1144042956669141056) (lf 122610245066955) (lf 122610245066955)) (node (lf 140203706269886) (lf 891817184522125320) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12819112095) (lf 119856968712216) (lf 12819112095) (lf 12819112095)) (node (lf 56630151028807) (lf 1117010363385823276) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913024067) (lf 9150539935839179931724) (lf 6913024067) (lf 6913024067)) (node (lf 3326251) (lf 93468420816916) (lf 3326251) (lf 3326251))) (node (node (lf 8486322024707295297670) (lf 8265123213309972791320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 9371900852629469298742) (lf 5436465223) (lf 5436465223)) (node (lf 7315742821) (lf 8634085152666482901082) (lf 7315742821) (lf 7315742821)) (node (lf 3539297) (lf 12349292570) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155659) (lf 3506533) (lf 90170691190816) (lf 155659)) (node (lf 162730942447652) (lf 8855464059666025971736) (lf 162730942447652) (lf 162730942447652)) (node (lf 7449731147) (lf 9371909859828724056118) (lf 7449731147) (lf 7449731147)) (node (lf 7584194605) (lf 8634112174264247173210) (lf 7584194605) (lf 7584194605))) (node (node (lf 647215) (lf 963853888912556043) (lf 12349390886) (lf 647215)) (node (lf 1499315) (lf 14630469704) (lf 1499315) (lf 1499315)) (node (lf 12544308434414017740820) (lf 1144037459110920250) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023651) (lf 882786895388639240) (lf 2023651) (lf 2023651))) (node (node (lf 30238650343447) (lf 1035927978913873974) (lf 7305793463174249873470) (lf 30238650343447)) (node (lf 96111964126363120197550110) (lf 918834384642424876) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489244826) (lf 963882476215304264) (lf 122060489244826) (lf 122060489244826)) (node (lf 3219847) (lf 936856480001851400) (lf 3219847) (lf 3219847))) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 1080983764853276716) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789603) (lf 8486484170782192386124) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 12349243412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3408241) (lf 7674728328156437577760) (lf 1597587)) (node (lf 26941055131661) (lf 15301640236) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 9150666024534118629430) (lf 53331750412365) (lf 53331750412365)) (node (lf 110620845065368920025317422) (lf 8855491123045232099428) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7600842271574581133446) (lf 1138746) (lf 122056931524646) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 136353133035596) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038163) (lf 125351037042752) (lf 14967038163) (lf 14967038163)) (node (lf 8523800663) (lf 882790193923571720) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026205551422750854) (lf 117656804573256) (lf 111063828348996) (lf 7896026205551422750854)) (node (lf 175926222913568) (lf 139646432919596) (lf 175926222913568) (lf 175926222913568)) (node (lf 52232909938767) (lf 1117009263874179144) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 6124994649384040972300) (lf 3178765) (lf 3178765))) (node (node (lf 123156108132504) (lf 819738699360550936) (lf 123156108132504) (lf 123156108132504)) (node (lf 1477224663142137864) (lf 1144042956669141036) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 125909249589412) (lf 9150639015030982262860) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522881) (lf 7453205264187376533526) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3539321) (lf 7010528450110397169700) (lf 1105927)) (node (lf 4228243495) (lf 128655075131446) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353741) (lf 117653516124218) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485231) (lf 1007624) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14027071633) (lf 15033524320) (lf 104465416306736) (lf 14027071633)) (node (lf 105015642841239) (lf 139652339056726) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101255893) (lf 1053958868151468096) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 909817289648668680) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635278484) (lf 981902375571374166) (lf 130855843250256) (lf 828750302635278484)) (node (lf 1613893) (lf 123151745351724) (lf 1613893) (lf 1613893)) (node (lf 140202699612319) (lf 1144034160575987784) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227927) (lf 999900281742016524) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 1026904284635594776) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 954863182198341686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143297191) (lf 9150593983432754987092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342675) (lf 1071957876451164182) (lf 3342675) (lf 3342675)))) (node (node (node (lf 614411) (lf 83571943604235) (lf 108862657576996) (lf 614411)) (node (lf 7583703085) (lf 17046683706) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 1008922871206674490) (lf 14430150867) (lf 14430150867)) (node (lf 16175186096) (lf 999903578733396030) (lf 16175186096) (lf 16175186096))) (node (node (lf 14161240211) (lf 9328607276) (lf 936856486981271620) (lf 14161240211)) (node (lf 34638576115755) (lf 131956697071716) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794139) (lf 1035953265466703936) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 891809487940616200) (lf 2089087) (lf 2089087))) (node (node (lf 2214846487) (lf 1080992562758418538) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 1144026463994478636) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401323032608) (lf 1117021358502264904) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309863) (lf 828750302298767380) (lf 3309863) (lf 3309863))) (node (node (lf 6912663591) (lf 8265060162915189489688) (lf 6912663591) (lf 6912663591)) (node (lf 51132458639373) (lf 1035927976699035702) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133265261412394) (lf 8486511197877514797142) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490139) (lf 111060741341206) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 828759099197227040) (lf 1106053)) (node (lf 58827831877675) (lf 9371981900930087698456) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 9371927874227233570870) (lf 14027448523) (lf 14027448523)) (node (lf 1957999) (lf 9371999951612480929882) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 1035911486239457304) (lf 7305793449980110340134) (lf 1302673)) (node (lf 12282388627) (lf 15704342600) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 1117019159478976570) (lf 14295916693) (lf 14295916693)) (node (lf 1859763) (lf 999880487445102600) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 125351036928011) (lf 7674737351848366751806) (lf 84023517438318590189256710)) (node (lf 105015575691422) (lf 1080963973643681836) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321755) (lf 1035940071326974024) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 936857579513495560) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 83567179038744) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 1080987063388209196) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772442819) (lf 8486511192379956658252) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 107762072190996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 108862389141536) (lf 1409359877)) (node (lf 26941055082509) (lf 16643981356) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 112155286831162) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 9372063007504822370404) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288473613) (lf 589831) (lf 909828291207708714) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 123159530176596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716439) (lf 136347495497792) (lf 16577716439) (lf 16577716439)) (node (lf 7986667575) (lf 747685501624123400) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768329) (lf 125353654517832) (lf 130855037943876) (lf 18143619768329)) (node (lf 5570617411) (lf 117653516058668) (lf 5570617411) (lf 5570617411)) (node (lf 105785658228184424395685918) (lf 1026938369496236104) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293453) (lf 87970325725196) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 8633895965198249279512) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 100060390441014) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 65428391780423) (lf 8855401042256591503444) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260743) (lf 7453223278585886048278) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3391869) (lf 7010555471708161441828) (lf 581639)) (node (lf 11879702695) (lf 524346) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670284) (lf 126450682888250) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762366017710) (lf 855774097408770084) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1812111379) (lf 15704580202) (lf 107763951239216) (lf 1812111379)) (node (lf 135801968320663) (lf 128657491050586) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255833) (lf 981902372551442496) (lf 15101255833) (lf 15101255833)) (node (lf 25233924212) (lf 101166210138120) (lf 25233924212) (lf 25233924212))) (node (node (lf 10404224882845061103626) (lf 1117010364392734806) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 46734412161093) (lf 131948912115756) (lf 46734412161093) (lf 46734412161093)) (node (lf 8265145767599913156766) (lf 1117015860944044104) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3490073) (lf 8191246158425383026700) (lf 3490073) (lf 3490073))) (node (node (lf 8338730055520019054755) (lf 1143997876692058136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478159274122) (lf 1026920777310011446) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071983720075411622) (lf 9150639019429028773972) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473749) (lf 8191210135125922136086) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1663115) (lf 10201653272) (lf 122056797306916) (lf 1663115)) (node (lf 7583703057) (lf 14362001472) (lf 7583703057) (lf 7583703057)) (node (lf 14698602707) (lf 1144030862041055290) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 720652908340805640) (lf 974965) (lf 974965))) (node (node (lf 10182981044251920580612) (lf 125353654517804) (lf 936857586492899398) (lf 10182981044251920580612)) (node (lf 11585104751532957909034) (lf 131956831289446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909905995) (lf 1144039658134208576) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093884496544902398014) (lf 107764488110088) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4228112411) (lf 100065759117336) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 1035944469373550636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101206689) (lf 1144050653250650184) (lf 15101206689) (lf 15101206689)) (node (lf 3457321) (lf 87970862596116) (lf 3457321) (lf 3457321))) (node (node (lf 100617059360931) (lf 8412670144302153367576) (lf 100617059360931) (lf 100617059360931)) (node (lf 112713566560397) (lf 1144014369366540342) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 9371981935014948159574) (lf 131407411765419) (lf 131407411765419)) (node (lf 3318163) (lf 130851950936086) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 909828290536620064) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 475180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 8486529194683838267446) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929839) (lf 9150612004428334268512) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433739) (lf 1143997877296545816) (lf 7453376409769309945894) (lf 1433739)) (node (lf 1466533) (lf 116561923440716) (lf 1466533) (lf 1466533)) (node (lf 1761367) (lf 1117024657037197370) (lf 1761367) (lf 1761367)) (node (lf 958565) (lf 855766396733407240) (lf 958565) (lf 958565))) (node (node (lf 100615985504407) (lf 126452897726528) (lf 8191264200311683235902) (lf 100615985504407)) (node (lf 1144019320927797406) (lf 4832313388) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321741) (lf 1144026463994478664) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 13556596744) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293657) (lf 1008889885857513496) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035945575865442438) (lf 1117018059967332396) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13134604257418382426180) (lf 8634103159368411021388) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277119) (lf 114359142055956) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 3539315) (lf 8781559994178788212768) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 12214403126) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750363153) (lf 123151745286202) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058063) (lf 9150666053121420951658) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435957257) (lf 13691314252) (lf 104465013653546) (lf 5435957257)) (node (lf 101717107957911) (lf 131955623329876) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650839) (lf 981896874993221696) (lf 16577650839) (lf 16577650839)) (node (lf 16712130743) (lf 882793492458504200) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094462613) (lf 963882479503720524) (lf 114362497499206) (lf 101715094462613)) (node (lf 14161584323) (lf 126450682822700) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 1117010363385823304) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260687) (lf 7674593209172499939340) (lf 3260687) (lf 3260687))) (node (node (lf 3422871587) (lf 83567179153432) (lf 3422871587) (lf 3422871587)) (node (lf 129206509478091) (lf 1008906378532044854) (lf 129206509478091) (lf 129206509478091)) (node (lf 13208400242012121219110) (lf 8486484175180238897236) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 7453250300183650320406) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1677860873) (lf 3506557) (lf 891813892295540772) (lf 1677860873)) (node (lf 12819226795) (lf 14362001466) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898653840) (lf 139646433034298) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 9372022478413690945710) (lf 855780694075883568) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10134659219) (lf 16107266160) (lf 111062486171696) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 125359358771296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711852185) (lf 1144031961552699456) (lf 16711852185) (lf 16711852185)) (node (lf 1007723) (lf 936839987327189000) (lf 1007723) (lf 1007723))) (node (node (lf 120407194820755) (lf 1035951068658057312) (lf 120407194820755) (lf 120407194820755)) (node (lf 55530505150469) (lf 963882476215304236) (lf 55530505150469) (lf 55530505150469)) (node (lf 9371950412022486253726) (lf 1080989262411497544) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277083) (lf 828744804740546580) (lf 3277083) (lf 3277083))) (node (node (lf 3020201989) (lf 981868287690866712) (lf 3020201989) (lf 3020201989)) (node (lf 59928820162635) (lf 1116992771199598646) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925227) (lf 9372062998708729348180) (lf 1925227) (lf 1925227)) (node (lf 3408215) (lf 8191237156723686408214) (lf 3408215) (lf 3408215)))) (node (node (node (lf 81000834017446539126980612) (lf 83571943931928) (lf 93469628776486) (lf 81000834017446539126980612)) (node (lf 131953275027600) (lf 15435874368) (lf 131953275027600) (lf 131953275027600)) (node (lf 14698569875) (lf 1008926169741606970) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 101164465094664) (lf 974931) (lf 974931))) (node (node (lf 14295408787) (lf 131950724382764) (lf 936859785516154954) (lf 14295408787)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 1144040757645852736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204243271902) (lf 122058139484168) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375858207) (lf 112160387203096) (lf 6375858207) (lf 6375858207)) (node (lf 47833655337027) (lf 1144030862041055276) (lf 47833655337027) (lf 47833655337027)) (node (lf 7181475939) (lf 8486457149184428113996) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 7453232284685629177876) (lf 3244331) (lf 3244331))) (node (node (lf 1035923583015338118) (lf 8486466127796380549144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713499443340) (lf 8486457137089800208438) (lf 112713499443340) (lf 112713499443340)) (node (lf 129207784521898) (lf 9372062999808240975958) (lf 129207784521898) (lf 129207784521898)) (node (lf 3440993) (lf 7453232287984164061210) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3244399) (lf 7453340377673756033056) (lf 1204363)) (node (lf 1053937981793255562) (lf 14227767340) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714439) (lf 8855473083357955145782) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324303) (lf 9150639026026098540640) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695879) (lf 12214255623) (lf 7674755353052736733222) (lf 1695879)) (node (lf 1351829) (lf 125358016593996) (lf 1351829) (lf 1351829)) (node (lf 65426780905495) (lf 116553870278720) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147495) (lf 936831191234035720) (lf 8121147495) (lf 8121147495))) (node (node (lf 6715326495144419672198) (lf 116553870278663) (lf 122058542137406) (lf 6715326495144419672198)) (node (lf 175926223028272) (lf 125351036928044) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034775) (lf 1026937269984591944) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 14898937864) (lf 3178761) (lf 3178761))) (node (node (lf 123705863954585) (lf 1080947480969183256) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120453641) (lf 1117019159478976556) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134604257418382180388) (lf 8855473095452583051340) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3408193) (lf 6051252714582900473878) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 828753601907441700) (lf 11074183301)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298454544) (lf 131948912050234) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203773485287) (lf 12349038600) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10805715085) (lf 14228217940) (lf 855785096081817648) (lf 10805715085)) (node (lf 101717107859607) (lf 123159664394326) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 1144026463994478656) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 999887084514967560) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 1144026464867303500) (lf 122059347443786) (lf 12416393367)) (node (lf 15235342531) (lf 139646432968748) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862815) (lf 1035947767908483144) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195157) (lf 7010555458514021908492) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 1143997876692008984) (lf 11476967587) (lf 11476967587)) (node (lf 120410416439491) (lf 1080963973643714614) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407143526567) (lf 8412724220483030745172) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 882806692101259286) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 7453340379872779288612) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 15435874362) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1080976068271767610) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 111063023444042) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 17046683659) (lf 909831590682116158) (lf 10403111059)) (node (lf 16711622839) (lf 136354475212896) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867253227672) (lf 1117012562409111616) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1007709) (lf 11408850952) (lf 1007709) (lf 1007709))) (node (node (lf 119857170497674) (lf 1035953267681312868) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377182403) (lf 1035940071326973996) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332555735073) (lf 1080990361923141704) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244321) (lf 8191029990041315360788) (lf 3244321) (lf 3244321))) (node (node (lf 125355399856260) (lf 1053925882802536472) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458688525) (lf 963870381587365942) (lf 51132458688525) (lf 51132458688525)) (node (lf 61030076801099) (lf 8855419057754612645974) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359067) (lf 8191246163922941165590) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112159649513604) (lf 918817895927611416) (lf 855785095410728998) (lf 112159649513604)) (node (lf 1466419) (lf 17046683712) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1117012562409111610) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 999876089398525960) (lf 811091) (lf 811091))) (node (node (lf 954846693886673028) (lf 100064618414134) (lf 13960151120) (lf 954846693886673028)) (node (lf 69823350956091) (lf 139654620758136) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 1117024657037197376) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148553160883421374) (lf 909831583300042760) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14966595743) (lf 123155503644696) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 1008926169741606956) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913024035) (lf 8412679180088710447180) (lf 6913024035) (lf 6913024035)) (node (lf 3391789) (lf 96766955749396) (lf 3391789) (lf 3391789))) (node (node (lf 3288653861) (lf 8486484142194890063896) (lf 3288653861) (lf 3288653861)) (node (lf 6376005711) (lf 8265105215404137693238) (lf 6376005711) (lf 6376005711)) (node (lf 7315742797) (lf 8855446081551400173658) (lf 7315742797) (lf 7315742797)) (node (lf 3375461) (lf 8191210137324945391642) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 286739) (lf 3539301) (lf 7453232291282698944544) (lf 286739)) (node (lf 162730942447624) (lf 9371972893730832941080) (lf 162730942447624) (lf 162730942447624)) (node (lf 6375989319) (lf 8412697182392592056374) (lf 6375989319) (lf 6375989319)) (node (lf 7315693645) (lf 9371981937213971415130) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590002182) (lf 981868290710913048) (lf 7231979452087373643814) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 15033172040) (lf 1466531) (lf 1466531)) (node (lf 102762974726246480931749908) (lf 1080989262411497530) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 891794094777597960) (lf 2023635) (lf 2023635))) (node (node (lf 47830836387863) (lf 9060286522) (lf 7674728344649111994430) (lf 47830836387863)) (node (lf 96114251522628260181950494) (lf 981884780365135916) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060489179290) (lf 981896874993221704) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227907) (lf 999906875724562440) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 1117012562409111596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772475619) (lf 8634058123372137234508) (lf 15772475619) (lf 15772475619)) (node (lf 3473719) (lf 7231979442191768993812) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3441009) (lf 8191237162221244547104) (lf 1597603)) (node (lf 59926672416811) (lf 15435874348) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 9372026953419035902006) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332567638062) (lf 9150639028225121796196) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1187857) (lf 1105984) (lf 130853024677926) (lf 1187857)) (node (lf 65424633159703) (lf 139651667968076) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134471) (lf 126450682888256) (lf 14430134471) (lf 14430134471)) (node (lf 8523800631) (lf 909811792090447880) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 119855827861576) (lf 8191291225207982391364) (lf 1253401)) (node (lf 1597507) (lf 4832362540) (lf 1597507) (lf 1597507)) (node (lf 69825364451415) (lf 1144030862041055304) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 7453160222693544607756) (lf 3195149) (lf 3195149))) (node (node (lf 123156108132496) (lf 819738699897421848) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663051) (lf 1117024657037197356) (lf 1663051) (lf 1663051)) (node (lf 125909249589412) (lf 9371999943915899535436) (lf 125909249589412) (lf 125909249589412)) (node (lf 3547567) (lf 87970996813846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3187075) (lf 7453250307880231714852) (lf 73735)) (node (lf 7449468967) (lf 131953610063926) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 119852807815226) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452495) (lf 909809595953266710) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027202705) (lf 15301927012) (lf 8781505959779352690736) (lf 14027202705)) (node (lf 105015642742935) (lf 123159932829786) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711868629) (lf 1080980466318344256) (lf 16711868629) (lf 16711868629)) (node (lf 206716307161204) (lf 936838887815544840) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269787) (lf 981902375839809622) (lf 130856782774366) (lf 1269787)) (node (lf 55530236715075) (lf 125351037042732) (lf 55530236715075) (lf 55530236715075)) (node (lf 140202699579599) (lf 1026943867054456904) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277079) (lf 12349177868) (lf 3277079) (lf 3277079))) (node (node (lf 15235080355) (lf 1035911484024553496) (lf 15235080355) (lf 15235080355)) (node (lf 8634004080183119200394) (lf 963870381587300406) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805189808295) (lf 9371954912317672259668) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375445) (lf 7231979443291280621590) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1155211) (lf 112159246352395) (lf 7674755351953225105444) (lf 1155211)) (node (lf 62126769446957) (lf 589888) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698586323) (lf 1035944469373550650) (lf 14698586323) (lf 14698586323)) (node (lf 132507124760752) (lf 13154345028) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7748434236364146507923) (lf 9328656428) (lf 999906881764573252) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 136354743648356) (lf 34638576115739) (lf 34638576115739)) (node (lf 52233044189211) (lf 1053967664244621376) (lf 52233044189211) (lf 52233044189211)) (node (lf 69826438225983) (lf 936845484885409800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228128799) (lf 1117021359777448042) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964839618) (lf 981901273039798316) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15101321425) (lf 1144042956669141064) (lf 15101321425) (lf 15101321425)) (node (lf 3375401) (lf 7231844334202947633172) (lf 3375401) (lf 3375401))) (node (node (lf 30239724199971) (lf 8486421091800106762264) (lf 30239724199971) (lf 30239724199971)) (node (lf 100344827939109294114947140) (lf 1053942375476953142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288167125515646877738) (lf 8855446079352376918102) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3178845) (lf 8781559988681230073878) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 7010555469509138186272) (lf 1138821)) (node (lf 58827831894059) (lf 8855491081263790243864) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448519) (lf 8486511180285328752694) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929895) (lf 9150666044325327929434) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 1053925884748972056) (lf 7674728331454972461094) (lf 1433745)) (node (lf 1515699) (lf 16107044936) (lf 1515699) (lf 1515699)) (node (lf 117112149942421) (lf 1144040757645852730) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 9932275720) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279848181766) (lf 136348770959418) (lf 8191246185913173721150) (lf 84023517546408279848181766)) (node (lf 139650796011694) (lf 1116992771199516716) (lf 139650796011694) (lf 139650796011694)) (node (lf 6241869909) (lf 1053954470104891464) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 13288128520) (lf 3326211) (lf 3326211))) (node (node (lf 35736342749209) (lf 83567715909656) (lf 35736342749209) (lf 35736342749209)) (node (lf 963883583311200390) (lf 1117015860944044076) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772442787) (lf 8634085144969901506636) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 108861583835156) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 7674755349754201849888) (lf 1409392645)) (node (lf 11068262641749675245580) (lf 17046683692) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 62128917192781) (lf 116553870213178) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 9150639029324633423974) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957261) (lf 1105992) (lf 12349423658) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 125358553464916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967038103) (lf 139646433034304) (lf 14967038103) (lf 14967038103)) (node (lf 17114800375) (lf 792721498568917000) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619751945) (lf 126453166161992) (lf 7674755370644922777670) (lf 18143619751945)) (node (lf 6644359235) (lf 119852807749676) (lf 6644359235) (lf 6644359235)) (node (lf 123710025195735) (lf 1035945568885194824) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162383) (lf 7674584201973245181964) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 8855256894083166552088) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 954863182198292534) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029808136231) (lf 9150548947436481200212) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 6272640665065582018582) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 3416479) (lf 7305703376888051138596) (lf 1237127)) (node (lf 12819243183) (lf 589882) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 128649974579258) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8855513644349823500462) (lf 11006861348) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812127763) (lf 15704342539) (lf 7674737344151785357360) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 131956025983066) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711868569) (lf 1035945568885194816) (lf 16711868569) (lf 16711868569)) (node (lf 16712130745) (lf 882796790993436680) (lf 16712130745) (lf 16712130745))) (node (node (lf 10404368998033136959498) (lf 1144031962157006934) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530505183301) (lf 136347495497772) (lf 55530505183301) (lf 55530505183301)) (node (lf 9371954918371161194654) (lf 1144037459110920264) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3162395) (lf 111060070252556) (lf 3162395) (lf 3162395))) (node (node (lf 1351717) (lf 918817891968155672) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1035927976698970166) (lf 1679437) (lf 1679437)) (node (lf 1108012517094375590) (lf 9371999948313946046548) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490133) (lf 104463671476246) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1155085) (lf 10200743947) (lf 130852890460196) (lf 1155085)) (node (lf 62126769446929) (lf 14630469696) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134467) (lf 981902372551442490) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 747674506507681800) (lf 958515) (lf 958515))) (node (node (lf 10182981044251920580612) (lf 126450682658823) (lf 999907981276201030) (lf 10182981044251920580612)) (node (lf 11585104751532957909018) (lf 136354877866086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909905947) (lf 1053968763756265536) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310388959) (lf 108863999754248) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596059) (lf 10201022488) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 1053958868151468076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709957996704) (lf 8043735291414593568844) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522857) (lf 7010501419716539875348) (lf 3522857) (lf 3522857))) (node (node (lf 127005875298467) (lf 9150539907251877609496) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 8486421108292781178934) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857656139978) (lf 9150639020528540401750) (lf 130857656139978) (lf 130857656139978)) (node (lf 3342687) (lf 7453205266386399789082) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 999900283084193824) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 524332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 8855464076158700388406) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 9371972933313251541088) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695883) (lf 360455) (lf 7674737338654227218470) (lf 1695883)) (node (lf 1515685) (lf 117661435084876) (lf 1515685) (lf 1515685)) (node (lf 52232641470535) (lf 1144046255204073530) (lf 52232641470535) (lf 52232641470535)) (node (lf 958549) (lf 882787994900283400) (lf 958549) (lf 958549))) (node (node (lf 118209782161559) (lf 136348770959424) (lf 111063425695806) (lf 118209782161559)) (node (lf 1144019320927797406) (lf 112155286781996) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6241820749) (lf 963886874261880904) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 1071967769371164680) (lf 3514795) (lf 3514795))) (node (node (lf 10625612834976808763408) (lf 1026904284635430936) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8486466157489704943750) (lf 1144039658134208556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604257418382426148) (lf 8855464088253328293964) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309887) (lf 122055723565076) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 114359947362336) (lf 10000375941)) (node (lf 3288719403) (lf 112162400469046) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192721) (lf 125351036977210) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058031) (lf 9372063010803357253738) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288604689) (lf 13691347020) (lf 107763548586026) (lf 3288604689)) (node (lf 105015777091751) (lf 136353669906516) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 1035940071326974016) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783975) (lf 891800691847462920) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 1008918475777507404) (lf 8781587036667273412678) (lf 10268893333)) (node (lf 15235326147) (lf 128649974513708) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162959) (lf 1144031961552699464) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293455) (lf 91268860657676) (lf 3293455) (lf 3293455))) (node (node (lf 6644097059) (lf 83567716024344) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 1026920777309962294) (lf 120410282221763) (lf 120410282221763)) (node (lf 13208400238163494748198) (lf 8855419056655101018196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293515) (lf 7010555464011580047382) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 909828290805055524) (lf 40133852274697)) (node (lf 16040452267) (lf 14630469690) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 981896874993221690) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 11812118576) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 16644104312) (lf 114361021104176) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 126458870415456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950489) (lf 1008926169741606976) (lf 16711950489) (lf 16711950489)) (node (lf 1007707) (lf 11140382728) (lf 1007707) (lf 1007707))) (node (node (lf 86871821664394) (lf 1080987064931844192) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042021381) (lf 981896874993221676) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 1117018059967332424) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 7231799298206673846292) (lf 3293467) (lf 3293467))) (node (node (lf 6778363941) (lf 1008889885857742872) (lf 6778363941) (lf 6778363941)) (node (lf 51132458688581) (lf 1144014369366474806) (lf 51132458688581) (lf 51132458688581)) (node (lf 61030211084363) (lf 8412697199984778100822) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424599) (lf 107762206408726) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79174300680324) (lf 83572212367384) (lf 828759099599880230) (lf 79174300680324)) (node (lf 131953275027600) (lf 15704342592) (lf 131953275027600) (lf 131953275027600)) (node (lf 8043744303020015894674) (lf 1026940568519524410) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974899) (lf 882782497342062600) (lf 974899) (lf 974899))) (node (node (lf 10268876933) (lf 136348770959404) (lf 999910180299456586) (lf 10268876933)) (node (lf 35738356244535) (lf 139653681234026) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357895706) (lf 1080992560946430016) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204243271870) (lf 1507336) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805829787) (lf 116558433779736) (lf 10805829787) (lf 10805829787)) (node (lf 56629748359235) (lf 981902372551442476) (lf 56629748359235) (lf 56629748359235)) (node (lf 6778806339) (lf 8634031101774372962380) (lf 6778806339) (lf 6778806339)) (node (lf 3260715) (lf 91269397528596) (lf 3260715) (lf 3260715))) (node (node (lf 1035927981061849222) (lf 8634040080386325397528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114362968211596) (lf 8855392018564662329398) (lf 114362968211596) (lf 114362968211596)) (node (lf 1071985919098699946) (lf 8412724223781565628506) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3490145) (lf 909828290133966874) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 8191210140623480274976) (lf 1335435)) (node (lf 128654538793098) (lf 14362001452) (lf 128654538793098) (lf 128654538793098)) (node (lf 16040845519) (lf 9150620988537844842550) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324271) (lf 9372026976508780085344) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433759) (lf 12214255627) (lf 8191264187117543702566) (lf 1433759)) (node (lf 101167016476820) (lf 126457528238156) (lf 101167016476820) (lf 101167016476820)) (node (lf 12618104422856248672326) (lf 117653516124224) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147479) (lf 999881586956746760) (lf 8121147479) (lf 8121147479))) (node (node (lf 7895918115861830975622) (lf 116557292929096) (lf 7453376426261984362564) (lf 7895918115861830975622)) (node (lf 175926223028256) (lf 128649974464556) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034767) (lf 1035944469373550664) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211529) (lf 15972810760) (lf 3211529) (lf 3211529))) (node (node (lf 123705863905425) (lf 1116976278525018136) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120437257) (lf 1144040757645852716) (lf 44535120437257) (lf 44535120437257)) (node (lf 125909316706469) (lf 9150621000632472748108) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 6493974572352735019030) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 7305658340891777351716) (lf 13221666949)) (node (lf 3154468903) (lf 123157516910646) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 136347495432250) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407411994831) (lf 111058526748680) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456909) (lf 14630871130) (lf 909828291610361904) (lf 11879456909)) (node (lf 135802102669479) (lf 128657222615126) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 963886874261880896) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 10737680392) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780629) (lf 963886877550231636) (lf 8781650089261079969866) (lf 10805780629)) (node (lf 14161633475) (lf 112155286896684) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 1053962166686400584) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 96766418878476) (lf 3227925) (lf 3227925))) (node (node (lf 12013838499) (lf 83567716073496) (lf 12013838499) (lf 12013838499)) (node (lf 129206509461699) (lf 1116992771199549494) (lf 129206509461699) (lf 129206509461699)) (node (lf 127008828350631) (lf 8486511196778003169364) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490125) (lf 909828289865531414) (lf 3490125) (lf 3490125)))) (node (node (node (lf 106507) (lf 3441023) (lf 104464611000356) (lf 106507)) (node (lf 1450033) (lf 15704342586) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 1117004865827602490) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792527724592) (lf 1507451) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12013723795) (lf 17046790270) (lf 999903583229689918) (lf 12013723795)) (node (lf 136901614297241) (lf 139653010145376) (lf 136901614297241) (lf 136901614297241)) (node (lf 136353804877976) (lf 1144034160575987776) (lf 136353804877976) (lf 136353804877976)) (node (lf 958557) (lf 101166881308680) (lf 958557) (lf 958557))) (node (node (lf 981871590588432522) (lf 1144039658134208523) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377247941) (lf 1053954470104891436) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348688) (lf 1117019159478976584) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277089) (lf 82473304375316) (lf 3277089) (lf 3277089))) (node (node (lf 1368103) (lf 1080947480969412632) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 981884780365283382) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030076604459) (lf 9150566962934502342742) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 108861718052886) (lf 3391835) (lf 3391835)))) (node (node (node (lf 385041) (lf 954846692946640920) (lf 891813892429758502) (lf 385041)) (node (lf 3959873587) (lf 13690830920) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 1144034160575987770) (lf 51132995510293) (lf 51132995510293)) (node (lf 811059) (lf 9395339272) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 954863185621057590) (lf 14899675230) (lf 1237015)) (node (lf 69823350956087) (lf 100059450884140) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 1144046255204073536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 936853181466918920) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 125354526933016) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 1026940568519524396) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504023779) (lf 9150548943038434689100) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 891813891221798932) (lf 3522861) (lf 3522861))) (node (node (lf 2617548809) (lf 9371927857734559154200) (lf 2617548809) (lf 2617548809)) (node (lf 7449747535) (lf 8412679167994082541622) (lf 7449747535) (lf 7449747535)) (node (lf 7315742765) (lf 9150593986731289870426) (lf 7315742765) (lf 7315742765)) (node (lf 3391845) (lf 107762474844186) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p34204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d243cb83068a4b149c2929271060d48ce9198f74a54b15b40d2439780a60e5a0a9c1530eaa085a951c2450aa2152c1fc849525054a862a88553253f11b428452498c5a1bea3aad2490ea91e5e3f687968f731e643dc529d8e4a1d3e423874ea537032c094810aa53300941b752978226039a94ac1bb03b91dce3b98216a2df01ac8b74735987a33fc1808bd2810f1cd4043526f809649ba949c0c7081e029290dc0c70822029203ad21b00e94a4651882ff14994a3e18c8196a51b1ea43dac8490f694a2e035824b01490f2603683c8a513030c0d15215810e485408643cd80da0f32943c051049a0292941c16d00c24a0a942c4110aa94a0e06782a524514a0610b8007029949fe04882788e731ce4043527d85360b4a93dc491026e138a93cc047025a0432397c72f010d49c69388086905f213c4178682a4ef0b6c16951f7813e02648fb52758ab610f2939c2fd176549c639a8795903e1e52937c0cf02d6018c17482a5029a496c936c7450ea5481e0058087240e1c0a935c7ed0ef149a61288654a4cf013c0c384af023d499606a922ca437486c04347318e62021a904c2e9010e48240a65185810e10e48c2872ea4c70944331473d805a011c058805d0e7a03aa930d243064948460dd9210a4bf011c054807100ba49763908728a4b7033c085421385d2084a91fc051247d49660c09257849e0c4a92ac0630425494e91e820524a31db4420523d8d2648f2927c263064947368e6876aa49b0bf418e524b90ba1e36427878ca493207c3bb52478ef21fb43965245817e09c290fc067017e487a921c83d0f3d1c4638887c28d931b24920c6e31076213c426476d90561db2365c69308b6143c36547178e2e1f3a91fc24d23ed48f634d86c88fbf213c3ef51e784d60c723c5c78b10b6479a41ec83f10791cde39b8086a4771f643fc88608f93213c3e45239863a1c6e38d878aa46f1114334431783020c5a91ac27f06020bba919c0bd23f5216642d885923c11cf639e88490e3d48c65c3852716f548be20980a4a45b013c0c282b902391dce04392070ee51dc64238770a45706cc2d781ea8ec320dc3b04721906e1c82914c049010e4854088522790b61e2a912c56d0351488e05083168e4f212439351718d061b8c8b8882c8ddb1bb4910c6e322e221628fec68323fa1ff290fc03900ed48764248772a4371cbc42387248e23021c38887388e671ccc0434a0f810e0e0c39987ab906e1eaa505ca0b14221864507521980da10340525217a42a021a909d213010d1d1641b8744a42b1d1441b8732a4271cd48cf810aa3f7019c8fd4741908e1d02380c0490e01484612c8051056e07ca907c81f0ea948360b5810aa41721243a852098ea2481e42487308e131d640cc415b80d2056a382c08d04e11c0606780870e5e1cc439987010e0a1c243ac87510e8a06640a7851d0219481606a811c8e8f1d1c40f8762a407065c075875b2403212439e51fd90b620b28cac06b23f91d9603691948e1b1c343b251ff90ba20564278814a3fb095410f415f80d203740af51fb806e01da8fcc08d011e0c5a8fbc1bb03e547d616e86d0a3e7014412c81bb03e920a632d87158e2a20a28f8c69b0dd647be8b086c6a3db10841f8516380d2057a188c69b22c50c3e188809f061d47ae05083128f1318cc37b47198e321e228f4c1c5038e1a42365c4830f9e1b2c38bc7171085479e3cd831ea3cb045c16a51e38d3a1b1a8f0c69b239d471e8e3878a8e2720f4389879f0639477e12f831ca3bb1aa41be849ea3b7062418980a30aa51c6e38d879aa3b309ac5c951d7807207728eac6a70dd9474e18f82ad23a31e6c3c0c85b0f01473e36986eca39b1c4c3cf51378c2e0df489b51cb82120ab2418c8310d051f2e41f87caa3931abc37b474d8e2e1d323c8c7e50ff21e423eec85b0fb9471e42d8838a38b030c13851c38e261e1415651c1893e1f1c3e9c85b0fa546fe34891bd804600942c851bb84aa086a8dcc26f03260c928dbc35f07e146d61dd83f0a3671b1c2af8455907a20fc3fa444d889a024422a51b18d4e0bfc15551af8d2e116424051ad802200941b451ab837a086a8c0c339230146a6036841506720f328d3c41b030e12fc2a651a5812202840d151a380a60e4435e838ea3431eb48cfc81f0e8d467604b809d0051466e34a859d23331b8c400883f10a106fe0df81c10d21465e0298415071d465620b83cca3271abc359854aa323198c3358251231f107c052518d81b611da0d5c17d0a9906960d5808d0349462e2088452a313027c0d35187818609e28c2c8470f81460e1288652a30301b420a83c4a2fb01b4199917ca2ff103c2a7c05306620e422a5c54f0142152a8bec3e9081a0f128bdc40f071d45e6371831d109a213c3ce517783b6076401451758a221b5c1d585fd22e713cc37187dd22e3216c425516f84ae087a8b6c1c3043545ae36b85fd075617928b4c6930d92165c8b3c83b0fff213c3ff51658dae14441d584f8a2c71b2437591619072457e42d8858a2bb1a4c34f86ca82b303940ac515b8d161a1c2e785c904b607ca366c6930d99456634986a10d95455e234846b0051455630282670cbd454e36c827f05ee0bb28a8c50d0dae147422e84f2a29f180c28a83e6a29b099c3028230a297079410246c78d261b1a6c8c42d086636428a4c37d0741) (ReplayFast.packedGroup 6 0x2342964d2f5011a030c0638eb91e224a4c0b1824f047e018c025830d06260a84906919f010e0ffc96652939d36469c778526f801a01da384c7410e1148162c085a0a34f061412792ce9c8318b42f94e3f82c605ac7d24751a14208fc0d980630096410471f80bf0186031c7538efd1d7239e49848f1105d21d44964821725fe0664000921d0e4a1cc421280729c7f3a9c850823f0366018c0259041234e48149848e3f1c823bf475c82e9109e1de497f8751042e0004069822b0e4a06643bb921d00e61454907873110664a4c0a85205847e06cc031804b1dfa0ba40b682d724de085c7448e9b0eea1ddc90e92050ec21e5439882a103d60c1c3108f17261b094413851a7a14208fc0d980630096410498693091dfa39e475c82e924de019c3a882171d3606643bb921d009e155c907873102a20fe4272851f1e26061c8d380a51e1609442048f16a61b42840d98efd109e49bc0668e9b1d1204ce0bc813303413e0642780cd1f014c2e0b6816b1f954c260b6816320394c1e12791c4a60b090c39953038146113a980c18906194bfe17482410e9e1dc497e8007042d4bf6174816d0299486e12781892435463e0c4918ea5f7194c32892f98b0e17d297bc62f01494bd61278270a5e70664039875b8e4e1d6a978d1f106d94bbe16592ed858a1a428c7c25d231d4bae2c085f4a5d31cfc39452e788360e3a93ac22924e9497e01580a924bd435605b802f21a90f861f08072a5cb1f743f8855ea1ab089492f5041a0824352971c2910d214b8608692dfa33e1c2a96ec40f089d4b6e09c81a0a08341041008f14a5b30cc4255838ea5af0cc41b452d5804e0daa969c1bf03b94b463978708a4db0434936814ea59f0ae418652cd87fa3c5c3798f12a5834b0418652cb85d645c2964c14d0eaa085a963d02f07fe0ff481a86f32061153e20e854e9d8b0a6c76252c58de60c4a961c30f061a1ae4960c25d0de94afe2b581a6a57b1ae437a52bb8f4a1b8a3ecc6010f751f163ec87c4a5731cec07552b78fba13ca94dc7290e7e03aa949c7dd0a3e13ca941c7190d054a0606083ef00f149e62138198a4eb00c40d8925f80e2491c10a50419da6080c8208297210148d63019170a4571b8c3d2831ea3e30cdc19a8690a3ab05ec0d0514f8d72216e29c86f490af212c3fb855e90ab0314227485190a2047a3dfc7bf1095214e060807690a31b0416842d7819a213a167c2cf0d120b5a182c7770f2a0c12292c1750a491c060b787008ef309043bc407580be01d2376c6d30dd9213e12092808427018c109484d87fa49d2424c2452505211e026922a8e7b033439e483f80be497a188c6d3062120de0b2929a906b014c949483182ca49e2415c6d92469208e36991f090431b4c8ea405d808e01722f2c6d50bc9179e36a85e68bc71b542f145e18daa178227bc6d709ed13ce36b84f28b331a542cc459b8d2a166a0a6c061029908560318214829f01840a74383809a0e0a038c05f00e10ebe03283ae870301341c04387809a0e1a1c2c04d07090546030815083d7012c0f5411180920442086c0490219043e024810e8217012408543ad80ca0eb2039c05f00e52066217914e890b1a5c24244898d2e1222243c697090d120e34b8482842f018c10b46e98da61ba2176c6d905d913e636b84f889eb1b5c27a42f38db20bca178c6d905e10bbe36c82ee89031a5c24046eb8da61baa2cec6950b39165634a85948b2f1a542cb480d907e20c2400c83f10191f5e41f87d68f0b20fc3c2476b907e1daa3fcc83f10011eee42788348f4f213c3dd477d909e1df2383c8370e0d1cfe41b873e8e5f211c39746ff908e1bfa3d2c7a70f491e4e3d387928eff1e9c3bf476f8f4e1dba3fbc7f90fed1f963fc87e48fb31fe43ec47cf8ff21f3a3dfc7f90f7d204e4158818901f20ac40747bd90561ef23d9c82b0f65200e41588028e1f216c387480990b6204a3ccc85b1011118e3cc8462903f1e6441147ef8f321fba3e1c7990f851fb63f688208fd7207c3f5475f903e1d7a381c8490e051b8e42b86e2909721543714835909a1b8a419c84b0dc520b642986e28fcf21443714683906a1a0a3e2c8330d051c3e41686828a331f9c28c44638f8a118a005c70f00151c2e385800a8e0f1c1c00547038e06002a37fc6ff00154ace174816d04820c12906c0cf00924832932c163256546ee03591baa35701ac8d5517b80a645ea1e2c06d078901f6033807c83e701440f943c780da0f1a1e5c06d079507ee02881fa83ef01440fb41f580a207d20fcc05103f1086e035821a843b01ac10e421f80d6087a8b6c06b22d9088603582208723014c1c8411d809e0472091c04f02450496027812480f3019c03c407b80ce01ea090c04f0241047e027811e82b301a40ac415780d2055a0aec06902b90e4e0298392872b014c1ca438f80a60e3a09ac13524c9465e19c9196a56b1d740cb520582f2013c0999204a5670184066814ca563163401452af8536411a955c29b1fe101de03380768ef3018c17482170ef21fb43969281000201c2940c06302da0ba4955475180c61d7c3ad881f10921ddc3a89280a55b01840b682e9019e09140d992ab842e1de43f687570299496e0b6804b054a496a954c29b20b9054e0308152a54f1b942a55271853641023cbc0390e93019c05e80768a4b149491481110a52)) (q (ReplayFast.packedGroup 6 0x4440a98307092a13942b392a682a3049c1ff84112612031c11f81b300963c4c1748133042e1ddc90782cb025a159c0a884e50a9a12ac7ec84091fce0e161288f32859706cc11f82e9042e1ddc3ca8fa5019e0a940a9830709ca159c37292a2845708ac165808d25e90b2e1158f0b047e06cc0258063024e0f8c21e80d5026a047408f90f7202a43d472e8e5b058a0b2c24a84a902d20ff42ad84b30d221cdc399872f010e43ac2b8926b0f561f043f5839d070a16c41c082170a56213421c832d05d6139c91a443d849e08fc02580631c7e40cc0968fe11d363f8c39787c100b6213432b827287c73c2c09383e307ff035493343e38456093c11f804b00c638fc1f187370fda10f409683130dca1bcc13983ff1fcd10f611f806300961cdc3f6824f06261b943798273206a0ffe32b862687c7093c1f1812d258a0ffa1f1c24f258e0c4a115cf0b047e012c03193090456027c04683e301aa061c2929113203a44541fe855b0e5e1f0402d82750cae10f2292c1b30096049c09985250542048425985c107fa101c89745c1a2760fec89843e39e1608ac98481b30096097c789818b0266146c1f18529825a3f92277c5bb0b821a421f1c1b3047e0ba410b87770f2a1dd43a2902f1f4a0fec06782a502a6044495983070d4a117424f83250f4a1f6a115d309047e06cc0258063024e097c11580d5023a047c15084950d820f8c2929113203a3984731911507fa156c86e87370e5e021c15a84a909661c3493587c10fd61a4488581eb042e14ac2b8839d108e16c417584ef101a10f421c88270c06196a292c23f0366012c1748133042e1ddc9078795060e0544294913c87c7049c933422ba61208fc0d9804b00c63c4c174813304563a6c067812d054a054c2929030845706cc11f8f1305d2085c935872d0eee483c984804b02660fe428d8f17025a3f847248e4707fe213c0a883fb04a2000406984e51fb212ac2aa86ef1e7202fc793877900e608ac1f191729e73014c0528021072e1e2413b4f17836608fc17482170eee1e541fc902f1f4a0fec06782a52056054c18384ab09ca1b942aa4f13a03a04b47e54f0b9f2604bc8194621847e06cc02582e902da04cc10b87750eee1d84907879503d6054418385290c4244fa77ec5910d210ffe7f083ff1fcd3b1606181a09d373f841fe8fe29d13027c0d044bf816a06cc03f90411cd63a9c75c82d71de23a9c11f84bf1d8a3bf225fc4bf047e058c0d9804b024e0ba409992ad042e3a6c3ba87770ec21e5474481b3047e0354785804f07f2031c03380a5030e3c4c2058f171e67198413c4f0b813e094408e8f17054207ac3108306897f3bc478884bf1dfa08fc762d2f5017e3a2673c92751d8912fe0b181b30096049c09983fd07f63c4c78592ad1d3603540c384bf023d0b5e75c8e8902524a4c16b4f2b819e0a9429281529da71aec37a4e6ba08201fc09381b18186068404f8270816b01fc0938ff51da6011c05a9007016204bc09690811eea3ec406a813524ce422484f81b107f2101c84a84b302420e3c15a82c10ee70cf419d86908363401c0b18133000e1c7205aced300fe41040d880b50152427479992330186049c0958fb102f248920d8d08100fe06c484e8771824e4a920d8ced3208201fc0938ff5008e1dc47ba80c323aa030c844927102da06c409983fd034205f484f4771818604ac84092db1f611c760318241241104ce031824105d21dca03fd041214204cc03f8edb01523ce40ff921f208d01fe09990a120823c54054807f1e863caa03fc1331e2a02a47a7813320821c7403f475fa3e20da203fc1331e2a02c4850904100fe487c0ff900280ff3c54850813300fe029c82081ff1ed641740d982e9042e1dd43a2925b243e4b6c7d64751881e0e4238ec24f014e09c2211c25124890b5e77e82d71d1104ce850813308461c7485647238c721bd238fc45b09e51c760ff8297208d109604f870488473b6c099d0a120821d440999001049e108c0b18425238a4052212c423260e469c71f4423847e06cc0258f5b03fe43e417a825f25ea02340638f911e9e3fc4015842324be0174115871d0e3e1c8c3b887270ebe085c039819703321b6421285151cd645e27c8c24f00c61ccc3a291a7061a0a849068fe488474bd4063808d049e3d3c7f884231f22415c8d38fe0a0af033c18692b905421d0441b4423884e108c9794f91a0ce0a6c7c84ff1818640ca7dfc0bf23f53e06027818501493dae90f90569eb7093c9224133826640027a1c1ff243e3fc2390c6b90a721be2099c7512142410409980c3018e1c8488b4f21a4ba01ca390d309047e06cc031804b05d2085c3ba8777243a1c84907875f0e6207fc97e8001019a01747908f430536405493c90f49e87400c93c90669e433dac93c8f90826704cc0b6930926164b6c86e4133a22e4104850875103fe4b3c11f81b300c6012c17482170eea1ddc90e926b0e42483c3af87310e5a0fe40998f2125fa000402e906905363d0c80a807303320f3c2158557089e43d2790d2fd0002033402e8f211ed601cc0cc83cf0856155c2278f908267428411f81b305d2085c3ba874524b61d447ad813303fe3eb414d8fbe9eb73d6c7c092db82f24b6a7adc2d71eb54b3e90f9068a593474418e505da43e41723a8d0a120821d449648ea6a59b190c37a48d18bea) (q (ReplayFast.packedGroup 6 0xeec1fa4f758b4616840208f748f7f14543df8818a627183c2bc85e0a533004494c53118c12075c1318234a61f0bfc18f530b807601f297cc06d00d64be2984c7f9104d4bfe0f29084a5fb15c48b452fba15e3d1c11290c0a5b71f4c25052cf8d5615e48b847898d6e1e22963c2f50ded4b160eb859ca4f317f493c52bf885a196295cc5730d2a45c2959c6b10da14ac6195920690af10bc42b52afa0ce1582956c68b0b4523c6036806b25d6019c010800f11e14aae3e784809273182c49c48f186da0fd2476c06d00d6181c2fe88ed25d623c2188c69306020c42954cf4b0452417a953c06d00ce11141f952a58d261b22951c5750b2d4a4e03680690a66141a49cc06d00d617fc3048938a4eb0eac27951cb88b6120a859c06d00d249d2839c6ad23953ed610683ab21663ed41529072a4f315d410683ab0bcd49d62338508914b229400e8093023a049426788daa4e320b438a8658a4bf204c3c74829905220b2910c82d100616523cac7950bc524ee91086ea8cbb20b438a865c927324ec9758938a4bb01b40358e4092cb49744b2860511e149762fc85ff11e922ae36c91a6914b22844528093003a049408e925d099203fc455525d803a024c0929233117d491e350924691a31e343c148ab8d4209fc34986d900da01ac45e88ab08b6143c17b82ad0f061e3441787bb22a615c42ed88d0a387470c42f525ba4820ab2923c2ad0d8e490638c8844a46b114c1f9523380da01a494f47178e2e120a912c7151059398673087e6a43b3d8424052178d261b1c41d92158ffe1eec33c8596a41b094c0e181f4a41309348b151d58da617fc30c87bb10ba44ea8d3c5ff041a20cc91382eca30707240e58690a2c706ec0fa5161880a0cac2d78386a27f3f641e64e6d815a02dc736513b8d461baa899c0c3226305ec052512f818605f40525117883a0e5288ac24b2355444e012901d22ae03f2885c6011fdd216642c8838a1eb459c36344bd88de12f419e8690a1d715d42cd50dd80824bc2850c353069a24aa84fc6932482456284ec26722f1425632d90898e2a2102158c41d0de90aa61548677056116ee255833d0dea16ec1c85081844a42023bdc81f0ef54206038924724a941a612c830ca0cf1fdc425505d84b207ca82bc24f0619411e0719162a08305ec1865035811e0c32818c049242940be020802890b70c34187825d10b540ae29c830ea03b162480ac6bf0d21402e0bf80dd0249401e255900388360e527d2c4151f493d767ae84ab1eb140060b29217021d3fde0c0825506191fd628987f50abd09ee262836884e709ec04782729feb0c048ac9161239d3fc6228856e9fdf15cc2cb4fe788b2120a7f1c7cb10bd3f8635a86d09fb311b42824fcb8c221baa7d8c34509013eb612b91aa9f4b0ce41c843718ff2205a1b3c367002a0dc27c8c82d0e2a197a7bcc0c100f13dd619983689ed70a5c2d14f618f9e212a7adc3bb02a11dd62fd87749e9f1f243ff85950cfa12027a1c46709253ce617e82f09e67119c795c35f09253c9e36084c29e2f1b041694f13905a204c2f34f0b8d16168c2d08041066a0da276dc285053d3ae61af85a69d4f035c0ab4e9b8a36141273cc5810bdd39ae1dd85029cc716140144e618f96120a72ec83b0d8d1fd63f987f50f9220f424186750d8d396e2c285830051392623385029c8f1a1c28145e580ca018c2fc85e489f3143c27c4e3f8c760292426d243063d211e2108835831a15ba3f1c25d0c9d1f063e085068fb70d141f847c18d0e1be43dec18100fd1e56409882c8ef316042d147778f7a1f8a3bac06500c61cb23b8c83d102d1d6e3f0883d0d8d1cde208844b01491cb62ba85e68e1b106432744f988b613e218bc255062d189e35c86fc8c43019c05e80a48b830cc41c745b187920f3419983f68a53031495f45258e821c9227ec5870bdd139e12886610826193a25fc01722c510f6236850287c705fc06e815685af13f40ac422b8b0e194210bc0710eb606620c5c0e302ad054e0b882a502150546236852f0a0504d625781248267035c05ac17702ad01fe0ab815b01ca140a02ad04100fe01548398edb016a402c09790ad02663de205ad0ad1db602d4099c1ff255d02d676d8f7902563ed406192da80ab01fc09980551d4e04d409980b500fe41040a880a71d7202ac8fd8e7882a306cc16b4135826a1dc403f4135826604d405c8f10826b39ac75c4133816a01fc25f8e6b02663fbc7fb812f1ec207fc95541339cd612fc03f8f0b0266054409a90f882a314a48194133a08201fc05a84bf1cd6054488b812704563c2c0a980a10316035498481b3009604cc10b82a1024212cc25a83e3087a102c2039132887b44c4204913e87c7198437c80a1013e4bea183c0c704f1054e98481b30096049c0a980d5023a047c1508307026643740ff92a8860f0fe410b91150966101c8854217847e06cc17482170eea1ddc3b0879503d60c1c2d586e50c4219848c14153a612031c11f81b300963c4c1748133042e0fe4935872d02a604b47f1840b080e3f9c7ec82510cc220d403384511e4e0f3c015807282a70ba411f81b30096018c7d28f2b206105467359309208201fc05a84bf04563c2c0a881871e260f8c0a943ff8cc2114a1f1c12d030e3f92165c58f2561054e0d9823f05d2085c3bb87950eea1d147d280cf054a) (ReplayFast.packedGroup 6 0x3c0a0d4c39d06460e647848e751d1e3f7c83c8099011621e40d48ebe9ceb050424884e290f3059427280cb106a0434755874309fe1ed443c8f1490d701441ce8ed71fbe108404e80990aa6138426c81270282050c7478ebf019605943fd886b1e061bcc331486b808a0a9412292130fe20df443547fb8d6e1fea0d4c1430351245694683ac92270bf48f048fb8532124a43cc32b075912fe04c84be90eb0a94909486980e64ba4076486780be01944338e7507da3bc23f8d03110d213244324757a1c63bba191c3230132022c0278879024e06a43ab84c71eca21d447d8929206e247c81685130fe61fc43e4915f12262454746853f124e3af48e5491592624d144104913824e40dc04c808b03523afa47dc0990116049c0d489151d7e3f7c0948f551d1d21d604c808b024e06a447e88fb122a3afa3abc8790eae21d448981091d0d40fe8e89340a05b144c2b049138eae249243ac7570132022c43c8127035240dc0278fa68eaf02640458879024e06a4191809d00a6014402790790eae154c48a8ebf10ea3f7c08488fb1226173c2e8868d0de60b627efc04f1d412456029804f073a3f7c096902c9227244c04c808b024e06a402d8ebf032a21d44aa8053207d244e0298913122a016c81fc37d1e1d21e643682e1207e027404d8099235247449a08315126223f4488887905fe133c2a990dea3530b8443c51478c124b12743cf6511f93a1674383991d09438e1ce839f21c541e60299039227140fe19186d10eae4d0c81cc39d1e393d9635a82dd2351258e02980511da223fe81f820320f11d5e04e80990d661d5a115c5cf045617423abc6af0aa50c8e04e8099009e0c8c47f812712c6154c263894b0eae3d5474f8f651d06013c7d0c1291d253d960278e9f1d613d5600b800d01f93a7e74f812d025e3d5274fcf6502563e823abc8ff024e252c02787571d3e04bc75ec12b1f4d3a7e47f812712960a643ab8f6d009e229a3abc2991d1e049c4a58e9f0136022c13887569d3f013c0948ea092c723fc74f812712963a3414c89629d3f23fc093804f12963bd47e0812d202d3a36746812d2071258e0278e9f12c63af2746c04f1fd5258e0948e8c9297026404581a8920b429489c85af228d23fe43682e1099e135419193412566252c47f890492970c8c959934101320274267855309aa026c9a1831521be258c9a286ab06fa252a9a2c93105fe24424b1c91505fe258a4a5c099013a154c028894f1292252c49f85130abe1fc48af86e90b5e42929a1c05321dd4d0604d809900a2013c18982cea67f0bfc4109333863a4cbe3d28862920707f477448fb9206065447d5037925221e40ca8910914f04b40978f5e90eb25240ca89128ff7014c02886330ba10c8e67b83228ac742041b643238646229c436819511810c8e04c808b0352027481b84530ac60c8c488932f10e9158e9998888864740dc2b187fb0f4a0c8a999c929265f016c75f432380a23afc804875704020c8c33092ed85ea47223abc0510eae3afa935c1ff20d5483e0ca805b1d614776446887906fa220a8e9c20103fe412a8e8c6af0da146a6028804f050a0b5267bc6af12030b8436848ff91fa240c4808cf711fd469e0ff8f1aa103014c02890558afe173a7c0c0531dde07fc82a47c58d521f148ee4cf78a2611648ee855f0fa61fc21f0c01303e5084e0b5816d23a505be8e8831e815f02bc0b784f107c24a741094cf1883a0e423dbc5870bed1d5e808820120111cae19983c4842703340a7414d8d761bda003d1e903e5000e1d786250fda1eda000c2e9044a000c0a68001000e33c2001c757241e49ac3958213000601c2678c237210133460b580cf0221308e23788f386821a4242dc23f03d520d60b580cf025249b2409c1950f1f213436642c594c21a74576932f229e0b1431e8af2858b1e3c997872105ea1a8433b86710d26469c586932f0e4219dc349867105ea1e3c8d3914f0d3a0b143238b9a858b4cbc39086770d2619c417a878f234e23d434c932f0e4214e48a7825d058a1754185864f102619dc349867105ea1e3c8d3860d106a2e149998b60906b20d422388f3014920d62b783f311e61882409c3cd2352162423792ed09850b163c7932f0e42453c12e82f50a7219dc33886931fb2051c0c082ef0f1a1e7440991a7061a0b142b7818d063e2ce2409d32f229e1a744098cf10c7a33da409d32f0e4214e47ec818105ea1a6441a885a8f1f4cbc39082f50a721a7434f86a10cee19cc37084c5267213947ec814705de1e3c3c688130f3a33446118835858a20d418f42c5a65e1a64949846d0a723f648a7815108321c840c0825d058a130c98c8053067218f40528447078d0b16997914f08321c8412e8699058a3e04223933d8d224cee20c85e906820f1a99ccacf0a1e2ad299bc46d266b19dc33985050a06051c1d382ef24be17823c8c5870cee19d427e85f1074e082c279879105d94cce3388673075617f4998c82d10261782997c69f15814cb608f82d8a657051c1774cd199a2453c3068cf10c7a33dc61e85e3041a2ce2611d14f0c1a3074604863d02a2308c1d385e0a65301440fa801f01494c9e41d87ff0b294c9631993238d6e1bd2990c465263f1b0434853178c0e4c5a98ec351263715d42ca531988da140c7d284c2a62f0d3c2ca4fad8b024bac7d685eea62b)))) (q (q (ReplayFast.packedGroup 6 0x21a243cc5a110cf1a2c249485980a63c3a3dac46509251eae02987a99d6a3aec1cc8eb68e233c241cc8f1a8ba30e6476a43ef9cf60e6473b43af9dc60e6477341e380be08e40568738800b001477b800503c509de1cc8e9c83c70a64747400580a6014400281e310b241fa0f1c00500a6078c7bf829d1f01078e02982991f1d05ae2bf85a0802f21043664005800a014c73a800507360a647c640098a561fbc3a54005802e0274045804f00360034004800506d212440b5839d1ebe3e5424d844f04f6134c2b68883025a3db20b5c01b001a0da42488e8e800b00140b5809b011601442e881e31d1e3e547bb8445040209dc7be41e38012005c02781e309363d7a0f1c5d1002e002474783cf080e02740458051009e3e547bb8f5f07d20fbc22981731f263c8c19583af22c2078a1d7c0a900ca01447bb809b008a00643d487ab0f6a1ccc1d7823f0baa08747bd45d180120e74747443b8e2210ea25fc20d22a50cb630b85b28353014c027868b0d0a130a004c00502d61742002c4351dee005c20380090036003425f836907de146c04e808b00a2013c7c28fc3210a3d1c0b9849b015206a4229800504024302002c051210a013c7e1801b001a0da41f490f9008a19848818f55048e458409380048353006c006836907d20d147aa81a9099a135c283893f129a251419686cc897f12447c2400980a600242488e831efe0e747c14009a1fa005c43c851b073a3a0c43e8eb10172156c2b7887d1d62013c749849b02e6006c0068369079e219c71e8e3b00a23b34203804512923d540d48127099e3a8c25f8959019e002408688230a5b1d2c3f7852c90f3014c43c90ec90fb04fc48a487980a621e4777485985323dca1c3c09b01320c32197c25f0402258a153c20b22a506de42c923c802f0cbc1538017036e159c14c8ef4836f0a9c00b81b7070e0e6443e81411ded21f614c89151dd90e1e153801710f906de00b8053070e3bba00bc32f054e014c0288017068a0e7c1cd81b7119a425c0ff829b20c506de0298567053243ba00bc32f054e005c2b381b7028243f443cc0530baf0e7487841b7865e0a9c00b856700a60e1c48a90e321c9005e00b81b7073a175c43c891589223d5243cc141027e405a2ebd1270ada409a0dbc053224243bc0b5c491036d005e0298017001a05ac890887921dd05ae2eb839d122a05ac248912a82d705ac87381b782823d520b5c0b100a2013c022801b001a0da41e783e907de3d540a081a91ff2420c7e090f71e8a033c0b581b6922b005c006912721f621e6248814101f9175e00b800d024e175c24880fc8baf014c02785d7073a44847e8856910f1175e2eb91271fa615a409690248baf159c2b68fd5025a409a1c3c299054d0cbe2eb88c0865b143c41d87c909110a9e2e885d7013a022c0288e8f073a0e6c7ca8f8d1eee3e5c2b38453089e0f3c1f48f93122a25542d781e39d1a3e620dbc40103c506d60db81b50e1d00262d782470e661eac1c38009065e0cb491482a705461eb6363870f1071175e2ab85d712863a3a002c7ad0f56467c39980050219250e2ab82990bae250c14e8ec09de315d42fd859692bb1b3444949438bae027404580511286114c4ae866112053af62bf85a292bb25744b0c09b011609c24aec943013a022c33284529207240c76b4943834621f614c8ef28feb15fc2d345dd8ae616522ebc87d0532068c191809d011601442e8839b1f2a3ddc7cb8f8d08a6113c1f48657079e3e4c200832b122a3af47cc82470b5e000c4b085d70bba1fd4366894310760d7c3ff859512b93af60288f771d1b19841008f7c922b0cac200809d013216ac3fd85530aa212542728915070d17460298f8e8b9b174434285cc9297050c4a5487d90fa3e12743cfbd025a404a73ad0e911af0e6c87848cda1da231e1cd90e490fb014484281ff053a41620d4c0991d4d068e0d181a9086b014c87841a38352014c02781a3118e3f720d1c1a90532014c0d18f8e83c7017c01580730e521c943a2872f03c6042a213c08b24dd068e0d18323086a10ac0d4842710fa136423c812700a600b406588c710d23d3402880532132026c100924521a1231e21381a3064610ac14c84d9073e108404e80990a9a22d42338493011600341af807707e60eec46b88c7119a1b342ba85fb264d21f60d1832309c11fc63408677093d068e213839f03520c8c029804f0fe2049c0d1894b1cea3f4443cc12d2045068e3f88127084e06a404c808b009e21f40d1887890fb04bc0968f5c90f3014c0278fa302563da23f8c427073e06a402980510036003400c87f110f2132443e836d211a07fc0ee906090fb21f41cf8053224521f6029805120f2426c25684a503fe41942cf92e290f30e7c0d4842b08660c8c449887d0d9a20ec42088390ffe203c8af88791116138c469c4651e5521e644888d3111a21e43068633112a1a6c37448d38d3a15cc2db81ff0b3121e602980510d7a174c2b885870b2a17ec447486b877617ba3f8c14110d912fe15282452001109e0298f0f035310cc469839d084e10ac21a84210646027404c805120f23bdc7ef8ed710d612543f884e3024e06a42a88663097e1bcc75588491e051fc6191907910d60e7426483991e123f7c73a8e8f019612540288ed70842027404c866312963afc0b281290fe206a412285510de6) (ReplayFast.packedGroup 6 0x4a4449808509be125443f801b001a0db4432816500f20d14065832f0d8e20ec42088390f921ecc8af819b112a473c3748409049240c405883a48337014c02786b90a724204261931908ae221c2878480810b021403c8019065e014c02884c51d260d7c8ee849b093a222c2e6860d0d8e210441c871522be1ba444a87fb1122180432c408580320cbc0298051003600341b4836b04f6134474991dd1126126c24e85cd2102183435b8895010347bc374407980321c9419780050036003403c8129127e2224040836b04f647742bf8f6a8103001403c8129003224fc432832f073a01441e78ed70102020e094823901090206197839d000a04a40b280b9127e020473f809b248a3ba2040c02f25e501e61978019073a026404581a11d7d006600c801b001a020c2698369000a0cbc392827900f20204210842707e5021605c816507f6032c0228759010a10ea076c7130d99020e0418725028609e475f408584d6066a041c005065e1c9413c801900f22304040c143024e032c028804500360034040805f005e02147888ed51d76100419581650156020c1e7836908f2134c26a80ed0e5e1cec3a086ff03ce20da042c0810286049c0228435079e02140418ebe8217419c2b2408580a23b5a039c72700e5020e017805f0196059405580851199020604089631cfd02060a18ebb01022584773408182ca3c44200806500a23b5409380cb008a02dc11c921305420a941c38efe80f3006413c87250286049c002832f013a022c00d800d0102020c1b483c5078e11e426984c90346042c03c8e7a83470cbc18c8937126a126c0d1431980a60144215842d1292255c1be8955032f18ac2e6410b805e13940658ebb02ca03b439d87410e9e38ec0a78f1909fe3aa2041c9610105021639487270e8a20c4086808506ea042a041c01907da09e4041805f1cfd020e13c872502863afc00c83ed079e020413c8127000a032c1978051008a05940418e7b1cde39cc05c893f04721d640cc408382ca09e4093800501960cbc0288045005e02ac48a92f30e4e24fc4188ed504723b9a040c3e90869006613c87250286049c00280cb065e02740458051008a25841d780190f56020c75f8165032e113c1e783eb01023b3c7718e77047202dc48a87271061020604e808b089e0fac1e781650196011419480330632021404088310e4e233473f4319813a022c22783eb02ca032c0288045063239bc7398239016e3a8c9094319813a022c22783cf00a201140858ed6832f049c0a180191d7e032c2ab856709a6065c19480330e0605941e783eb0632020420392f31cf90c66028804506323b2c0858e72863305940658051016e4bcc73783ef1cf9065e0b280511d9e3b8c7838239016e126c20390308107032c022819706522164042808301021d647818ee9251e3afa0cbc0cb00a201147678eb51dc63be411c8165016e0c643ac81968f570cbc13c801912c21c940a18127000a032c02880450f563c54200832b10b23b3c75a8ee31df208e40b280b710e921660658051008a21647568eaf1d6608e40b882a52426109c736485981960144022816510b23b8476582a5048a484c05584271ce5216601980511dae02dc0b280450472216439947ab8f561c9245ac165016e40c23d5c2db070d1c0e45c834d11690fbe0b9849b016e08e4818401980be018c04d8019084e086c73843af84f20cbc1d7805f07dd0ebe19782790ba225841d782390e4a050c3d580b702ca049c00280cb008a20c475280451e0a0ca40198703035e0a5c76348318e8620c43984ea5865e09e42e88961075e08e439281430f5602dc0b28127000a032c1cc893f1db20c6477c8ea503313b6611c80b702ca011400c819b0eba1d643a2806302a63b648dd8ef887df109c1f74ea582ca032c022875d0eb21d140318061106e3b6475282a11fed1cbe06590310e5e125439d8ef48eb31d743ac87450e5e20c61bc810c8ba301442e88ece84f309e4392814300a240244b082790e4a050c1009010886b0274045801b001a113c269836884f33cd4197839b000a049c21a820104f2109c04e808b089e0f3c100802d10621d0c39388cd12c23cfa418c09d0116113c1e78045019620dc418815305420dd41bc810b070e3d2a13cc165016200b4093801b001a155c2b384d3084e1c241b483cf088a4bcc04d808b04f23cfa384c16501961c2471d912a886b02c479a832f073600140168127086a134c21385670aae059400280cb065e014479b90910e1238ea79bc567000a0cbc028801b001a0da41e780cb1e6e429446685251c7510d601680cb013a022c028844f079e109c21a8f369deb3bd40764f35865e0e7402890a304020e744b090d69e5f258410090ca9e473cd40ff8f2e9deb11e426c4eb78f921202751c2a1070d3a7623b86908f471fdc3d14e93898a134c4414e8d89a60682392ce8d1ded042e017805f0196059446680ab0e521c943a287070e5e079c0854e8d80a242141008961218138f624d88829c7705cc24d810c92c70034940495984ce0c924a5c56d12952536891839f226924fe2ab893e918324fc46048598e8a032c41b81e10e0d10d694d88cc865f2164029843512c20a5c1978963128707fc827493f8ab6068a48ac02f119b02ac039475381da1cfc3a9487d8132022c0d040af806602ba434c02f0156)) (q (ReplayFast.packedGroup 6 0x413c797507988b21c3a244c4891009419e2898a3e8f331e6441c50638ae61a748b4493f8af2186449f4e638b52168c1b18e62a0c30bd48ef504fa4c619aa81bd3331d4540a6934866aa04f065408550258d7e0b52811c7a5249d405e16f84daa0271a5c90e5001888a15ba7fcc4450cc53fd635786f49fbf1aac34a86c89fbb108430686629fab18342f04fc39ef60f1a7e0c03900f923ce19f88f29f7b051c2824f7f8bf63dfa7bdc0a301223dea7d1c5790c3217827cac6630cca3e0e1268f81818e09c2325c7f90c9536566ca86090c0e2d7a6cacb910c1636527bfc5ff0bfa2d6a7bdc2711e993dce1b485a69ecb3d9454a851515593d9628b8513153512263e784889ebb0d042c84f55828e3f627a6c40d083219a27a2c40d078d37962fe8de49e6f0ce420a83c69e6b186489d4f2f8832195278cc45b0f5924a600289289e271b542ba85fb1e2346642cb4f0784ba19a2782c6d50aea17ec9984ef58d721a4276cc6b10ba53b5635e85d29da7149c2794ecf8d4a149c3764ecb8212491a763c3cd081a0fda22ac56108aa1b1a75dc5231bad3ade17b884c9d6b0bfc4264eb38d3e1b22756c18106251e8e3d183249d5318047384ea5a4c21b1a396c5fb0e593a8e35382ff0dd53a4e1a083cc8f5b1b542bc869d0f5939f63e788049cef0d0419985a08ed318343b447258d3a1c94441415f82fe057a739c0c508a539c63dd8e6f90761b32611cc23079925762bf895c9cdb1f3c2434e3d8ae618049104de58af223324b1c1fd0b69257635885c892af184430c8d5c92ab11c4348494b8a4e37924a4c47102323c9a4a1d2bb064124fe1be85b2926f203440b85e6926b0d448d74427884e358a48fc09b00512136426915891ff185c89d48ed82ee0292466c6d51e25230636987bb107648f245cc5f91c5522be34d9168912b00144574893800a247a202c6950809224612b8664911f1abc37c44058daa17ec2ba8f12847738d43008e26800710140014001847600022ddc4b10b7522363538ff4842f02ac10b4135830e04d238ec16d0e390cb6351832c911708dc86a464b8bf6192a251c69f094510ee210843a83c7012c0f148898bf64c7241fc24f22651cf6097873c8e7700ac41f41c5838a1cea0d1c1830345221e2fd90ea910717e4989487f85fe2082294c17d0a5120de024883690eb09548d5486d8c1623b216bc18305ad2196129916c90b70f241e384670666124a42cc41f04ae0292418c41b25b11fbe217855e8f6b06ec0f947ab8d4a1ba23b8c77d04651da617a814c8eb3075c3048fee8e9709340fc47438ffe1da23a0c24d24891cee15981f68e5f06ec0fb47278c021652392c7710d8d1c4632f870ba1121b32384c68f05a91c0e060807a8dff06cc42d464d8a7e3f622b2c50f0ac9177e87c91030bbe42ba325c35321d517462e8864b0c0618046ca464b8ba238943038da28ba317e42fe85fb1b2d128e22c84a28acb145c54c45638d521a7c3528e3288fb1b0435f839288770e744a64435884e35843078d66884f185c3088d5a87df1afc2bf85c8875f372c1a98d9e870f286c512835314390dd60de81dc865f119c282431983063a9a13dc58b0051020634d808084f30cc48bd4239808207720f3c8ff0402250a0d4c3131da60c320d1c41709fe15420cdc0dd245903be2c683b90bdd027632580a30c99020e30b86eb10be1e1440082ab0cfe16d203cc03b00ed0116303859480331a742b993270d8d001600287250032013c0288961052e011410082031f5101160278fb88033013c7508005865e01141cd839d00f200140288f2f211d0016392894b00320014022812b10ca0cbc1cd8079019603a404e808b00a203bc0418453092a1ed427183232052424c0b984070162080481890cd048e198489640ef800a0114095832f073601e42ab8567205202c4384404580f20014392832f008a04a40774153852e169a077c1e70e21011603c8019065e0014022808302a6138c19180ef0a3606a20a9c0e90f6903be263887f0b42222c1a88f088107068c270404580f2006419780451126132c38888830ace126c78e40458aae00644328079065e0014074805300a21b14022888323ba137c24d849d09261b1c343868b108220e42e9871522be183437488950c6618f4448888f0bf2196432d8421073210b42e88f07010615a475a4045803201e400280cb065e131443f86cd10761f24022839907f6021424a8557110e14bc7838173001238ea022c01900f21b3442087b310720014262887f0d262194065832f00a201141d28329006611f41a8888b0336225434d81531daa159c07741538da6457c0da870b233e38ec0a991ce83370064262887f06a2222c03c853901df06a40cd85a6810b143c22d848080f301e43928005010a03bc0958f1b03cf252c75f41a39c7a0c8a077c01910d9021603c834500320014065812902ca02142ab81a309c2138c4ae849508f2210408687b30e8648041d2802d01dd068e0428557000a04a400c832f00360034191851b0936220c26381a906da168c0cdc2970e490216002812900321c94197801b001a222404286cf099613442b191dc810b00140948019111205941a280cb065e006c0068893010a0db426f887f092a04343a587ef0346066c36384070a5620ec287845b1d6d068e34c869d210222320cdc019000a) (q (ReplayFast.packedGroup 6 0x2efaa11c11b1e4d50863c2885e81b3036406d8690a7ff1a6c9ff541f82f60c4a64bc1e52361309e61382f7192d5076135933ea8370bf447f54198a223b3aa0bc69d1bd9505623983c687630fcc2d883b10ec9504e3088fd385fe208a27ac45b0a1e13d27e8c6bd0b953a5e7e98e97073a3f42a08c575262d412e34d869f1be540f619883928bc315d42f04ec19d8240f4100904aa81f134c1714315849e0c52a06c2ff0639502e22d84591999502634a8ea8a7ef0d4c9fb54078a724c92a01c6a705fe500a27ac4f5106548ee352923b0dd150169e28234a8071844a00c26726954ffe35286a718054ff60488554a7f74fec28785111af54fee6dc85171b154fe68fe910aa7ef0d4468953f586a2451a9f9c35306a2341a9f8c45b08ba36ba9f7c447087e02929f6c6931d654b9636a851125c94fae35e869104f7162413d53e9a57600a29f3c35909254f96232849327c701041b593e1804e077291dd23b0941423e2ba85fb211d3f763e48fdca7bf005c2cb52dba5b620e29bac51b26e9459e2fd9166a7bb01049695079a0f21ff29edc77d0f394f6630485fb17454f5630493d48e27099c38952a38c664c94332921b0cc5005e40180168c971a5436a864aa2cf1b1c8b392a2a7af0d4c1a88d10a56f0d4c1a88d088eef201c3b7914a87cf1ddc1f35037a56e1ff23f5c2ff0c2240da043c0870fd614aa976c8070ffe1e94412831d25da196a841d0831b8d4f5634a909ca7a71fe4885536586a64d92406c6ad10194f46289850d1b754f3e35882df85be1b429e6c6b523e9042e217810a97232e442fc85ff0bf62e4a6eec5210a4637729e5c5210a4627c29e4c5750bc54f1e36a919926354f163bf8806a787144c2868d18a7834ebc32f53bf84ce45549d7831c9c4b099c84e87bb05ea209471291c8a77b15e4355860f277707942da53b9883223cc1e64f7f804e11da325c64b0fcd36567bf8d94a76f1dcc1cb4f138d2a3c4a890c35322414ed621683e6a767096c00353b18122154a9d7c7150f414eb6050844ea047182c81153ab84c6452a9d4c60d0a363fd29d3c46f22ed4e961358710a7470384090465d84ce19729d0c6b70ded197632e917925db1834976539f84d62c9a9cec46f1de947b61d391eca113422432f465d84ce19727eec7f310ba3f72811c19520461b8a1e4c41707914e6e132865aa73311bc3485397881a0f229cac42f04ca1c429c9c61126911f6e1d387da9053099c41444f58fba13d29c8c6d10d66136a7eec6a50a463f729c7c51b05ea223a813c42b204d45961d5916509ee19f428d85e10c1a3fd29c6c34501094e2e3088ea2a12f0d3484b53898d4634ba9c3c2670cb54e161a29012a707098c99f53818376173a9bfc7bb10ba1ba29bec6d30daa38da9bdc417078d4de61a691aea6ef11b49a253758c1a1bd29b9c8390d8d42360de93509adf42346b74d778a364c925b7cd770c1617f45b74d779aee17fc5a94db18026009c1b444b989721a426b7cdb10a2a14346b74db19ae214446d853718cea404a80ac57f20294cc668185151a35363e36a933097172e2c2fe85ff16b12e2e6c7860b17152fd6350869d17e94dbe1328230a6db15e42da40838d4e020a9b5c26306394da66ff845b1b894d9e20b8552a46b019c0368089012e48d29b2c45920254d8e1c785cca6c311241f9535f8d361a8434e8c20a6bb105c20c8ff4a6b715e430785e2a6b3119477a5357812215329aac585039949fe051927ea6a727dc1d589e29c171b5c36a8e0a9d8f3b1c1fa535184960872972c8330fba459242bc51510ad369e19983c6974b2e942fe85ff16c92e965d2860b1b4d454628e92e522a11f863f085fd0bfe17e45b04e09a6a238242ff8b84a6a317e43028b8297432e842ff85f9174d4d3e9a785fd0bfe2d8a9a7cba30c1636929a6c5ff0bf22c329a5d3330dd51eae29387aaa693425491e53478c2e19629a2c5cf0b964d0e20e838ea6833a8c17f9332a26f10b489b4ed388ba3b4a998c6d30dae3832993c6d7212d4c763ce83249c4b183432d4da3868216825d0ce350c0a2e8a3f0c7e11b46182c5d04b5f86660f2a3f0c6030c0a2d7a3ebc49f0fae1f825c8ce250c0a18045c84e259c4a18245d053138c1a1992979cae30c1228a2974c45d09e53aee2908ebaa5b318dc2e6824d0cc94b166058cdd05fe384a95dc6bf2557162c348529b8a4e14846f4528f95ba1434568528d907a478a937c2ff0dd949a6215855ea4c729bc2868a709bc7149c6f15261868a124a916c34522c1368634d869d1b4148a635e8690a43b17ec2ff8a24a0ff17ec83f4eb5954a145456e455985fe456475a88390ab2457c410520195aa145454e51ff94e2145453451ef95be14545534817902e20042da51df88ce010401e8492a3bb0bfc8bc51cb84c645e26dacdb50a2235d28d4c6191f4647fc89d4aad9556143455647138e261b1a8b6c60d04be19a28b0c5fb21ea4c6a899c8030eb1449e30487baa2434c6c87dd2ab100943de22d90ef88b2377a3f6c50f0a2e360a3d7c7ed0f5d43ae1a983511a1d3dee7bd83c89fbb1ba47ee855ea1cf181c1a99012a1cb0d4424050d58a1e144c5635081881a4202868c7f90f3d4266020836ca12f116c809509186a63d3a847c1d722d1423628785170a263602841c50f0a263802840c445079141fe2ff8b329e5f) (ReplayFast.packedGroup 6 0x48e2a81d32f261d54060fc81f529ff0afc8f44031805600c476454fda306086aa7dc75d0e7e03c27cbc4170e553e3e7cb849b1f1d0e0e8c191ba86570cac200838280bb00ac02e54f98c0a18045a354f78d421a7c5ee54f5811a028422854f381c204926d3c40d1b4d53c60ab94ed802253b2a77c27f05dd3d4e0c181569d03061c09145c39ea6170c74049eb93d635fc0848bf0a9db00941b554eb95ae26040ca8a7484a72a4c54385211509070e0e1825303e553a6a6f81f901c2027c08e54e78d621acc0fc809f024505fe06e817ea9cb105419c8396a66723fc1359332a93f148c536819512f14d2653e8adf032a26222d2c4ed0a1214142d292df86664dea92ac04900960aba201c2af0806012496f521787761422905c5330a09230612d81f89107061409147e98afe517475e47b985b60a14a4f94588f5b18042f2c695242e19cc3388f108a571a6c36992a489db1a2c282850906824dea201c2ab055e05c408643d38d721bd429f83ad882e0f12182c52b029e482c3f442e58b0e172a136c62f0be109861e185028373184434d86930af248f441180812692420441d884102ea09ac130826d102a203c38a85e51106178c2d985b5268e100c026832b03ca1ce40dc87b90f5a230427683d3075906e617281b9060a4952a71c04128d5516616d9458a9c316bc87851c38d4e470c41054dfa3d207da1c0c40106560e0210fc0cd02c6053a0e5c21f0436072c2f74525922a149441b4f53825e04b47a954dd8b0217c2830d0610cd1536e3168664a9b318b42f847b18f921ec23dfc6030f7d117e065845f0941535e1d385ee8fdf14543f740d181a2032c24154d584fe0aaaa69c39b2251253e494894f0a4614844a254d1924a148c49844558a2611529efc60927bd533e09581291d7d1c5e38b86c6a99b09fc17b82aaa9971a3416c54c990ce169a840c2650c0a4d222d8d0810b614f2609494c88bc317ec2f050d58bf64f22556d0d515594c6e2fd931a98ff1b4c63f4c938da6324a889c02722254b3e36a92cea4270124909421382c6084a380c0610e0153260b29462a24f1a5489352158d2a4852a63c5110fcd531629c856ea98700fc8d680fca9831abc37a825d111d52fe35b86490ded422684486c6a97b09ac8bc54bba5461e229bcc51726f152e601f8368a96f14f42b7522f818a48ba820c6f50df20974820432184ce0c8271fc6391c7d0946128912ea96b14cc2b75029a052198aa59c521104152c62f888650ba552be033806d07e950fea18943e85770aec34854ad82260b52a55c6870d12039a65ac58306ba1682658ccb1196a145c6604001815a0002993c5a90b46160c1b44e918a1e4c9a48fc095123d170e09781291d21006e2e18690801b003400d836893470bf44d154698b023dd4a3454a983120c4aa53d41f02894cc699885130a2e3422a52c6bf0b9d528e28a93ec9bbf4a6c6ef8dfea8a7514c680507da0fa07fc77554678b0a519aa50c1e5196d4e663609398a82f158ca0b5435a86a19a2a4fc1bb23a55276142901ca9370b043484fa18c6252143344eb1841a08c274fc52f1fb132c6287851119613a0e74f8eb11f423a0a1d1c05b074552661be8df4a92f088c18e4c938db21b5464951518a1a454263fc6d70db231faa4ac35d08d2124a62dc60b0bfe316aa49c62b0be1255635e8954a8d3513ca34545b8416516aa35c06d28d52bfe17f82fd15fd524617e82eea91f50c498f548d8822154aa45c089012a09c29bbc68726ed52262e68fd1232d521e125821ea63f11b498f53639fa24d8aa39c0a328e5521612582510be1520e2c08ebd0c5644542f854819eea39e2a3fc24b043551f60f28cd8a75b02349d6417f82fe047aa3dc0410b4151e61318208a8ef510497a5475a86a4c32a39c09104e151c60de8220a8df05fc06e811ca8db0cfc23b546b866600a27a6c3331e9a0f12a34ce790b0250f4a33c013004e3dcaa32c1e51b7d518e065810ca8c30cfc1e2545f85aa0b440c2811ea8bb433c9d3d43f274d4ff604693fca8b718342f85459822e474c78b945784b207d29b3d3670a11515620d8390a8a7326417b8c289ce31a4c738545185fa0c7aa27c5811cf217d40de943ca19f0a1498f50cb876e0fc2428c851059d3b9e77390cb0736433aa26c75119e2199aa25d37b0a1143be9f890ef1b7150ce33594330cc9496e34d925b2479509e35f94310d215096a129426a89350ec348502785fa2eb238ec0cd0e393b0628a9026826b04d40a2495b92b63b02a23c263045d4f4666482fd18d5420e9e89082a88b0b54a21c0e10d215106047808d062540e689c9039228550fe36089549e331a4c78c543d8bea18c410d543b850e0a240145431851650c2940c03b250150e615a8690a86f12d42548690a86b023c0488654a0ef1a4c3d6495b92b641daa19c413089d50c61468028a85f1044227542da18a3c0c100908aa8573a8424d8f0ea853096c0fa5427987e0c045ea4ddf8a46377a766cbd10c322f3a4adc20303fa3b324a7c95b12a214744a753cb9dee43041009084a3cb1b04238828d0d212ece37586e91d460bf45da85211765474e36091e497630bf417f8bb09817454c63549ff98fa454c60549fb85fa0bb24dec2f7137927ce9e589fb0a4e27ca4fcc9ff0a3a27e283bd07723a63b7a5e2cc2f06022f12a12c2ff05fa))))) (q (q (q (ReplayFast.packedGroup 6 0x18bcaa284cb01161552027c6630cd607ec1a2800d0c56183428d95450136013c26584d101160c8c4ed89d113c2274c4ea86a901310c8eaa283231a4e35146b08d3708b6021435487c70fa6128408493cd17d90c8e12f8323093a1ba442e88630f921e940428d2919421164192923b02521212191cd1f1a2e1aa437488630f4a32749268c42809f026c331866b068a0034315860d04be146caa2804f0a96131c19187d10ece1ba443084990fee346c9e18561032a32723e8c49d0ecf353c6938d45210602143e487f30ac21c160ca8cae893b1a8c68f8d3d010a1f44653958b1899126643087f710ba1f240428d39278615840ca8ca08647276c4e889e113aa1a8c04cc6e91fc60212027c6630c5e413c3359545009e02643828892854b0d9c35985812a861b4204dc6632a8a026c26a809909ae18bc827804f0cd506d66a48d2f1ac2347c28984591fba1202006c00d0369091617e8bb8836b06d4331862b200e23f4492839d1d4106d6331891103f618bc82780052a8a061c25789190149003600286630c5e413c335862b200e23f448881fb225e24941ce8ebf2a8a0034781918f031202fc8fc88931cfe0a8435a86d10646010401f87791d1e0d9c1e78524801b198c315900711fa24941ce89110cd6413c0da82a51dae003477b41b58cc618ac80388fd124a0e7477b866b0cc618ac80388fd000a18bc827891103f644bc492839d1d7e059405c8e451c860fec026825f2a8a003476b8245036a3aac0c18893014a02fc73f832300be00fc3998e8f0e8a20da0dac245009a0184424873306fa126424e876103d606bc0da876704112496827866b1e3609c433586630c5643f4317904f1222551404680bf1126003419190a3008249aa48cd3fd0116154a488c6630c56401c47e890722520e6c78d4907873a0e6478448fd800a198c317904f0cd63c3c4a6862b2a8a0714878889303f6029405f8f0f001a426c191804103fe4192449c4d1098e154a191c32310fb0a5c3bc432386ce0db419983f283f7003c01095592af60db20e2c4250cd50036006848b2a01026e26b84cf0a95022e331866b000a134429a9191017e022c04cc3bb2676014a045c3f306ce3eb43bc40539eea0d9a027c705254100369048779001a07ec009802706d9003635a86d103ea071400992f0800b0014aa28931009e19ac12f800d011640fc029408b801a013c33595451262097c3678911267e47d447e405391fa4cfc488404f809e159c0029545001a24c4488809b01320c4c48382fd2239003602784cb2a8a134400288931262249422c86d300a611140068919240a145c850892b0c0e404a029c04f09ae146c43e856e809f022caa2804f129e2584a19404f8646146c4948053009e001449894d10a42130c2368926929f0c8c28d86870d6639ac4a75545a4ba18b4aa28ff50cc6146c2b38322ab1f0bf4a9a52e58bfa4b92ac1c57f0c661adcac185c8906315fc31993250d6e20c42e4558d88ca48a2ac5c7a52499562616d8edaab0f09fc17b88aa8217145408551c784ce541245fd159238e454a45bd587117e144428688b6ab0f42cc462c8bd0a2e144c45bc8b7254e2312ac2c35f295d55e6abc890e906320c40b55583812e0084319914f071d3c1634a8f048f6f01b403587b6ab031a2434685c8a13b181484e557f841a5412abed22722a555ee04b809321661344263854ca56310049585579841a23daabbc06d00d617d2abac49106d955ce04a80930619549635b85872a4955c604a8093062555be236850aa1031844840556d86be219c75c52ab8d6e4aaaab5ca590a26294aab4c02508e6559e2848f530a05559653c8a7d11fe29d2ab1cab70a262b72ab0c513155d557e52b850f14a5557652b850d14b1556e28a8a58aab301ac03692eaaaaf14fc95e555584ba17c2aa9c51b1cd5204638c8810aaa30fac060840d08a1118e231800aa3fb47f42ca554f8ae64882aa6c5fb278d280e71f914e93f3151c391425184a2198a4f9c9f313f2280aaa5c6bf05b1552635386d3060224eaaa3c5870be14eee35593baaa8b18b4aa055438b42168c148804103b21a448f884750051550633180710cc954fe460874b0cc954f62c3953b8c7a17c2a9cc1890a9954de17b95358db245e29e2c20d1de24f148a6553383ae3bc2a98c259000d54be185811eaa5b0cfc27d83cc8633142418c8502a58f0c7430692c6aa573d3c72e55298d22174c161d1e90585549e3069270aa4b18f42e452d580264b52161c259058607caa91c03700f9005e0eb80171de15486216865ea87f50fc0144251883e0942a8fc4671cd5547631e8ff4aa371ae42a486f8a9ab0c043509043248248f283dc6b70c7a172a821c1e529a9240e82189031d91410e821820103fe4142821d043040641eaa8cc0470092013474c54fb88ce485a038cff524364722017c02f015601c4305891481e311e42ab802f29f6155c01780ab01e21cfc3ae819902d206dc2689518a9f702aca7d5519956e134c4c354fb82ce53ec0cc4f7980723de281bc50f08b615d41a98045075640daa8bd0f5111147068d7845923815456180951384fe0bb293ac45d24e9524e2c3949281b7035c06d8504aa2311141f8550f8c5613f2a86ccf518720c045e7550b813a193c20f86f8aa13095c10e55078d560794a66440f881e0e52a82d15305ee) (ReplayFast.packedGroup 6 0x383697186d09c0711d423991769c0318b435c86f6978f2ec45e34b7f8c16181c5bf4dfd9bbe38826fdc0270436088412b80ee9bc30eec7204ddb804600440ee4dd9a80a165a6ebc6d9254936ee2178658999b0d041e54c6fa14e41bc0ff8f1e96ef2ddc802906d0ab641aa5bbcb7718de07fc804855b214931be75f855b1e392dde8d390a2928f18b437b46318c624bda022c353008925161b084928fd319e48b4470b850a0b6c07b829e8cef1fa4385869f0d3a19dc34c914f0dee25146ec894705ea31bc6668b771bae52ec6fe826b063a1e743c682ed041653747ee8dda96ef1fa4385914f0d3e19cc4a98b768fd31a6c3f48e030ce62e244a9c1d727bd25462c4838b0b911fa634d869d1c0e1a84606869f1bc2254c4a887e895970a1416d91d28e171a6c3858acb1c0131d687090af05d23fea565c6a10d3630344a9869d1c0e1a7c6f08951159638443158e0d098a36ec366883b0ffe1fa470188891a891fa614287e896fb006c16a4acb8c1a1a6c66f826b0d9a210438a865b0c0a2e22385cf3f159618cc6fe870b1bf617e43068673202e196c41288150bc631d41068b7ca02f2df41338cd69fc70fdc1f98fa386660f32385cacd14de1a7c7d1870b0e4231ba385c6f305ea1c2c7c1856e8643099c19093af0cb51c2e2fc860d0e153e8e2fc860d1f461c2e210870b0cb13e8e3068fa30a7217e434f86730d9a20ec40a85e31fbb08345bb4fa38d321be42b782f51f0706343c74acb8d3a2b2a79fc69d0c7a2b2a6fec2c51bf93cee5d38b8f085e2d8a116c22d1e7e3cc41118f3a9be714746f94f4f9bb2148c6fc4e9b9bfa37747084e438d0e1a3c16948179f4615e440b4da7813e07d25dbc6010ae61964984859487cf14442fe83ab07ce49d2028c051176d34562fc935a99ab1834a6e45a58ef21692668c30104fe042492d4ca1841a5452647c82b0602051c74d81b698f30bfc9b54c7388b20d4c28b8480986b0eec2fa4be580ee023c06091b504392f7e1f8885307e913d634b84f4936b1a3434282d091270974898404f809e224c17f8301136908b611690ab04524142116c22d044a41225e5c3b509f92ede0dd892e976b04ec08f4b65852224ba57fc3e908a1274e125827093a347a40fa49bd9f4a1d4419e85ee934716042d344b5827a047c08e84a9096a50e24b0c411129f159c2a6494d8bd2171e28283cc870316fc2e38690822304448d08380803716f400d49338de217ac34847478dea1a142f7441d851a0384a4d4397883a0e5a0f5c1eb0e8e334206fc0df288524c63b9917a925f47c4817477b848608543bd8624925b105ca96492b822a0b4a494c3e91b4d249e2b484c2924b029471f8723082219a23e8c6d50fa1248e304860716c9246ea868c8f05ee308248ccc1b19da0bdc645491192222f341808c3692230bfc17e8bb6848b543417f8244896312c4253869091fb23f45808b1306022cf247ecaff16220bdc5924893809e26f44e6404f809e26ca424d42528a520de5e5830118691f4636b86d918f10ebe1d78e228f47032c90947678a761c8a2a8c04106dd0b9631582e4854b416484281ff1ded013e4d189a4801b0bf417f8bb4800b003402785670da20a940028f830cca18c431595012a7e129480b4005801a159c20880052a8a1d9c33080c7285e10942a8928b077617ca3b3c04f0da21c1614b89028dd307d416c462f8c1245e2027c00d2a8a159c027454185fe409a24ecbfb18da0bdc665432598e6301417b8cd4854b0034aa2841109a2131c449854b275a060ca7d41b588ba127a04cd485011718c4332404f8d661a1c20891930aa64eb40c19216801b0034331862b0c1a146c02792050116132c26884d7036a1b4c19286e910ba0a949e6851b0dd22174369809913b627444ec89a70d2e11642b9882f04fe26da152cd171a5a0a948938b42854b145c2878d05236a34a204cc51b0dd221743ff82a51a3e026468e42a58da6116491d810917c60a948938b02854b145c2878bd9236a2f7a0dad5451525022e0279205001a198c315860d0a365514045854b236a06d426a9545054a353c4f08d151ab21454303869518aa1b6438292ae854b0c94374885d054a1266543851514fd0c963529388854b2a243698498836b551499882a5064a06d224cc695224e1eec242c607167d0c9635186e9064a21720dacd1f036a34341a98d5085bf1ad416f432595122a0c54084590f921204191c35314fd0a969988d271ac234dc68a8d5908b20d4c2b981fb89021f3440180448117003428d86b3099e131c045866b2a8a07ec6a7908313c2097c04d8cae83f72a1c331862b0c1a4f0c4b981fb0dd21a8c35391f517c907ee43087f70ac2065453340998eb22d02045c4c7009e481400686630c56183428d9545236a4cc4045892f1266248c496891b0d460d4c30386e91e9e2172045c00d098e013c8da85410cd61acc36884af094a133c331862b0c5e097c82780052a8a0294a80808b0131026e0ca87a30ac10266359828f267a4a7a045d3310c1a146c0d194410116026404d8caf193a2c9c64d8bc118561a5c305954881372a4c99886d3267e2f845ed8b0317b21a5c811409993c226fc99f89a68117532c348828b2879013e331862f209e19ac002954503f6013c0c18893014a02fc04581a30aa615441f982a48117013c0c181fb0cc6)) (q (ReplayFast.packedGroup 6 0x11cc014433f867e5272057cfd71fd23ca47cd8f5f1fd602bc7f255af8d1656ba759c6f70aa938de54a8aa5152e15947594307860e028c71b465f8c06197aae9c5812ba34b0c95055cf81420f12ae6c08d011e14cc0d486faab371b4c36c8c98842b06cc11f82148013126c004542ba8563c727f8c865232a0b4242cc06b10b135d604780a31fe1303e6868d7506a2364a5fecbe1181e0df45fe5291811a02842294e17a522566c5324de39bc6385a69bc5210a3a34daae5c04900963eca89bc5171501264e4ce89a11332264c89b8990ab93440ca709084aaab0954aaa55c7956e145c55242bba8620aea399c063046e1cca71bc0c708a538d671a8e36ab8b111433583f3017e57026ecc60904c6075c6ec55c38d121a342e555c187e601e41f855bfab7e36643058b94ab7f18243038b62a7b34f645ca85ff1c4d1ec68d787b1074156f621094b4ab77180c41955b98ae64c5aad0c6bb0a661be2a73c3bb09f9508e345846708d254ec1e647c588ba14743e253c9851a4a5a072c0e52b6541a630092b89e0f1a54300906891a30bdc9649506916b56ac4689506827304e40d248358d2a55323c5c2f70f1656aa3aecbcd0c0e2f0a32fc42f0cbd147e2a08c5481cb057407280250d82539c0ad815f0142060ca1181812b420e42001c2430bb2000a0ccc2f704fe4564426924710762114094816901964f243c687a50e8a454ca77831d0eba018c11b8835016e22d428f819886270c4c1278f06ab6f09ac57c55b5a4860c7aad9c68d0d16046407355b18416524a961c64109f91c2672182590e114a46acd9290a05740ac961559bab3629f41808a32ab5f039c13d55adaad6556c4a28a50ab570bdca77559b85fa0bdc525513b8a7e193435c86f91232566a7d3d15f22753db67b694cf1f4d56a6346928aab4f062c8df8156ab4b29ac2898a70ab47169c4d184ecab430e0416c559f888a19aa48cc46d0a7e555c32689190a0610641f185bb1e4d567629f864d0d721be4acdc18120a1564ea769566aad3564c56c4fd992e63c8e5338195150d39ee99d8502923311b429f864d0d721be477a89118302062a2a3d319095e0f8c7ec43df922224621eac62d2aad01562fe805507be0f547918e7a8563151c15854e781c60572602c6a10d36301293ad3ff0d5a30a28a8c42b075645423ebc45d0fae49d2a31c51d08560f9a709cddf1c253606219842d1b014e1e3029386820f181c0835439818a50e299ec6a3267951160ca9450a1cb144c87243b7876e55a2951c6b529cd3ac62ff8eb0a4eb144493a47fb8d164a8a0b6c7fb0f1100060b6800087ff031c1ff46778aae19da824c2c72091254635e8950870b031c1c24bb582f22ed283dc58720f50176054805ca82f1b14a0b49f98d7227e2889c02122254e9e14293a69d671a5c75951658a2245929cac28d288944862fd91208c97181c32553778c164e52951c47326ed1fee3fd92a2a82f1a6ca0b52bb85164aea6a2cd291a8a148c69c40098012518a876d19704f20fca20ac4151f4a465c253838126c50fb601d833307da0daa57fc40d15fd1c2634387088eaf1d5c87655998d0a1a34708559784b207e222fc57308bd565699290a10f11564e4c1819514ed54ae28a83532a555146a289243a48648f2ac8c5132aeb4dc495255438ae631cc73e8044aa5f0bdca2e419b8d6614fc326888f03364c62a96c78505555436356837d0ae607942db53758f7610cc3f9927126ea157aa81c6ab208553ee3049199a3321d62a19c60925494ad62a1872289431ac44ae90551d7a096c3da445fa86646ba22ac1e5040d00ce22c869f0a261b1c22a883b1072210c3e487d30fee3f9c8d784a108be157c0198165025203ac05c873f256936ee3018dbaa05b065481654d183de0732a65c37d2381526e33f82aaa8bb09fc83954538d2e3982997c6a505fa493499791cea5b71ffc2b88594a12b4b6c3635091a12a1b1a083c5172121040e0838103240d50e62098892a86739f42ca540586be05aa9f4c1e521354f5ea81887ea787119c8ef92d2a75f14cc7fa536f8c0a4dba9c9c5f927254e3e1b3938986da00ec1f94e35a71238c430c8e34a713184430b8e2e9c6f38cc71c860f1c6d0ffe20983fe966f17ec3048b36a6b70eec0ad533d8af218642da5309814a150c97bc07f0a0d4b8e31e84fca5831aec168952f05a94ac634a86971a394abe2c3858b04394a862fa85ef04ae194a5dbc617176d0946128866aa53f00fcaba52298afe48a2945c2d305aa09644e8526b84d64302934c28528b9250e28986970db2250c9c792aea4b70bd437e482f8db209fc417523b8a7e11b4735521390024eea8fccc350d16485a8e9cf810cc5469e16585f49af34f5c691834f1af1468628a9268a32712bc74046838ae61aa4341513188ce0eec18c849297cb160461a89a3262a06f401c8be4a25f1adc29d86470de93e8e20b8fa2a157055c0ae81830a05429e3b9838ea14b004c01180fca14309649804e89811e3a22841c023004e36c4731836ca0db00fc97840bd817a01ea835c03b25e141a636c87baa0cb1adc37c5051a5821be2824c18520d140fe17b8301195d40d620683c480cb0194958502f82f640d40d350278112024c0d35023841a345280bc7e70cf21652408d04310224eea7eec5e324be0bb279fc285293a4fa2708c7730725) (q (ReplayFast.packedGroup 6 0x52654481c90ba2083c17592b107520ba46918c9d05d2247449083ab0a2257d4add882d1e0a10143ee88090e2a1834309821122ca3fd40a4814b0a3613cc97484611a2e453c68d87bf0cbe0d5413787070e650ea62888a890392174469090eb0657116cafa901285d7313c6258c43188e0ba61a983ab206e4ea4af1420f839217441078d071a26340c121d5f50a1e39c2107c1c90ba24ac4afa82431a32310c4908d211a46247468e8d2507560ba468f86b7193a0eac28895bb278e101478287dd244e0d241aa8211041e183430982eb06564b9427b86810a36496c177432b8292052c90342eb886209bc7c842e98e4a348a173c35305af145caa6424383922a242e88517256257d441687e7100620f41a9931b008a359433986c683934ac40e482e7048634446818d0b19361804683850f028e57d441684f50e2a146c7fa860d270e2cfa121c2eb193a0bac68e81c905ce090c68f8d231a321444b0182d7028e4ac4afa95bb244e2d04ad583a910522f6c340860d05d20532175d60303920b9c121836707a20d4c1958d411a7a177440287cf18e634a426582ea86570f441a9960303920b9c121862907a20d4c28b960303920b9c121832a87a3580c0e482e7028e4ac469d8d550a2e57d441984f51d221f7428d84f91fea0f44a9342e985ea0bba16bc1c905ce090c1748c4084871abca8e858705ae060c8238690839307242d692e308be0b9cb0181c908ae4ac4afa82431a32348c68e8d1f168232741d4c5111c7a19741e884f08487580c0e484572562145c1218353075234f487d85dc84870b9c17492b1048632921a0c0231efd090e28b824285d3312c1748c4285cf0b9ca92918125c50b9e1a08d071a2634446818d0b1a1a1a74287860105cd0d06b0183411a32349468f869d0a220b9a2d6c68728c2576496643418a2e580c958960506a657d4b03954f1ab90bae2268d39085e44a2174c3532c060b0e62382eb1899090e6a88d552bea56ec3c091d12a0e0b745f141c9a56257d40e483a72302090c9ae83c506820b0c1748d071a22340c685845b0a1e180459f8c9b09e320a49d4917285871abc348863d1db20b0c8e442e9ac064d741e2834109e20ba468c8d231682144495895f50be218344148c9c85d3580c95895f50a2e0ba469d8d3d27e6553a174d60305d20d4c2d6862985d635722d6c3530a2e580c19542e9ac064ac417444f1a6ba0f1401385ed23764722175c5dd100a1f3c0424243839246041218d071a2634446818d0b0c020bac34e95251a190bae28782e7abea4a92121c1c923025494afa96092c0657d428887af2c06090c1a98e9084871444b0241c983920b9c12182eb08bf341c6888d03167e34342878d0b0c0a4ac422f42eb85ce57d4b04960305ce4ac428882eb07522d0468f845fabea46621d4c5112c060d4cafa8f6101090caeafa8e3d2336075c5a442ebac064ac468e82e9968e355465285112bea19742178d470f76209442587cf08b64e1c3068ff5229e146c696917307a246ba121c1c905ce57d41218d071a2634446818b3f1a1a1814287893284870b9c1b395f504865822173c5870c7a17da121c5112c064ac4afa96050f5e14442ea86e52bea116c1a990b709e23ffc89283a905ce0ba417591090de617dc89685710b1a090c8fe9455224616b4314832a85cf0d4c6298c4d0d3a54ac22f8c490a7231120e4c1c905ce1abc8e491832c17191410d42e7a5c657d41738d071a26340c59f8d0b1a1a1a74287943285cf072497195f505ce582669d8d191a8234f49f985171c790b9e97185112c060d9c95895f52c0a0b9c3d7cd251266347a173c51108b60d4c8848fff2c0e0b9a314c7af0c510b9eafa8c511ad23574173869d0ae647f2b03d5f51c7a2a2ab02d6032bea355c6a889338d3a4a92278d12b224a13c47ff41c984aa086c0e581c91265580e30186071aa900de03e930b006e124a3dec3bb0f7a141a9fbcd2527ee355a130c8951e52098401456018a661a2c34285030bd257eaaffc6910597225416555fd833e52d2afdc5330de94c261e09308abf316341d64cd584163352afbc63d264557d636c8a4eabe7099c18e87a10e2a4e1a9c4d389236945ce36b9172a50f031c94355f181aa047a06fc0df023d57be36c85730d26478c952883b0ffe20bc23d85dc8e2f19c433d8716abdb1164a2955eb8c0e531aaf4c6030e2104160828175248d020e0f280829cfb1b9c155472786a215cc49a8e7d0e4d40263d2936a9d7f401475f81ff201113a6347849288c713a4231549785ee525c8a955e78d3a17e43079090a98f1b5ca6346158c021b8c33c859a865317e432d860f0c2a0ca2a95c6072a555606435868b1cd5534e35d82e29c7b1a5471e53b3920e365289ac43b1e36534c89a45cf8d1a1a2434785cf27665602483c5ef0bea095ca7e443b8876241c787487986be21e2214c6130852196295fc603257d57960fb951b8b0a06ec2d152418616546a821c2f7208649048f155e3a63657861b885e091db01a447655df8efe3ac2aeecebd06d9576e2d081dcabb313ec20b9460a87f2bf456885271585044624d8110a7331a5434b8dc8980b1a7c6024c3da2ae124a204c30118790ca61948408941f4e64a1f4409809a102450755d7a8ae5756a14814ca93b056c0735277850a49da7f5c45d19813e6e3488f2988ea) (ReplayFast.packedGroup 6 0x14662af814b149e01bc9588533086e4c942a38d950a322a2232fc6070bf6343a2a3c6b90a8d146644a8533264a10dc94985190d764ad4afd86f90c76137c18580a5089657f22adce472bf5146628c95f50fce20cc3e592270cbe156c10691530cbb2f646398bdc8ab7343c6398d308a3357d45a78b491fbe2c0a21bc62d0a6657ecb0092490d0e1aeca6c8ff72415052e0a58a80865357d45a58b43160615d422c827f101906460a3864c82972a3c38382130a3201bc95895f50296329430086e3105a1dfc4018b270c02075c9b78f130b2e082c65485711869052e0a5870704261464527806f256257d4a7c87bb10961f5441287cf150e2864133865d1052250c21084370c1a156c0c891c92aae2a0c45882f5235e0d148da8a8d11560ca43f847478ae61aa49fc47078e0e2a3a399c3bb0a0d1c1e0a5870700dd1c961068fdc8e0f1abc29986f905ea4ebc3068a672be62862364cf8f1ebd18a615c88828a332a3c28c85d18abe44dc68145199512180403792b12bea174429987bb104a18a428c465f993631cc64f4629951201bc2e885330a7e146c95895f50c021f9c3e587bb0fe629fc63987ef1a55174654486010296293c03792b12bea17443dd88250c5214666818c9d0a32346a314d2b100de293c0a58a890ba257d43008ff50c1a1eec4128629193636ec651462980de293c0a58a892562223c17a95f5213a2cfc30095f51066489c44782f506a6404c22b86811f7a0bba2e8cff50c1a1804afa84cb0c52174464e4629911e0bd430095f51066489c32f901306a618a4682465f88ae1a04995920a8c5357d43f387cb18e629fa28cc26b0cbd052e5488a8f02962a2454082130a3117464148b408a3318040e442138a262a1a0a5c06f151218042e88a4f256218a464e814b042614cc34c869d0d3e57ec37c8d1f1a2e183417a863d08da4cd46904213912a4a4c2998557079e1394363883b0f1a084c5ed86bb2bf61be417a825d06164fbc7c194b4842709fcad582f7248e084c067814f0e9e1462314c06f149e174454486010c5214cc34c869d0d3e57ec37c860d05ea2a2c31e8a8d266e2a0a314c5330c021b1c42087150c5228d4af78a8b0d6e4c8c83290510c1a05ecade86588c53225494985330d7657ec37c82f504ba0c2c9f794b5031a1e3c53345d195124ac42e88d231a06349489b814a8ba32a24afa85d1266218a46888d691af2580caba462995224ac4998814a8ba357d42e88d111ad20b14b0185172549174654492b10ba218040378533256257d468993f70a2e38f43f38d5f0ff257dc98d8d648ba3052c2afc51714fd13de14290a683f7145c1a9952b0ce619d40fd432b820e3972121c18d2969052628992a480df2a040378aad0656090c9588149279a13e45428a8914ce13dc54544f9912a52ecab9878889ef116c2b995f5146a09fc35592832a0d052644a95f51212312ca5d8c4d29f62c52037c14904862a245428895254e52ec533850f08b628645458573088a1d640378dd889eb522c332406f900a01bc3e78fb107ed13c60de94d888631a243468287128e46eca6c432b9502090c1958aad25622a2421884618c12286222fc21d2a12095437b44319522299cafa87e7109620f43fb91e3086210845438a8b1aee157a218d5f50dc61e94545863320c21e22195c24302924ac41e88a8907b20cac5424405802a1d921ecc6090bf62d2a1e8c4450c5a198a1d4c58729610cae287845b2bea2a4450c9127202620ec1a291e32a222a2c1d393250a3645ca173c50f1509090e540824302924ac41738a8485d30ba477842e785ce2a3cafa850f0c02116c7488a1914ce0d1432e91ed09e10b9e28795f51aaa32945a394f91c490b0e01d874884872a045428a8904860a9e30086091699090e1218a90839357d4738414babea3aa20a4c1c902924ac40a58d071882340c685845b0a1e0a9c68785fb05ce4f3416142eb8eb2075c13182e9abbe201a161cc410d5e2f641618d0d0c665654ae185cd083612ac85342e78bf615d428795f51fea18343ca820d167d0b0e13f92ce854f1abc31689471fea083e1538255039616b41c1414b950207240a492b11512052c10782e71a7d083e1a986070a2e0caa0a5c3530c0e145c357862d041e251c7fa82f503120a9c1058255061a0b0c0a587fd100a489c3e782ed0d0212020a5c0450ae2052c2f742a79c8257e4a6c41c9839229fa107c7890c661adc2c382eb2a1d07260a492b12bea072469d8d191a864fcc30385170fce1f2c6398d29041e553469f420fa7e657d4316914f2b2234e20e4c20f25621444153860705d2072469083ab0aea23341068b4085d30a9c3038511041e052495895f505d2349437187930752347c992950f0f12524c28d83a705ea082c8b9868105d90ea6afa928d0fcd0bae8c085ad2a510ba60e482a685af2254316866329b649743a385ef24361a144a342a78a22083c0a492b12bea34746ab8ca508b60a9c6a985fd07564b948ba851b264a354434e857925963792153cd5708b6144431682a71aa24c94a8787890a360e9c17a84f30f221d6a153c5110d3a0b5c316845b0a22478c41d878d0f921f7c04283d909e6146c37a86850d7653641538be285af57d4364420f9896311c62181c986a6181c748414b850a16b4348414994fe07249588a89029234649f982d71a7d)))) (q (q (ReplayFast.packedGroup 6 0x1bdc28d85330c1a2a1432c845d0a22127c1fd918490af1b342a3c8450f4a479a0c8d5f502f739c4548410b80de042c26384d509a2299c527816f946a2a1c4b9816f1505042e0bd810b00de57d40c8814109922a241538a911ce253dc5278a3514ce0896366883b0f1a56ac0a38a870a1a2a14233921703f7124c9168a8c8323138454482a7152207245338a35149e1b3441d878d03f60644ad541fbaaba28d417b8fd90f1d05ee085806f015e299c26284d3143208948c985330a7a293c51a815b04fe0bdc0bd860d03f6099ca828547041603bc2f985f1051e01b4345858f05321bc607389450051151ea82820d15190896262856f0842293c51a827f05ee4efc0fdcd691a663b2c4ef417b844a57cc6b4410b80de05ec26884c709aa2f8c34a81fb093257d42a3851b0de2042c5be82f718a2310442b8c488a8f57d47fa888f0c1a0bd45be854719552df6afa894da2f21cee1358a8e8217042c5f446f1abea346a2a3cc9b194610bc93844f790b6559a0bdc17b03f62a4424c81c8858f14fc2a34225a9ee1b1c420871514ce4e1c547417ba81e01ba088d4f50add03162b794f520a102be03780af044a0b1c0d281110d7604ec09f9589050a49dc16a879702f606ec5f080c507ee0d840ee411180de08941638159034a461c088902f099204fc05784f70ded044635b811089ef40bc0ac9187204e01bc08886b70c8e13dc14f86f902fa4f0c2a644f78d1e1a349f3894516c90b1e112806f09a615a47449187058e1be483286bb02210b1e0378225015e134c74485691a6234842b6817b0de22f84186862101120fcc1fb833309160d843df86910bd2253432783e316f908960378d290286069474484c50ad234c468f860d031a0bd468c94f91a2e32b464f8b270d3e02f61329090815f02bc0d2814302b2461c05e93cb10ca06940938f47218242bc112873a82b3023c8c4411183f24f2a057c06f1a5202f426284d30ad215b47448d21230e34bc6988d2d0d6e4194afb817b22de0c3414284f72796006c2338159091a508c15093cb058e006c24580af21fe3e14878811121f134c637d817b035134b60378d2909a615a46978e89230e063430693cb03f21aec37c82f51a5934be7448d1f02f6461c18682b70e0934b60fd8d191a2e299a694c4d509a20692691c6b70c7a1bf2690c0910142068268fd4d30df107eeb0181fb1a151cee7a3873b1ded2f8674681a697b314f437c410b934e57d45f0810b17b1347618494be9a3732ac64d885719452f8e6258ca51a8e2f8c69689d902df0bdc0ca816f28b9042e0ca810a822305cc06581109a3332ac3c78d689a2f1e3c1908b4e9a2302fc03d477783ae1d6413187769a1b18349dd4c3d95161d6450c4895912a30f242cc89510b123b644a88ec9a1322547cd4d07912a3ca2681c8952b5d283e44a8a0e8577225415d4c9d912a50e2128c89504a1310e44a91a6981f22547014bdd912a420a13dc89504f52f6e44a93ea96cb2254a244b43912a3cfa318c8950c612d0644a9218925f22544974a03912a2d924a1c89529c5224e44a8892924b22544924933912a509a490c8951cb501c644a8070923b2254aa04909912a280a466c895245d220e44a8e3e907f2254a35480d912a4e9a404c895291d201644a92688fe32254a1d47ef912a4fba3dfc89528611ebe44a8e628f2322548894621912a188239bc8950e6d1d3e44a918e8cbf22548c844f9912a45da052c895014900a644a8028865322548ab4213912a456a0fdc6070c0234420cec95922aa0634ade414b8a6639aa037ca81029601bc3a78a89149e052c037819d0d5e4ad495881fb0f22084c32f83b7071e13e41948c9f1a6234bc1758b4289f318cc3c484f90b9a0adc8e8432987b257d43f387f90f5e2a2cafa85750fce116473080e90ff21aa43ac91711e2609f40e7829f05ba0ca23d7cd5b0f2b1d645a5465fa56201bc0a5819d151207ec3c882130f2a197c6828d3106a655323cac633264a1e2426d8545279e0c34aca808f049e173496e86668cbf197c22c92b12bea1f9c80987f906a6303c3ac8b3e8f23225435792b50a664a4c37c93250f221c1c2229001107e19aa3c8c18102ae11d4ad347078a66482ca0a850683f72254544814b00de497421b855f29761c1c2428213256257d40fd47079a56342495b8d490c0e177440287cf18e519763058b4683f707ec3f387f90f961d643c841fb890a144cafa8b3f26ca2d0a0ceca8100de052c3a7806f029607ec2af819d0cba2a441098a832bea0f649f6465d80de052c0fd819d042657d46ab8d2d0d3e157c5a38d530bfe4a920cec8950a664a4c22293252002151c26f819f033a38fc331455f8c5a0eec6f0886b03961a1412a894683f707ec5404519a32e174a0fdc14b149e01bc958855f0a321c1c32e87950a7e4c94afa92b10cbe1f9c41e81fb25624fdcaa68d6483f7478c68681fb1a911e5632f855f06461e5232ed2b100de293c0a587070abe49743d7865c8f2b57d43f390130f9619d495287948cbb0f5431695f5090a19743f347af912a028c04880a12611121630484848cbb1f2c32e87959a2631cc69a465d8f9620f48ac91e30cba1aec27b83a90f2334346398d2e8eb718b492486f50d0e1a1435d85051fee5362383c55f1aae342c3838d2d0e9f14fc99285468e0f1a7c5a3860b1bad) (ReplayFast.packedGroup 6 0x306a5f1c5cd1e6e140c3438be2a06f2ae428b8aa6a05f29ac28b8a68a01b419c51c4ce78a2e2a72662cb2b185e32846624b37966e41fc6734fff8c6e17327fbd21d25e53f7e9c082129fb328dc28a8a3e9fab28e428b8a3683f709fc0fd4c018d3e1a846004b998c1617f45cc4df98a2214546fc4e7b8d0a39ea7e9ccef0bfe2cd2687c2ff21392d2e23584f8967f343c59f85fd1695343e2ff860b1a1d04063628100968f0f645a385ff1aa52a8e5518511159d244629989110df13ef656485111539358e23884f8969b3ef46b185ff16993ef62fc860516953ec628b8aa29f5719ec2404e298a262b7a13cc665247e198c13c85cc99db33b47148b9719163e7610688be9f3717fc5504f958b3e34ca73dc68b0a6639ecafd4f8f86b61682495c30b12553e0e32183c481b3036407e4f7f83de0b427b0c57f20aa0cc49a24f5f88ca15fc86743fb8d760fec37b825b05b13d5629f93188c770c2431d814c9db30d7476c4f3f86be168221ec53f08793cbe302860316b93ca665c860b167138fe2c18e3e9e0b027c13ac08d04e93986342868d0d164a2c06a811f013e06147304ed98afe0d946954ecb9a4215ba754c5350add3a3615a875e9cc70a5c9934e618b0a07d44da4a7f9432182c53f4a9f95ae145454f4e5d944e182c54f4e5b83b61c2a723d4291f29390627c858310091ebe2d4835b0f5d38fe2c28c409c7b076c2d44e25889211040524e03812202840d34df78afe20126f2c11f05a52f6635d830b17b1378e22c90e69bc3145c54f4d798c16404a6bbcff9088a3cbcae24d5d8c121f9a6aac027002a0772261c465098535266f18df69a8f0cbc20b8d3e9a8748342c785f08397072c2f94d419e8653c41974d3f88ce0c6269ec3290d2134ee2888aaa9a7302349d84d35891e1a42699c48b0d2134be31586629a5b119c3484d2b865224ca694c14302760b5268fc255255d0b96a49886505c9346e6ed84769a3311cc23a83c7016a141a3c8c0150f21310607d8c409a2f154c0c185089a0f29542938a569a0b0fc483583f299a316fc2584caba71e5442651d59f017e0ec264fd4c71555314634585bf098506260c480a4858b0b148254c498db2449a622c19f1125310607a802897d3098c9264be38d16172a5d6c50f15912df614694ac968707bca524a8585fa208a49bcd0716852236369893a8edf035416a4701a72a517a365c7bf0d21190683d861f90ca54f2237d56115a90c16751916d2819094e2378bda8217042c542423782022a420cccf55105504063b7806f0392066451a8641020248f40db8a4f1072215c1294101946a01bc0e48a4f151204045334199946a01bc0e48a93149e299c11b8a80820b351429085271a5504062ab827f0d2645644468fd328a20664923883b107a146c082840b031a3344080878d200252442628d052bd60c1211bc27f0d4245644468fd328a2491c0cc883b081605a4094944519a204043c686cb060a52420ccc27f22b222347e99451248e20ec422840b0f1a1e94a8a9491249a08dc38040878d4233444468fd328a206640b4840b0c3e064c36580868edf1dbc54848ad821209fc18088ad20e5215e180915f244e215c41048ad8f06470c3c688578a36204ca77478ba7ae1e2c28d8813828e0cba380c0b70e011dbe0378a350d421b1c42287a515262a3c533826b28191da60e194888c8301bc549451f84ce562a173c2e715010a9e15394f91aa9146631f8641014907260e48bc1039240fc61541c98a3e0bdc2a08bec82df146427e40af8d2a4882037c1c9279a0724357881300de02bc3b48a8909aa56749e1816f024630ac6248bad162a26dc62281d704c606540848f9d25123eaa057c06f039213544098a89015e1dbc0b781c9098e01ba3b7c6952bea30ac6248bad162a311c30481d704c6143437191790ede0bd48a587891899204e0e484d100dd1c9617b87248ed31514447865983020cba230d3252af605b20b7c16f14cd07ee106893683932a44544806f039219644b980f9015e11843b484c9150e1264541850d0d3e2a14233855f03f51da603795f527da1324541465980de134c4b981c9824e072432c8a9114ce2a1c2868a8510260bd427086b90a7e1be2275c4eb0e59196603784c503922a445338a8322ba20ec41c878d102a1e0432c8a352a5e293a32cc6bb14322a240578a4f0cb22a3410690d50e5a18340a695fb05ea2a1427582f083932a440e4846188c22a2232cc62d086e0f461e8820f928e083c37a449f8ae2082c61a43fbaa161bda17dc46517b506462868a848217144453f40af94ce01bc0c8810b015e134426a8fd9151e28641338273201906460c88a66844b03e4ac4419180de0bec26481911512293c34a95f515222a3c5438a831d52180434f850d150a119c11286bb01f256241428691039e4bf2112c499146a03e411242fb85f6064603784c509a6293c5488a8f14ce25cc541915d108220e442287150f021e94a978a351432099c9c387690639042e08582dd02160b6c0c882fb89c2299c544806f0d2a57d45488a8f150e25cc36686011d52204c286883b09320bd45428815247614fc7248a8d0c4e0e9c2ba8fd48323042c03784d314ce01bc5448a4f054e064426285570d762a4454788b1115a25cc54186cd0d3e210441c88450e2a1f4c3d291b910ae0bd417d82f90df2)) (q (ReplayFast.packedGroup 6 0x26469318f43068a4584539489d94f24ef453a453d8a7a1ebe651865e8e633e3c27c87ae8bcf119ca25832e86ff1a84119c6d52549084635086c7042220ea0c9c5ff0bfa2642039c97b298e25d201ac035148a1a8436388450f4a00d4039818f831e0bdc52f418f863a098c514407394ee00d601a896d006a3b7c039934d1a1901ce76f86cd108a1e94420880f107620543be80350daa412c2ff8263249e4dac73890fb0326063c17a889d1142227c5188e17041a3ac417c816d0e4208cc0ea8a43147630042bc837f0bce1cc41ee8072a09700d45094f559426005c5204edf806a28ca686c6cd108a1e944208715148e09acaf393930cb60c745218d0d149500d601a8edf12e22614a0985f90d421b1c42287a510821c54135898912d6579c32d936b1a1a260276fc0351eaa3b7c13986c51f630b8c9354edf9eaa00d413986c505c6285c533826500b63b7a7aac0350d421b1c41d878d1e9d3b162bf958c9a1b0bd430693a0912f063417b94b52abd1db6135831d05ee2852043d5a5254900d601a8f55010e3b1222ac29d1e85021e35086c710761e348ab86a10d8e20ec3c688450f4a21043b6808704c612fca068a65149e44a402d845514b9021e35086c70aae20e43c08841101e286444c88971f6228745ed8a2f010e28525edd129144e2f6c2bc8d0d229d3ec62628a1f2a5e2852762cf550d421b1c41d878d1d8a455c0ca86a10d8e21143d28eb7249e28527aac6c505c6299c4b8805b1ded3cd62bc81e527764cf42db860d14fa0df48a78a6c9d8b288c25f8a58985f0d743f84bdb944e287c2bc81e506fa16da01ac0351f6113ae52d8f9d1449101634386f8806b1a8436a85fb16da45648b09167107621141a288150f4a427c01a84eb070e44dc2229511074e1784306866904be109405f92f520d63b1403b84050df50e1e0eb838689d73d54ab540358d8a0b8c3509161068a00d42628101185e2db48ac88390f0220ec01a84c520961ffc080941114a100d623c86d50bf62db436286a122ce427c8b08345116e3d54aae8f351e860edc07a80fb09d613845ed80349eab456442287a510721e0435082f7299a07f418e4f35aab63ae60eb8b1696db1a84363883b0ffe2db47784405a96a1012617c4452a22465c3ab839907363bca5b6c1d7142d1f8e17e8f348e5b46f477a464d8bfe17e459c446388662d6221ec5ff0bfa2ca21a3d14f0fc6104c69094c485e72db425f8c66842320543c68b2b198a30bc1068c490e5a0bcc1d3843c806b119436a86a1092a17ec8b0909f068a124c23186a122ce458401a86d50bf6427c8ac883b102a1dd42ba88450f4a1ffc080906b068e0844aae8d3f074e1cb41118a1488c71a848b09167006a456441d88150eea15d42fd87ff092a01bc32683472aba08468ac88390f0220ec3c686a10d2609fcad588bf042220bc92a80d308c5193635c8f5528de1932693c39b1ded0a8e22c86a1054504c60378d268207040c09844a38bfe17f458242a38af241dc1be85b70546128a30dc1231d0205e42b7437f8af2186c1bf85b295373ae4ac28a9a963f316c58f4e3f92ca1f8475c8a9b9c7e55b254cca9b1531455e4b584bf12dd43ee87d8a328b7729e40ca8ada85630ac42dd44eb8d1e13aa628c68518a1410e34e9042a2731a7c93a46db8ce21b6a5eec01f17b906e62fc81b892231a244885137888a0fda158c6b9056144a6ac1816c9ab301bc6ac4f8f8b063e3a80bc6932731105623493e68207012408143398672105240bc695202d2046355881080cb0134032480d8c32205a3f4c68b10191a0e34a86828db71b6c3f44bdd80262f72890c28528b1192e28b91208aef145c3254347868e15dc2ca5125aad217ec889ca7312fe065456a50fb947e06544b650eba32e0fc2873d12b22720e6c78e50d5a2223c0c1cd91089fd71a3c1498fea9a8f34fc1e380a11d4e351a6b7c7d11ade39c2566cacd1ce12446347891124150dbe8f8803f06dd42de0508d409a7b1adc69e50918d2247c424794b8a1070f7c30488fca0ff0bfc870506b9c2e0c72387c345263511ee349857522c211ec3874d3d84f634f2676c58927392f6e919846d17b52fee3ff8ced15ee41ac4448bfaa0d71a843c68b7519da545c57b506795a6143456f44299472143c51e426f84fe1a8436388450f4a20e43c088410e2a20ec3c688bf1d6e0bdcad58cc124aa5334031831d02c628a411f826f08524b427f5d3e709d5330642287a510821c5413392c7270d13ae1438c41128a1fc2179c27f097e083417984eb198115768aa855d12b132fe7f58cbea0c314cc82094b4959b1b6436a8a5e95432b342888aa097ff1a4c3f392a50ff219cc34f86a10b2a2ffa825cf9d05ee287ca2e896a9f9750847e54dcfa8262ba2665c6b71a112dd66e78c6d199612fc5ba5047804e0cec109503f804a0f1a571ca4115c63ec65128a731f3a296a7a7ca4715e628ac53c84bf14c13cde12d951b03e533166628cca9d772ac42898ad69537143454d4de19bc22ac271bcab30a2e2a8269dc6dd0aca34ec71b4ab59f622ad26d9cab50a262b6a3f1c7210fc6453a6a4c4130ca1246e75d8d488a93152495e4245848a246a3f6c7ed1ae614446d94bef97de4a92673cce7155d2fd660092a497df19d4350869d17ea2fbc8738c1498031a74600494b9e9e14844a54ced99da) (q (ReplayFast.packedGroup 6 0x941b64bad895644d2244c48917452dd62bf8e6096db35a4689842f1a99277ea678ea08ed318aca87876929250ea631583a893af277c4e7842f13ad2c662b6913494033fa41cf8fd693d33bec1cc8efe93cb114489a488993d2280421689e484db09b41e242779d2e222413b4ae3a686199a21ad231175509de13b8e98884f10d421349e9885610cc4f44ad98d0e0d0a559cfa91f5e08a479248d791ae3a1a54cca3b00d60dd4165873129012a564c2898712ea10b4af44a4584ae086a51dc5f10be601b41654a29807e03623e2c57904fe1f124c8c03f06d925664c1896d12de25ac4ba8fb512f5255e35694ca927f4f841b648c7804a005407e448996e612245ca48a38ee646748534105820a351469b8d4e912f578477847c39dc60e647724435886a1f0a444c39f07363f6a418c68b0d0e3f7a3abd0fd1dee0e7c87446138eae184c4638ef28cef126c87945d79dee175c87e464d8c9a19da40bd003222e3fd23edcdaf02122fe23e9ce810df112261a8848911111f0e4ab8d6a8f3308345b947758a1e2b4233bcde71c3e149c74d464d9bba37cc74d4613a1c60e6477645f98146488a2f3d0070685176e34b882d10060d442ca867d2025109e2138d668bb30d343d845138f321b1a060c0c12ad913ae6fc8d850a1a3632274ca7d14ce29b449f8a7489472a6428a8511158d03061af94951d8e00e403b809101820f348db424384862a5223dca1b0a22288222dca510a22295a21cc69f0cee144454b4233846629a21c3cbd90d7614ccafd92f708320f1c383837f804a055a1abc6bb2bf50d2e3ff881526361f6c2f04305975a2aba179cbd9225e34743f795fd014909be23385e706661422108d01d04f624ca0cec69d0d3e333a01ac6bb0df1002e0058a45006a0674266800b042209bc51986e11a1909be108826f033a002c7ea8445085228cc51d8a130d9a1a7c13188451d4a1e940c6936b296a385a176ca370a2228f2137c991033b09bc108819d001600d4069900c85d3075c156c26305d109be0058f548423002c36a8e710bfe284a0cec00b1fb2002c36a84a31ce1063e274829e82932acc2898ad881a7561407c8a288017034c00586a10d8e21143d2818e81a7002c53b40878d8e20ec41e87ff102d002e043800b092a00d409384c9099a067450e8a230d421b1c41c878110761b540a480d31429067635086c710761e3436a819c81a71e3417b95ab1d6e058c3c686a104fe56ac2ed82ad01a6116c936408780161b5401a84c90422193426686a1010d084635080350016132426682f32b4a084436a86c7254a20ec2ff878d162609fc1768831058e09ba176c5ff162623f459e88230bb20bb2179c6d5165617fc0434211806a002c2648b370daa1a8436392a5107229cc108847b04fe2932151c5ff1ce109be2ff8fd31e322cba121c5fd193d08ce2888a6e833b17fc25f956b213d02e63708d3a80171a8411986c710761e3401a81271dbe02e40058bfb1e9e504c1218a651f3a0672121c5570d421b1c1218f9d19821adc66242438dc21a8436388390fa621044078a19143e2854151826f0d6e289a0cec19d1455002e05c800b1dbe13ac35082330d8e21143d2883922be210440782f3088a0c141a58f9d249e557c1218a64869728645ed8a2e85e72b8c28b8b6c817302e41bf85ff0bf228aa0ced413145d02e60058edf09d61a8411986c7108a1e9441c878122be20ec3c686d501721114182909f0bfe332c5ba8b192252541c17940b98daa328c84f400b9dbe155c35082330d8e21143d288410e2a20ec40a878d10721b5444b8b9106fe0e1c1e78bfb033a45843ba847b2a2e0d2c1ab827f05060a047a788a3142a002c4ac938722aa1f0c30980b90871067635086c7108a1e94420871515ca2eb4512819d1b9d2fee11984eb15c7294c7ce8a1c912f3b7c27586a104661b1c42287a51072457c41d881520960e1c222830515c645841a2951102020e9c5fd85e10c1a19a412f8ea5112e0c721c3c4eb20961a846739161070e459a825c6d5243a427a6e7cdcf15c93b7e27582331dbe55ac7ce8f35943a144c5114edf8d421b1c41d86d5254a17fc50e8ccb8bfe285450f84590bb5331635086c710721f4c420880f14aa293c1518a5c8bb71a8434985da997f15fc6654ca38d421b1c41d86930bfe17f45b78b55162e11642edc8bf0bb620ba275c03509a613aa518c5fd162d13ae01a80f909d621e45184c8f86be07640ed8894946328c411986d5213e09e45b6955b29463e745114b6d94a23e7450d4aa985ee479a518c5ff0bfa286a275c03501f208cc27586a10d8e20ec36a86930bf615d48b0909f068a3d0c249955d08ae20ba44ecaa915620df45404279957a145454b42338d4208cc13c89910d8e2104407889d0c9a1b545358a79142e42041328a7d21121adc2109061254a18de2878a6e84f31a84518823316da1b1c41d878d194605ac75e912904f20d140ec863703e63d843438cc50f9202143c68a7d149a323c5374ca38d421b1c420880f14ce3cd453a4b6d96da29ca5a5d40b197d28c6119899189a600d221ec533264508ce36a86a1132208ccad292a50bfe285a119c03501f228c421e82329463498c79991fe887b17fc21e88e714530d7c54d84151696124a4c8c6a11322569436a8a2893231a8401a80f90daa2644514cb372549) (ReplayFast.packedGroup 6 0x35a617b9153044f0c741138a24819f1e34005869309ca033c3dd8e8b1cca31a43898c81ab563f4c8a94c69963a181464340cf80161754ab595a5201a033c6d9414f829e47fa52bc62d29b6198ca3f802720691d560a7823282673a9c09994f52969053e23d8aa308b6053c17647139612181460b43d58dae1b6452b421598021b1c10a8a1514c21c4c52e4215980208544b58985029e25b210acc010d8e20e43c0821510721e0460083d5148e290c389ccc100321a1c93043d585ee54bc3898ac0842b284ca978a1e841f18b435c83d5041d058e316820e829f0bdc38940cf8d423adc13f88bf05ee56aca6692470e26058c067814f0eaa085262ed02f156a3f543508c5d14a60cac5284c5d8d420bdc3898a1d0656286a3deca1d0a1e28820a5c53302961ef42024c1d98ba3204a958c68982b1a743508c150ce21a7435094091839265e4cb8d689d173a2c302860919d13a2e59c86011665365e0058849167633cc67c8bd51a02365c61f4c2d868a44c2456c8ad16f5304e3708e8a906f1d74a8a8c370c0e30b2006cc13001a20da7edc5730d2a1eec371879d0f26525c7304fd38416051c8fc4e8b8d8e20ec95291271d153d5e53d8d99832a2b7249dd01700164f649be8e271b3237247118c191c5a3d5c30c85170d5624ea6cdcd9b0c162e5a7e4c65d0c12181c0428b5696ff19740428b7e9b07277c4b54b7f96fe360a7e3c6070c122ca225ecfa51c92515425e90029f3b0b2c6964c25abea12649524bb98d2e20a25d7c267270e4934a068617177123fe369860504ce1eec926955e8a3f147c7158e390d2a23fa28fc8492b36147c7168f9d1755147e47f8695175e32245ca8ceb0a3e218a5cec2fd05fe2ef247fc84913d2566c7e38b9d0f761f9c371879d10ba1fe43c988ff174e33f46128c95292e3fba687c51b0c1a56025cec6d319e638c460f8d0f173913ae83184ea9f8f3d5c7aa8b949bc7571c6f14fb5801633e45ea8b3b194230fa7d7cdcd16e631ac5fc84bf19913ea62878ad29f471b8c8bc879305e230fa7ced3d51a010f2681b83c9205d3e1e24888c69edb3e942a785ee9ed33c0c884839f22353d9e4ef804e9eb310b49df4f5799d6306417f8e2c9eab38ac84e8cea81e303c44c44ef98962137a74acf871df204bc80d4d639f8e3a541cd8fc893d3358c5d386011729277e4f489df1d1d229e78188a720413d3e7819021025e3e2a7a5cd6b2b253c9688b840f0cc53c060828f009e33521c3324bb19f4a072c0138bb09e23055407348699f163d2c4349020950324bc14f432395020c8c5444991a55242d2463c8c713211776122884907be420c2ee935f21e93c3631594931e0f51fc3324df382aa14126a2cd451be628aa780cf89203e3ff439e8f009d97401c2078a059d960e524cbca050c02265a617c365185d3bfe19989291f463b2c1e64ef3a54a2f1421488bf2abd04d609a856e9ddb161c96191ab0be93b8e42b8c2c9dbf32241068b948bcf179c2494e658c0218245154dfb93e639926b5cb5f25be42dc42d4d0b824a051256ccad918bd338e3b9919d276d32166e68dd51b9647545b94229a162416c1148f4895b332ec5f88b63097e36923cccdcd0f3231aa2c4c58915b217221dcc58d1bf60ee2609cc8519c60bdc6094c31811e02443294bb18b1a387a192cbb106492f1e35386eb2a5a217a5d8cbc706022ec46184c0d8da64dfa4a5c94b1ad52dae6b990e896a71b4c36b8c0c8cbb2dac303860916a51216242865d1a153a6e781911b073a4442732cf01221e0e7488c4d919ba218446ea4d739b2239946e44b6b96d6182c6b948ab8016212445547758eea2ada5e2c63714d52ebe6448e2b19d638b4a0d8e22893b12745e282fd05fe2eba74cc6851c3d378e6e68da51bc637ba455cc891832389c13f88aa92731b4c475c6d914c921b649c886d11d53a5e3048e8b8c0e286a743c5f5148a17ba732c34d06a236626c8c34f06a235ea455cc8911562e525b6cd9116d9353e6a7854b1cca2b0c57e8ecf15a10ef620a8e132ace0ef442d4e85a7fe24ea4f6c6950d2e27b22f3c68b2aee0ca21e4c2ff1fa90d0e1a1856f0792179a1a1c40f068537b63f88dfb1bd9398634a8f1083970e446788fa50146072a70fd43d0bdd384e0128ddc9c0f113c3094d9d8b3a3fbc1a98d9c9bfb190c37d4343a72e0d0a6fcc3c31a7d31f636b86d918f937ce3028601144937b634683b90fe131de36b86d918ed379e36b86d918f537761e195669b9f25dc287897a87730ee42fa4d9784fe083430c8fdc9b1b4d9c2824b938db2322a5adcb930c0a180c3008b5a972736345c9860b1b2d3636303860916c1252e4a58e070a3a37b26b5c94b1c3535a6502899c9ac718143048e2a9a9f377c6fe8e130a3a37d26a6cba9172e3c1c5924a058c0a18245024d458c0a182457248d791ae3bda69bcca3226934361c585ce999f32d427c46bd8d7a09ec2e9423f848e08fc85d4ccb895a1a42651c491298528060eb8b4e927f010449f49e9914e3db24aacef5273a358a3d4c7a913d20e6c1cf910c8f53441c77c839d220909de5008ea0825b09dc09687a90252328a129c95504a600a264fc40707fa3c32096c12b025a327a662c39f073a4322651ce851d15327e7b3839b1ed104b6097812d1eae0e6c7ac42239d923ba41118edc97f70fc47d2913497b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7c6aa949509bd044626f811105c60a7c3978e6d0c360b8c11b83931dee389c9f18e748c37002c171829f03b2076c27c83290c3615b47738123084a4f2a773ce83130d186e335861b084a5272736c2e31be70a7c662c72f1911044608884de91af3a6410ac44129b23e848d5411185c60a7c088868b0d0a16042c784931bb62a02088c2e3053e331408881dd1bb6010409084930d0e384411b90411ec6235ca6c899712e225fc10a898682230b8c14f81db09f22254194835f0d220b5c0888ffd29553316171829f0e5e06f4a6c8c8984e64f2a60cc7211d3e060481548879c562e544438ceb1912471c60c49ef9be64142179d29306ae0bcc31e838693732e547118f548f873b9c66287c291731b5c36c89b8847708ec2fd88b88fb71f6c4f74c85990a37525fccc6b17f233245b98dd10f32471a68acceb2162497c68a4e31a93235b2495c6bb1255389e31c95c49a634f6480b8c912ac631ac5fc8cc90f3239b2341c68319911d969dc8d048c731d941e69001014618e46984e239c4633aa2edcb730bb62e524ffcc7d105a200c4ff4c8d9bfa169a605d01713d220b44018c0b19d633cc8858cfc9817405c4f4882d1006302c3718793191a389c7f78e309c4f442c5774c8d983232046f74c0b991a32248858c9493ff2bbc7f78ae690531dd4713431981e603dc2999293027e24842b785a707d21f0418c448781d21dd41a289ff105231f43f386e30f961e4c7d790f7090d20a61a28af9145a27fc074877518fa20a466995ed199127fe34b8ab690531dd463e87e70dc620a43e587930c1a537410589ff27e2121c6058a389a4f405c4f48c7d0eea2be45738aef27a61f9a621d0f11a4e43a23f8c68d0fe20d8c2d349b19f3e20cc4d8878120ed097612e8c42990b4f4464250e3a982193a864d13500dd3d767ae8690a0970c641e3937b01423a9c2824de38d0a1a1caaa8c429ae735cc9fb426d84da387a2bbd34f2b8e32444198de3244e2b642bb8fae8f9b35ccae38a7b15ce1a0c87b84870f9a1f1c4019227209542eead185a700d2248285bc6870d0a169c18c8db1107d22263168889128d31c66468c7118be3224aa18c6aa16b37ac6e58c731b3d04ce29981330a0a1a1c0624edfab8e389e393806e8e8f09fc3a34e2399120bdc60c4d159c4e38ac71188871a2937be6758e2719123064ac38b94910f3b7c71344bf910e4de46f784bf180542c68588c189e97119c7a58f42897f2dec25f8c70a163389c64484bf17292ee66af8b4f1a4a35943078bb898671b5c36c8c32a13f33ac6798cbb19a6550c664472795de2b0c55b8ae70e4e2be2840c68b0b1a0dac249503f9a8e23cc69f40c58a6603127c1ca3705ee2942736d57d1065031682080c49c5f2d6c63e93fb202e2b9c55b8aa5109643dc1a98e6c9b9b28ec7c185f49b5f36bc6e4c69515cd36be4c387bb1b324c72396c4710e5934668c990508d0731f45fc8db91b5e372c6e48c6b110e4fc413f87930d05221e5fc8dcd16e612fc635459b8b36221c2b98e2e94af14cc6908d190e0e140c81f80b485af0b5c0b18a570d0a5362820c569208141de5248ac32a5e298a80ecf430a664072835c6872415412e56c93172b7215d47174c918db21b54648501d9ad6392280dd16f232a1bda70ece151c3a37149b4864a82233a04091817902213ff60ad8177030604427cfd09d14593cee93888291e753d8e10d91bb013e028c3228eb30df91f4e348933b2acd190e00a80130c8a190c10d83c50be918a631487d29d5f056c0c081830df126ee8dd8255061a009cae749b193760bdc4d849d78c1618146d443bf877e190c2f74889a6021bd22e1c5c31ec63abc0958f9e8acb22244eb42438d264a943638e370aca20f41214ec19472294c45f8a6a9d3b0d746204e1b985e4d626fed1f11d3936861e28f971bf9220e5ec8882941b1a4c29592a50d3a36845068cf51ac23b0470d4ab18d26212c95287cf0cea1a7455849b5aae226d27e4c6310be12dfe32e8485153a3f245bf4a9d869a0d4454e4fdf85fa08ca6cdc9231b353f76010836d295d3ab609f856e98873ab4a548504878700a41e18c429d3318b474c81630cd21a14a3f94d8888318b422284411f52536434289472a721bd27d4d1ab2376027c7cec54d24913a660b190351d3137e66fc8c40876f0edc2c8931e9d6f0b2c7148691004e4632714c2cb005223cc2f7960b0be9039607291e497bf0654511435986b223cc5ef4db58d760ca444a892f02264a5c169830b02b5319e8598f9c8fdb321c63390630fd9321e2f28c771ce1319e6da850f0a2e361260acc150d991c5e36392a5108219e436c8717101e16d46334c1d9c522ae2558caad09062ac2579c6710db2307464348ff978a1ef499c88ff1f522ae23f1cafb15e629843f18aec99832b943028a24982b30545e287bd19824ce260ac83d0fce1b5c36c8de71866330458d470dab422f64299835706121c3497b4227917e0bdc1134305801631740a58c15060a557c2148bc505ee456441d88450f1a1e9418e87bd04ce525c8318aec982b30549524c5d96b62fbc62e8ce69ad32d6c7b287ba8e27002c75b923b155a0f547ee8c150d8e4a9441d88451d161e3473287a51ad21c4a7eece7118d339946344eb79802397c34986c7107620e4422878d0f021e940678aad0f763a2c7328c691482) (ReplayFast.packedGroup 6 0x56fc53d861b145900ce3168f6518021b1c41d86dd23661084334825f0066082ca6c8685128e093c44440339d820cac0198a6c86571b1c42287a5063a3e0c1958a5b2a0a290236ecad51446312452c45439a221c0c334453d9e961d6c316854329b611d63318305818e113a13cc111029e0024182827888870f8c28485070a8a53ca1d0c52904a109e6088814f0012033c13c87470c5a53741058a7b145a298c52482632a0909e6005862d0b02537473c83c10886002c31694dd041630047a1875b068a146c3638843108a1fdc3d28279084219a412f83a114d229c48d08a6687430c747c183a1184a10ac52c9505147d0e8653f860b0856288a13cc6c710821ecc23a8c25074209e436c86dd2366296213cd2a5153e0df413c44758d8e21043d986e114fe39748d991491579110e0a982e9811e113c7d04153a356519c10d40cf8222053c0048153018a002c53d888714c628b41748af4818b031413983bb019e110cab1847519d633245ea8cf319a630fc67e845904fe1aac36c906888eb405cab184751372302c0eb8a2c819f03141dd82730886300436388390f0220ec3ff80cf2b4a3a2c6eb8c3718721d6458940cf84e6033c23ac6d91cb209ac1318b208887119cab380231bb62a62062c27316b6031475a8443202e427c63886d91ad21f9c4dc87830ff21f2c85a95070eb22c3a062c2730d263004363883b088635a45798e5904d60312221cf4327c64b5454c41538222053c004887d00162e84648844301a62fe4ab186970f76202c0a9800b17aa33cc67e93bd19f1110e005827314f62db457c4153ab6e3682062ca6914f229c49bb8a168013139409385570a66134c06284370016054c22184450e0e402c23a840f06ce35cc8918f8d22563f5c2038173001111d62228e7b1ed5054e0a194b4818b03140a9839b8296002c53d800b1a2a2bbc5318af505d628b20a9c4d3046e054cae3872682a708dc1b3814318ba52d47228e67081e0e6c73440c58a664a4c43e80c5052e1cc42d184750d0a27ba062c533018a050c34394b51aea140c20684510c9e57320a7c14f02a614f44ddc9bb001608dca9f8f25163720a45ea8cf319a62b961be93e8937718b4a6d866328e6109406392f51f390eb61d6895780161d1e4148a7a875b18b40b1868529b217bc4dd9249082e0eb42a68027013e086a29ec14f02220efc3a38445254e050c29e90008e8f053c0a983bf00164f6451687470f8b405c0fd474789a604421dfc62d1ff20b5a0a9c14f0222054c1df800b0fa21d1c069882919ba33245ea8cf319a630fc6708cad19f21a5c3e24829945a098c5318a492afe2bd23a3c1530222053c1df800b15a22b745528ac31522454457a453b80160d145688add154a2b0c548946315e90efe31683bf1346537473c83331b0e0c1606984d882a7053c088830502a6034c22282970eea1d1c0a190010a3614ec1d88829068a0d8c03b80bf0cd218345728cc917aa33cc669895719592b965318aef14922bd42bc82f7102120a62d38e932a211d1e3ba84450c5a16047d089a30cd222248e283450d32400428d8ab715862bbca658a9082a704440a7830502a6134c51687750e8d07ee63e8ad1154a2b0c5318aef14922bd49f883ab0d5207ea3a3ca7b269e186e1318da0860b002c600862d29ba082c269829713460d14363883b0f920c1477986d70db219ec36e848118c50c163708ec1235e021455d41538c5a39e4a6e8581137649247cb8152829f320c0a78c7d13d20c14947861b044e1d1c037422798fa33746758b3b17aa33cc6698c3f19fa117434a82268e8f2be44f484330e8e1a54adb8f908e8f388c9df8b948e3329ec94789e918fa2b9c34a86e30e322bbc531950714910c160a78c830222134c414422783ae1d1a0a7cc83044e30041ea855d0016053c1dc86c71082203c139823703960c145238ae515825434576455d9d16498c952430598021b1c42287a510821c5462b92a52aba2aa4509855d04ce2ff4869414f96b6053c952422798020444641827309a60c1499c8de7044e3a2c5fa42279bce4ce436392a5108a31a43d28e65044e305a182c6930d8e20ec1828c33178a3a2c3dd430598ae0c143de92a50dae1b6458d430584ce39641824c578c023302022c6c7254a20ec36b86790db231dc3ff8c63008a315a6d0cab714c6292434b953696db11345b6826b21ad320e14b811119061de400587d117424a3c6d08a9b17f243dc9c285a89b43320c3bc800b251e2e843e888db14f62be46d08bf90d2e2bbc57a860f1e753686a6483650b461a2c34289211d5e04f40734d8793763682641c27309a616a45dccbdd153307dc4814a5797f21a5c3ba8ba10fa229ec57c86e310961e4c3e78ad9097e2e845dc411195320444171829f1cda13842998a571bb6320c222900120c2323e05a906a990710dc80e84de94af14cc607850314ae323c26f4a57886e295c26f885b088652d2608d3e31e852a660448093114a06841718e8310e107ee2bc81fa93af2dbc30585ff010a361a46bc9d716c6180c5d3461b98fa37a46ff845d0c3513ae75a84eb2401186e6088e1919063854355827f2571044608884e089e318b41df8ddb1aaa13c430d844100262a6230dc669243e44541fb804114750efe31681d90b02537446b83bf1f5113c60b18e990d0a13c2088c11105c6)) (q (ReplayFast.packedGroup 6 0x1aec2cd81bd181e3d8a2cdc68b0b4e15de24584de87071aec1c194fd0c8a05322b5c44d2191157e51681d715cd15260f38ed103fa3b922a2cba316762e9c36a94bc8a7b09cc481442f9e26485467c879d04750f4e7e3875d03ca339210ac3d326d608521e9ca1d1436287c9bc8a18874356dc67e95b7074108c611893db26d50e2e07980f700510956a728254817b181405e4255872e17ca0d5ce03035508ee9b58a2c842b299c5358a6d26f229a2088c1bf1df90426088810882a7541c58740cf8d2e09ac8098f91073e3ba2004c009019e255c35c88891c0218b41278664826b002c53140cf8012033c0a982550269054e1c58a7b0716085400480cf04aa08ec64883d302a6132417181a5203236644c343d380121c842628c1905ea405c3ba8f9e842b0e2c10a8a7a8743099459d4215871620a4067857f00121ae431e861f29ba39e410a85d28717033c004800b04ab161c31e861f1fa1085610a838b04aa1524186438b871618f43db85870d72348c25b8ef516ca076c3f84215871618f41e940cf8742002c57c83a100162e8410a8cf3019e2cea10ac21507430e8457c83a114f614f41d08009085e48ec5168265251e157c6d0853d07420024217923b145a099463e928f0abe13242a28dae885f0e8429e855f04e63ad42b58c3f19e6338459d8bd519761b640f28265085e3e4434a8e512bca33aa2b5c53d074209ac2af8eb51b4214f41d08009058e151438c455f8c0a28b21d0c55f14f2291c35086c7107221143c087a507424dac17b8a608abf0024163853d04e600241ea855f1ce22ab493184c91f61157e3028a1322b221143d2876d142d15162c095591c36481229ec009229e230413984cd0a770b8c9e544f195a2144455243af8d1a340a004c00909e20ebc3a344f18d6e002c31e861f0016161c0b7448787aa39c2221c68b181e169a218cc91213a29ea1dfc1d71cc10ece859857f185e34b21d7c64100110eb63258aa48737002c52b437198020dc4520839b04fe296a1cdc6c710721e0415581e515c10dc65208a5b05ee29ca195c32b18061aa460f432b8d561ab46f5400992ae0024344843104e61a3ca6f828f052a256a060cf3301810b5e1998fc28267556461789a2820f1974363883b0f923f9c0998b79020e2d52099c6090c1635f2004c0090265033e0678cf8844f328c2d341fb92b6070c4608a3a826704cc26c414f80162bd2004c009026603e4270413383f6053c00482270a6604cc21b800b05ae137c7568445046e0d9c5b542d789a612447658c43046d04ce004822703f60e6c099422780120a741138009065603e40fd80e9046e0b5c2228ff92b8a3ab431686ef27710b5e16b800b0f990cae004829d00120cac113959f1ff25714a398fbf0c5a16c2113c1fb029e09cc1b8800b044e28b457c826721810dc60a783ad054a070c46085f08657053c19582d706e10cae004814f03f609cc1d68279046e0caca728d3722fa310a1d6c68b0d0a537c4ad432b846e17d42f78645222e086c96a8c4283f7002419580f701f203cc1d6829d063207ec1d78445254e3ab449083b1191a3efc3778668875f07ec005800906560eb414e831901f22e8424385a8875b002419580f301f203dc0fd819f1cf60a7485d90b721210e8659c8b211736541c586432b80120cac14e8a9b09bd0cae0a7800903f60cac1b8853309be036c07d829d194642ea1b8c00b154a29ec5168f7b15ea098c1d0948706e20834531437186e242b21d0d0bf06e30eac568432b826609e6139800b19224d3c5528a7b15f209ac7298ad10a2226c20fdc009053a1de20a7c299001104969528515143504260eb81090b3504461b8927882131d641d740cf84ca183c32d8825104e20544009023277a2efa019c10903ca2aca004c11100120a7c067803303f6405c0a781250016324429e4215801620a2092cddb0c5a13c43ad8545024a05140ac8529238a19a20a7d017039e053c38989e92ac627fc72f8c0a829f405c0e78b5b1eca085484f8c710db220b4401814f1ba2367471542159eca2d6c6008e5f254907ee6ed8cc503f626ec2338f432ace0fa4335904f084a471468541fb98220eb2019c0cf09b200cc004829f03b60764067811101a652540fd8fc3042a42cc72484430742051210ac00b11b614ec44a41fb8b02536404c821a82a7558c1358da0829f09ac46b8f651b4104d60058af8819f002414f8111019e376c6aa8cc5026a11140a79061191e52d20a7c445077e18e42698caa826b002414f80cf198a35546ed81350a6610dc7e187c12acd04d60888009053e033c66283bf001628b49ec84d30f89033e004829f022207640ed8033019e111495395c5026a053c2998c0f296a0ecc0a98504829f053c31c4135888a009419991370e9204d2067c0cf252614cc60784370a0a140c8058fc3004a02d40a240cf89a6033c0cfc00b269e28b455b869703f5054e0cf904f11d9053e2c08214819f134c0ec862d0b023a64a6e802510ea054c924809f1f4204942b58144806737cc004c111029e002406782790066157c0058c910656405c29ecd312ac628b46f7882917aa33cc6698c3f04fe1aac2b990790eb10cae00584bd046e54fc58d403384f2033c088814f001214f47b290170066002c6f78a2d03ae15da019c111029e002406782790a7a1d6c28d8f650066) (q (ReplayFast.packedGroup 6 0x15b4335431b8d9a39c44218b8b167e1fdc2b08195234225d2185c055001244ec18489f90c764904163830b09c6453c29c84450c5a40043108fe286170b1c271800900aa44ec184820f058e490476d86bb229e1c8429c860d05ea0ae41db844b0ade06341a390cf0b4e115c1a2830b2b8e29ec57a85450f3a0c6c1318a2c8a8b1f2440a84811af636e43cc916a876f2424007932686171c8417a85390d76112c2b7818d0f1e0d1c1858e6e868f1a2c15889268617433c2d38457068a32c43e4848114d50c2629e81cf058e002402a828506123554185834709ea4c7c91d81c1076d13d66a28d27155a321a1a3cbd9229e0d1c322806f213223c43f78bfa861714f41848d551bb6073c163800900aa0a142a884f5263e14fc0ce955706164cec0ab956e89eb2d6c13987ed14f656dc6b990cc861314f4004830900a90e0e1428e4107062012184c6bb050a0a5c16882d5061212bc08c94370dea39042c085d287071aecad9811902b60c2c16c42c780aa11941638009050a4c8435d83832482056cad984f5038215140ee8d5502222514107454593f2131400488d31c820224a45844f0cd513d6004863b08ca0a149908edb033a0ac415c8f270de610c68e98664870701542328009050a4c8429e81c1070607741fdc94527c90e0e02a846500120a1499082ad8b3e124a02ac055053a0ab426f43598c6613d40b642ad80120ab402a828501ea03ec1c18a9b05324b042708009050a1aec1ac92a7005207bc30f91e88707015407d80f500120ab431d86bb050a0e0c81f8431264a1e24319879106160fec0f78c41233a02242a6827108d3159c334443180aa002435d82ad0c760fec0fa848d23d10fee00482850d76015407a829928bd0e0e07d80f518ce058a156c2ad09bd0bae80b8c150eea2be42188544855b138400482850d7601542468691092209cc07d80f5055a161c95590151a7a406c5c888a303ba01bc033843b045a23d447393a511ed0ab602a80f500122f6408f848d0d760a1414c928a8477007401084768433068411689df10e504b680b8f650f762adc3ce87f304760bd401a851b205a261a039cd551a35015627082eb07f60154039812d09be355489780091a3a2f6434586bb050a122c853806f268a44d494a800f0fdd04b61fd80731bb6355417580550432002409684772a7a0e1a096c3fb00122f6403986bb00aa1a2c06f82eb225e073c10c828508ce122ca9d90a700de0e0c9928569129e04b44b7896b130625fc156897087072c644ef897b12ea14441c1407385d608642c8807300aa0fec175912f2252137c234848b08d6333c1c7808913ca22ca2c8c63d29b90bae270864307f6002435d82851bb60bacad091f30b210bae17583fb0c86376c6aa800900aa187c23b42eb8b5a00245ec83fb0c86376c6aa86bb00aa1a2c06f8285070e11dc2458e1100de2c644ef898112de25fc4b5897105d6260a2d6c0550c860fec6aa8ddb0d16086400485ad0c3e30d423b45ad80aa1a2c00486bb050a16b469684de8b5b0fec32180550d160864a6c800917b2376c6aa86bb01be16b423b85f709160e5c0378b1913be2a54325c98512d6099c4b8464380aa0fec00486bb0d162f6406f81d9052e1a2c14287010e1207d21fdc4e100aa00241fd8edb09be44bc5ec868b0b361aec234846709164d14037838f056e1be44a7913487f70fec270464196c6367c6d28cbb05d6317a31cc7d1116e39c446d43fb80aa00242cd83fb09be187e5ec86bb091652bc0378bfb0ace1fbc18486f887f7002435d80550d162f6406f8219050a0fec31d8767276e137c2cd848b00de2c6489a844b0e0609c41168d8287f7137c00480550d761a2c5ec80df1db60864142846908ce11ac30f83fb056e14f230fc5f10c86373217cc009050a074417c461b80121aec8f4942905f113b6276956702ae02841e345ed87a2153413880971249164614b945e80ab015426f443980824a521e8c08d26ad0be60048edb056e05320cec6bb05b2499c37c405589c2015400486bb050a124c9ee8edb033a0adc8f4814d03a3006ca14419d833a44bc2e085cd0c6614f20cec0090d760a148f8805517b21a440ce85912b4e4b549058e270a79067600486bb2c02240c1e8827282cf50a4060d4570ded015600482850d761a442c290152bae015427040a791b621b4738405580120a1435d86910b0201541c380738182137a02ac009050a1aec34880550b3e019624984de80ab137c2d4853d06ca0154a45890280ab002435d8285202a1d9c9db85a90d22160c2c08e27261618ec77f8edb17b2056c10c8921014a032407380a708960ae433586f904be146c02a8af515862a945688aef15221aa42f640558fa21a4c02a819d1ce21b3422d843908f6042c41e8ea5132201cc0b382f900b63c3c78a8ec903aa0744032419d94da29dc5378a6714ea29a40ce85ed86fa1f5a02ac0551f36286a2e9c0970c9d0e0e4c3897f0f5a261210cc0090d760a1443284fb07060864345870089f7002435d901a89bb57dc27d92e287a318b41e8421980120a141c1868b10ca1aec2e98219037a46ac6ed91bb013e12d416c421980120e0c10c846709ba2f641ab85330bda4bda10cc0090706174c432806b0d763d8c0118027043211dc24584e1001241ec35d8bd91d9601bc89a87ef02c614f22e9c06b0012) (ReplayFast.packedGroup 6 0x2df405380c1019e522c90f8f8109f224842d883f50ade0d0c28d84570476571c5488aef15862adc552837d0d520d348e0423b8d2608ec55d8abf22ea2a5a11dc69f212906ae269803482cf002401a958901f2136401a80092b1203e4039863b02ce07d417c831928cd059e004803505b60a14ac486bb025b04dc16a4073806a0bac03980091596045c26681ef05b60a1409681ab03ba03dc02081451c0639cc0b3806e83570bac01a8073025a00241428ced159607bcac4838b011203cc385919d099a4a7c037845302cf334489a412d80120a14175803500e62b2c432953d022e133416d84c9202a3af422b846d0fd21f445568965204e05140749453117901ce00486bb006a0bac096807302ce0bcc26c416781f24f0c1d98f4280e704b414e8072829b2f14935933880e704b40b382eb001200d435d8285029a006c2de85c50c7a4ee40d5807302ce0bac0048285006a04b40a6801b0d760b6c2de85c50c7a4ee40d5823b0fa2115c323860d03e224ac2d082c5068a044c93b814505ea06344668797188a3f8c55687e120261f846b78a7b15f20c845b941ab83564a5401c804107ea134c2b541ab9f2a16820a6c2db0d76053437a9049028a15a40d542c58afe03042d0412d85d6002401a82db2b121c2c0798273025a0b140f78865070624da162c009006a0b6cac48285026e4092096c009006a0b6c35d82c5050a24ac1759589061607bc07c83b707161dcc19f80f30e1609ec6fe85890c8e153437c82f51d6e0c2409643b7812e08ec2a681d10de90b16004803505b60c2c4328273058a0e0e033822d11ea49ac47342c5806a0bac004958901f20b6c142870b01e60c24185912f03e221940f7827312561aec13d8eb7071637f43e8806f214e0cfc2c4860d1722405c07491350876214c3f7822d0f7a122416282428617002401a82db04e6256a184c6bb202a15fc64685a709ba1d7c1798ff1246a534465f42eb85d6002435d8285006a0b6c08b928b08da132489087b9099a2ab456581c72b1203a4a8d8273002648340ef84b1094a01bc83686f5226a1834429822d061227a463e85da86132ab46a28ab10ce21c5a175c00902ce0bac8f981bb2ba90bae004803502ce0be4ac480f905d6077c26c813f202e03a41ab870d029652d43068b5b08423b7c1848ab5274a40ba184c7170ce20b1693882c485f3562407c86bb05f2412437b9429068247a217cc2db050a49dc945834128ad0bae0b38009050a00d416d892b0d760bac8f981d922c6076c93b9429012a028c08986fd09f2248475984730d210bae004803502ce562438580f30b460b1e0e38921012a07d20cec9211a11059e004803504e6033e16d93ca8183167c6fe40a7aab238a202ac48b219100d601a835900aa002448c800900aa00d405380c1019e2194a9e819d0612015401a8009018206740678166833b002413980a710ca030401a81ef00aa0a146768c410616019c116889a819f1aec142857f1d8a036451481db0b4d0306060819d09c50306067819d0181033e0ce8009014e00d402a8285202a115c236886504e616443e88ebd0fd2259446a84e3012602240d087212092277c6e7888110ee033c43d419d801200d405381ef00aa119418582f8814f029c02a8009006a1aec0ce9407264a18cc163868b0afe4b4c01e804110ce138a0cec055006a029c185800922760e0c0ce8b910d760a1414b82d105ea0baa1c1c009014e00d402a857f050a0a5ca1b90248617002435d82851d8a119496980fb07f50c263e89017155a2e444168803090e2b9c516953315e9030601a800902ce0152053c0c1006a0154053940709c50b1e86784b71da9029e0048055006a0304053816709c506762c3863d1fa1059e35d913b229e1c8431e82f5025b2e4417540c18012015401a82852642162c67680c11882522c14c895a8183002402a8035050a4c8435d8edb227603940ce82b10572130c37985cc814f3af401ac05500121aec05380c1006a073c0dd916323e650a404a809f0c761c84313853f02b613d41428e41100a046493e95b2806b002406080a700aa1aec096863b03ea42948f48edb056e129401a412d825a0304053920d00aa09cc0b380e9214a07d4a2b9429011e1c8431391fb0a7e08b45568d45145a0f5455841678012029c02a86bb0c363b6c15b84a50df104b600480c1014e1aec09690a502cd04b6956861a8183029c02a80090d760a149908465038e074406040a7814e0a74096420fa40213ac0eb847a825b029c14c82a4821318241df40ed850a4c842c78c40814f0024184863b021246ac0e7805524820b1c35d8285014e376c6aa8157033a0bd418580ed022211b4556812d27b210bc573412d8fa22ab40968b371ce104b6096878e81db405c02a820f23f25364a6d857104be03b45738a7b18fa2ab43178a2c81db03b453993df142d0c2e00486bb050a453c316811109520a5c16a40a7858e138c02a80091232042402a8309229e18b400482c707061f4495388c5014d04b68928e7082130c2c02a800922760c2416386bb050a0424271914f088a18b43b24109858e0c2c02a800922763b6c184863b24820a1410784fb0e5a067415c83b70fa236542a28ae715ea298c3208e1d025a2cec0848cdc8a8b36546b743b7a29e0edca6289df0e06112c3308909045a21ca1dbd1c5068f)))) (q (q (ReplayFast.packedGroup 6 0x35cc82d4161a02e571cacd95bf1066489c3f387cb0f761e740fd8849061e0d9c11b8d7320b608549ff86ed1d0a146c306840b0a863d240b08fb5097e2b620b0c60d0cae16ac2ea85872926082c0e1816f210e1a1c12385050c4a051c0ab881f1f4605840f14215985232646809497175507ee424959b202e0c3c13989b9074241348bc81d7167506e6602800b01a20674a49820b0357053470b8fd5205e1b1c41d88450f1a1e948a9936b14290536602814c833b30140ce8e171eca40dc7ea8ab5205e06dc426826b2112146c423419d980a06720cfc6d91c9a322c0eb8b24833b1b1c952852b10761b647278d4d03ae322a068c00b0b0e0c3c8418d9b16b618aca4981c306ce05bc34380d0821b18ac2c3866501323e0469740d180162d6ca49820b2a1e195c32e86e10baa0b8c09385ab046e465c36681b7104604f441d88450a36102ca8c8d630f1a1f243d2850502e6034441b8147063e0c74178823d016e189440e881f0e8a1ce4086890d18e6242a0b3c035180a1b1c42287a510761f2470b8214808b029c01a807318fe02e475e9017008a2124adf815d14f5011603980a71d7a02e401a8c05008a1b1c41d87c916fd029e14f82e300e600d405384d31e86119cab38167033a3af416b949325aa161c1e082e90435067675a88492b360c3c0884167853e0b8c03980a708ce0ef47a1803509a63014363883922be3af41b58167029a3f648f788572b59059e7a192d50016420c6cd8b5b23c2524c28d821b013e35020a6d2a50a5623aa053c035061e0a7c17180a710923af4adf814c82bb45e4419826322be2c3c5d5843510fd053627884d31a9d044613983a111ae39548bc8a7a814f0a7c1718035180a002c75e80a705da116c11987552926082c45f40a7980a31fc26992a52106366c74b891b036d01ce05380350d8601cc088814d06de057401a8849061e0a646b990da82bb00d4602830f0d860dbca9180e91c2e24e414c90db20a63d040ae92a51bc23f548178ce707ca410c75c415d8dc2041a0a7cde1206e2ad40dc8e36829b00d43618073014e04440a69467033a005401f84432095053601a86c3014e160484889a2822303ec69682cb207d03061b38110814f00d4039829f014e030409ac30f06ce0952088c0350d863844062d0d5046d0306039829f014e00d418786c30182002c9a795c710920314a33819d03ee088400a8fc32ace115c221834500162124649830f0222055c212813520261e6209ad0a9208a07f483841118a0e146c53d8a2d15fa4e0c52440c584e602741d08e35218d030601a86c30b02268c348834508ae385c49c80c12b8e2adc5168d791549030660286c7107621143e487a50429029e17180350d86134c7a18d2d08ce47c4ab384ed0fa60f042c080c508ea1992039c0a700e600d436180c10222137c07b8135001624ec0a78682826b0b2c0d5411180e603a4139839b022203dc0a081fa82232d6c139803518fe0b8c717814d17dd030601a830f00e6057436180f901f60b8c060848d0d220b2c0b38c750269030607c82e301f600d436182790596123434840a780e600d4361819f01f6248469a85a680e700d40538111006a1b0c060807312ad0306060949529920d9401495e526a903060538035018204460888035061e09563618237047738440e3ce1721a90446187834502224a3cadf88491a9d044663f83711d2e083c5ff40c1806a1b0c06080350d865254a6483650052122c8c140a7806a04440e380a70172405c11d800b127632140a7d0ef075a053a11dc035061e1b0c11d858d04aa08dc1b38e172222442454e889c84771a44a3685f4838f00d436180a7033f01cc0cf412d84c642a2088c0350d8604440968163014e059c0d5c69108ee0d044798e1e82cf058c2c785eb1e0d058e8b78f18825b00d45ad80a70172147c6028044822300d436180a7018301cca338220814f503c14f405581260152039c581191901560448095012e4ca4481403580e60d6401a800900aa01cc4fc811715960b6c264863b050a24ac35d9121241a4ca494581c708da5364611951b014e112468240a7801200d416d807300aa132456591210f720a1408b86bb2516562490681c729b211b4266951b01d2115c6ca9017155a1f440538ae728a620b46e5913316e5029e55687d1156101560398359001200d40398055014e03046ed86bb050a0b6c31d916305aa04449e184d8822314cc21b8387176a4002060c0090d7600d403980552b120a1416d892b1d4e030407c84d881ff0d2c41d40c1a56a14cc21b8707027e400202ac03500e6029c06080ff00121aec14282db0c76458c6aa8ddb125617b437a862d072e044423b805509ce4f2a07fc0090d760a143b393b71aaa376c269847700de42640df8111226a11040b140c180120a1401a82db0d76562417c812c814f002401a80730c76059c8b180a70182002435d828505b60b5409b84d91f2a3d0a060c0a700120a14039816703b2076c35d803505b618ec8b18b7d19c6002435d8073050a00d416d892b0c7617b439182d5026e136416d828503b2076c35d80d31b6a3e540448e071165029e004803505b60a1435d80730ece24ac31d816722c62df40ab81db03b2029c69480c10a66033e8008706818300d400486bb050a0b6c039863b02ce458c16a8d2903561d9c07f81d903b6) (ReplayFast.packedGroup 6 0x2e0a07dc0a700e60a14362853d17ba07d404a808f0146137c36091f1072203ec1b1873100ee2524271852f0ace0ec207dc6c5006a053c3f0852a81ef029c3bc80f70d8a00d407d81119aee138a07dc6c5006a324c81b811081ef1b1401a853d0d9a077c420883914fa2bdc578880f22be1f8c307869d26d9039636280a709bd03462c2858305b6562438580f307160b1c4da40a7814e1fd405394c901f603d44d18a9b0d8a169c49082c710da42cc31c853c814f01cc1428133024a03dc91e88450f4a1de4039835d068a089454d82850d8a00d4053852b020e119c13783e31f863924ab3851b004606dc17a80d10d82391c16c40d1a47a2104407869b01a213a453b40d1a47a21043d982fd01a1029e07b923d10861fdc3bc8073044a0d941a286d315360a14370886d167e029c09a86c1264216144908e9d023203942629319034a2e2c28d89df063646844e04135967e48f442287a51072457c42087b3026a244ca288be90a360634a4f8b8b0ade10841d2805b0326266a092c0f7247a21143d2877900e6089454d930b06ba1a6c36982850d8a00d41398e3f013a14ac4818107241a119c6a384bd04de08b476d83e31432540404780a31d120494228885b13be26540a8899281a329544b78a5d01a2293a083c233020e4dac23d4135826a182c5968b35131a03445934135996e32cc64d80d11381041e7ef845a81ef03dc3fa8073044a2a6c3628035020e2e946498135098a47bc738413580e6089407b94c901f603d436280350b4e0a143428921058e024cab8932c81ef01cc14280f702671afc2bf8d3281ef01cc11280f700e6089454d86c5006a041c5d28c93098a47bc5064111974a39c2083c073050a160499086c5020e166c80a410780e616044d18285264203de1a286c5006a505c36388410f662a4c562898915e203461be83a2818355640054045808a01cc06040c596b636543038609162e2c14a8a94d50416524c5ae40c1806a0314060923d1c2e20ec41c8845036e1e343d2851b01a203dc7ea902f26d611ec0cc8a1481ef00d470b923d10720c3c26482e320a6075c23d8a1510ae284a068cfbd14b6339c42b8a40818b030429590830d361b4c609923d108a1e945ad800b018a034491e88390f0220ec3c68823036e102c32b869b0baa535413f95150556082c0f094930ef6182c6c940d18eba4dac58440c598b2182c58e40c1818247bc26290368183299436c8d9b254a02e63508a4a814f2c7c62d8a30808b029c0608045006a2124187855f02dd011606080b9014e011413e803501a23ad426980c481a300d442495bf27fe566c06284d31b921b8c3768a630f26146c6ef881305dd0316424830f2b7e0b8c8298ae714c6075c0dc8b0f115a267a060c0a7008a00d41878849050e3af40fb828f020d02e601a8afd014f00d4022868d01ee0344347827d0d12029c06080c500160c3c1448287247a14ac41d8839108a385c7ea902f19ce02e43ff87810f4a37748d8940d26d60e2c0fe8a1d0b3a11fc7b740c5a06e0c3c6028e17033e4a92060c00b006a0c3c84193b3018253941b380c481a303dc0538035008a0a1c34686890d1e002c269823701a2030460281110da61b1c95288391fb2078c42b84a281832d6c06093b28223366c8f786c7254a20ec33c86d90ffe322c98b8c6081a330140fb81110266034429541338d8e21143d2830f2106417c84581fd063a0f4a088cd9b23de23ac95240f7808a03dc0b34107a0fa414a07bc1330015034610791ef1fb2078c42b93728183465c1d440a789be002c02280a7050e1a3470f82e30d12465c1d481f70549029e00580a7006a30140228287018237e43aa816081830b8c01a830f0d1a1a243478907031e0d148cb90e10b9e1772053c045001604cc26f4045806a0114011801100fa029c06895c72b360c3c424811101ee405cadf92990fce1b8c3e587930182405c424830f1ae608dc0b78107292608a44558faf126a2dea083cd73038651fc84381fd0299030601a8849061e030207bc035008a004406880a72b8e566c1878849022200940118ebd1ee61a2c2b88581269e08847e18d97269e00d4424830f2b8e01f41b480f71b562eac6ea8d6d069a08a207bc32b109203dc281851b239e1bb442e86970f1a3eba07bc8492b362adc34b815c81a3029c0228035180a03dc079800b053e041c09a8587033a524c315820b028203440d5419d96b6067209ac0a7020e00d409a4141804a008c70f85f1206a3e8410d4107808a002c05391ad134503de26f80a7808a0044012803501ea11ac249836b00e63af436186910ae216049a788291b2d01ce3bc800a808b00d40398045014e03dc0838ebd028105361b38d7321850506424830f06ce35cc0a090da820f00d409080fd007e3af418782e310922b9c86d8fbb13d60d4c3ed40f7814e011407480730b5600d460284df01ee002c2ea877903f6041c3708e171faa40bc69d86c7104606dc41d88450a36102c3c687a504c20c749b581ad04d628543bd9512820f002c01a80e90ef23014083814c83f740dc6cd8c050d261b1c41d87c90f761b6433d848318d905865ad816083c7556c52841b995ce2b445248ac3154a1a541809418814f029c0224161980a31fc95240a781f200d4171830f1c2e4382022c073006a0a7c05380451d7a06e40b0416f86ce)) (q (ReplayFast.packedGroup 6 0x649af86c7108a1e944208715020e1b845238baf04aa2c2a134c6c5001200649af86c710761ffc13c800b1c2e09a2143c0e50d1639ac28d81b704fb1b140048e16817333d43ac8b3c8033006432b86c50012002c043827d2926082c0e182870516082c00585870b561b1400482c50172419c363883b0f1a0b2c8a98b250c12075c90a42cb96a6449c58842c58016175491e883b107221148af87a5058a503408182ff10fe3a8c11e831f081605a431280b7103e098c47088e30e710b163698131224e284a145d2630d8a00241458cdf167a02e436b94328517498c91e852b107618243c68a132a2a2c4a143d4932a1e161c31592f9088a3e84334821b238a09c40098023050e15bc19c86bd27f909f600c86c500124d7c363883b0ffe0a2c16288390f0209f41658af10d8a00248338c7f224e541c59242cb80320a2c13e86c500124d7c363883b0ffe0b1442287a51072457c32b800b0baa021c36982ff10fe3a8ca0695b5081605a4306823d04be02dc077944d03ee0b2c465894b29d61894264881f155a1ce489388ee85971b14004830f058f44442d7908a83ef350c0fb42c5858a285a145c5930d8a0024043800b088a04041878bb1042b385c74d40198d8a002400580870776543c9af828b00320a2c005808707761b14a87800926be1b1c41c878122be20ec3e482c704522e7c005808707761b14ae28009143228bc5118215192e287434090e4858f0a2c005808707761b14a878009167a2cd4a6a8b1280330eeca8795c50d8e20ec3ff8609058a00645788ad70ab214aa00cc3bb00320d148da931510a6004c0088e1f0d16559a162c75914e90a2e00580870776543c13eca130d8a00249af86c710761ffc3ac8a4284f32f3c3ac8b0084d31a84363883922be29f452695650b0e040a114cea31a1e21fa10ac00b08ce39ac28d88fd036d04c60988a3e83a72b3c2868ada833f28842868a228263143451e4107a47a20ec36991270a5618045864103a47a20ec3c6831128b65452062c4672aa5021e3628593001201140e78103010e03142f291ef1fb2385c8ff923d0ab221148048b58818b164c06241038d8a00d40438607008a073c08191ef0bc9040e3628035010e01140e78607247a21143d285e50a2a47fc70b936b1445021e0818086818b1b1401a8923247a20ec3c680c4820701147e086c5006a073c0818297098a301418786070bca1b1c41d8e170ffe3d041f2859c8207040c3628035206e08a2081c607008a073c91e883b0ffe16741a7832281d33fbc7d387fc808b03a403980450d8a00d4574923d108a296c3d28be9144903b63698b9281d301cc5398045808a021e52886c5006a2a9c91e88450f4a29a45f48a1a808b0114074808702621454112897d0d8a00d48f7923d108a1e948ff81e328a22fa45ef40878c0e2b3430386c5006a0b143038045010e0d1407486c50262089485982151e8603b427040e9808a04c41128107051614443628035050a181c13c923d10761ffc0748aa12822042a074d23d108a1e94421874d107620543ff860704fa13140cf834506aa0d3c1a483d7151a299c54188b112e649347a185e11de2074c11e8269040603a430e8102820f04c41658511008a1b1401a82850c0e041c13ccad3058e28bc831895304f22bc2083c045247a21143d2883b0ffe0a14303810705ae00642ce85950ae234b435f81d7144d0b5e1a2834f2166119c7a18df9257630f2165c13105171b1401a860705150b1e0eb8a2e8517131414542c598fe39c2145c52b14ca2b1436c93ec8453181c295808706a62ae2098c6c5006a04c428b9037205e294c91e88450f4a2fa411441318c0e14ac098808684fb0064262827d22c21a7c34d8ac484fb2bdc575923d0d7e20ec96d8d2c84f315c435f8d2c833f0d3c527404584f2067c51b86a10d8e21143d286c500120a2c49e86c50089067e13c8bc3033e32f491e827d107240bc771823284fb3f1c29542798d8a00d413c86c504fa1a8436388450f4a0a2c46f804485170bfc9b586c51136011213ec6c51142011213cc6c514661a8413c902f04661b1c137883910ae293213cc6c5006a181c29585e503ae2cf2137c00914f9098610589fa810f1a4c04386730ce2488212ad23d10821c54407857300324d1c1cc832c848f1c3c7a14229943a145c50d41318b2604c210ac4671c2504d62c58134841f125489c41fd89ae00d20fdc4150de1079e403861483c3028cae941b98d4620320d5c37f1e89067e3628034833b185c95f413186a60d3c09841878d2614ac0c387ba81a3145c1a680d08233046494541998c0a180c59441938a620f04724418fa57e4ed430694d68317182c6c441878dae2e22068c69301a220ec363867126e103463e480d082df1a1434682d102ba044c1634167814647aa0b0c1e70a923b0a0aec68b2b5103ee23380fb1a59053e2a983c71c9105360a2811709b10506252856e826b0a2ca684133830e0cba092c6c109723c5a053c8410e2a20ec3d380a6822318b4a6e40fb8316363207bd3fd200103961dd886b254230c420995c081a33eac3dd40a7903236ec1d3860d1cf101ce75e86c5006a01cc05380d10b45029e2d480a70ef203dc34d80fb01ca48f441d87c9024a1b1401a8110824b1b1401a8c93068a46b416b812508da559a092c24313ae2dbc0428b570bfa) (q (ReplayFast.packedGroup 6 0x7240968105061e152c4b9946f1f9a3e24094901e838b25cc1918e94825b01bc0e4830f076d00ce1da82e306a600cc1de86cf038a0a64096848b29be09547f583e906aa0dbc11d95671c920ee6788948c86df537c091830d884a240a11dc54b061e08ea12ad4ed275a04840ab830d2a8a09541dc9050861b0c3c0e5854b04770c344f9804f223904b614c81c505c61b3c1de81a5076a04b41a98f4306de3faca9f8355047501c6330807086df103c9d683b9024641441878f6721a9071617186cf077a0ed4096835300660f247929135068a122ca6f81c51fd619ac331904f0d2210943068271248a048c9b083a70bd20c344bf95e313050716792913529da0484186836e81f744d4a7683d12ace35ac0e280fa87a304840d289df077d0f261498f871c2244d21e0c6af20a10efe2a5830f009e37ea1dec3b509a20b8a1dcc3d1285d0ed626d812d05c60d4c01986cf051e3c94a9f83b5088a567cae2913503622f742b78005125a3d721dac367076a10842b383b90dea198448143b9861e43541e48245093a0c941ef837d06a21ec21dad13520062812096c3b5006601bc1718353025a0d9c26d959f1aee11140d880050add04b6019806f05320c3c0e483b505c6122c26886cf29be240c21294730aa644740828d412a3e04b21dbc1a50a963c021dac353006601bc171829903920c3c1db84db2a7e240c1da8ff9084644da1dac06f03920c3c48181b1084a048c2e88485114e0ed21dbc06f09a23d0c2a5810522390ed6afa89d9134e276c4df898f1fb626da1a9c29706a50ece0088bda875b1abc820435385c609cc1a9830f1c2e0ea682f8f03040643121cdc37112050d96187913521aa15b47b3435386e214f211dc353061e08ea1a9c30f0a9604140e4911c84434a444b0905080670b8c1cd835300661b3c14c8365052e136ca9f8bdd0ef2168c1c18d770d16088449485670ada46b42818121061e277c4ac436589a230bc1ae836506be122c7ca86910ef224841c18fc3275a048ca4680e780fe039a1b7c36f12d90e964c789e1134e4e0c4df43a3a34a39ca1cdc35305c61b3c139839b052e09cc5dc439b985e122c7ca94df12050e5e04793028707198ca3a866a86ff25ac9df897080670b8c0198371ab2e23048e4403380660d4a1b7c98115ca25e2019c2e300660dbc2b38ff5070a1c121b7c6af09b630bc1af8f95089a0d5648e8385120500ce0198353852e16a2019c2e30d5e18a401984db091630bc1b284910d2224840738147061a25b44b78971116a2602186c1a513bd00ce17186af0c52205c2688299208241841aa8db1235a280c3bc845f06a619ac8279245084a0c341b78a3512e62a2c541803314310dbe4ef8e9b12da25bc17b897086a70b8c357862909a20a64830835505c61abc1a943558e623abc1448297255a039a1a9cdb1235a280c29e4047808e0134777434f869e10ac2168b8c869f118c5b0428d8826194a13ec28d237d04b6233827c8233522c035891712d2243c47b811905fa04b208cd57912cd00f61a7803d03b20464402434f850a0a7c0ec81db0232283a1a5c6bf0da10d2613191d88597106c2b742c595221a5cacd884b0f9e2b0c9bc8aa484db02648d5826c85171354268828b0d6a0a1414f81d903b63e5444a40f5850a1ad416280f5050a0b2a0aec68502b90d0e8718ff482331a2c2c186c10f7e0464014419983323ca21a0d0eb0f850cfe21294730aa90ce680194e507260cec281432d8c3217fc60643218776559a18dc58110d50c663028617244a4e6a185d38d24090c2671283f685f30d6c1b187be85e71ad41b2848b06ba1b2a178c4451fc50bbe89b8fbf2b3d0bb61d08273013a38d486c42eb8c62198a172c6bf05c9061e26386b523a2061a174c285020e49da16bd0130cfa02ba162c285058a0b2e14f8ddb28be47cc8b182d3013e047a145c2850d6a136c07ac28b01ea12348f4945e858b4294145c28b28ae1dbca2f428b85a60b446d395f0850f12a4977427dab4e072a07dc0fb03963a9c0ab8011210109e604883b5087e5702099c17f0266072a137d59f06ce44d2134c6a306fa148c8e0425588ce4ad427b423d9cd621ac61a92171a72060c42c41f79c6238ca0e5c4671b1903f607e8eda836f14642f84187850a007404995711bc9041e8f982d48207003c7ee4101813e028432a40b98b0e1da2043c0c311d900661dd938880131b140048087003202e408186a10d8e21143d2810115f5040e04386c50012292a05cc6c504dd021e0db8087247a21143d2883b0d361b4c00580b90b0e1b1400480190b26041c2ae8103281a55746348263030d06de043923d108a1e9441d800b0172161c362800900321a542c981cb020631a429588ff1c2e06dc2628d06839748f442287a5003228cc13e91e7148d021e00580b90b0e1b14004808710d6183470b88228203385c8f340b98d8a0024080801926be1b1c42287a510761ffc05c81cb15f62aa453241cb98421d64588410182021b4c362800900324d7c36388450f4a20ec043859303961574083940d04c639940cf8186820f0064098810683970a1c00541018b26040413485570d8a00249af86c7108a1e9441c915f010e002c18783b90396095417f940d10fe3a8c83f884d2222101c306823d05c605a405b804d03ee049c16388cb25a1095613486c50012) (ReplayFast.packedGroup 6 0x95617e8b14849f01bc5418563049d05fe541806f0ac605fc127cd591ace35b48478b5082ff01bc127910305b613840bf8cad1abe355c6b28573169e0bb40eb8dd91ff23c4c44b83dd1a2505fe127910305b62a0c03785630d8e208c0408841101e09440bf82fd194a32a48478b2682ff313c54185270a3615e42d984df09363fb40bf832f188d094665382fd1899093e541806f0ac607841278d511ab6423c5a4424f950601bc2b181e10d8e20ec3ff86190f2a354a074c6190bf603a211dc29700e508d61809502845717fc392421b8d6205569e68154842b0b8401941f38d4e3f2c15541a3a48650320aac90100661b4206dc0db1ad9038e1a48ce904ca2cca06ec2631709035e363923d01ad036e17e8c5281af1a746b040a594fe14ac549406d80da035c73b80a507960f1404880a105d5029606b866b1cee021c0f9806d01c6068c2808215014a05ac2bf8041126648fca4183c708322f8a052c0a51cee51a4a3983c6814b0854071808703e6068c06b806d0cc6413c20c933b0caa16842a7904f222a477c0ec83c301b6055406e80a5052e030c0a28e830bae25ca10ac0d70b464cec33140e3842a168c03680e3181e141210ace770d1616049bd850481c713fcaec85a5010e035c0f9806d0cc6413c99d85a1066601045b2829d09f209c4a5584c11a71021e06b806d0cd6198c8278419267616842d1872b06660f1c69780871d3e038ca728251053a0a5c7c28ffb0bae406439e8ef6810f13fc043856e837f298c5618afd265e29ea071d1c50add035e036840d04421604902877904361cac19980d70896014c04c832f1682055427c40d7844248143bc804106661034395821b0b0201b4029839710aa119c19780e3037e06ec4a180d701ba1ed41798809057e051427041bf84421de410d840d240a1cac2c08053037e0cbc0ec894301ba08520dfc221240a0ccc20685810ef21cac029846704360cbc07191a3032e113c06381f3037e1b0c36793ca837f08842c092050ef21034395805308ce086c19780e30d66113c06384c90a75038e34881bf01c6250a110cf451252368a10dd2050ef2010403683330b02086c0f98221291a57642568b648443026439b421b881a481439585352759085614b82ce83e707cc4a386af006907ce73b83c726f6106437d41e19abe35b430c8d648397096ca80801b0566173a0e2c035038a474417081c7006a474417083591d7a00cc35784c7227601bc5568997117227b44be93751309071601a8127020a07144ef41058d5e464c082888e838f132c01941c5875a06920dbc2dd1db506a667887510cc5022e0de821b222a022ca38418da5d607848d541798d2a182c3ff877d0f76451c1f28234829f082c9b74133a32e103c81e83f0825b161c0db4105830a346207dc0fb04d6099459540fb96e2098c66340c9a0ae093c13a4033852e00ca05ac2910d62383409688310f6a028c853403380663af405a82e3053200cc14786b1020a122c06490a7070251cc48140c9820a122c35886910b1647c4268817901f609cc06489030b7a08ea064c587031a04cc1878273034a11e44818007013e028c2a981cb029e4bdc0ab83cf07da03244ef804f10d106362c3818d089a4a444a292350246056c1d7418d834a0efc4ef812102460044a76808d014201dc7f140fb8d621a442c5858702f2134423092d903e6173431a80fb0266063433589290a060ee4ab3418d87fe10942a9830f034a2ddc0068e9a81f707cc48183ff248a3f8c07d417989a201bc18781c902f209cc1d44179834a4b640f985cd120618d41ff84250aa62ddc543410589a206943588f43092604143459047274604b40bc9197214e24c49a180a30142106c1f88663047606a44ef825482f344d40bc8359044105e618781c6825328ac1358a16816b0a3c1718033053206340bc84db0d6204a45ee8367076647c49788121007643b410986910b0e02d410a8273038a44bc115856720ca4174481422ba0c23f8a0e2cb91068a0714494956713be25ec7488976842b0d6422281c5861e0852094c29905c600cc0c6817909b61ac40e2812904de0b2c09186292746027c050800704550b2e26d86b1038a09bc89a856708420634094836520ca0bd44ef837f130909be8538931059504a626d8359061e071c8538773126251cc09441c59a4215b48539134831b1ac42d48f6117ba07cc12d80a30b8225720bcc28f053201bc0e492b12bea136c17180330d6205e48f88bdd06ce0ecc9788121007643b410986910b0e2d1c0c68a67016a07142b789290a060b9c4a641c584e6146c1d2873b0b8502d61d98d210ada15a405a85c7271d0636acf8445036215bc28d8a19152628d49c18a6682f30a6403781c9061e0b8c01986b1031a51bc740812102464e8c0088025011a05e4348850500ee161c76381c4831b0a6417180330d6209bc4b9806f03920c3c26d832300de072418788a700de299c15392b12bea06346908e892456429c17385d1219600641fb86510e920f842e6426f92e60a6403781c9061e136c13783238ada229a137c29900de0724187866b209e522c0d88425248a0c240e2423184c608c212ac04f13e6159488c423ba39242847fa412d8d22411c9a2412995c609ba019c03301260074090808903420a644ef887080ab522c02a4033852e00ca082c1a500de))))) (q (q (q (ReplayFast.packedGroup 6 0xd3488f41899a4a359468985fd006a0b120b7c8db001615fc01a82db2ae205ba0c1ce3d001e0f142b784d70afe0784020807315de134c266842100e60624548416da8f6168a0a0d013156d003e0a0800f030605b419f85670cd5060e0c18141001e021c0de827123a106f619f81bd020219920c1c0350282078419f8183001e146c0438665037a19ac080842102d60d1414441bda7fa4a1432f41838d8a00d404381e100e606f40a0800f27fa0cfc3358665250a3de43a78183052e00020a0c5390a6e021c0a0826f8ace40a20a0c16b1d7a078426280410afe0da47858db1219e09ba007c08703c20d2c26585392916003c0a08468801f0084007816b11b60da47af800a8697024c04489610cc64c34335432b8b460a54348431382160292144caa515ea2b0c1f38ad083c30f1422281e1296a52dc80092a7010e1eba0f0c3c5200211140f084cb04e20dba0f0c3b1078a400475e9007088a021c1e3834b00ee0f248fd801506c6105cab683cd07a63aa426f80730e160c4c19588490f5207841448bea878f0ec41e284452002021c75e83f3082e40a21d8c3c52002146c22292a7010e0f1c1f9913707620ccc49684170b3e01041e9959f2052097c499800b037d0f1e222921f0cd508c610682308487363c12143c58ada19ac82791c4864b132c0aac68502a90ab61878a83064a3a6a138d3cd04290976351934a84572a0c1568d6c8283025404b8654810f021cacf8141010e16042228fa12389050612e8581010e050490f80bf0b4e0d8c03b414184ba021c22285811f4209c4043844507e60eec80091372ab205049fe862d04550506043835b0b021114aac814085132d3c6b683bd19590976acf808682830a240a04189ab8e2adc5618aa505161762043c7791f5a097433295590cd6112c31885810132168404380531e9a062432c425d8ef20f54043930703b639dc2c085a1290a556402994731f020f1c1e294b504ba198a1eac5810bea44543bc43d38a5e15ba0a0c56f0282332a000d0e11ff642bc86080011e8d0f465918bab05fa2cea196c6a3065906f60de821c843f3dc48028ff31e62087c94e891487930fccae0834b817e50d210ec21d26a22242144c28909f21fc2136d5c5077635da113c0ab015a40420c3c26d030e1afc2bf85a7050a34ca0c3c26d030e2bbc11380350532532481e828b14f62bf44c38a91145a298c131805b05fa3b94a3b8efa855b32b49978c5282c30584145cac306fa2a42113cedb16ea089a0c3c2dd030e3af4145426d84da0b740c3834b051509b657c8297053a00d40ec81db050a525415683c9011604641948ed90d222bbc7928e4709c242141da83cb04da17d46f18086879751d49e54119806a556408c43c9806a07640ed88950bce0466ab88118855b1a2c15643c78d160ca40ec85a2878700d471c43238d3a144c2da42f78c1a4d2a17ac16b1d7a128402092d682232da40888cc28457247401a411186460bd45f98c6505ee02d436c822b1b7a1a5408891ca8647044417a8bf318ca0bdc36c80b51b8a1a4c8e5422b85ea2fcc63282f70db202d413183230456370c84e9505063a19b4105820d0f3e37043c2953d28ca5332191c2f517e6319417b8dc70d4e4d2ca82860d04160834a6e8dc084570bd45f98c6504fe2504aa2816d123a37046df860d0af208aa088c2f517e618242ff860b0c0a36f46e08d711b860c8c6e287792a8a4814a278dc707d21a9c335825f02210c8e3028dc30c1635c42ff8dc10c1236f417a8bf30d42098c088cbf318ca0bdca82831d0646082c3cd811129ba457c6e3860d17650bd663293cd05e90efe2b9810885eb371401a82f51b8d0ef613181f985fe4d2a003c1f90d6e001a1dcd0d91e3e080c83742cb8d3a0b2a1dbd0191f0a3d1c2ef90af111643021dad4e122050ebe8968f5107b645020d3c569034d0eb668b854a874b03343a99264872f0fac381424b84963e021bfc0cb093614b471d405d80ba02a4790436f8cc600148e8841f256640a21b2c73106d10d569a989f086a70eec18083530c1a56042f9851b04162084925951486470bdc91c8c80845343443ac41498d560bfc30b934a816b3cd4191836f1b663d9455683650c1a02d460e900d2b4a0bfc1aa82290292199412f831d0f3a1e34650956a86df0d9430680b5183a3d9455686170c223aeca73814886cb569405a8c1d064640347518f3506ab218c3d280b5183a0c8c63c900c86a71a9c18086eb10ba1e34a8a8fd3105502d61918aad006a1abc1aa846f06a63aec89d857f1d7a02d43684355955a3d9401a8f3503ae0d546d982650646403437095a52ad64bb49e295050b2e127c0a44355918a05b475d835386464034ad28f352ad60d2613188d085f31ad40b5857f06c60be43488d092a361fea191d5a51e6a55ac9e69563006a307417ad24317d10bce7b88e8f03fe3dda176c5bb130908c617e823085d71b4c8ee42e7a20219dc7e242cb8d561a8c614418988220622155c48b06d909d6031930484df0084686825284a318149cd424f838653720bfc6a70556508441040e98afe1ac49a287b50146096c1c7895c81b705fc306824f01b6357c128882281b7093c0bf860d01b632946ab882305fa312a06dc24f00de2a0c2b1857304de036c1ec916881b732b46b280db01d109be127817f03ae18345a78b271046) (ReplayFast.packedGroup 6 0x2dc7744141a256450c1cf8f1c820b48340e885f280d73d5c4c3406980ce01ac0348c7525f62392064d4371e2d020e9ff820f1be901c61808082806b1b4c18c4007806a001c0fe814105ba071a003c03519ee001a037ca8f04ca4e7a003c243043a0504019803500e21abc00384ab094e223c06495311205001e0038243033616a2003c06f0486066c10e8141006600d403886af219204149489051094a462c04780071205066e10e8141006600d406786af03360a4486e859f12aa1a4404984a520a1066e01a821d028200cc0cd80350d5e083415884b1094e383414981c4841b00d406786af0b9e33b41189055245208345ee82128463426494f81c4843b00d416e91d0841b00d416e921106e252fc3da419b86e201c429e4105806a0b7403886af1e0a0c1c5d6905080e30d6401a86af02820b74170828f2a8a0dc40678105048600cc037819b046227e46118903291601c489a8d0506cd07fe137896a820b00d40a082e104860b7475e83710b4616142b88003034a1de410e826104be522c48e860d020a0a6475f956913be25bc4b585ff041a178c40d877f1d6241d40ff8edc84df2f7c50b4261806a050416e82431d7a0e6a121c297028108c601a814105ba0b8401989f90d5e1dcc1c884ab26490826131805b032a08248e6924e84571a543ec422984524daa110c5ff0461069e2d485a10d0a0a5c368403d9bee00f202ec6a7077900ae015805c82fb05f40d34217866a0aaa10ad5771f9107a6287871e83cf162c5a141e18c7e2f2a0ded5db2b1106e634a81e683570b742658214819f0b7406741898996086a074c29109610236074816b011a0d7417a41878f1a09820c1c66d269503a675e8f8f01d10606355861705fe50020bbc05b1dad05be363883b10821df438a914d19aa4e1a0b6c05b06fa0ce4787416987763bb20afc9df05723d3a0aac56d074505467dc8ee902563df20a5d36b0ee21e72090cf991ea240ec7f683af0a4903c616e86b5050a41b486e829e819f131c10a408d81d23af2029ce3905fa33f201bc03500a610f429995f720ca44bc35b929309a2135c2658037193a2444853808d070e0be403780cf118e0b7430940cf80a61adc21e912f0a6657dc268929320ca00dc64e8911011a0e1c17c806f0996429c16e81b721ba184a046c0530a6610f494980370d6e419464e9060806f4a4c029912f087a192404685332bee52d43f780370e0d023626b84cb17b200cc8e84053a52614cc02994b5019e03c401a86af111e53040908661089624940c0808c8283474401a41218a66014ca5a8035111e033c1a181210d5e4f34828412183021ccca7a40cf8a661034209855a8187000c228408d8a6610dc0674053806a02342b6853317b213442658817018658040a592f700a63dd486440c3811a1c34949835711060e1c061959e81e314cc078408d8a660234283850302ee1a1c828408d8a660234078cff500690236299841901e2048404683c100690486949853311da224c202920a81e314cca608034810f0f3c022407f84d6563a01bc1ab00fd000e078800303c2048428185330006078409080f1006e0094ab34037800603c40f081210a06159c00181e1024203c4281853102a20e3c0a0851b006e021c335902904be3af40b58041030e0da426982e30bae08aa078ce7701e105060f080030242050475e8295202905060f080030242021c0a082210ace140a0a0c003078a021c2b78531205104862338f0a81e307841e2808726f63d142b7403783c2021c00180370b4239ec2c1868b02d63f0c281853104dd00de0f080730b3e00dc00191ad1e163dd4ab3403783c201cc362800308ce00d4269803701e1003e91e91e315e1000e0c4837302de05b40f0808702aa2d7c1a281410996000c00783c50aae061c0c184d106d20c9c0de812113be05a4a1581e902be06e489e41e986fa0e7450489fd13ce0f9c1d581b989363f920b4c169150504868d684cb02423f8435a8e8c82d301344ef835513ea27dc44289e3227a40cc78a8fe506f617f40b4802d0162032c818837f037207a497041bda35a2d7c7c98f850d9e1d7c10b89df0379085e15a8120837b1b241aa418982aa0504265816f02da061c792827121e1061e26581e125661ac42688f610ebe0acc17a418382de0a742d1416f864a05020afc9d513ba0eac4e741558282132c0aa85a0828307840a080731f82057c14b8f4682bf07840a08073010e000c01a8fc101e2003c1e28557052e00d477b901921fe05a40158d8f0626016c6e782170546260a078c3c5052e0a7477b90191e8e3e1409780f0828300d4001800f03c2021c32b8141098a061c171830f109250fc86f4141806a363c9a784f115222b445529097156d000e0af86850b460a5c0af81410d76134c0f086850b421a247859015010e36c472383cb0282421426b815f0d761a240f084d31e16405434285a30b4205b41b48331064e3dd434c80870cae19941da908d15de090c87c90af22062e64001414189a6078426b8087099a057c34285a100164fec8778e0b068a4d3c0a0415f82be07842698f0b0655057e0c18189078a05bc0af814509a6078473141898306134c0f0829d264d05be26981e103061a343af857f099a56640438ccd0b0a160c78584d702de00a49e4800b15de4fec0c48ab715ea2b44552828b0756)) (q (ReplayFast.packedGroup 6 0x7c003805700520184245801f29fe009c0118013007a0a14030848b003e0b7400e800705b21a1436085a3039a13841b580791206521c4e98273064203da03cc1b1120500a601e8061003e007401481b11d1207d44814029850a124424582dd000e277c4c38073008a0d8420a81fb005201e416c89030d82109413984e104da056a03cc285057e07d413e809f26b60412030c03d003e0b7400e8285000e2f7426f86c100c20b64906942903ea023c12682990cca01e4744822d13be26744cc898d1342261c4b786171509018615b80070095014648f81f4807b0a5c00f402598620274146841315fe574200fc01d050a001c00f86bf204a0b4c0f79571007a3f84012403da3e20a7c01f8c4101b200a42bf83b2804b07bc35f828500a200941d9803d09bd009676c8dda803f007400a8285004a0b4c7218f17059e1ad490680610082458c2eb8095011e027c051825b252a007ca6e892909c200842b380e680c3008414f402582ba00741428025053e168c7c34025a3e6001ca3b93ca8043124426f401f8e62030c227401d800e007416d801528ee175c00f829d028a507c2b68158803f0b6c77b90590406430200ec01d0d7e0b6c167920d0d0e00542eb9281003e051407c803f01e60a745ee883f03ea42ac1268000803f04fc2b6958902b2458a00ed27705b60a1416a8259000e55c4a0f814501f200fc83680f323e20d9200ac285000e0054198847d003e008400e82db24ee0b54ab882590716529a00ec021003e0054198847d050a001c00e80252ae224bc014803f1502015e15b804ba8ee240a012c0150662001c142847d003e0084012804b04260e42012c01d066211f414285c125ce45ec4518041007e06dc690856f09c10076198847d050a001c00e8011004a170481e816705b20b4c2df82dd1a56137a012c33108fa0a1400380250097028c0b3838d0dd1009623883310022007423e8285000e0e441c082d928824bd410689028043007c00a833108fa0a1401080252886012c25d90ce804b0cc423e82850049008600f8015066211f41428021004b045c08988a300821c2a010c015066212cc2e0903d232e45ec02580910afe5704a76401f802a0cc4009801f004600842c589211f4a0e443a892d501225702010c023066211f41428021004a012c25d869080971704050811e804b0cc423e8285000e0b6c08b85c1207a059c7bf40218046007c009833108fa0a1401081271a660db427c80fd05ba3be2010c01f00260cc423e8285004a0e440f782d505b2008415d40258046007c009833108fa0a14003816705b249dc169805103de0b741c98987264201cc1b640218046007c009833108fa0a141c8838f03de0bec56582d506da0b744c387e900e500560258027004a0a14010833b002a084419e8a0f072a028402b8091081e400c3b986b509be13845f0856e80af012c19e8015050a00840138a0f004a0cec108840f05b61d5a025c1fd00c20ae415b820f050a001c150816707220e3c2d58495094e12ac03d90cf09de428c68f8fe91e36012c0b981408097012c0a091452172102c37f87630ec2467c13a8057021d01ee003806102ce0e3c25584a7092a0e442d581fd05720adc1078285054212c42778d1f00f651dc8668f090402424a03dc39f04ee3b5c78e95cb02e60ff478f823f1dba1bfc0d9876103d609d475580bb24b23ba2030c21d071e02840fe82dd05b611f426f806101be57c4433406183fa0b6c16e821d09be0e3c1fc80a10122025c8cb83932686083c23e828505420b641c081ef1ed20ca424694730cce09dc03d80390342017c0b8806113be048432582490f463df203dc32900860fc403d421d88fa0a1425984a705b2084c1c880a313a1083e8bd8751041e084e14284b3096216fcaa5420f800e51dc0fe829703fa0adc481420d84a615fc0ee41fd8eae07f43a8917b050a33420fec75122f60a14259902483c7551c57741c7881233fa0e2c007061d066e132826b165d05de0f282a12bca05da0bcc00715a5052e1ff95c8827b3b5c78785af1e3d041e09e8fb281630654088406395f22bd43088afc80c302c41138f2c80bf041c73781c50f1a05e43be88a900be018498888e280c3001c3c688a900c2018c79c819b029623e20bcc8a900c2018c0bc41c58efa22a4083805f00c601cc0e780070336511c471419b8f1a1df4454806100be018c79c944711f105e648680071e72257a0a5c06100c6098c0eb895f121a3ce438d924c820f22a444c805f00c6001c46e826302f2227c17f81070dc2052a0bcd3cd11b1041e454800711ba226408388bb0d2e098c02f806318f20bac3ce85ff0c121df446788c9045e073c3bc4107820e230c45488d9019e13540d2886f241e22c2083c4d111b103b6360846511a6251496940c9850a03241438106816f002405b80ed000e182414281d720c62bc435f85e520ce34b42b88952816f48f441d87ff0c121a6c36992a501da164c05b817914d2498c8479147185a29da0bcd23d108a1e9441d87ff0d3603b45f4908f228e55740f18c2d14bd03b605a860903ae179205bc0ed010e073c05b86db000e066c5388adf04c648f40bc883a8337021c0e786070a2a1792076c087039e02dc36d80070c0e28bc511869b0a2a4a9205bca25000e03b430583cf24021a4c3dd883b000e48f457440b18162) (q (ReplayFast.packedGroup 6 0xaf44ef81a50362567a00ec0450532240c17981b11d7e277c0af801d025e0f8c2228ff91dae3b247558edd0d9a18340d780cd01fe213a013c00115220004003807301ae2a2441d87ff18790096000801f054a0094544905903ae2862012c5a31d7a1614723401b80361c2cac480f305be009403985a302322482012c02500020b6c00d82df003e08945448ef720b20a9410181d71c8e43045a788e917ba07b43a0842506120112012c00105b6006c14282df003e5624079870b044a001c35f8ebd05ca2a248368163026a0084022810305de09ec50784d880432804018401f84e6009a00dc1cf05b6049c0008285000e0084012801f037600a49e6829d1e1a00c401581db0006006c26c857f029a409c507402b9dee06ec0e78a89252a475c5a380410bca3d1c87483e5005500c66568d6d1aca2d3c1108c52803f0b6c1428007003d00a6139800105b6009e03790c0804b008416d8001050a001c17481150226055c00f920903764834a2b8e47004d008616d8001050a1a1c35f8025241206ec90682c903a2458c010809f0022055c3328026804b0b6c00080071912022c9e59477059e0f8c63a8a4e804300043608a830d7e1ad4342868705b60a1490481bb241a0b3416481d122c6023c04f80a3072a008426c80251d4e009c10a800301b5009e54790c118ea09ac6154025a2c6023c9069209000e4a540a2866529ba05f421382e6804303e45f08144803f4f2ca3b82d0803703e41429295037615fc7ca81bc802b25cc0d28f232031000600d829900360a5c00086850d7e00a2000c0010042006c16e82db004e1c0c0218007008a566c00f8567002a0a1401280290d1615c424984df2b8e252446d89212bfe2b9c7fb8d73015d00a600d82dd05b6009c0228aef003e261c010856d0ace000400a8285000e439c4ef9437287e05b456140258002008400d82dd05b6009c3818045130e007c2b68567002a001c0f38025148a0e140af822d07a1009e00f80210ada006c0008015088a10fc2d480290d7e009a014c2dd05b609cc2108007005214f415e920d056e277c01889870c96265c1cb83b90e2217cc505402984e6001c329825b1205009e00d82dd003e0084222800105b609cc2b3801503ce00940138a450b0e3a1ca529551057a0adc018402784e6001c6a481f1120500962e685c9057a1a2c62880648043000400a9134803f006c16e82db00021384271846511f5007603580730039006e00080151885000600d80010042000400d813700020b6c00d801f0082049c0ee893f06ea0f8c0e084790276085c9778ef71f0a406463a8ffb005a0e9200fc00105b6396c00f835b00fa006c19b833525de0ccc00a8047022642ac012829d1f5a51c487c90f11dee3fec8708f471f0a42bc20080a90e39009600d80210001007e00d800105b6044c00f8021826e562200fc007004a13e2000c021003e005400d80010afe1074142901505ba12d408d8576800315fc35f8285000e40548f880e1004e0a7c0ec84f907c60fbc52280672ae2522c0004027891e28a2012d571291601a2010c01f0d7e005414281e7004247c40124021803e0054013802900424a04922866a8043007c010800700360af400a8027032e52943458337253e1afc9ee85cd0c6a0f8c01d803d09c2183401f83cf2b3e0bc412f81b109ca0cbc28d81bf0102087c51781d715d100fea76830d023d00f635f93dd098a0694025403b86da0d9c26f84e300763a7c1784027803e005400d828503ce1afc8f88025057a529434582bd04e64f744814025a53e08e414f40218d7e47d200fc03d003e009c01e801b004200fc29e82970042009c01e8015050a001c2eb829f00824f8c1ba81dd250209cc1f481ad038200940aa83b6807f0a1415e8439053d008601e801b050a008416691f1253d008600d80070042061415c92572795008600d80d5050a0a64428811b004100f6013801b007a0af4139803f0b3e240a01fcf6b007b006c0138273007a0b349e5403d850a00f414f81d90b3e01040138273003647c434880e100a24f2a01ec02704e64f3486083a100e600842cf86c10191009e013801b279a3e1c001927a804f006c00a93cd004e000c0d2803d03b200fc2eb92810116391c80c81ff29d6052c97d403f858207642cf8285083a24bc04984b4807b0694142829f00e60af40358ebe804f4f3400d8285000e009c160803f07660d9c271826d007a50dc6fe403f8036009c15e82c1279a0054142803f098a11949ee81390097007475f403f800e122c2708691052e00f402294ed15de047c2128160807b57147fc85e91aed009e9e680151db6175c49f93e3088a03b4270401f85ba03c426380f4803b01ac0ff80b72225006e01e801f05ba007400a8285000e009c35f91f1007e015caa58865003600c4161928113be19ac02a864b0446434c1ce90d68037007401e8285003e0b7401386bf23e200fc00380572a962194025801b04e500c6003822d00aa277c0a881a500b6277ca8c8ea11e0639fc76e817107a2090401880ad010e01d42b4856d193e40e202ac00712de26344d082fd0751012e03380890126522c10c403f807e1244aee401b803606c41a381a480370a1475e86bf000e012c00d848b09be138c1b384a52001012e02582d88037006c332866328e61094943402983e23ffa013c03d00aa) (ReplayFast.packedGroup 6 0x336c06e81a318110116150800914e61a8415080090d8e21143d28045000e0f7c18e404585420024022800704c62e5a022c2ff0346097c0229313104501160d182a10012038a020c1c32a8d00a601480410996011410d8a8a8053000453380071526012c51a86a705fe01440268029151e09ac8f387eb03f21e746a5860d0f1a551c105951514b100a6020821b0052133c3ce89731e464c3a025ca35000e01544b9819505fe013418f879b22be01443ce93d70a462a0c0148a8f27163a8c30681a5151a161c27e805700960eec24c405785fe0c7c3cd915f1d4618343cf87850f3a57d4915822b0cde392c54491b10bf239dc0ef936280530104afa800d098e4ac40144055809a010417092b280a30134020805100aa2a3c006810d151217ec5f340558c0a2c0a028c04d00821ac417f86a700a20a9c5a6806f05ee007a028c041001a04345a3404d95160116022804100a201540068a8f00ae099c02682731cae00d202bc04100aa00345478051000e2d4412a933280ab011454495f5077e2862028c05115122c9c02295f5077d01460038caf008200345478001178201c46154045808a01360038001195e2fb45a8826311a23152022c045009a0004581404d809a011458a404d80820144006804c80a31b7c5448051150615cc180827f0d46079411a817f0f061e1c417880f092e16da028c0410996131c05a404d80e22a3a025c191150d01160258a8f008a00045e085412665012e0228041001a2a24025822900021502025c0011781011602081e5008a2a240068a8f0c2e094413288270ed6200410293bb039e15c42d140458eb21ddc3fe8781046a30aa021c27f03e5002e000800a80830004020800b008a010a023c25119aa4dba022c041000201cc0e78045164e2f043508017151e02f48ac860d107653743be814e808b01040228a8f002f000405c8016808b011c91e80450a8d011e03981cf000e00045a88bed0d4205ba022c073039e000434d82ff02de2c0a021c001046d01065a78007000235b46568beb04c6017463c860d0f3a1e3462982372a0a328410594dd1ac900fe0f492e91b5900f6535863716961202014c0b50f75009e00381d71c59008650981e5144d005e0068007000254fc010858101321de49028f6d08621834014935f004e00f467a8caf17ae478c97f81e515ca4fa441c82e305360c8c76b8f7706ee1e0409381070cfe15f401680cb002d00f601380290042160404c84310c1a0004a9f800114660004003935f240a1de40e785811eda00f48f192ff03ca0204411883905360c8c929909b1dae3ddc0ba83030f0219fc2bd857d009a101c01680b3055e032c00a403d862230e2013c0290042160404c84310c1a009c00088230077001c70b4027800e00a40108779039e0004a9f8031173e009c588403195e2292c9d5925123c500a60108581013210c430680012a7e00340038aef00522bf4000800d145a0034003826310920972014c779001a00045ea802783ca0a5c8424021801a00040058a7b001a0004003800b15de0b2ca9f830f109200840138c9918520d245d540218c1a0b1c331866504960082013c6eb04ba217c131878502a62c8a006c003001a146c0038001007e00141c18027291a133c014825f0062131c0888a6b016a026c4bb4031800200fc003800d000a0e0c0018027291a133c29484af0a3611e434b80b500624e4414c89df136626ac4c5832d135900c60018479000200fc003800d000a0e0ca9f851b291a133c2578529272200a414b829904be00c499f93491d7d00c623c80b50d2e001c01889df139a271c196898c80632724654817719dd009e04f8101086100360008027000e00ec267808d2a7e3c94006947500620b84ae482448063009c003803b084a0c5401e400d804e10940038315001a01b4018400d804e00ec2128007062a003401ec2e121c100369028345004e160404c8f8100761354267808d1e4a1094003831500062404343823d001a072201dc1a7004e10940019289000e0c5401f803d2a7e0e148bf803b18de3afca758e17058d00ee01e802728e6000c01d8304807b00f401fc08d1d7a15fc95980e9094100f601384250cc6001c18a94750ef2513c001806d00770d7c14b93908063513c3bc400d855a3a6c05a81c9093a0914006903904d21474569402b99f62f441808c3a804f009c014c66500023cdc0148033279500a633280011e6e000c26387052721009e33282df1e6e0b849e540258a422962010c0031e4a3e940d4838925d63e3c1829028803f15fc12785ca803b0004004401b80be4b8200bc05f0805005602f92068003000400a801f052e007200ad3cd003a000400d8973000e005c0128027005200540108a88805300049e68a90804f567c0d88285000e3fe4ae29001052e0eec2f49477024a0cfa012d3cd00022a44000801d039e00940018a89090a4f8c2f285d108aa042a012c0070932029200bc001279a57d400b8003004a2cfc24c817a804b000400d8017000600749e68015802a0a6c43c84e2802f4f3400e81cf0002001c5448b47004a009c5a880171acd009e00088af0aea2a32012c0070061008605b8b4516a22c9ca228b14803b4f340008025003a09cc03789030532000400d8973057a054200ec0250532000400d8973000e009c75e82e51512058c0108045003a)))) (q (q (ReplayFast.packedGroup 6 0x159c281868b1d0d02ce1dd8593068a24fc5db8bdd01c6161c7434019805209e41dd8f5b236a0fccae080b3003224fc05f85d7066a03bc0e5890281f3033406c83bb2b8a01aa05bc03700d2024c110806c806f01ac06c803700cd02ce1c785c12195018e03580d9006e183418d806280d701ac05b80b3016a0d7c5f2809108ce3cac07986e1280a01a469f80e3074e46a417e806c80d7002407980b3016a02dc034800100da017c3c5835310ae01ac04887fd01f2091a07bc5ff012503d6302809281e7001c03340f185fe4efa076c30f217900260048ae680ab002402a40278012009a031c00900c503a600489868107002404140e780122a92029c00900a501ae004806a81cb00241e140e380122bba070c00903ed037e00495b681bb002446b40db8012364206cc0090ee9035e00489e881ab0024acd40d180120e82066c0092b8d032600495be818b002442440c380125092060c00927a102f6004937c8177002494d40b780124a3a059c0091d6902be0048df0815b002460140a9801230fa053c00919f902960048bf0814700245b140a1801235fa04ec0091975026e0048da88133002456e409780122be2049c009145902460048af4811b00245ea408b80122e9a044c009171d021e0048b3a810b00245d540818012340203ec0091c7101ee0048df480f30024710407580123752039c009192901c60048c6a80df0024587406d801229ea034c00914c5019e0048afc80cb00245bd406180122b0a02fc0091491011e0048ab6808b00246e8404180122e9c5d18611175500f6233801c8063031400e40218a06007200fc32f0039005e9649072801f09ac9e091e6801700dc00e40098002003c004807303b2076c00580c1000e481400b8c2f008a1b1c41d88390f1a457c00f8a7904e600841318297218100860038ba9161a3a8c30694dd0416454c590401f80520024005800f002e160479f9205018230bc03986c5000e076c0ec80450d8e09cc0e7801f02de49ac13582e309a611341a790d6803f210438a883b0f4e1df49028345196a160479f80290332011c59e8b29031e067405392bf0a222cd4598860d003a01040c99362801f003c01e800900e6002c2c080071eea0632007c01f00c2002c0048007017257940079085108a1e9402f803118f20082018c01f001602e4018405f800e292c004800b01720184af29085000602d401e852b0042182c51b403d80ca002400580c100e6076c6f6801f000e076402286c710761f2401e86c7108a1e9424e80fb063900f600580730b02001c0338169003a01a4042401f801201cc060800b000e017c363883b0f92007c03281db1bda29ac0ec8581000e019c1068169007a01a61a285a080cf1604072830b0039019600480170015007e003805f0052002453586c710821c5441d877d00c2002c03380b9000640bcaf28a7d003e421403294a080cf01cc0e7800b005206640688b29008e32e2032d23d10761f241a684810cfa1a0491e88430fee20e43c08841101e29d453881e5277639f48d0401f9786007c580406184760022022d35f041a3012018c007001201cc0e78031145d0026004804480bf1a6c3508bd6808b001c0228bcd183648f442287a516120f7c9b540419e6e010202bc00100650156306861703c50136216802880970d44014401f8c1614aa00ec01d003e2b4201ac1d728f1007e01a8aab003e0004014817914de28f417f804b26d62882025c79d0ffe012a00fc01f1591012e9fa8a20806b13542688029003e2b245108a6f158e25ec0eb8208803f012c00e801f009a13c455180350465013600f80010052012c00e800700aa01345c392c519ba3d646c5405584e6001c0bc86d3170a302466d80dd00aa0bfc8e5830f1ca901365378035833605e400f804b04e60004014803500be479c99987a10e2a3cbca908d84806b00a40c4844d1b02435a00fc04b04e6007400f803519b62f1466e819b009900d600e804b003e09cc0008029000e00d45c38e0f07424b149478775277e0d7c2628421068100d6025801f00ae066c01a405783a6134499c40358096007c1398001000e05e401a805709a210a43de955f280601740a4950519aa381202bc19f016a04c40c084c71296507201acebd0312430414d8056803f012c1398029003a05e4369801f165e336c66e819b0c0a01345358697006a3e4466c84330312335a026c02909aa270c02d8ee8803f012c1398001003a001c0bc86d3003e01841d0804d1b72394c06982e280c309cc000817900c201945c28b6726660d7c0b58b8080cb001c0bc8065181236dc9c184c709a21932032c26302f21b4c72b909c80c3000402f8178803f05e4000801f00bf0bfc939401f800e05e4369801d0096000434b804d00be2e14583819b266652f435381f91702382430686b1003d017e0bc86d30096000434b91cb26d64274704879d18121e3402e860d29ba082ca8a8c7a809b2e1c70792c52139012e00e800d15a100760008009003a0114603401d803a195c026800a803b0074025800a80ab062c5c2404b800201540254057816a21e4251405582f21a6c0008055180e2f2403981cf02de2c1a02ac19b02f21a6c36388450f4a5034537404d8002012c05c8a3d00e6073c0bc804d14de098c51040518b7216dc373949a809b48f442287a524a65034a3e404b82f2) (ReplayFast.packedGroup 6 0x945198a7914fa29340218a76802b0054781812b1f9d005e0008007002e09ac13980271c2e431200bc033000e2bec0008a4705fe049c1878a6104fe2344a82924d26824cfc00b8aed04161e743cd860d0a362b04011800312a21e348af8adb05da56aca59900f028e00dc035927f2a8e44fa019c263025100c62b98810802b001c018800104e6071400a801f04ca23f2018c001000e0c3c0158273003f0ea400f8f8a80571cd45ce8c26802b016c77440058002004c01580150c32071401d8013038a183430c8015005600f401985ab000a54fc01840338b560714019803b935a2eec02d803a807b00ac00a86170002004c4d781c500b62ef401dc2fd1e0500ce4de866280630b1c37389048057005430b85ab0c1a00040098ecd134a2f4c331953f0b56016c4de813c802b186430b85ab0dca0a8400a8013038a00c40f280330dce013c015805b000a3c72019d08b0e961cbc1d4403180260a840e289cb038e00a602d8f02802b188c01882ff0d464e0c63c81e504c61e7c3b587851002325c1548281050601240b9914b040e01440ea805b00b200a400a40318c2e28ac17f860d054216ac0f2953f0cca198c84580c725e9003e148800e804f00040e24023801e050c01181a480070624001400d801a000a011c1ab00050016002800280434a8c001401f8536003a00dc001061d005600a80b70035007602b800e8033000c067800e8027000c170800f80020714870800b800200ea004ca6b016225da001c00700ce002400780030132002c05d80130a460182009c0070032024c003800b0176000404191cf10c61e949b5806c801f001c005800900020344139800f01a60b8c00c80ec801f000406e80f30026021c051808b00de0bfc026800e802703cc06e827301a2001c009800b000202ec00e809d0142029404d938328060bfc02e82eb0a36149c0488e55003e0c5c02a401d81e6000404b805f009a03c403640098012001c00c803101e50026000800901261824003800b0176020c01f801d00421b5c009802700121a543dd80230faa06d200ec0090d2a004c00380d5007e00cc04885fb0aea002c00c80bb000203cc0418109003a1bb2019c0070016006401f8027017600cc01e91db0266444201fc00b000e02ec000803f01d2015c00c830f015900fe269800a804f03cc013806d05fa01a2013c00700ce009c018c09300da1b4c064801300121a548e540278026001c004803f008a01040138091017a15d408440278082035c00380090d2a00c4040807d04ce4efc18e80b30f4a009c0dc4031801602ec369803114da427405740318d4a3b3c01886ec8083035c00380090d2a002c05d8065010a1a9476786ed111a146c0198040808b024c01f80470122001c02280090aea004c0844047800e0114009800900a6024c023875901c5011e0048609000e1a5400580bb2a1e011c1d380630042449c8b9885d0cea11748e7807a80a71fe400380450026002434a8d5d0125011e222800b017618aca87858703c23e8491b8063084a471403b856e808b002c05d86d30dae02f406280e0807f001c00c403d83c202ec01e8063075a00ce03180be804b027c047812d0e5d0076044852300c9002e005801d0026009402280a70d2e037c00380e50da6014c8bc40258066004c005803f14d6001c03a826b00e2009403f924d0c1a19bc80b879d030e537201fc01300161a5c036800700e500ce0038091008e020401f86970016184400980a92a9200ca039c06700fe01a2023c00b007e024436a869700260064a5e403f803a024403a80db004b29ac009800b00e20304135818300fd007602380f30016009436980130d2e1b8c3c987bb0f060074019c0010119009634b80930da6004c3dd879d17d201a200ec2a1018602a404395031942545407195b10121002e005860b0125002e073800b00121824049400b807e000c003800b000200cc05c801d01c601b4033809300be098c9c188d1004900762c0801c807f03d404b400b801600ce07b8090801703d43708581019a0114057845909b2002c03985a7000e01e4293803f0c1a1eac42e87df09e60e9c019403f81ea033402280af09b2002c00380790a4e160437085ef074e00fc07a80cd008a02bc26c800b000e01e429386a50fca21848e780f500a501ce07a80cd008a02bc26c800b0dc20d148d787c70fba01cc1d38ed301c901ce37080f5019a02bc1a28045235e1f1c8af84d9001639e430687ab01c9002e370800b00c6036403c8e79068a1a9430691af0f8e457c375805380a601ca06cc0631cf216042fa82572356169a066c00309b1007601b801c818b018ca8740bb800e131c00080c5061e132407482e3015b016c7754027800e009c0424023804602b203cc0850c0a01f2011c07b24de29b2010c0bb00f2147403d401d80c63a1c00e802100463d4a05fc03d004100a61bb8028816f0de401440b3873200a202cc0590051016e02d802880ef13942aa401d8a120072035c50b0039018e1dd801c806f11b400e401b8092006a019d44f0319006600080c48027004c03584d3000e0004062830f00520064074803300b63baa00cc013098a01aa009c06b0026002400180cd00c600dc049800100da017402f40138026024405b81d70125004e066806b0b2603e404b80d9077600dc00c8421088e02cc98a80770026)) (q (ReplayFast.packedGroup 4 0x1c0008005048a00640098980800b001c0098001002200140158019006500160068007002600040028017009600540068005002e001c0098001003226cc3bb89a08033009c0144017804e001c009800107be00a45034005801a009c00380130002005c00283df005226a2002c007002600040258005002b013c02d801511f900162b980050d461bac42e885f0ffe200412e89630b3100460038001004a006c006802f0022006400f801d800a00c200dc0070002006c00b801c8067284400b89ae80330064557402f803228e2004c019001100b600c80b4804b006424e4021803229aa00fc01914a5007600c8bf6803700646e94017800a079417f8ea3178e217c33f9212802b451c3a180348023006455c400f802a001c00080130036013c00782732859003e1398013002e008400080070036229400a804f29d20ea400791f70376048c08e80110419005e00b8273000e00041878013002a013c1d4801f007200043da809503761cbc0078013041a007200fc0190002005c0038013002a013c187827307521cbc00180b50046007c4b7864b1f6e3954770900f1e7a032c0b2802d015603ac901873f2a6a1ca4017401784e6004c00a8001000e013c187942c802b009c00080071c2e09cc0008015114a005c0008007285a0ea40ef81c30f6a) (q (ReplayFast.packedGroup 2 0x2692004c00b0031000e00380011c2e003401080130006012c00c89c48007000c016810d001a004c00c89c5106a2722002c001000e0014004802b002600644c240098046001c0008003021a385c0068009000e324c009802d0022444c892804b05ad004601390208013009c0038013000200940049020800b) (ReplayFast.packedGroup 1 0x10cae003a000c005001e001c0098001001a000c0058009138a271c4b789cd003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34204 : (runProg 6 (evenMask 217) (s34204,get4 s34204 0) p34204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h52 h64 h68 h84 h90 h94 h100 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s34204 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R (R Z7386 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u20 Z976 20),Z4886,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1990 7),Z5476,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2783 62),Z5822,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4012,(R Z7591 u28 28),(R u7 Z306 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2157 u44 44),(R Z5569 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2947 57),(R Z6737 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z496,Z4334,(R Z7767 u28 28),Z496⟩,⟨Z1566,(R (R Z5209 u86 86) u96 96),Z1566,Z1566⟩,⟨Z2339,(R Z5652 u96 96),Z2339,Z2339⟩,⟨Z3318,(R Z6853 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4746 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,(R Z5287 u86 86),Z1787,Z1787⟩,⟨(R u121 Z2538 121),Z5725,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R Z7131 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R (R Z7459 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z4929 u14 14) u78 78) u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2030,Z5502,Z2030,Z2030⟩,⟨Z2842,Z5852,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4064 u14 14) u78 78),(R (R Z7621 u52 52) u116 116),(R u71 Z331 71)⟩,⟨Z1341,(R (R Z5008 u14 14) u78 78),Z1341,Z1341⟩,⟨(R Z2212 u44 44),(R (R Z5590 u96 96) u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3022 57),(R (R (R Z6762 u52 52) u68 68) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z543,(R Z4475 u100 100),Z7800,Z543⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5232 u86 86) u93 93),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2404,(R Z5668 u100 100),Z2404,Z2404⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4783 u86 86),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5307 u86 86),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5746,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3617,(R Z7192 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,Z7495,(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R (R Z4960 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,(R (R Z5521 u93 93) u100 100),Z2059,Z2059⟩,⟨Z2864,(R Z6007 u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4094 u14 14) u78 78),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u71 Z364 71)⟩,⟨Z1377,(R (R Z5026 u14 14) u78 78),Z1377,Z1377⟩,⟨Z2234,(R Z5609 u96 96),Z2234,Z2234⟩,⟨(R u121 Z3060 121),(R (R Z6796 u28 28) u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u108 Z588 108),Z4564,(R (R Z7842 u52 52) u116 116),(R u108 Z588 108)⟩,⟨(R u65 Z1704 65),(R (R Z5248 u86 86) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,(R Z5684 u100 100),Z2440,Z2440⟩,⟨Z3422,(R Z6992 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z847 65),(R Z4827 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1911,(R (R Z5431 u96 96) u100 100),Z1911,Z1911⟩,⟨Z2656,Z5770,Z2656,Z2656⟩,⟨Z3689,(R Z7254 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,Z7539,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1189 20),(R (R (R Z4976 u14 14) u78 78) u93 93),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u57 Z2100 57),(R Z5541 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2914,Z6577,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4197 u86 86) u93 93),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z428 65)⟩,⟨(R u90 Z1436 90),(R (R Z5042 u14 14) u78 78),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5636 u96 96),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u62 Z3191 62),(R Z6830 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z705,Z4702,Z705,Z705⟩,⟨Z1756,(R Z5265 u86 86),Z1756,Z1756⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5701 u100 100),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3501,Z7062,Z3501,Z3501⟩⟩,⟨⟨(R u20 Z919 20),(R Z4848 u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1937,(R Z5447 u100 100),Z1937,Z1937⟩,⟨Z2740,Z5795,Z2740,Z2740⟩,⟨Z3737,Z7278,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R (R Z7421 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4894,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z5485,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2790 62),Z5832,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4022,Z7599,(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z4996 u14 14) u78 78) u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2162 u44 44),(R Z5575 u93 93),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z2957 121),(R Z6742 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z503,(R (R Z4376 u93 93) u100 100),(R (R Z7774 u52 52) u116 116),Z503⟩,⟨Z1597,(R Z5216 u86 86),Z1597,Z1597⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5656 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3322,(R (R (R Z6861 u52 52) u68 68) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4750 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1802,(R Z5291 u86 86),Z1802,Z1802⟩,⟨(R u121 Z2547 121),Z5729,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z7142,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R (R Z7466 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z1082,(R (R (R Z4933 u14 14) u78 78) u86 86),Z1082,Z1082⟩,⟨Z2036,Z5508,Z2036,Z2036⟩,⟨Z2851,Z5859,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4071 u14 14) u78 78) u96 96),Z7634,(R u7 Z335 7)⟩,⟨(R Z1362 u28 28),(R (R Z5012 u14 14) u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2219 108),(R (R Z5594 u96 96) u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u57 Z3032 57),(R Z6774 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z547,(R Z4486 u100 100),(R (R Z7810 u52 52) u116 116),Z547⟩,⟨(R u1 Z1663 1),(R (R Z5236 u86 86) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,(R Z5672 u100 100),Z2415,Z2415⟩,⟨Z3375,(R (R Z6915 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z809 u96 96),Z4807,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1873,(R Z5311 u86 86),Z1873,Z1873⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5750,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3644,Z7202,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R (R Z7510 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z4964 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,(R (R Z5525 u93 93) u100 100),Z2072,Z2072⟩,⟨Z2869,Z6211,Z2869,Z2869⟩⟩,⟨⟨Z387,(R (R Z4099 u14 14) u78 78),Z7705,Z387⟩,⟨Z1385,(R (R Z5030 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u108 Z2272 108),(R Z5615 u96 96),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z6804 u52 52) u68 68) u116 116),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z615,Z4594,Z615,Z615⟩,⟨Z1718,(R (R Z5253 u86 86) u100 100),Z1718,Z1718⟩,⟨Z2446,(R Z5688 u100 100),Z2446,Z2446⟩,⟨Z3428,Z7001,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z854 65),(R Z4834 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1921,(R Z5435 u96 96),Z1921,Z1921⟩,⟨(R Z2660 u116 116),Z5777,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3708,Z7258,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3939,(R (R Z7555 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1199 20),(R (R (R Z4980 u14 14) u78 78) u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2117 121),(R Z5548 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z6647 u52 52) u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4208 u86 86) u100 100),(R (R (R Z7746 u28 28) u52 52) u116 116),Z440⟩,⟨Z1461,(R (R Z5046 u14 14) u78 78),Z1461,Z1461⟩,⟨Z2302,(R Z5640 u96 96),Z2302,Z2302⟩,⟨(R Z3232 u64 64),(R (R (R Z6837 u52 52) u68 68) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4732,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1760 u100 100),(R Z5270 u86 86),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u108 Z2487 108),(R Z5705 u100 100),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3509,Z7075,Z3509,Z3509⟩⟩,⟨⟨Z930,Z4856,Z930,Z930⟩,⟨Z1951,(R Z5451 u100 100),Z1951,Z1951⟩,⟨Z2757,Z5800,Z2757,Z2757⟩,⟨Z3752,(R (R Z7285 u52 52) u116 116),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R (R Z7442 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z1041,Z4902,Z1041,Z1041⟩,⟨(R u71 Z2012 71),Z5492,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2827,Z5836,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z322 71),Z4038,Z7609,(R u71 Z322 71)⟩,⟨(R u90 Z1316 90),(R (R (R Z5000 u14 14) u78 78) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2177 108),(R Z5582 u93 93),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6753 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z519,(R (R Z4422 u96 96) u100 100),(R (R Z7780 u52 52) u116 116),Z519⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5221 u86 86),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u62 Z2356 62),(R Z5660 u100 100),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3328,(R Z6869 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z768,(R Z4773 u86 86),Z768,Z768⟩,⟨(R Z1814 u100 100),(R Z5299 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2556,Z5736,Z2556,Z2556⟩,⟨Z3595,Z7158,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,Z7476,(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z4952 u14 14) u78 78) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2046,(R (R Z5512 u93 93) u96 96),Z2046,Z2046⟩,⟨Z2855,Z5866,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4075 u14 14) u78 78) u100 100),Z7652,(R u7 Z339 7)⟩,⟨(R Z1366 u28 28),(R (R Z5016 u14 14) u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2223 108),(R Z5598 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3046 121),(R (R Z6783 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4510 u100 100),Z7820,(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1689 65),(R (R Z5240 u86 86) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,(R Z5676 u100 100),Z2429,Z2429⟩,⟨Z3384,(R (R Z6957 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),Z4811,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,(R Z5422 u93 93),Z1898,Z1898⟩,⟨Z2633,Z5761,Z2633,Z2633⟩,⟨Z3653,Z7221,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R (R Z7520 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4968 u14 14) u78 78) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u100 100),(R (R Z5529 u93 93) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2875,Z6405,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4108 u14 14) u78 78),Z7715,(R u1 Z402 1)⟩,⟨Z1389,(R (R Z5034 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u108 Z2280 108),(R Z5622 u96 96),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6811 u68 68),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z623 u14 14),Z4646,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1726,(R (R Z5257 u86 86) u100 100),Z1726,Z1726⟩,⟨Z2451,(R Z5693 u100 100),Z2451,Z2451⟩,⟨Z3443,(R (R Z7036 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u20 Z865 20),(R Z4839 u100 100),(R u20 Z865 20),(R u20 Z865 20)⟩,⟨Z1925,(R Z5439 u96 96),Z1925,Z1925⟩,⟨(R Z2664 u116 116),Z5786,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3715,Z7265,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z3976 u14 14) u78 78),Z7569,(R Z268 u14 14)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z4984 u14 14) u78 78) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u121 Z2125 121),(R Z5557 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2938 57),(R Z6719 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4240 u86 86),(R (R (R Z7752 u28 28) u52 52) u116 116),(R (R Z466 u14 14) u26 26)⟩,⟨(R Z1471 u30 30),(R (R Z5050 u14 14) u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2310,(R Z5644 u96 96),Z2310,Z2310⟩,⟨Z3255,(R (R Z6842 u28 28) u68 68),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1764 u100 100),(R Z5274 u86 86),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2507,Z5710,Z2507,Z2507⟩,⟨Z3517,(R (R Z7093 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z961,Z4868,Z961,Z961⟩,⟨(R (R Z1971 u110 110) u118 118),Z5462,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5814,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3758,Z7314,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3806,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z1062,(R (R (R (R Z4925 u14 14) u78 78) u86 86) u100 100),Z1062,Z1062⟩,⟨(R u71 Z2019 71),Z5497,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2836,Z5845,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4055 u14 14) u78 78) u86 86),Z7615,(R u71 Z327 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5004 u14 14) u78 78),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2204,(R Z5586 u93 93),Z2204,Z2204⟩,⟨Z3018,(R Z6757 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z535,(R Z4470 u100 100),Z7788,Z535⟩,⟨Z1614,(R (R Z5225 u86 86) u93 93),Z1614,Z1614⟩,⟨(R Z2370 u14 14),(R Z5664 u100 100),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3339,(R Z6875 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R Z780 u14 14),(R Z4779 u86 86),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1819,(R Z5303 u86 86),Z1819,Z1819⟩,⟨(R Z2584 u52 52),Z5741,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3613,(R (R Z7172 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R (R Z7486 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R (R Z4956 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R (R Z5516 u93 93) u96 96),Z2052,Z2052⟩,⟨Z2859,Z5872,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4082 u14 14) u78 78),(R (R Z7680 u52 52) u116 116),(R u7 Z343 7)⟩,⟨Z1373,(R (R Z5020 u14 14) u78 78),Z1373,Z1373⟩,⟨Z2228,(R Z5605 u96 96),Z2228,Z2228⟩,⟨(R u121 Z3056 121),(R Z6787 u68 68),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z578,Z4532,(R (R Z7830 u52 52) u116 116),Z578⟩,⟨(R u65 Z1698 65),(R (R Z5244 u86 86) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2433,(R Z5680 u100 100),Z2433,Z2433⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z828 1),(R Z4818 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1903,(R Z5426 u93 93),Z1903,Z1903⟩,⟨(R Z2638 u52 52),Z5766,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3670,(R (R Z7246 u52 52) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3880,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u20 Z160 20)⟩,⟨(R u71 Z1172 71),(R (R (R Z4972 u14 14) u78 78) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z5536 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6527 u52 52) u116 116),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4115 u14 14) u78 78),(R (R Z7732 u52 52) u116 116),(R u65 Z421 65)⟩,⟨Z1393,(R (R Z5038 u14 14) u78 78),Z1393,Z1393⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5627 u96 96),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6821 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z647 u78 78),Z4666,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1743,(R Z5261 u86 86),Z1743,Z1743⟩,⟨Z2458,(R Z5697 u100 100),Z2458,Z2458⟩,⟨Z3469,Z7046,Z3469,Z3469⟩⟩,⟨⟨(R u90 Z899 90),(R Z4843 u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1930,(R Z5443 u100 100),Z1930,Z1930⟩,⟨Z2723,Z5791,Z2723,Z2723⟩,⟨Z3722,Z7272,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z4002 u100 100),Z7581,(R Z295 u78 78)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z4988 u14 14) u78 78) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2136,(R Z5562 u93 93),Z2136,Z2136⟩,⟨(R u57 Z2942 57),(R Z6725 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4251 u86 86),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u90 Z482 90)⟩,⟨Z1555,(R (R Z5054 u14 14) u78 78),Z1555,Z1555⟩,⟨Z2320,(R Z5648 u96 96),Z2320,Z2320⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6848 u68 68),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4742 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1770,(R Z5279 u86 86),Z1770,Z1770⟩,⟨(R u57 Z2518 57),Z5714,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z7112,Z3524,Z3524⟩⟩,⟨⟨(R Z968 u84 84),Z4875,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,Z5471,Z1977,Z1977⟩,⟨(R u62 Z2774 62),Z5818,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3763,(R Z7359 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,Z7405,(R u1 Z6 1)⟩,⟨(R u20 Z982 20),Z4888,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1992 7),Z5479,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2786 62),Z5827,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4014,(R Z7594 u28 28),(R u7 Z315 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z4993 u14 14) u78 78) u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2159 u44 44),(R Z5570 u93 93),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2948 57),(R (R Z6738 u28 28) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z497,Z4342,(R (R (R Z7768 u28 28) u52 52) u116 116),Z497⟩,⟨Z1571,(R (R Z5210 u86 86) u100 100),Z1571,Z1571⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5653 u100 100),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3319,(R (R (R Z6854 u52 52) u68 68) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4747 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z5288 u86 86),Z1788,Z1788⟩,⟨(R u121 Z2541 121),Z5726,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z7132 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,Z7461,(R u65 Z31 65)⟩,⟨Z1077,(R (R (R Z4930 u14 14) u78 78) u86 86),Z1077,Z1077⟩,⟨Z2031,Z5503,Z2031,Z2031⟩,⟨Z2843,Z5855,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4065 u14 14) u78 78) u93 93),(R (R Z7625 u52 52) u116 116),(R u71 Z332 71)⟩,⟨Z1355,(R (R Z5009 u14 14) u78 78),Z1355,Z1355⟩,⟨(R Z2213 u44 44),(R (R Z5591 u96 96) u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3029 57),(R (R Z6769 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z544,(R Z4476 u100 100),(R (R Z7801 u52 52) u116 116),Z544⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5233 u86 86) u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2407,(R Z5669 u100 100),Z2407,Z2407⟩,⟨Z3355,(R (R Z6899 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z806 u78 78),(R Z4799 u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5308 u86 86),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5747,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3618,Z7195,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3863,(R (R Z7499 u52 52) u116 116),(R Z87 u68 68)⟩,⟨(R u7 Z1145 7),(R (R Z4961 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,(R (R Z5522 u93 93) u100 100),Z2064,Z2064⟩,⟨Z2865,(R (R (R Z6021 u52 52) u68 68) u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4095 u14 14) u78 78),Z7697,(R u71 Z368 71)⟩,⟨Z1378,(R (R Z5027 u14 14) u78 78),Z1378,Z1378⟩,⟨Z2241,(R Z5610 u96 96),Z2241,Z2241⟩,⟨Z3069,(R Z6799 u68 68),Z3069,Z3069⟩⟩,⟨⟨(R u108 Z591 108),Z4570,(R (R Z7846 u52 52) u116 116),(R u108 Z591 108)⟩,⟨Z1706,(R (R Z5249 u86 86) u100 100),Z1706,Z1706⟩,⟨Z2441,(R Z5685 u100 100),Z2441,Z2441⟩,⟨Z3424,(R Z6995 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),(R Z4830 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,(R Z5432 u96 96),Z1914,Z1914⟩,⟨Z2657,Z5771,Z2657,Z2657⟩,⟨Z3696,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,Z7547,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1193 20),(R (R (R Z4977 u14 14) u78 78) u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2105,(R Z5543 u93 93),Z2105,Z2105⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6579,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4199 u86 86) u93 93),(R Z7741 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5043 u14 14) u78 78),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5637 u96 96),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6831 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4706,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,(R Z5266 u86 86),Z1757,Z1757⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5702 u100 100),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3503,Z7071,Z3503,Z3503⟩⟩,⟨⟨(R u20 Z922 20),Z4850,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1939,(R Z5448 u100 100),Z1939,Z1939⟩,⟨Z2741,Z5796,Z2741,Z2741⟩,⟨Z3738,Z7280,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,Z7428,(R u1 Z18 1)⟩,⟨Z1023,Z4895,Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z5486,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2792 62),Z5833,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4026,(R (R Z7603 u52 52) u116 116),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z4997 u14 14) u78 78) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2164 108),(R Z5576 u93 93),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z2961 121),(R Z6743 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z514,(R Z4379 u93 93),Z7776,Z514⟩,⟨Z1598,(R Z5217 u86 86),Z1598,Z1598⟩,⟨(R Z2347 u125 125),(R Z5657 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3323,(R Z6863 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z754,(R Z4769 u86 86),Z754,Z754⟩,⟨Z1805,(R Z5294 u86 86),Z1805,Z1805⟩,⟨(R u121 Z2548 121),Z5730,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R (R Z7143 u52 52) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7468,(R u1 Z36 1)⟩,⟨Z1086,(R (R (R Z4934 u14 14) u78 78) u86 86),Z1086,Z1086⟩,⟨Z2041,(R (R (R Z5509 u93 93) u96 96) u100 100),Z2041,Z2041⟩,⟨Z2852,Z5860,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4072 u14 14) u78 78) u96 96),(R (R Z7641 u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z5013 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2220 108),(R (R Z5595 u96 96) u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u57 Z3033 57),(R (R (R Z6777 u52 52) u68 68) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z548,(R Z4490 u100 100),(R (R Z7815 u52 52) u116 116),Z548⟩,⟨(R u1 Z1672 1),(R (R Z5237 u86 86) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2423,(R Z5673 u100 100),Z2423,Z2423⟩,⟨Z3376,Z6926,Z3376,Z3376⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4808,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1879,(R Z5312 u86 86),Z1879,Z1879⟩,⟨Z2613,Z5752,Z2613,Z2613⟩,⟨Z3645,Z7204,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R Z7512 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4965 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,(R (R Z5526 u93 93) u100 100),Z2076,Z2076⟩,⟨Z2872,Z6313,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4103 u14 14) u78 78),Z7707,(R u1 Z389 1)⟩,⟨Z1386,(R (R Z5031 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u108 Z2274 108),(R Z5616 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6807 u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z618,Z4602,Z618,Z618⟩,⟨Z1720,(R (R Z5254 u86 86) u100 100),Z1720,Z1720⟩,⟨Z2448,(R Z5689 u100 100),Z2448,Z2448⟩,⟨Z3430,(R (R Z7007 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z856 65),(R Z4835 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1922,(R Z5436 u96 96),Z1922,Z1922⟩,⟨(R Z2661 u116 116),Z5781,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3710,Z7259,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3955,(R (R Z7559 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1200 20),(R (R (R Z4981 u14 14) u78 78) u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2119 121),(R Z5549 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6653,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4212 u86 86),(R Z7748 u28 28),(R (R Z461 u14 14) u26 26)⟩,⟨Z1464,(R (R Z5047 u14 14) u78 78),Z1464,Z1464⟩,⟨Z2304,(R Z5641 u96 96),Z2304,Z2304⟩,⟨(R Z3233 u64 64),(R (R Z6839 u28 28) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4734 u14 14) u78 78) u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u100 100),(R Z5271 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2489,(R Z5706 u100 100),Z2489,Z2489⟩,⟨Z3510,Z7076,Z3510,Z3510⟩⟩,⟨⟨Z943,Z4857,Z943,Z943⟩,⟨Z1954,(R Z5452 u100 100),Z1954,Z1954⟩,⟨Z2758,Z5809,Z2758,Z2758⟩,⟨Z3754,(R (R Z7290 u52 52) u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R Z7445 u28 28),(R u65 Z22 65)⟩,⟨Z1044,(R (R (R Z4922 u14 14) u78 78) u86 86),Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z5493,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2828,Z5837,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z324 71),Z4042,(R (R Z7610 u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R u90 Z1317 90),(R (R (R Z5001 u14 14) u78 78) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5583 u93 93),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6754 u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z522,(R Z4434 u96 96),Z7782,Z522⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R (R Z5222 u86 86) u93 93) u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u62 Z2360 62),(R Z5661 u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3333,(R Z6871 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z775,(R Z4775 u86 86),Z775,Z775⟩,⟨(R Z1815 u100 100),(R Z5300 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2560,Z5738,Z2560,Z2560⟩,⟨Z3596,(R (R Z7161 u52 52) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,(R (R Z7477 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z4953 u14 14) u78 78) u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2047,(R (R Z5513 u93 93) u96 96),Z2047,Z2047⟩,⟨Z2856,Z5868,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4076 u14 14) u78 78) u100 100),Z7654,(R u7 Z340 7)⟩,⟨Z1369,(R (R Z5017 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u108 Z2224 108),(R Z5599 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z3047 121),(R Z6784 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z573,(R Z4512 u100 100),Z7822,Z573⟩,⟨(R u65 Z1692 65),(R (R Z5241 u86 86) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2430,(R Z5677 u100 100),Z2430,Z2430⟩,⟨Z3385,Z6965,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),Z4812,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,(R Z5423 u93 93),Z1899,Z1899⟩,⟨(R Z2634 u52 52),Z5762,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3656,(R (R Z7225 u52 52) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R Z7522 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4969 u14 14) u78 78) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),(R (R Z5530 u93 93) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2876,(R Z6493 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4110 u14 14) u78 78),(R (R Z7716 u52 52) u116 116),(R u1 Z405 1)⟩,⟨Z1390,(R (R Z5035 u14 14) u78 78),Z1390,Z1390⟩,⟨(R u108 Z2281 108),(R Z5623 u96 96),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6812 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z625,Z4648,Z625,Z625⟩,⟨Z1729,(R Z5258 u86 86),Z1729,Z1729⟩,⟨Z2452,(R Z5694 u100 100),Z2452,Z2452⟩,⟨Z3445,Z7042,Z3445,Z3445⟩⟩,⟨⟨(R u20 Z868 20),(R Z4840 u100 100),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1926,(R Z5440 u96 96),Z1926,Z1926⟩,⟨Z2665,Z5787,Z2665,Z2665⟩,⟨Z3716,Z7267,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z3984 u86 86),Z7572,(R Z269 u14 14)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z4985 u14 14) u78 78) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u121 Z2126 121),(R Z5558 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2939 57),(R Z6720 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4242 u86 86),(R Z7753 u28 28),(R u90 Z469 90)⟩,⟨(R Z1472 u30 30),(R (R Z5051 u14 14) u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2316,(R Z5645 u96 96),Z2316,Z2316⟩,⟨Z3257,(R (R Z6843 u28 28) u68 68),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4739 u14 14) u78 78) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z5275 u86 86),Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z5711,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z7100,Z3519,Z3519⟩⟩,⟨⟨(R Z964 u84 84),Z4869,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5466,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5815,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3759,(R (R Z7318 u52 52) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3809,Z7453,(R u65 Z27 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z4926 u14 14) u78 78) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u71 Z2021 71),Z5498,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2837,Z5846,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4056 u14 14) u78 78) u86 86),(R (R Z7616 u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R u90 Z1328 90),(R (R Z5005 u14 14) u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2207,(R (R Z5587 u96 96) u100 100),Z2207,Z2207⟩,⟨(R u57 Z3019 57),(R Z6758 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z538,(R Z4472 u100 100),(R (R Z7789 u52 52) u116 116),Z538⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5227 u86 86) u93 93),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2401,(R Z5665 u100 100),Z2401,Z2401⟩,⟨Z3341,(R (R (R Z6876 u52 52) u68 68) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z783,(R Z4780 u86 86),Z783,Z783⟩,⟨Z1822,(R Z5304 u86 86),Z1822,Z1822⟩,⟨Z2585,Z5742,Z2585,Z2585⟩,⟨Z3614,(R (R Z7186 u52 52) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R (R Z7488 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R (R Z4957 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,(R (R Z5517 u93 93) u96 96),Z2054,Z2054⟩,⟨Z2860,(R (R Z5989 u28 28) u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4083 u14 14) u78 78),(R (R Z7687 u52 52) u116 116),(R u7 Z344 7)⟩,⟨Z1374,(R (R Z5021 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2230,(R Z5606 u96 96),Z2230,Z2230⟩,⟨(R u121 Z3057 121),(R Z6788 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u108 Z579 108),Z4540,Z7834,(R u108 Z579 108)⟩,⟨(R u65 Z1700 65),(R (R Z5245 u86 86) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2435,(R Z5681 u100 100),Z2435,Z2435⟩,⟨Z3412,(R (R Z6980 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z840 65),(R Z4824 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,(R Z5427 u93 93),Z1905,Z1905⟩,⟨Z2651,Z5767,Z2651,Z2651⟩,⟨Z3672,(R Z7248 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3881,Z7531,(R u20 Z161 20)⟩,⟨(R u71 Z1174 71),(R (R (R Z4973 u14 14) u78 78) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z5538 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6545 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4116 u14 14) u78 78),(R Z7733 u28 28),(R u65 Z422 65)⟩,⟨(R u90 Z1423 90),(R (R Z5039 u14 14) u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z5629 u96 96),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u62 Z3181 62),(R Z6823 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4670,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1744,(R Z5262 u86 86),Z1744,Z1744⟩,⟨Z2463,(R Z5698 u100 100),Z2463,Z2463⟩,⟨Z3470,Z7047,Z3470,Z3470⟩⟩,⟨⟨(R u90 Z910 90),(R Z4844 u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1931,(R Z5444 u100 100),Z1931,Z1931⟩,⟨Z2726,Z5792,Z2726,Z2726⟩,⟨Z3724,Z7273,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),(R Z4004 u100 100),(R (R Z7586 u52 52) u116 116),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z4989 u14 14) u78 78) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2141,(R Z5563 u93 93),Z2141,Z2141⟩,⟨(R u57 Z2943 57),(R Z6726 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4318 u96 96),(R Z7760 u28 28),(R u90 Z486 90)⟩,⟨Z1556,(R (R Z5055 u14 14) u78 78),Z1556,Z1556⟩,⟨Z2332,(R Z5649 u96 96),Z2332,Z2332⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6849 u68 68),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4743 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1771,(R Z5283 u86 86),Z1771,Z1771⟩,⟨(R u57 Z2521 57),Z5715,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3525,(R (R Z7116 u52 52) u116 116),Z3525,Z3525⟩⟩,⟨⟨Z969,Z4876,Z969,Z969⟩,⟨(R u7 Z1984 7),Z5472,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2777 62),Z5819,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3764,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R (R Z7409 u52 52) u116 116),(R u1 Z12 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4891,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z5480,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2787 62),Z5828,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4015,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2160 u44 44),(R Z5571 u93 93),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z2955 121),(R Z6740 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z499,Z4350,Z7769,Z499⟩,⟨Z1574,(R Z5211 u86 86),Z1574,Z1574⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5654 u100 100),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3320,(R Z6858 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4748 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,(R Z5289 u86 86),Z1790,Z1790⟩,⟨(R u121 Z2542 121),Z5727,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z7463,(R u65 Z32 65)⟩,⟨Z1079,(R (R (R Z4931 u14 14) u78 78) u86 86),Z1079,Z1079⟩,⟨Z2032,Z5506,Z2032,Z2032⟩,⟨Z2848,Z5857,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4068 u14 14) u78 78) u93 93),(R (R Z7630 u52 52) u116 116),(R u71 Z333 71)⟩,⟨Z1358,(R (R Z5010 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u108 Z2216 108),(R (R Z5592 u96 96) u100 100),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z3030 57),(R Z6771 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z545,(R Z4478 u100 100),(R (R Z7806 u52 52) u116 116),Z545⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5234 u86 86) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2412,(R Z5670 u100 100),Z2412,Z2412⟩,⟨Z3372,Z6904,Z3372,Z3372⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4800 u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5309 u86 86),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5748,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3619,Z7196,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z7503,Z88⟩,⟨(R u7 Z1146 7),(R (R Z4962 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2070,(R (R Z5523 u93 93) u100 100),Z2070,Z2070⟩,⟨Z2866,(R (R (R Z6023 u52 52) u68 68) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4096 u14 14) u78 78),(R (R Z7703 u52 52) u116 116),(R u71 Z369 71)⟩,⟨Z1379,(R (R Z5028 u14 14) u78 78),Z1379,Z1379⟩,⟨(R u108 Z2269 108),(R Z5613 u96 96),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3071,(R Z6800 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R Z593 u68 68),Z4590,(R (R Z7848 u52 52) u116 116),(R Z593 u68 68)⟩,⟨Z1712,(R (R Z5251 u86 86) u100 100),Z1712,Z1712⟩,⟨Z2443,(R Z5686 u100 100),Z2443,Z2443⟩,⟨Z3425,(R Z6998 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),(R Z4832 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,(R Z5433 u96 96),Z1919,Z1919⟩,⟨Z2658,Z5772,Z2658,Z2658⟩,⟨Z3706,(R Z7256 u28 28),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3895,(R (R Z7550 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1195 20),(R (R (R Z4978 u14 14) u78 78) u93 93),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2112 121),(R Z5544 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6589,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4200 u86 86) u93 93),(R Z7743 u28 28),(R u65 Z431 65)⟩,⟨Z1458,(R (R Z5044 u14 14) u78 78),Z1458,Z1458⟩,⟨Z2295,(R Z5638 u96 96),Z2295,Z2295⟩,⟨Z3211,(R Z6832 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z710 7),Z4712,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,(R Z5267 u86 86),Z1758,Z1758⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5703 u100 100),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3505,(R Z7072 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u20 Z926 20),Z4852,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1942,(R Z5449 u100 100),Z1942,Z1942⟩,⟨Z2743,Z5797,Z2743,Z2743⟩,⟨Z3739,(R (R Z7281 u52 52) u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R Z7434 u28 28),(R u65 Z19 65)⟩,⟨Z1032,Z4897,Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z5487,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2825,Z5834,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4030,Z7605,(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z4998 u14 14) u78 78) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2166 108),(R Z5579 u93 93),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z2962 121),(R Z6745 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z515,(R Z4399 u93 93),Z7777,Z515⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5219 u86 86),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u62 Z2351 62),(R Z5658 u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,(R Z6864 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z758,(R (R Z4771 u86 86) u96 96),Z758,Z758⟩,⟨Z1808,(R Z5295 u86 86),Z1808,Z1808⟩,⟨(R u121 Z2550 121),Z5733,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,(R (R Z7150 u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R (R Z7472 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z1088,(R (R (R Z4935 u14 14) u78 78) u86 86),Z1088,Z1088⟩,⟨Z2042,(R (R Z5510 u93 93) u96 96),Z2042,Z2042⟩,⟨Z2853,Z5862,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4073 u14 14) u78 78) u100 100),(R Z7646 u28 28),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R Z5014 u14 14) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2221 108),(R (R Z5596 u96 96) u100 100),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u57 Z3034 57),(R Z6780 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z551,(R Z4492 u100 100),(R (R Z7817 u52 52) u116 116),Z551⟩,⟨(R u1 Z1674 1),(R (R Z5238 u86 86) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2426,(R Z5674 u100 100),Z2426,Z2426⟩,⟨Z3378,(R (R Z6944 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z811,Z4809,Z811,Z811⟩,⟨Z1893,(R (R Z5419 u93 93) u100 100),Z1893,Z1893⟩,⟨Z2630,Z5758,Z2630,Z2630⟩,⟨Z3647,Z7209,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,Z7513,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z4966 u14 14) u78 78) u93 93) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u100 100),(R (R Z5527 u93 93) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2873,Z6367,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4106 u14 14) u78 78),(R (R Z7710 u52 52) u116 116),(R u1 Z392 1)⟩,⟨Z1387,(R (R Z5032 u14 14) u78 78),Z1387,Z1387⟩,⟨(R u108 Z2275 108),(R Z5617 u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z6808 u28 28) u68 68),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),Z4614,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1723,(R (R Z5255 u86 86) u100 100),Z1723,Z1723⟩,⟨Z2449,(R Z5691 u100 100),Z2449,Z2449⟩,⟨Z3437,Z7019,Z3437,Z3437⟩⟩,⟨⟨Z859,(R Z4837 u96 96),Z859,Z859⟩,⟨Z1923,(R Z5437 u96 96),Z1923,Z1923⟩,⟨(R Z2662 u116 116),Z5784,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3712,Z7262,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3974 u14 14) u78 78),(R (R Z7564 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1201 20),(R (R (R Z4982 u14 14) u78 78) u96 96),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u121 Z2121 121),(R Z5550 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2933 57),(R Z6716 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4232 u86 86),(R Z7749 u28 28),(R Z462 u14 14)⟩,⟨(R Z1469 u30 30),(R (R Z5048 u14 14) u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2306,(R Z5642 u96 96),Z2306,Z2306⟩,⟨(R Z3234 u64 64),(R (R Z6840 u28 28) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4736 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u100 100),(R Z5272 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u108 Z2498 108),(R Z5707 u100 100),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3512,(R (R Z7080 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z954,Z4862,Z954,Z954⟩,⟨Z1957,(R Z5453 u100 100),Z1957,Z1957⟩,⟨Z2761,Z5810,Z2761,Z2761⟩,⟨Z3756,(R (R Z7292 u52 52) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R Z7447 u28 28),(R u65 Z23 65)⟩,⟨Z1046,(R (R (R (R Z4923 u14 14) u78 78) u86 86) u93 93),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z5494,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2829,Z5841,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z325 71),Z4046,Z7612,(R u71 Z325 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5002 u14 14) u78 78),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2189,(R Z5584 u93 93),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6755 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z525,(R Z4450 u96 96),Z7784,Z525⟩,⟨(R Z1604 u96 96),(R (R (R Z5223 u86 86) u93 93) u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u62 Z2362 62),(R Z5662 u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3335,(R (R (R Z6872 u52 52) u68 68) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z777,(R Z4777 u86 86),Z777,Z777⟩,⟨(R Z1816 u100 100),(R Z5301 u86 86),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2581 u52 52),Z5739,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3610,(R (R Z7165 u52 52) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,Z7478,(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z4954 u14 14) u78 78) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2048,(R (R Z5514 u93 93) u96 96),Z2048,Z2048⟩,⟨Z2857,Z5869,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4078 u14 14) u78 78),(R (R Z7658 u52 52) u116 116),(R u7 Z341 7)⟩,⟨Z1370,(R (R Z5018 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u108 Z2225 108),(R Z5600 u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u121 Z3048 121),(R Z6785 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z575,Z4518,(R (R Z7825 u52 52) u116 116),Z575⟩,⟨(R u65 Z1694 65),(R (R Z5242 u86 86) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,(R Z5678 u100 100),Z2431,Z2431⟩,⟨Z3386,Z6966,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4813 u93 93) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1900,(R Z5424 u93 93),Z1900,Z1900⟩,⟨(R Z2635 u52 52),Z5763,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,Z7232,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3878,(R Z7524 u28 28),(R u20 Z158 20)⟩,⟨(R u71 Z1169 71),(R (R (R Z4970 u14 14) u78 78) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u100 100),(R (R Z5531 u93 93) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2877,Z6497,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4112 u14 14) u78 78),(R (R Z7721 u52 52) u116 116),(R u65 Z415 65)⟩,⟨Z1391,(R (R Z5036 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u108 Z2284 108),(R Z5624 u96 96),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6813 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z638,Z4654,Z638,Z638⟩,⟨Z1731,(R Z5259 u86 86),Z1731,Z1731⟩,⟨Z2453,(R Z5695 u100 100),Z2453,Z2453⟩,⟨Z3446,(R Z7043 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u20 Z876 20),(R Z4841 u100 100),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1927,(R Z5441 u96 96),Z1927,Z1927⟩,⟨Z2719,Z5788,Z2719,Z2719⟩,⟨Z3718,Z7269,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z270,(R Z3998 u96 96),(R (R Z7576 u52 52) u116 116),Z270⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R (R Z4986 u14 14) u78 78) u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u121 Z2128 121),(R Z5559 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2940 57),(R (R Z6721 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4244 u86 86),(R Z7754 u28 28),(R u90 Z476 90)⟩,⟨Z1553,(R (R Z5052 u14 14) u78 78),Z1553,Z1553⟩,⟨Z2318,(R Z5646 u96 96),Z2318,Z2318⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z6845 u28 28) u68 68),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4740 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1767,(R Z5276 u86 86),Z1767,Z1767⟩,⟨(R u57 Z2512 57),Z5712,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,Z7101,Z3521,Z3521⟩⟩,⟨⟨(R Z966 u84 84),Z4871,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5468,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5816,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3760,Z7326,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3821,Z7455,(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4927 u14 14) u78 78) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2022 71),Z5500,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2839,Z5848,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4061 u14 14) u78 78),Z7618,(R u71 Z329 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5006 u14 14) u78 78),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2209,(R (R Z5588 u96 96) u100 100),Z2209,Z2209⟩,⟨(R u57 Z3020 57),(R Z6759 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z540,(R Z4473 u100 100),(R (R Z7794 u52 52) u116 116),Z540⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5229 u86 86) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2402,(R Z5666 u100 100),Z2402,Z2402⟩,⟨Z3351,(R (R (R Z6881 u52 52) u68 68) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z791,(R Z4781 u86 86),Z791,Z791⟩,⟨Z1825,(R Z5305 u86 86),Z1825,Z1825⟩,⟨(R Z2586 u52 52),Z5744,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3615,Z7188,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R Z7491 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R (R Z4958 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2055,(R (R Z5518 u93 93) u96 96),Z2055,Z2055⟩,⟨Z2862,(R (R Z5991 u28 28) u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4084 u14 14) u78 78),(R Z7688 u28 28),(R u71 Z362 71)⟩,⟨Z1375,(R (R Z5022 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2232,(R Z5607 u96 96),Z2232,Z2232⟩,⟨(R u121 Z3058 121),(R Z6790 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u108 Z582 108),Z4552,(R (R Z7840 u52 52) u116 116),(R u108 Z582 108)⟩,⟨(R u65 Z1701 65),(R (R Z5246 u86 86) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2437,(R Z5682 u100 100),Z2437,Z2437⟩,⟨Z3413,Z6983,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),(R Z4825 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1908,(R Z5428 u93 93),Z1908,Z1908⟩,⟨Z2652,Z5768,Z2652,Z2652⟩,⟨Z3675,(R Z7249 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z163,Z3882,Z7533,Z163⟩,⟨(R u71 Z1175 71),(R (R (R Z4974 u14 14) u78 78) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z5539 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2902 u64 64),(R Z6547 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4119 u14 14) u78 78),(R Z7735 u28 28),(R u65 Z424 65)⟩,⟨(R u90 Z1424 90),(R (R Z5040 u14 14) u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2291 108),(R Z5630 u96 96),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u62 Z3182 62),(R (R (R Z6827 u52 52) u68 68) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4674,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1746,(R Z5263 u86 86),Z1746,Z1746⟩,⟨Z2469,(R Z5699 u100 100),Z2469,Z2469⟩,⟨Z3471,Z7050,Z3471,Z3471⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4845 u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1933,(R Z5445 u100 100),Z1933,Z1933⟩,⟨Z2731,Z5793,Z2731,Z2731⟩,⟨Z3733,Z7275,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),Z4006,(R Z7588 u28 28),(R (R Z298 u78 78) u86 86)⟩,⟨Z1235,(R (R (R Z4990 u14 14) u78 78) u96 96),Z1235,Z1235⟩,⟨Z2145,(R Z5564 u93 93),Z2145,Z2145⟩,⟨(R u57 Z2945 57),(R Z6728 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4322 u100 100),(R (R (R Z7761 u28 28) u52 52) u116 116),(R Z488 u78 78)⟩,⟨Z1557,(R (R Z5056 u14 14) u78 78),Z1557,Z1557⟩,⟨Z2334,(R Z5650 u96 96),Z2334,Z2334⟩,⟨(R Z3263 u125 125),(R Z6850 u68 68),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4744 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R Z5285 u86 86),Z1773,Z1773⟩,⟨(R u57 Z2522 57),Z5719,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3528,(R (R Z7126 u52 52) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u20 Z971 20),Z4878,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1986 7),Z5474,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2780 62),Z5820,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3775,Z7367,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,Z7417,(R u1 Z15 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z4893,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z5482,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2789 62),Z5831,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4018,Z7597,(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2161,(R Z5574 u93 93),Z2161,Z2161⟩,⟨(R u121 Z2956 121),(R Z6741 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z500,(R (R Z4374 u93 93) u100 100),Z7771,Z500⟩,⟨Z1579,(R Z5214 u86 86),Z1579,Z1579⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5655 u100 100),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3321,(R Z6860 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4749 u14 14) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,(R Z5290 u86 86),Z1791,Z1791⟩,⟨(R u121 Z2544 121),Z5728,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3577,Z7137,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,Z7465,(R u65 Z33 65)⟩,⟨Z1080,(R (R (R Z4932 u14 14) u78 78) u86 86),Z1080,Z1080⟩,⟨Z2035,Z5507,Z2035,Z2035⟩,⟨Z2849,Z5858,Z2849,Z2849⟩⟩,⟨⟨Z334,(R (R (R Z4070 u14 14) u78 78) u96 96),(R (R Z7632 u52 52) u116 116),Z334⟩,⟨Z1361,(R (R Z5011 u14 14) u78 78),Z1361,Z1361⟩,⟨(R u108 Z2217 108),(R (R Z5593 u96 96) u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u57 Z3031 57),(R Z6773 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z546,(R Z4482 u100 100),Z7809,Z546⟩,⟨Z1659,(R (R (R Z5235 u86 86) u96 96) u100 100),Z1659,Z1659⟩,⟨Z2413,(R Z5671 u100 100),Z2413,Z2413⟩,⟨Z3373,Z6911,Z3373,Z3373⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4801 u100 100),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1871,(R Z5310 u86 86),Z1871,Z1871⟩,⟨(R (R Z2611 u118 118) u122 122),Z5749,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3620,(R (R Z7200 u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,Z7506,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z4963 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R (R Z5524 u93 93) u100 100),Z2071,Z2071⟩,⟨Z2868,Z6209,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4098 u14 14) u78 78),Z7704,(R u71 Z370 71)⟩,⟨Z1384,(R (R Z5029 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u108 Z2271 108),(R Z5614 u96 96),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z6801 u68 68),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z599,Z4592,(R (R Z7852 u52 52) u116 116),Z599⟩,⟨Z1715,(R (R Z5252 u86 86) u100 100),Z1715,Z1715⟩,⟨Z2444,(R Z5687 u100 100),Z2444,Z2444⟩,⟨Z3427,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z853 65),(R Z4833 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1920,(R Z5434 u96 96),Z1920,Z1920⟩,⟨Z2659,Z5773,Z2659,Z2659⟩,⟨Z3707,Z7257,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3931,Z7552,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1197,(R (R (R (R Z4979 u14 14) u78 78) u96 96) u100 100),Z1197,Z1197⟩,⟨(R u121 Z2115 121),(R Z5546 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2927 u116 116) u118 118),(R (R Z6623 u52 52) u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z436,(R (R Z4204 u86 86) u96 96),(R Z7745 u28 28),Z436⟩,⟨Z1459,(R (R Z5045 u14 14) u78 78),Z1459,Z1459⟩,⟨Z2299,(R Z5639 u96 96),Z2299,Z2299⟩,⟨Z3231,(R Z6834 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z713 7),Z4716,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1759 u100 100),(R Z5269 u86 86),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u108 Z2485 108),(R Z5704 u100 100),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3508,Z7074,Z3508,Z3508⟩⟩,⟨⟨Z928,Z4854,Z928,Z928⟩,⟨Z1945,(R Z5450 u100 100),Z1945,Z1945⟩,⟨Z2744,Z5799,Z2744,Z2744⟩,⟨Z3742,Z7282,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,Z7435,(R u65 Z20 65)⟩,⟨Z1038,Z4898,Z1038,Z1038⟩,⟨(R u71 Z2010 71),Z5489,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2826,Z5835,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),Z4034,Z7607,(R u71 Z321 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z4999 u14 14) u78 78) u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2171,(R Z5580 u93 93),Z2171,Z2171⟩,⟨(R u121 Z2963 121),(R (R (R Z6746 u52 52) u68 68) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z518,(R Z4416 u93 93),Z7779,Z518⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5220 u86 86),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u62 Z2354 62),(R Z5659 u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3327,(R (R (R Z6867 u52 52) u68 68) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z764,(R (R Z4772 u86 86) u100 100),Z764,Z764⟩,⟨(R Z1813 u100 100),(R Z5296 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2551 121),Z5734,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,(R (R Z7156 u52 52) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,Z7474,(R u1 Z40 1)⟩,⟨(R Z1097 u30 30),(R (R (R Z4936 u14 14) u78 78) u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2044,(R (R Z5511 u93 93) u96 96),Z2044,Z2044⟩,⟨Z2854,Z5864,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4074 u14 14) u78 78) u100 100),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R Z5015 u14 14) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2222 108),(R (R Z5597 u96 96) u100 100),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3045 121),(R Z6782 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z557,(R Z4496 u100 100),Z7818,Z557⟩,⟨(R u1 Z1675 1),(R (R Z5239 u86 86) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2428,(R Z5675 u100 100),Z2428,Z2428⟩,⟨Z3382,Z6954,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),Z4810,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,(R Z5421 u93 93),Z1894,Z1894⟩,⟨Z2632,Z5759,Z2632,Z2632⟩,⟨Z3649,Z7215,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,Z7515,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z4967 u14 14) u78 78) u93 93) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u100 100),(R (R Z5528 u93 93) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2874,(R (R Z6395 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4107 u14 14) u78 78),Z7713,(R u1 Z398 1)⟩,⟨Z1388,(R (R Z5033 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u108 Z2278 108),(R Z5620 u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3107 108),(R Z6810 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z621 u14 14),Z4618,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1724,(R (R Z5256 u86 86) u100 100),Z1724,Z1724⟩,⟨Z2450,(R Z5692 u100 100),Z2450,Z2450⟩,⟨Z3441,(R (R Z7025 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z864,(R Z4838 u100 100),Z864,Z864⟩,⟨Z1924,(R Z5438 u96 96),Z1924,Z1924⟩,⟨(R Z2663 u116 116),Z5785,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3713,(R (R Z7263 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z247,(R (R Z3975 u14 14) u78 78),(R (R Z7566 u52 52) u116 116),Z247⟩,⟨Z1202,(R (R (R Z4983 u14 14) u78 78) u96 96),Z1202,Z1202⟩,⟨(R u121 Z2123 121),(R Z5551 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2937 57),(R Z6718 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4233 u86 86),(R Z7751 u28 28),(R Z464 u26 26)⟩,⟨(R Z1470 u30 30),(R (R Z5049 u14 14) u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2308,(R Z5643 u96 96),Z2308,Z2308⟩,⟨Z3254,(R (R Z6841 u28 28) u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4737 u14 14) u78 78) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z5273 u86 86),Z1763,Z1763⟩,⟨(R (R Z2504 u110 110) u128 128),Z5709,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3515,Z7086,Z3515,Z3515⟩⟩,⟨⟨Z958,Z4866,Z958,Z958⟩,⟨Z1963,Z5459,Z1963,Z1963⟩,⟨(R (R Z2766 u118 118) u125 125),Z5812,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3757,Z7301,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R Z7450 u28 28),(R u65 Z25 65)⟩,⟨Z1049,(R (R (R (R Z4924 u14 14) u78 78) u86 86) u96 96),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z5496,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,Z5842,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4053 u14 14) u78 78) u86 86),Z7613,(R u71 Z326 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5003 u14 14) u78 78),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2200,(R Z5585 u93 93),Z2200,Z2200⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6756 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z529,(R Z4464 u96 96),(R (R Z7785 u52 52) u116 116),Z529⟩,⟨(R Z1605 u93 93),(R (R Z5224 u86 86) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 Z2365 62),(R Z5663 u100 100),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3337,(R Z6873 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R Z779 u14 14),(R Z4778 u86 86),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1817,(R Z5302 u86 86),Z1817,Z1817⟩,⟨(R Z2582 u52 52),Z5740,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3611,(R (R Z7170 u52 52) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R (R Z7481 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z4955 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2050,(R (R Z5515 u93 93) u96 96),Z2050,Z2050⟩,⟨Z2858,Z5871,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4080 u14 14) u78 78),(R (R Z7665 u52 52) u116 116),(R u7 Z342 7)⟩,⟨Z1372,(R (R Z5019 u14 14) u78 78),Z1372,Z1372⟩,⟨Z2226,(R Z5603 u96 96),Z2226,Z2226⟩,⟨(R u121 Z3055 121),(R Z6786 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u108 Z576 108),Z4526,Z7826,(R u108 Z576 108)⟩,⟨(R u65 Z1695 65),(R (R Z5243 u86 86) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2432,(R Z5679 u100 100),Z2432,Z2432⟩,⟨Z3388,(R (R Z6969 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4814 u93 93) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,(R Z5425 u93 93),Z1902,Z1902⟩,⟨(R Z2637 u52 52),Z5765,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3668,Z7239,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z159,Z3879,(R Z7525 u28 28),Z159⟩,⟨(R u71 Z1171 71),(R (R (R Z4971 u14 14) u78 78) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5534 u93 93),Z2083,Z2083⟩,⟨Z2878,(R (R Z6525 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4114 u14 14) u78 78),(R (R Z7725 u52 52) u116 116),(R u65 Z418 65)⟩,⟨Z1392,(R (R Z5037 u14 14) u78 78),Z1392,Z1392⟩,⟨(R u108 Z2287 108),(R Z5625 u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z6816 u52 52) u68 68) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4662,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1732,(R Z5260 u86 86),Z1732,Z1732⟩,⟨Z2454,(R Z5696 u100 100),Z2454,Z2454⟩,⟨Z3447,Z7045,Z3447,Z3447⟩⟩,⟨⟨(R u20 Z877 20),(R Z4842 u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1929,(R Z5442 u96 96),Z1929,Z1929⟩,⟨Z2722,Z5790,Z2722,Z2722⟩,⟨Z3719,(R (R Z7270 u52 52) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R Z4000 u96 96),(R Z7578 u28 28),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R (R Z4987 u14 14) u78 78) u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2131,(R Z5560 u93 93),Z2131,Z2131⟩,⟨(R u57 Z2941 57),(R Z6723 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4248 u86 86),(R Z7756 u28 28),(R u90 Z480 90)⟩,⟨Z1554,(R (R Z5053 u14 14) u78 78),Z1554,Z1554⟩,⟨Z2319,(R Z5647 u96 96),Z2319,Z2319⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R (R (R Z6846 u28 28) u52 52) u68 68) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4741 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1768,(R Z5277 u86 86),Z1768,Z1768⟩,⟨(R u57 Z2515 57),Z5713,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3522,(R (R Z7105 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R Z967 u84 84),Z4872,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5470,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z5817,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3762,(R Z7356 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,Z7458,(R u65 Z29 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z4928 u14 14) u78 78) u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u71 Z2023 71),Z5501,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2840,Z5851,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4063 u14 14) u78 78),Z7620,(R u71 Z330 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5007 u14 14) u78 78),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2210 u44 44),(R (R Z5589 u96 96) u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3021 57),(R Z6761 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z541,(R Z4474 u100 100),Z7797,Z541⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5231 u86 86) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2403,(R Z5667 u100 100),Z2403,Z2403⟩,⟨Z3352,(R (R (R Z6883 u52 52) u68 68) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z802,(R Z4782 u86 86),Z802,Z802⟩,⟨Z1831,(R Z5306 u86 86),Z1831,Z1831⟩,⟨Z2596,Z5745,Z2596,Z2596⟩,⟨Z3616,Z7191,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7494,(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R (R Z4959 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R (R Z5519 u93 93) u96 96),Z2058,Z2058⟩,⟨Z2863,(R Z6005 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4092 u14 14) u78 78),(R Z7691 u28 28),(R u71 Z363 71)⟩,⟨Z1376,(R (R Z5025 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2233,(R Z5608 u96 96),Z2233,Z2233⟩,⟨(R u121 Z3059 121),(R (R (R Z6791 u52 52) u68 68) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z585 108),Z4554,Z7841,(R u108 Z585 108)⟩,⟨(R u65 Z1703 65),(R (R Z5247 u86 86) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,(R Z5683 u100 100),Z2439,Z2439⟩,⟨Z3415,(R (R Z6990 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4826 u96 96) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1909,(R Z5429 u93 93),Z1909,Z1909⟩,⟨Z2655,Z5769,Z2655,Z2655⟩,⟨Z3677,(R Z7251 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R (R Z7537 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R (R Z4975 u14 14) u78 78) u93 93),Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R Z5540 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R (R Z6563 u28 28) u52 52) u116 116),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4120 u14 14) u78 78),(R Z7738 u28 28),(R u65 Z427 65)⟩,⟨Z1430,(R (R Z5041 u14 14) u78 78),Z1430,Z1430⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5631 u96 96),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u62 Z3189 62),(R (R Z6829 u28 28) u68 68),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z651 u93 93),Z4691,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1755,(R Z5264 u86 86),Z1755,Z1755⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5700 u100 100),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3472,(R (R Z7051 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z917,(R Z4846 u100 100),Z917,Z917⟩,⟨Z1934,(R Z5446 u100 100),Z1934,Z1934⟩,⟨Z2735,Z5794,Z2735,Z2735⟩,⟨Z3735,(R (R Z7276 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4010,(R Z7590 u28 28),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,(R Z5565 u93 93),Z2154,Z2154⟩,⟨(R u57 Z2946 57),(R (R (R Z6729 u52 52) u68 68) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4330,(R (R (R Z7766 u28 28) u52 52) u116 116),Z493⟩,⟨Z1560,(R (R Z5208 u86 86) u93 93),Z1560,Z1560⟩,⟨Z2336,(R Z5651 u96 96),Z2336,Z2336⟩,⟨Z3317,(R Z6851 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4745 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1782,(R Z5286 u86 86),Z1782,Z1782⟩,⟨(R u121 Z2535 121),Z5723,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,(R Z7130 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u20 Z973 20),Z4882,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1987 7),Z5475,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2781 62),Z5821,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3776,(R (R Z7375 u52 52) u116 116),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34204 ok34204)
