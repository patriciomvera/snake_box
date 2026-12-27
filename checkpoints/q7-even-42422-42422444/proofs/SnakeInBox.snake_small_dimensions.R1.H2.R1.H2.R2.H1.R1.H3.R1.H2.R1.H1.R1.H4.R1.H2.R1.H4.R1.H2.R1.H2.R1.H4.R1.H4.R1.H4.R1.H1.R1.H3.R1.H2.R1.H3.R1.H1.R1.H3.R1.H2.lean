import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s21424 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105565599039546) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 9150639008433912496192) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430134419) (lf 7010456383720266088468) (lf 14430134419) (lf 14430134419)) (lf 3309867)) (node (node (lf 106507) (lf 6641602571436743295004) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 1103486372243030036) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253867162) (lf 6789149501329412243482) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375461)) (node (node (lf 10256777044238822162438) (lf 116553870278696) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136351858475188) (lf 5534689829625983565832) (lf 136351858475188) (lf 136351858475188)) (node (lf 1108012517094375590) (lf 7969849215037097885734) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 16644104312)) (node (node (lf 10625612834976808796176) (lf 864790092957876276) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 7969903241739952013320) (lf 15235375299) (lf 15235375299)) (lf 16712130777) (lf 98966515908636))) (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 128651317035080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9003002018649834406036) (lf 7231862348601457147924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3408183)) (node (node (lf 94568470126730) (lf 9150449837458353291292) (lf 94568470126730) (lf 94568470126730)) (node (lf 1098977826827436180) (lf 1103503965234642976) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610177982622) (lf 7010591498306157215776) (lf 122610177982622) (lf 122610177982622)) (lf 3162479)) (node (node (lf 120407060603027) (lf 1117012562409111592) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 7969669054559328321544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69826438324327) (lf 972885277557686320) (lf 69826438324327) (lf 69826438324327)) (lf 9060319272)) (node (node (lf 12013838499) (lf 1116991672091082804) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 8191020978444014092300) (lf 47834058006599) (lf 47834058006599)) (lf 3227907) (lf 12214255656))) (node (node (node (lf 4630618117) (lf 117661971955796) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 1035944470984310868) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 8191237155624174780436) (lf 135804250415255) (lf 135804250415255)) (lf 3227975)) (node (node (lf 1204243) (lf 1053928083168247836) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 134704670638128) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504023779) (lf 7010528450110397169700) (lf 15504023779) (lf 15504023779)) (lf 3416479)) (node (node (lf 1279038238836817932) (lf 9150449846254446313516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691372703) (lf 7305649318299359805448) (lf 106115691372703) (lf 106115691372703)) (node (lf 2007219) (lf 8191327247407931654200) (lf 2007219) (lf 2007219)) (lf 98964502642699)) (node (node (lf 125906229436579) (lf 954863185017077814) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477229061188665412) (lf 6789122472035066576908) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 3260687) (lf 11543347244))) (node (node (node (lf 319495) (lf 126459138850916) (lf 319495) (lf 319495)) (node (lf 26941055115281) (lf 1103464381204840456) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564384981) (lf 7969849206241004863510) (lf 14564384981) (lf 14564384981)) (lf 3424597)) (node (node (lf 10182836931262867980292) (lf 837769590141796392) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 134703462858822) (lf 35737953558581) (lf 35737953558581)) (node (lf 15369789637) (lf 7969885242734605287460) (lf 15369789637) (lf 15369789637)) (lf 12483387450)) (node (node (lf 6375596059) (lf 9150638997438796218412) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272032) (lf 7010591485112017682440) (lf 106115624272032) (lf 106115624272032)) (node (lf 8121147447) (lf 972888577569128522) (lf 8121147447) (lf 8121147447)) (lf 136347495530507)) (node (node (lf 88859811120685952352403462) (lf 9150639005135377612858) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 855760899175481356) (lf 5302214727) (lf 5302214727)) (lf 3490077) (lf 125356405981236)))) (node (node (node (node (lf 155659) (lf 125356808634426) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 8456339528) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 6051252713483388846100) (lf 48933972369429) (lf 48933972369429)) (lf 3522861)) (node (node (lf 1155211) (lf 774704906270769180) (lf 1155211) (lf 1155211)) (node (lf 31339638579237) (lf 1103503964429336596) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832853205) (lf 765696602269892634) (lf 14832853205) (lf 14832853205)) (lf 3506533)) (node (node (lf 118209782210711) (lf 136347495497768) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 6124985639985762959368) (lf 34638576050203) (lf 34638576050203)) (node (lf 2040037) (lf 7969885243834116915238) (lf 2040037) (lf 2040037)) (lf 1138814)) (node (node (lf 10805829789) (lf 1116991671688069172) (lf 10805829789) (lf 10805829789)) (node (lf 55530505183301) (lf 5682263784414951669772) (lf 55530505183301) (lf 55530505183301)) (lf 2007261) (lf 10469572636))) (node (node (node (lf 1335435) (lf 14362001480) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 116556688949324) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 7010510426915794632724) (lf 52232775721031) (lf 52232775721031)) (lf 3440955)) (node (node (lf 1302667) (lf 1116978477548503068) (lf 1302667) (lf 1302667)) (node (lf 34638441930775) (lf 134701314867238) (lf 34638441930775) (lf 34638441930775)) (node (lf 1827033) (lf 7305793446681575456800) (lf 1827033) (lf 1827033)) (lf 3482023)) (node (node (lf 120409073868947) (lf 128651317035048) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 7010456377123196321800) (lf 69823350956087) (lf 69823350956087)) (node (lf 13503584176538181550126) (lf 7231979461982978293816) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 119856096297000)) (node (node (lf 15235080355) (lf 864791188845625398) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 6051225687487578062860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3178761) (lf 622632))) (node (node (node (lf 11074084997) (lf 128657088397396) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 9150566962934502342742) (lf 7449485359) (lf 7449485359)) (node (lf 8191327264458147414166) (lf 5903651740395191353366) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408201)) (node (node (lf 10134659219) (lf 864785690750451752) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 1103490772705525816) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772475619) (lf 765702103988781092) (lf 15772475619) (lf 15772475619)) (lf 9060319243)) (node (node (lf 720662262378037388) (lf 963864884029227052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144299327662) (lf 6789149491433807593480) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1859795) (lf 7969885257028256448574) (lf 1859795) (lf 1859795)) (lf 102263037575179)) (node (node (lf 810742502000967812) (lf 1026920779055136822) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99739700883462732043010058) (lf 7969714092754625363980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3195157) (lf 125355869110316))) (node (node (node (lf 1368199) (lf 15436071014) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681310224) (lf 134699301601288) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136354006221012) (lf 6051252716781923729434) (lf 136354006221012) (lf 136354006221012)) (lf 3359063)) (node (node (lf 99516339626117) (lf 1053942375476805672) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023607) (lf 1103503968992739416) (lf 66524816023607) (lf 66524816023607)) (node (lf 1099004218327990436) (lf 7453250308979743342630) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 14228185172)) (node (node (lf 10805829787) (lf 819754093328646196) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 8191183105831576469512) (lf 1597507) (lf 1597507)) (lf 7986798679) (lf 1035945571099918422)) (node (node (lf 819750800901554310) (lf 105561572573248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 7305793435686459179020) (lf 7449731143) (lf 7449731143)) (lf 3244321) (lf 12080627764)))) (node (node (node (node (lf 548883) (lf 12885491776) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1035945568885194824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531270608053633044) (lf 7010483405318030360596) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309873)) (node (node (lf 1155085) (lf 810733703289798684) (lf 1155085) (lf 1155085)) (node (lf 1387139475112755220) (lf 1103500666028621846) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832803997) (lf 7969876230037792391194) (lf 14832803997) (lf 14832803997)) (lf 3424615)) (node (node (lf 963870386419851398) (lf 136347495530536) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911276715) (lf 7305577260705321746440) (lf 105015911276715) (lf 105015911276715)) (node (lf 61030076604459) (lf 7453340383171314171946) (lf 61030076604459) (lf 61030076604459)) (lf 981870490002604060)) (node (node (lf 1335331) (lf 963869284760207412) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 6272559594774731063308) (lf 125908377182341) (lf 125908377182341)) (lf 69826438225983) (lf 119857237147676))) (node (node (node (lf 1597603) (lf 15704342600) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458404) (lf 126452293746764) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232641372183) (lf 855765297221992468) (lf 52232641372183) (lf 52232641372183)) (lf 3162431)) (node (node (lf 1433759) (lf 9150539909450900865052) (lf 1433759) (lf 1433759)) (node (lf 93694038668630720082395158) (lf 1103500667102363686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832836769) (lf 7969885240535582031904) (lf 14832836769) (lf 14832836769)) (lf 3252619)) (node (node (lf 8043618171440365453450) (lf 8412526040109193527340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96111964126363120197550110) (lf 7305631303900850290696) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 974899) (lf 7305793459875714990136) (lf 974899) (lf 974899)) (lf 136348502523944)) (node (node (lf 1351717) (lf 8633941017687197483062) (lf 1351717) (lf 1351717)) (node (lf 117661100425350) (lf 6789095450437302304780) (lf 117661100425350) (lf 117661100425350)) (lf 3293449) (lf 15301640232))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 9150639022727563657306) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 7305631311597431685142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342667)) (node (node (lf 10403111059) (lf 94566456066088) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 1103500668712976446) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772442787) (lf 891802890870849572) (lf 15772442787) (lf 15772442787)) (lf 1105960)) (node (node (lf 990879889489035404) (lf 1116987273641558060) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 860289795624386718) (lf 7969741112153366380552) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 2040053) (lf 8191327254005001420868) (lf 2040053) (lf 2040053)) (lf 963875879145439243)) (node (node (lf 8412526040113556504708) (lf 7822284280641524072506) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128656485138570) (lf 7231862344203410636812) (lf 128656485138570) (lf 128656485138570)) (lf 3227927) (lf 100067638165556))) (node (node (node (lf 9740061023700435124228) (lf 774704900767809564) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959873587) (lf 1103492968507588616) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224209946) (lf 7010483408616565243930) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359067)) (node (node (lf 954848892909928580) (lf 102263037575208) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279119913) (lf 5682227753418909384712) (lf 66524279119913) (lf 66524279119913)) (node (lf 13208400238163494748198) (lf 7010591501604692099110) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 14362435670)) (node (node (lf 10671579287) (lf 837768495193604148) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 7969849198544423469064) (lf 13356277955) (lf 13356277955)) (lf 16712130775) (lf 119856096591962)) (node (node (lf 8486322024707295297670) (lf 9150539929242110165056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107603027) (lf 7453376395475658784780) (lf 6107603027) (lf 6107603027)) (lf 3227943) (lf 12214435894)))) (node (node (node (node (lf 1138821) (lf 119859653066816) (lf 1138821) (lf 1138821)) (node (lf 129205167038635) (lf 1117012562409111624) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510599237781) (lf 6125057704176870785044) (lf 121510599237781) (lf 121510599237781)) (lf 3473717)) (node (node (lf 81000834017446539126980612) (lf 819740902544556060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 134700912214048) (lf 101716973625493) (lf 101716973625493)) (node (lf 12913288357382309134366) (lf 7305658338692754096160) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3441003)) (node (node (lf 85231410240267290920763402) (lf 116556688949288) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 5682272789415183171592) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772434634) (lf 972878680487821360) (lf 15772434634) (lf 15772434634)) (lf 85771236130844)) (node (node (lf 3422871587) (lf 1026919679543509044) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276495052932) (lf 7231790286609372577804) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 211114689232960) (lf 136349911810076))) (node (node (node (lf 1409359877) (lf 15301640268) (lf 1409359877) (lf 1409359877)) (node (lf 11611226276) (lf 9150548947436481200212) (lf 11611226276) (lf 11611226276)) (node (lf 122610110881991) (lf 7969822183543728963604) (lf 122610110881991) (lf 122610110881991)) (lf 3350935)) (node (node (lf 3288473613) (lf 981870489130188828) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 134701583810602) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859683) (lf 7231871364596804927524) (lf 1859683) (lf 1859683)) (lf 3506553)) (node (node (lf 18143888236557) (lf 9150404810258172526636) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405495) (lf 738665108900970504) (lf 106115691405495) (lf 106115691405495)) (node (lf 1666396739890462770) (lf 7969885253729721565240) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116987273641295883)) (node (node (lf 55528894341157) (lf 100064014434358) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 7969687071156861091852) (lf 48933166964805) (lf 48933166964805)) (lf 3244301) (lf 98967589650476))) (node (node (node (lf 7231862348606289805445) (lf 14362329174) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226795) (lf 1117018060370149476) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882121) (lf 7969741119849947774998) (lf 66526426882121) (lf 66526426882121)) (lf 3490125)) (node (node (lf 14161240211) (lf 963869282075574312) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 1103503967650562116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195719848542244) (lf 7305793448880598712356) (lf 195719848542244) (lf 195719848542244)) (lf 12080734260)) (node (node (lf 4228128799) (lf 9150566939844758159404) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 828737101985349640) (lf 35738356162593) (lf 35738356162593)) (node (lf 2023543) (lf 909835983762571334) (lf 2023543) (lf 2023543)) (lf 105561572507659)) (node (node (lf 30239724199971) (lf 102263037689914) (lf 30239724199971) (lf 30239724199971)) (node (lf 182524098199620) (lf 7969741114352389636108) (lf 182524098199620) (lf 182524098199620)) (lf 3162395) (lf 12080218164))) (node (node (node (lf 9195012228) (lf 954848888546983964) (lf 9195012228) (lf 9195012228)) (node (lf 12148170899) (lf 1103463281961631756) (lf 12148170899) (lf 12148170899)) (node (lf 121510733373595) (lf 6272631660065350516762) (lf 121510733373595) (lf 121510733373595)) (lf 3211615)) (node (node (lf 954862087519248516) (lf 1035933474257109032) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184567) (lf 630578717843881992) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577781927) (lf 7969822193439333613606) (lf 16577781927) (lf 16577781927)) (lf 15301959780)) (node (node (lf 14966579351) (lf 8412580087702768582708) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 882780301137838088) (lf 13624729795) (lf 13624729795)) (lf 16577650871) (lf 128651317035019)) (node (node (lf 31339370061863) (lf 981890280339488832) (lf 31339370061863) (lf 31339370061863)) (node (lf 14295916739) (lf 6051225691885624573972) (lf 14295916739) (lf 14295916739)) (lf 3408169) (lf 125356540198966))))) (node (node (node (node (node (lf 155653) (lf 12482838586) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 1053947874377547840) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698569923) (lf 7231817312605183361044) (lf 14698569923) (lf 14698569923)) (lf 3326251)) (node (node (lf 221195) (lf 6715389547731715719196) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 1103489670777962516) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253801626) (lf 7231871359099246788634) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391845)) (node (node (lf 10256777044239291965446) (lf 117653516124200) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136352328261814) (lf 5682263782215928414216) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892581) (lf 7305793449980110340134) (lf 1892581) (lf 1892581)) (lf 16644137080)) (node (node (lf 1297054836638056464) (lf 963869282075738164) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1613893) (lf 8191327221019652587528) (lf 1613893) (lf 1613893)) (lf 16712130745) (lf 100066027552796))) (node (node (node (lf 1335431) (lf 12885934144) (lf 1335431) (lf 1335431)) (node (lf 8633913990596238000266) (lf 136347898544200) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9002984002601856041108) (lf 7969732111551181389844) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3473719)) (node (node (lf 253969) (lf 864776898818342940) (lf 253969) (lf 253969)) (node (lf 1098979476296204436) (lf 1103483074781839396) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967087321) (lf 7969822190140798730272) (lf 14967087321) (lf 14967087321)) (lf 3285391)) (node (node (lf 120409073885339) (lf 119855223881768) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 5903651732698609958920) (lf 1564735) (lf 1564735)) (node (lf 61030076833839) (lf 999906875724562480) (lf 61030076833839) (lf 61030076833839)) (lf 9328754728)) (node (node (lf 15235063971) (lf 837769591081353270) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 666609718046916620) (lf 56630151028807) (lf 56630151028807)) (lf 3252619) (lf 12482723880))) (node (node (node (lf 4630683653) (lf 119860995244116) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 9150639019429028773972) (lf 3288719403) (lf 3288719403)) (node (lf 118211661586583) (lf 7969885233938512265236) (lf 118211661586583) (lf 118211661586583)) (lf 3260743)) (node (node (lf 1543675923) (lf 1116978477951549468) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 134705073340464) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772459235) (lf 7231889378995314442276) (lf 15772459235) (lf 15772459235)) (lf 3383707)) (node (node (lf 88521223397525) (lf 864785694911365164) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309487) (lf 7969732104954111623176) (lf 105015911309487) (lf 105015911309487)) (node (lf 2023651) (lf 972878681964478520) (lf 2023651) (lf 2023651)) (lf 1026920779927552054)) (node (node (lf 99517413499013) (lf 963870384271835190) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477229061188665352) (lf 7010483400919983849484) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 3293455) (lf 116559775957036))) (node (node (node (lf 581639) (lf 136354743648356) (lf 581639) (lf 581639)) (node (lf 91880723694654925561987088) (lf 1103466580228128776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136903762043093) (lf 8191237156723686408214) (lf 136903762043093) (lf 136903762043093)) (lf 3473749)) (node (node (lf 10182981046450943836164) (lf 864791188308672552) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772813353) (lf 1103500669518282826) (lf 31339772813353) (lf 31339772813353)) (node (lf 15369789605) (lf 8191246171619522560036) (lf 15369789605) (lf 15369789605)) (lf 12886007872)) (node (node (lf 4228112407) (lf 1053936879261270060) (lf 4228112407) (lf 4228112407)) (node (lf 12953567392) (lf 7231952413996934955016) (lf 12953567392) (lf 12953567392)) (lf 8523800679) (lf 9329164364)) (node (node (lf 127005338427555) (lf 1116994970625966138) (lf 127005338427555) (lf 127005338427555)) (node (lf 6375989323) (lf 972854491231944716) (lf 6375989323) (lf 6375989323)) (lf 3522845) (lf 126455917625396)))) (node (node (node (node (lf 286731) (lf 126456320278586) (lf 286731) (lf 286731)) (node (lf 32438747504683) (lf 1117009263874179144) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 6125039689778361270292) (lf 48933972254741) (lf 48933972254741)) (lf 3178801)) (node (node (lf 1269899) (lf 810733699934355484) (lf 1269899) (lf 1269899)) (node (lf 1387139475112869924) (lf 1103483073842315286) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832853149) (lf 7010528444612839030810) (lf 14832853149) (lf 14832853149)) (lf 3539301)) (node (node (lf 819742003734659206) (lf 8456306728) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814629402) (lf 666607514862911496) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16644882660) (lf 8191246172719034187814) (lf 16644882660) (lf 16644882660)) (lf 85771235426332)) (node (node (lf 12953329823) (lf 98964502839348) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 5903624713299868942348) (lf 55531042054213) (lf 55531042054213)) (lf 1999068) (lf 10469605404))) (node (node (node (lf 1597579) (lf 14630469704) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 1117012562409111628) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 7305658332095684329492) (lf 52232775720983) (lf 52232775720983)) (lf 3473723)) (node (node (lf 1433739) (lf 85770363273244) (lf 1433739) (lf 1433739)) (node (lf 31339772698647) (lf 1103483074916057126) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967054497) (lf 7969876233336327274528) (lf 14967054497) (lf 14967054497)) (lf 3359091)) (node (node (lf 6862900449933387776138) (lf 136347898544168) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956063) (lf 7231817306008113594376) (lf 69823350956063) (lf 69823350956063)) (node (lf 110621361574202983892762670) (lf 7305766438277950718008) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 125353654517800)) (node (node (lf 12013887651) (lf 864791189114060854) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 6125012663782550487052) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3211529) (lf 14227767336))) (node (node (node (lf 13221568645) (lf 136353669906516) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 9150639020528540401750) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 6051225692985136201750) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490121)) (node (node (lf 10403094675) (lf 94562832187432) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 1103500668310323256) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504007363) (lf 828752495148138532) (lf 15504007363) (lf 15504007363)) (lf 10470088732)) (node (node (lf 990879889489084564) (lf 1026915279751938092) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 864796144299327646) (lf 7010510420318724866056) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859763) (lf 7453376426261984362564) (lf 1859763) (lf 1859763)) (lf 102263910547514)) (node (node (lf 1026919682631049378) (lf 1053942376819408950) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99740291179273090748661770) (lf 6125057699778824273932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3227925) (lf 126455380754476))) (node (node (node (lf 1630343) (lf 136355146301546) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 1103483072902791176) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 6125039693076896153626) (lf 1794139) (lf 1794139)) (lf 3178841)) (node (node (lf 117110136348821) (lf 100064014286888) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279136297) (lf 134704670818392) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 828753594659766310) (lf 1892455) (lf 1892455)) (lf 14227767307)) (node (node (lf 10805829783) (lf 9150404814656219037748) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 828737105609293832) (lf 4765294659) (lf 4765294659)) (lf 7986798647) (lf 1026940571136852058)) (node (node (lf 1035923583015338118) (lf 981890277923455040) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 7453367388276404027404) (lf 7449862223) (lf 7449862223)) (lf 3277089) (lf 102266795671606)))) (node (node (node (node (lf 548899) (lf 12885524544) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 1053959967663112264) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531272257522401300) (lf 7231844334202947633172) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3375413)) (node (node (lf 42334217805837) (lf 819740898920677404) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 1103503964563554326) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826911) (lf 6272631663363885400096) (lf 1826911) (lf 1826911)) (lf 3457383)) (node (node (lf 7896026205551422750854) (lf 8456339496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911276699) (lf 7969660047360073564168) (lf 105015911276699) (lf 105015911276699)) (node (lf 1630363545429098570) (lf 7969849217236121141290) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1026906486276390940)) (node (node (lf 2617548835) (lf 9150566944242804670516) (lf 2617548835) (lf 2617548835)) (node (lf 125358554259650) (lf 666609713886167052) (lf 125358554259650) (lf 125358554259650)) (lf 1040505) (lf 125354795368476))) (node (node (node (lf 7158066364012550996100) (lf 16643981384) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351104630041640972) (lf 1117021358502264908) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 103367511432038939215151174) (lf 882786895388868628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244351)) (node (node (lf 95668115947654) (lf 954848891365916700) (lf 95668115947654) (lf 95668115947654)) (node (lf 93696104730989123407855654) (lf 1103503965637296166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810593) (lf 6272640672762163413028) (lf 1810593) (lf 1810593)) (lf 3375481)) (node (node (lf 8043618172539877081226) (lf 9150395803058917769260) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251527134608856891422) (lf 7969714090555602108424) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 811091) (lf 7969876246530466807864) (lf 811091) (lf 811091)) (lf 136347495235595)) (node (node (lf 29140078370853) (lf 9150449851752004452406) (lf 29140078370853) (lf 29140078370853)) (node (lf 126457193447558) (lf 7010456379322219577356) (lf 126457193447558) (lf 126457193447558)) (lf 3326217) (lf 15435874344))) (node (node (node (lf 11074183301) (lf 126458199326806) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1117012562812010586) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 6272631657866327261206) (lf 1777753) (lf 1777753)) (lf 3375437)) (node (node (lf 12013723795) (lf 864790088797028392) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1103490773510832196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8634112179769926238370) (lf 972867685371478052) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 327691)) (node (node (lf 1302559) (lf 94566456328236) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 765686706665242632) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 972885279034245188) (lf 2007269) (lf 2007269)) (lf 981890277923356683)) (node (node (lf 1026919682631049348) (lf 9150449853951027707962) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128657491845258) (lf 7969732107153134878732) (lf 128657491845258) (lf 128657491845258)) (lf 3277079) (lf 102266661453876))) (node (node (node (lf 9740205138888510980100) (lf 810733698323644444) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 1103500665089097736) (lf 12282405043) (lf 12282405043)) (node (lf 1558295504352788506) (lf 7231844337501482516506) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440987)) (node (node (lf 954862087519248530) (lf 954868679756480552) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524816023593) (lf 5903588682303826657288) (lf 66524816023593) (lf 66524816023593)) (node (lf 15504007367) (lf 7231952430489609371686) (lf 15504007367) (lf 15504007367)) (lf 14630469643)) (node (node (lf 12819095707) (lf 864790089602433076) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 7305793433487435923464) (lf 13624713411) (lf 13624713411)) (lf 16712130743) (lf 1117018059967332363)) (node (node (lf 26940786663461) (lf 954868682575216704) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107619411) (lf 7969885229540465754124) (lf 6107619411) (lf 6107619411)) (lf 3260711) (lf 116560447045686)))) (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 119855223881800) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311307415701) (lf 6272631656766815633428) (lf 119311307415701) (lf 119311307415701)) (lf 3506485)) (node (node (lf 774704907278172292) (lf 837755301054070812) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098979476296319140) (lf 1103489671583268896) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967070935) (lf 7305676353091263610912) (lf 14967070935) (lf 14967070935)) (lf 3457387)) (node (node (lf 85232590831888008332066826) (lf 981902372551442472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454618) (lf 6789077433839769534472) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772434602) (lf 882809985133166640) (lf 15772434602) (lf 15772434602)) (lf 100064886702120)) (node (node (lf 6644097059) (lf 1035926878798266420) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276495052932) (lf 7305577262904345001996) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 3162371) (lf 10470015004))) (node (node (node (lf 2483101701) (lf 15435874380) (lf 2483101701) (lf 2483101701)) (node (lf 11611226252) (lf 9150566961834990714964) (lf 11611226252) (lf 11611226252)) (node (lf 122610110881943) (lf 7969849205141493235732) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 2214731785) (lf 9150611967044938924060) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 134702522892336) (lf 101717107957911) (lf 101717107957911)) (node (lf 6913040483) (lf 7305658340891777351716) (lf 6913040483) (lf 6913040483)) (lf 3539321)) (node (node (lf 15944730714125) (lf 819749698637578284) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 6789140484234552836104) (lf 106115691405487) (lf 106115691405487)) (node (lf 2023669) (lf 8191246182614638837816) (lf 2023669) (lf 2023669)) (lf 94566456066059)) (node (node (lf 88255274414891845003001860) (lf 1116992771199696950) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 6051252709085342334988) (lf 40136939708425) (lf 40136939708425)) (lf 3162383) (lf 100067101294636))) (node (node (node (lf 1105927) (lf 125358956118106) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 1117021358905032810) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 7453250300183650320406) (lf 66526426865737) (lf 66526426865737)) (lf 3539277)) (node (node (lf 7748434236364146507923) (lf 1026919677798285352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 134703328641092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603336999258325028) (lf 7969876235535350530084) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 12214919222)) (node (node (lf 6375612447) (lf 981879285223211052) (lf 6375612447) (lf 6375612447)) (node (lf 35737953509409) (lf 855758700152225800) (lf 35737953509409) (lf 35737953509409)) (node (lf 8523817079) (lf 8191327255104513048646) (lf 8523817079) (lf 8523817079)) (lf 126452897726536)) (node (node (lf 88858040197222780681601030) (lf 954865381221695546) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 182524098199564) (lf 765688905688498188) (lf 182524098199564) (lf 182524098199564)) (lf 3195163) (lf 116560312827956))) (node (node (node (lf 9195012228) (lf 1026906483658653724) (lf 9195012228) (lf 9195012228)) (node (lf 12550856883) (lf 1103490769752735756) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066907) (lf 738675004505620506) (lf 122610245066907) (lf 122610245066907)) (lf 3277151)) (node (node (lf 1237015) (lf 1116998268757737512) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 7231754255613330292744) (lf 136902151184565) (lf 136902151184565)) (node (lf 15503777959) (lf 8191183122324250886182) (lf 15503777959) (lf 15503777959)) (lf 15436144742)) (node (node (lf 14966841503) (lf 8486367063997741006900) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 7453376393276635529224) (lf 14161600707) (lf 14161600707)) (lf 1117028512710705334) (lf 136347898544139)) (node (node (lf 26940786663433) (lf 9150611986836148224064) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 6125012668180596998164) (lf 14295916691) (lf 14295916691)) (lf 3162411) (lf 126456051843126))))) (node (node (node (node (node (lf 286725) (lf 116560715481146) (lf 286725) (lf 286725)) (node (lf 31339370061833) (lf 1116998269160849472) (lf 31339370061833) (lf 31339370061833)) (node (lf 14698569875) (lf 7305604288900155785236) (lf 14698569875) (lf 14698569875)) (lf 3457325)) (node (node (lf 352267) (lf 8412490002516081475612) (lf 352267) (lf 352267)) (node (lf 6863008549520194945170) (lf 1103490770289606676) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 990912328639266970) (lf 7969741122048971030554) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424613)) (node (node (lf 84023517546408279781031942) (lf 125351037042728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261812) (lf 5903624711100845686792) (lf 136352328261812) (lf 136352328261812)) (node (lf 16711999717) (lf 7969876236634862157862) (lf 16711999717) (lf 16711999717)) (lf 1106046)) (node (node (lf 1297071879269629968) (lf 98964502806580) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 46734143692867) (lf 972852293685411848) (lf 46734143692867) (lf 46734143692867)) (lf 16711884985) (lf 102265050841116))) (node (node (node (lf 1597575) (lf 622664) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 1053958868151468108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9003002018649834291348) (lf 747678905225494548) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3522871)) (node (node (lf 647199) (lf 981870486714122268) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 1103489671851704356) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 7305766425083811184672) (lf 1827037) (lf 1827037)) (lf 3309935)) (node (node (lf 102815008776339) (lf 1117018059967332392) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356244535) (lf 6125012661583527231496) (lf 35738356244535) (lf 35738356244535)) (node (lf 13503516619794991923246) (lf 909835981346619440) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 117656804573224)) (node (node (lf 11476983971) (lf 7822257256844736544822) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 5682272791614206427148) (lf 56630687899719) (lf 56630687899719)) (lf 3318163) (lf 12885426216))) (node (node (node (lf 9463472261) (lf 125358553464916) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 1053958869493825620) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 8191246162823429537812) (lf 122609976533143) (lf 122609976533143)) (lf 3293511)) (node (node (lf 1812111379) (lf 810742494416699432) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 16442572848) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789635) (lf 7453250307880231714852) (lf 15369789635) (lf 15369789635)) (lf 3178881)) (node (node (lf 121506840682637) (lf 94563100852268) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911309471) (lf 6272640657369000624136) (lf 105015911309471) (lf 105015911309471)) (node (lf 2023635) (lf 7305793463174249873470) (lf 2023635) (lf 2023635)) (lf 1116992771199516683)) (node (node (lf 125906229502117) (lf 9150566945342316298294) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 7231844329804901122060) (lf 1663051) (lf 1663051)) (lf 3326223) (lf 117659287601196))) (node (node (node (lf 1122439) (lf 15301853284) (lf 1122439) (lf 1122439)) (node (lf 11215841098488869093392) (lf 1103469878763061256) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885015) (lf 7969885235038023893014) (lf 16711885015) (lf 16711885015)) (lf 3490133)) (node (node (lf 99516339626131) (lf 100060658843688) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136309) (lf 1103503968053215306) (lf 66524279136309) (lf 66524279136309)) (node (lf 125909316706469) (lf 765703199339659302) (lf 125909316706469) (lf 125909316706469)) (lf 1105992)) (node (node (lf 6375596055) (lf 1116987274044571692) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272032) (lf 7305739390291907379208) (lf 106115624272032) (lf 106115624272032)) (lf 8523800663) (lf 963886877550231636)) (node (node (lf 127005875298467) (lf 963875879145504832) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 7010591487311040937996) (lf 7449731147) (lf 7449731147)) (lf 3178785) (lf 128654940913716)))) (node (node (node (node (lf 548875) (lf 136351925076026) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 116556688949320) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522516036) (lf 6272613642368306118676) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211569)) (node (node (lf 1400971) (lf 8412526031313100505116) (lf 1400971) (lf 1400971)) (node (lf 1387139475112869908) (lf 1103489670912180246) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1810645) (lf 7010591495007622332442) (lf 1810645) (lf 1810645)) (lf 3359079)) (node (node (lf 963857191810515078) (lf 116553870311464) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414164371814563866) (lf 7010429355525432049672) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1925227) (lf 972870983906361386) (lf 1925227) (lf 1925227)) (lf 819740903416971292)) (node (node (lf 12953329821) (lf 9150539922645040398388) (lf 12953329821) (lf 12953329821)) (node (lf 55531042086981) (lf 6051198665889813790732) (lf 55531042086981) (lf 55531042086981)) (lf 8523735135) (lf 116558702215196))) (node (node (node (lf 1335443) (lf 15301640264) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 1117018059967332428) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 7969741118750436147220) (lf 48934106488855) (lf 48934106488855)) (lf 3506491)) (node (node (lf 1302663) (lf 1116978477548535836) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 1103489671985922086) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826977) (lf 8191237162221244547104) (lf 1826977) (lf 1826977)) (lf 3506547)) (node (node (lf 8043492070650799079562) (lf 7084360466799689891884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148511) (lf 7305604282303086018568) (lf 34638576148511) (lf 34638576148511)) (node (lf 974947) (lf 7969849224932702535736) (lf 974947) (lf 974947)) (lf 128651921014824)) (node (node (lf 15235113123) (lf 7822284278442500816950) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 6272586616372495335436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3227913) (lf 14362001448))) (node (node (node (lf 10000375941) (lf 14228111444) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 9150612001129799385178) (lf 4228243499) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 6125012669280108625942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162443)) (node (node (lf 12013707411) (lf 1053936877918584872) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 1103503966845255736) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007331) (lf 855774093315014692) (lf 15504007331) (lf 15504007331)) (lf 10469212171)) (node (node (lf 990879889489084556) (lf 1053936877918814252) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 864796144299262110) (lf 7231871349203642138632) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1728691) (lf 7969885260326791331908) (lf 1728691) (lf 1728691)) (lf 105558217064459)) (node (node (lf 1026915284114751620) (lf 1116992771602710582) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 6272631652368769122316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3162391) (lf 136350985551916))) (node (node (node (lf 1122313) (lf 15704506474) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1103489669972656136) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 6272613645666841002010) (lf 52232909840411) (lf 52232909840411)) (lf 3277145)) (node (node (lf 117110136283269) (lf 864793387331960872) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542185) (lf 134705073471582) (lf 35737953542185) (lf 35737953542185)) (node (lf 61029808136231) (lf 891803990382477350) (lf 61029808136231) (lf 61029808136231)) (lf 14228217940)) (node (node (lf 12819112095) (lf 819754096684089396) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 7231979435594699227144) (lf 5033730115) (lf 5033730115)) (lf 7986667575) (lf 1053962168901124186)) (node (node (lf 1035927981061849222) (lf 1116998268757835840) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 7969876222341210996748) (lf 1728595) (lf 1728595)) (lf 3195173) (lf 105565330604086)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116561118134336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 1117010363385823304) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510599237843) (lf 7305631310497920057364) (lf 121510599237843) (lf 121510599237843)) (lf 3391797)) (node (node (lf 80999653353768227677749252) (lf 819740899189112860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740181) (lf 1103500666297057306) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364451415) (lf 7305649331493499338784) (lf 69825364451415) (lf 69825364451415)) (lf 3539303)) (node (node (lf 1269787) (lf 1026937269984591912) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 8191020976244990836744) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630363545429098538) (lf 855785088431358000) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1053928084040663068)) (node (node (lf 2885984291) (lf 981883683269722164) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 6789068428839538032652) (lf 116561454579844) (lf 116561454579844)) (lf 1040449) (lf 126454307012636))) (node (node (node (lf 1089541) (lf 1032264) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 128651317035084) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748167) (lf 972858889278455828) (lf 119311441748167) (lf 119311441748167)) (lf 3277119)) (node (node (lf 1140957193) (lf 963856090620674076) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407757334) (lf 134701315375142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777825) (lf 747687701318516772) (lf 1777825) (lf 1777825)) (lf 3408249)) (node (node (lf 1286173) (lf 810742499382820908) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608856825886) (lf 6125057697579801018376) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 811059) (lf 8191237175415384080440) (lf 811059) (lf 811059)) (lf 9060728872)) (node (node (lf 55528357437477) (lf 963870381587365942) (lf 55528357437477) (lf 55528357437477)) (node (lf 126458200121478) (lf 7231817308207136849932) (lf 126458200121478) (lf 126458200121478)) (lf 3178765) (lf 16643981352))) (node (node (node (lf 13221666949) (lf 128657222615126) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 9150639028225121796196) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603593) (lf 6789149499130388987926) (lf 48934106603593) (lf 48934106603593)) (lf 3440973)) (node (node (lf 14161207443) (lf 98961147199528) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1103492972534120516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 7010591500505180471332) (lf 1876069) (lf 1876069)) (lf 1138728)) (node (node (lf 2214846491) (lf 9150539918246993887276) (lf 2214846491) (lf 2214846491)) (node (lf 35738356228145) (lf 7305676339897124077576) (lf 35738356228145) (lf 35738356228145)) (node (lf 2007253) (lf 7969903275824812474438) (lf 2007253) (lf 2007253)) (lf 1026926274868150283)) (node (node (lf 1368103) (lf 963872580610621498) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 6272640659568023879692) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3293463) (lf 105565196386356))) (node (node (node (lf 79791760605864921497911300) (lf 819740897712603164) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550840499) (lf 1103503963624030216) (lf 12550840499) (lf 12550840499)) (node (lf 12765570287405265141786) (lf 7305631313796454940698) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3473755)) (node (node (lf 954862087049461892) (lf 963875879145439272) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 6051162634893771505672) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007335) (lf 7305739406784581795878) (lf 15504007335) (lf 15504007335)) (lf 14630871130)) (node (node (lf 14966579355) (lf 7822284277342989189172) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 7969876220142187741192) (lf 14161584323) (lf 14161584323)) (lf 16577781975) (lf 125352782102539)) (node (node (lf 31338833174565) (lf 963875881829974080) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430150867) (lf 5682272796012252938260) (lf 14430150867) (lf 14430150867)) (lf 3309863) (lf 117659958689846)))) (node (node (node (node (lf 1335429) (lf 126456722931776) (lf 1335429) (lf 1335429)) (node (lf 129205167022243) (lf 1117018059967332424) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510330671253) (lf 738671705970737172) (lf 121510330671253) (lf 121510330671253)) (lf 3522869)) (node (node (lf 85771370446980) (lf 864776895462899740) (lf 85771370446980) (lf 85771370446980)) (node (lf 1098979476296319124) (lf 1103490771094913056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967070879) (lf 891800691847594016) (lf 14967070879) (lf 14967070879)) (lf 3506539)) (node (node (lf 85232590957989897410068490) (lf 1035945568885194792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 7231799291609604079624) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772237994) (lf 972881979022753840) (lf 15772237994) (lf 15772237994)) (lf 102263909990440)) (node (node (lf 11208532131) (lf 9150639001836842729524) (lf 11208532131) (lf 11208532131)) (node (lf 125358554259588) (lf 7453151215494289850380) (lf 125358554259588) (lf 125358554259588)) (lf 3187075) (lf 11543085096))) (node (node (node (lf 4630585349) (lf 16643981388) (lf 4630585349) (lf 4630585349)) (node (lf 95119165653132) (lf 9150611997831264501844) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804250415303) (lf 7305793440084505690132) (lf 135804250415303) (lf 135804250415303)) (lf 3162439)) (node (node (lf 3288473609) (lf 1026906485403975708) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 134703328297008) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181475939) (lf 7969741127546529169444) (lf 7181475939) (lf 7181475939)) (lf 3187075)) (node (node (lf 18143888187405) (lf 8043645201829859950636) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405471) (lf 7010501413119470108680) (lf 106115691405471) (lf 106115691405471)) (node (lf 2007267) (lf 891813888671662136) (lf 2007267) (lf 2007267)) (lf 94567329153068)) (node (node (lf 99517413499043) (lf 100064014467126) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964745) (lf 6125039685380314759180) (lf 48933166964745) (lf 48933166964745)) (lf 3211535) (lf 105564659515436))) (node (node (node (lf 73735) (lf 136354072559706) (lf 73735) (lf 73735)) (node (lf 104465350082726) (lf 1103458883646619656) (lf 104465350082726) (lf 104465350082726)) (node (lf 1549287205854937160) (lf 972859988790083606) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3375445)) (node (node (lf 1220629) (lf 1116991671687872552) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1103500669249847366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603336999258325028) (lf 8191237164420267802660) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 12214951990)) (node (node (lf 2080595991) (lf 9150611975841031946284) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 891787497708060680) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121147495) (lf 972886378545872966) (lf 8121147495) (lf 8121147495)) (lf 9060728904)) (node (node (lf 88859811084653856798556166) (lf 102263037722682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495237412451287052) (lf 7231889365801174908940) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3244315) (lf 117659824472116))) (node (node (node (lf 1122438) (lf 1116978477548240924) (lf 1122438) (lf 1122438)) (node (lf 12282388643) (lf 1103473178103300116) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 7231862351899992031258) (lf 122610245001371) (lf 122610245001371)) (lf 3318163)) (node (node (lf 10256632915856606773254) (lf 105561572507688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565532897460) (lf 7305541231908302716936) (lf 105565532897460) (lf 105565532897460)) (node (lf 127008828350631) (lf 828753598283710502) (lf 127008828350631) (lf 127008828350631)) (lf 15436177510)) (node (node (lf 8191210140627843104918) (lf 8633941016587685855284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235342531) (lf 7969885227341442498568) (lf 15235342531) (lf 15235342531)) (lf 2039929) (lf 10469310492)) (node (node (lf 31338833174537) (lf 1026926276613275712) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698602707) (lf 6272586620770541846548) (lf 14698602707) (lf 14698602707)) (lf 3195179) (lf 136351656640566))))) (node (node (node (node (node (lf 548869) (lf 117660227125306) (lf 548869) (lf 548869)) (node (lf 10920724715757726105608) (lf 136347495530568) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1744981) (lf 7969687075554907602964) (lf 1744981) (lf 1744981)) (lf 3506477)) (node (node (lf 614411) (lf 9150359765465805717532) (lf 614411) (lf 614411)) (node (lf 1482805) (lf 1103500665894404116) (lf 1482805) (lf 1482805)) (node (lf 1810651) (lf 8191102050933888303130) (lf 1810651) (lf 1810651)) (lf 3457381)) (node (node (lf 118209782145171) (lf 128649974579240) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 6051198663690790535176) (lf 1531963) (lf 1531963)) (node (lf 2040039) (lf 8191237165519779430438) (lf 2040039) (lf 2040039)) (lf 1032203)) (node (node (lf 1297071879269613584) (lf 954862082686812212) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 46734412161093) (lf 5534689831825006821388) (lf 46734412161093) (lf 46734412161093)) (lf 1121531563521802424) (lf 105563585773596))) (node (node (node (lf 1204363) (lf 14227767368) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 1117009263874179148) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 6789149498030877360148) (lf 1761367) (lf 1761367)) (lf 3359035)) (node (node (lf 81605370723245044590002182) (lf 1035913683047874588) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638441930791) (lf 1103490771363348516) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967087265) (lf 7969849211738563002400) (lf 14967087265) (lf 14967087265)) (lf 3342703)) (node (node (lf 120409073901723) (lf 1117021358502264872) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956091) (lf 6272586614173472079880) (lf 69823350956091) (lf 69823350956091)) (node (lf 13503584176538449985582) (lf 972886377069330480) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 119855827861544)) (node (node (lf 12013854883) (lf 9150422830154240180278) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 7969669056758351577100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3547567) (lf 589864))) (node (node (node (lf 10000343173) (lf 126458065109076) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 1117009264277127252) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571270) (lf 8191327227616722354196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3342663)) (node (node (lf 1812127763) (lf 819749693805658152) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 1103489673193881656) (lf 135802102669463) (lf 135802102669463)) (node (lf 15369789603) (lf 7969759141945038684196) (lf 15369789603) (lf 15369789603)) (lf 1105931)) (node (node (lf 121506572181645) (lf 954857684640268332) (lf 121506572181645) (lf 121506572181645)) (node (lf 7084410014100092207262) (lf 747672308155727880) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2023603) (lf 7969876249829001691198) (lf 2023603) (lf 2023603)) (lf 1116994970222805003)) (node (node (lf 125906229436549) (lf 981884782781349942) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 7305631306099873546252) (lf 58829979623499) (lf 58829979623499)) (lf 3178773) (lf 119858310889516))) (node (node (node (lf 1237127) (lf 136354877866086) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681342992) (lf 1103472077786349576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885013) (lf 8191246163922941165590) (lf 16711885013) (lf 16711885013)) (lf 3539285)) (node (node (lf 117110136283283) (lf 1026920777309929512) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558569) (lf 134703731294282) (lf 35737953558569) (lf 35737953558569)) (node (lf 15369543845) (lf 6789167522324991524902) (lf 15369543845) (lf 15369543845)) (lf 1105996)) (node (node (lf 6375858207) (lf 7084369478396991160372) (lf 6375858207) (lf 6375858207)) (node (lf 12953518240) (lf 7969822176946659196936) (lf 12953518240) (lf 12953518240)) (lf 8523800631) (lf 1117009263874179083)) (node (node (lf 127005875364007) (lf 1116998268757803072) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 7969849200743446724620) (lf 6375989319) (lf 6375989319)) (lf 3211553) (lf 136351522422836)))) (node (node (node (node (lf 286739) (lf 12483280954) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 1026938369496236104) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531272257522515988) (lf 6789122476433113088020) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244337)) (node (node (lf 1663115) (lf 9150395794262824747036) (lf 1663115) (lf 1663115)) (node (lf 1387137825643986964) (lf 1103490770423824406) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1810589) (lf 7969849208440028119066) (lf 1810589) (lf 1810589)) (lf 3408231)) (node (node (lf 963870385950048390) (lf 125351037075496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414162721943142426) (lf 7231790284410349322248) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61030076801099) (lf 7231952432688632627242) (lf 61030076801099) (lf 61030076801099)) (lf 85771235721244)) (node (node (lf 105563922088092) (lf 954862085505450036) (lf 105563922088092) (lf 105563922088092)) (node (lf 125908377182403) (lf 6124985642184786214924) (lf 125908377182403) (lf 125908377182403)) (lf 8523604031) (lf 117658213859356))) (node (node (node (lf 1597587) (lf 15435874376) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 125352782102604) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 765693303735009300) (lf 47834326425623) (lf 47834326425623)) (lf 3522875)) (node (node (lf 1433735) (lf 85770363306012) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 1103490771497566246) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810649) (lf 7453376406470775062560) (lf 1810649) (lf 1810649)) (lf 3539315)) (node (node (lf 8043618172539944263818) (lf 810742496027377708) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823216705591) (lf 6789122469836043321352) (lf 69823216705591) (lf 69823216705591)) (node (lf 974931) (lf 8191210153817619808312) (lf 974931) (lf 974931)) (lf 128652189450280)) (node (node (lf 8338730055520019054755) (lf 8043645207327418089526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 693631311650439180) (lf 127008023044291) (lf 127008023044291)) (lf 3260681) (lf 14630469672))) (node (node (node (lf 11074117765) (lf 119861129461846) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 9150621008329054142554) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061472918) (lf 6272586621870053474326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195211)) (node (node (lf 14161191059) (lf 1116987273641295912) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 134702523334712) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772442819) (lf 882795691481890852) (lf 15772442819) (lf 15772442819)) (lf 10470121500)) (node (node (lf 990878240020267148) (lf 94566456295468) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144030826654) (lf 7305658325498614562824) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108019663920054450) (lf 8191246189211708604484) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 954868679756480523)) (node (node (lf 1026919682161262724) (lf 864793387868880954) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119860392116362) (lf 7010501415318493364236) (lf 119860392116362) (lf 119860392116362)) (lf 3211543) (lf 11543756844))) (node (node (node (lf 40134926016521) (lf 16644030584) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959857203) (lf 1103490769484300296) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 6789122479731647971354) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342681)) (node (node (lf 810733704834072708) (lf 1053944574500093992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023605) (lf 5460866824533992112136) (lf 66524816023605) (lf 66524816023605)) (node (lf 13208400242012121219110) (lf 972868784883105830) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 14362402902)) (node (node (lf 14966595743) (lf 7084387492795500675124) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 7305766411889671651336) (lf 5033746499) (lf 5033746499)) (lf 16712130791) (lf 1117012562409111563)) (node (node (lf 1035927981531652230) (lf 105561572606016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839167571) (lf 882782500161093644) (lf 5839167571) (lf 5839167571)) (lf 3162407) (lf 12214403126)))) (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (node (lf 129204227498147) (lf 117656200593480) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311307530389) (lf 7969714097152671875092) (lf 119311307530389) (lf 119311307530389)) (lf 3424565)) (node (node (lf 81000833945388945089052676) (lf 8486322014807327686684) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 1103473178908606496) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913148743045081579550) (lf 6789149504627947126816) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359083)) (node (node (lf 50031738724379) (lf 1117009263874179112) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 666607519023661064) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630361895557480490) (lf 882806686598234160) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116978477548142603)) (node (node (lf 2886000675) (lf 9150611980239078457396) (lf 2886000675) (lf 2886000675)) (node (lf 125357547602052) (lf 7010429357724455305228) (lf 125357547602052) (lf 125357547602052)) (lf 991297) (lf 128653330300956))) (node (node (node (lf 872488965) (lf 14227767372) (lf 872488965) (lf 872488965)) (node (lf 95119165653132) (lf 136347898544204) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441748119) (lf 7231952420594004721684) (lf 119311441748119) (lf 119311441748119)) (lf 3309887)) (node (node (lf 2214731789) (lf 9150566931048665137180) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091763) (lf 134701583302698) (lf 105015777091763) (lf 105015777091763)) (node (lf 122060556402848) (lf 6789149506826970382372) (lf 122060556402848) (lf 122060556402848)) (lf 3449251)) (node (node (lf 18143888236565) (lf 7084369473998944649260) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251522628260181950494) (lf 6272631650169745866760) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 679987) (lf 882806689416904760) (lf 679987) (lf 679987)) (lf 8456044555)) (node (node (lf 55528894308389) (lf 1116992771199664182) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 7305604284502109274124) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3195149) (lf 1032232))) (node (node (node (lf 13221798021) (lf 136353804124246) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 1053967665586847844) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 7305658333195195957270) (lf 66526426882133) (lf 66526426882133)) (lf 3457357)) (node (node (lf 12013756563) (lf 954862082686615592) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1103500669115629636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 195719848542276) (lf 7969849213937586257956) (lf 195719848542276) (lf 195719848542276)) (lf 12080701492)) (node (node (lf 2214846487) (lf 954857687458938924) (lf 2214846487) (lf 2214846487)) (node (lf 35738356228129) (lf 7969759126551875895304) (lf 35738356228129) (lf 35738356228129)) (node (lf 2007221) (lf 8191264204709729747014) (lf 2007221) (lf 2007221)) (lf 1116998268757737483)) (node (node (lf 56628540153895) (lf 1116994970222919738) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 6789149493632830849036) (lf 42336231399437) (lf 42336231399437)) (lf 3326231) (lf 12080185396))) (node (node (node (lf 9740205152083120300038) (lf 85767007567900) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12148170915) (lf 134699302109192) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350219) (lf 7969714100451206758426) (lf 122610379350219) (lf 122610379350219)) (lf 3490139)) (node (node (lf 7822230220957683957892) (lf 1026926274868150312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136901614297269) (lf 6272523563778688778248) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577781959) (lf 7453313359374526644262) (lf 16577781959) (lf 16577781959)) (lf 15301927012)) (node (node (lf 12819095703) (lf 8043645206227906461748) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 8191237149027105013768) (lf 15235326147) (lf 15235326147)) (lf 16577781943) (lf 1117021358502264843)) (node (node (lf 22542605918217) (lf 9150566950839874437184) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 7969669061156398088212) (lf 14698586323) (lf 14698586323)) (lf 3326247) (lf 119858981978166)))) (node (node (node (node (lf 1597573) (lf 128655746220096) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 1117021358502264904) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9003002018649834406084) (lf 6789140490831622602772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3359031)) (node (node (lf 94567463469188) (lf 8412580074508629049372) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002839869819446395028) (lf 1103500666699710496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038111) (lf 972865486348222496) (lf 14967038111) (lf 14967038111)) (lf 3539307)) (node (node (lf 102814874558611) (lf 117656200593448) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 7305586267904576503816) (lf 102816283967642) (lf 102816283967642)) (node (lf 129207784521898) (lf 891820483057057840) (lf 129207784521898) (lf 129207784521898)) (lf 9060286504)) (node (node (lf 11476967587) (lf 1053941277307781172) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 7969660049559096819724) (lf 1630279) (lf 1630279)) (lf 3195139) (lf 12080021544))) (node (node (node (lf 1409392645) (lf 1032268) (lf 1409392645) (lf 1409392645)) (node (lf 11611177100) (lf 1026937271729553492) (lf 11611177100) (lf 11611177100)) (node (lf 119311441649815) (lf 7969876226739257507860) (lf 119311441649815) (lf 119311441649815)) (lf 3211591)) (node (node (lf 3288604689) (lf 9150638988642703196188) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 134703462531120) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181492323) (lf 765702099828031524) (lf 7181492323) (lf 7181492323)) (lf 3219847)) (node (node (lf 1279039888305635348) (lf 8633941012189639344172) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691372719) (lf 7231862342004387381256) (lf 106115691372719) (lf 106115691372719)) (node (lf 2007251) (lf 7969903268128231079992) (lf 2007251) (lf 2007251)) (lf 1116991671687872523)) (node (node (lf 125905692565667) (lf 9150539923744552026166) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 6272613637970259607564) (lf 48933166948361) (lf 48933166948361)) (lf 3244303) (lf 11543314476))) (node (node (node (lf 188423) (lf 14630764634) (lf 188423) (lf 188423)) (node (lf 35737416605737) (lf 1103463281693196296) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248486510664) (lf 7969822184643240591382) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3391829)) (node (node (lf 46732801187861) (lf 98964502642728) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1103503967784779846) (lf 1515577) (lf 1515577)) (node (lf 195719848296484) (lf 7453376408669798318116) (lf 195719848296484) (lf 195719848296484)) (lf 12483354682)) (node (node (lf 4228112411) (lf 1026915281496997932) (lf 4228112411) (lf 4228112411)) (node (lf 12953567416) (lf 972852292208689160) (lf 12953567416) (lf 12953567416)) (node (lf 8121147479) (lf 8191327257303536304202) (lf 8121147479) (lf 8121147479)) (lf 119856096297036)) (node (node (lf 88859811120685952419553286) (lf 954865384040333370) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 182524098150412) (lf 7969759128750899150860) (lf 182524098150412) (lf 182524098150412)) (lf 3375389) (lf 119858847760436))) (node (node (node (lf 1138699) (lf 85770363011100) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 1103483073708097556) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867210) (lf 6272640667264605274138) (lf 999920078253867210) (lf 999920078253867210)) (lf 3514795)) (node (node (lf 10256777031044682629126) (lf 5100863528) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1116998273120780468) (lf 7969624018563054534664) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135805189808295) (lf 7231979452087373643814) (lf 135805189808295) (lf 135805189808295)) (lf 15704612970)) (node (node (lf 1318945) (lf 9150449850652492824628) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 8191246156226359771144) (lf 14161633475) (lf 14161633475)) (lf 1693419988264353848) (lf 94568469331996)) (node (node (lf 31339370061861) (lf 1035933475868033088) (lf 31339370061861) (lf 31339370061861)) (node (lf 14430134467) (lf 6789095454835348815892) (lf 14430134467) (lf 14430134467)) (lf 3244331) (lf 12214845494))))))
set_option maxRecDepth 524288 in
private def p21424 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25a1e6c08707991a1635b86908cff1adc34240158d6200522e5c6b10b9516ee35e85ba8b371af42cd464d8d7a1a8231dc6bd0c9918be31d862e8c3b18ec30e46098c7618222f1c63b0bc519de33f86768ccb19fc33246598cfe1962325c67f0c95178633f85e08d371aa434d46938d521a4a32bc6a90cad1a1e35486868b431b0c2d046978d861a5a346c6c30d1918e631c86a68cdf18e4337467d8cfa1a9233dc6a30cf519b6351866c8bd71a8c2f5459f8d7e167a2f6c6bf0bd9166636285988a731abc29c46ab8d5a14e22d0c6ab0a7100562d080148b3f167c00a459b8b360052705c0bb00ba382a721c30902be09341984e4180ba055405e81fb007204dc7054dcb818e017c6e5411982aa04626d2c5711b4936460468d909b2702346c9409f8112027a14fc557053d0a862ab82a083d301a40f443d1811e0f420f8c06903e107b603481ec83d701a40f541ef80d207ba112c08d0449087e046821e844302341104223811a088a210c5550841042e033810a8223019c088411380ce044a04ec0890139026e044809a81430224050410f80ce043a086c067021913a62a984e8884b155421244238aaa108a20fc555083d0a762ab829c8547155c151429b8aae0a6a2c3c5510b0d35960458d64825b022c096412b811604aa098c08b02610ed603583b49af7155c6bd4e3f86f235da6b1c0691ac5382e70580709c7b05ac6e0c0671b81046604180c5026e046271dc4cf006516b62d686b10c1e09a271cc6190c0b1aa43024dc9817a372271bc1450b153736033816b02150ede03583b68c6f19f431b45f582ba0aac2fa46518c7219422ecc6bd0bb103f606180fc8bdf01a40b582c3021517060ce81cc814f170405345d1808a35aa04cc5ef013116fe02e80a700ba16fc35885d11b9938d631e85a89c67109c2504e2980d238a2712c36f1c49376e6ed80a69c6318fc327c6bf0c9d0f4e04783d29bbb029c6ee80fe87ab023c1ea4e2f855e17d22e1c0a70b8619f435285289c5738ac0534e2d804a02ca715c5bf1bea01d2714c4fb076917162e280a69c4f017407f4e258a220f322ddc5bb014d388e113826483a7074c0ee4e199c32029a470c32711c135d60298d749c4301740fb803b00e1387e6fa860e9c3b02ec0fd82450be9386e1ac82689b7f164429445f580ba379c33e85f503b6003c0028dbe9bcf01742d885d51bcd376e6ed81de9c33170431ac6a30c69370e0538dc30309180633e86009c2f0d8c1824e15833e08ea709c0c91b65191e31c86469c23164c45545ef8bde029a707c04f046a38360cf81c88b7b16f40534e0b9bee06026e7c19d1b9d38266fa85b8841f0214107486d8b2621b203cc06500f1381e2c9899e90931f9442480df0f2d381605680788d83170c053465f8d82197a701c26f05190c2e137830a9c0306341b14dff84de0a2a6fec17306a1296e2cb8a5a8b93172435f85aa9bf722242c988869b67019c0bb8db29bf30a640e44df184de37c22fdc6bd0bf501f6032807c8be31ac42f84df78bd237d635885ac9b9301840fd8dc89be7017c0538ddd020937c614586270615280e5008593140516de35f85b69b5f36bc1324db78a7236dc34045fd8d7e17f26edcddb0be137b60c683669bab01846f645ef8b761af42da45a5817208bc132459d8bde17d42ce85a50b5219146ea4def8b7e029a6eacdd500e9190635886409bdb065c0ee4deb86de10c41d64de980be37622d1c05f017a081405385bb0b7e16742d185a90ba2379e038800301f901260248d6a80f3011c03c4de580be03f26f1c08f016537866ee80a69bb337640534ddf8d6217426eec5d11bb71ac42df4dd98b82360407e4dd7814e170c13386118b4a18426eac0070751173635e85cc9ba7017c01d80bb1ba301c46d6c0a71b5a16a26e7c25b00d20af40f44dcd83d20a9407e4dcb82ba03f26e4c03900e1371e35e85ee8bb71afc2ed463d8d7a18f26e2c5e50305370e6d685e4825f022c0974dc18192042a2e9c5d30d4617ca6dfc0fd00e236f62e686bd0b5136ee2f38db98d7e17226dbc6c30d5536d62d285f49b670afc08541d38bea029c2d285c28397072c00e81d29b63098c6d7c0a70c1636b635e85ba9b57233c6d4c59311a1369e034825b033a07a26ccc06904b606740f54625803e00c40e4434b809635aa099c08b02650d261a580b10691169e2d386248c4f36643134da58aaa118c2c34da3834e06a42a746158d8218526d0c5571b4110ce2b483a508653686139829c9b3f15cc2a882f90b0d36760d080329b37013c0e6461f8d86187a6ccc6c30c2519c61f8840e8cc31adc33045df8ce21b0c2ef4d978cba365636186708cd31b0c33446178d6e185a269c02d005e134a6c9c259043d364612b82209b1f11546c6c3ef0819362e00d802f072936265f6822f1a41361e18d831f1b0b02340cf82590441360e1bc83ce8c6309942f786bd0c150ece35e8630876301ac1d985750761360635185d29aff0ecc6bec4f309ee153a6bdc275053506860d081a30a9d35e603583b29aef01ac1d84d75853203ba227c0c901e10f3e04783ce8893113c2a284489ae712cc2c54d71894a162a253c4a70b1535be0478373079d35b60358371076535ae032807a9ad3071c0e080328d071b043414d67878e11ca6b2c0d902590fee1fc83fb0065358e0d2825703e1) (ReplayFast.packedGroup 6 0x2345ed813b185d1d7e116822917c11c3e38781170ebd2c66044808b045a08a45d74b0d979e08ac666476d811a2ff43b68139027630323b6cbfd011202345c88137177d1c56044808d179a04e46494709811202340458117012631c45d7822917591bf63b687148deb0224045848f031a0532361c08f003202340148e510a3e07342a582a08a0b141417d818d0d851bc66608c53055e32ca282c0ab005207a401382fb050a32340158b0d0e121b3c61886dd18520bec36c86e10daa1bd408b86f10a0a119c59245058daa00646b580290116313458c81d703ee1bf46258505039d2c9600c8d6b05be02a40458b251652321421584a1190d2ca615781f71be12c96044808b164a2bc4157813d16520d745914c3188c615441fa85710d5e1132614c08f011612246244b0d85f61bb4384c7090db91bb636786d901be1bb2384c6e1004e006417d80ef015600a40f48d6b01520d4436a8709065e30a458681fb186133a6013801901e1316e10683c71a22316c1578ce89bcb103c63dc28d0ccf187433346c38112009c00c808b0d860522638c089011a022c5d48c79045631ea624c3f709092fd659381f718fd2e9663882af17ea312409e8ba4991b02a47374c718112022c6358bfb027a2eaa636c68709ad30460da8ee497fb0224046808b175a31b409e8bfc97cb12f426c476d822e1db25e1cbe519192ece044808b17663794608813b17852ece5d98c709e43155c2c54c018ae2161a5d9cc01027a2eca6f2c13702722e5a6dec13b17912f965f281391941245612b81a503d524366de8de49203014404f41ad922a24341c48900835706ac0d6854e9e3f153c0d6831e9e3b021412186c09c6306740f543cd87c20dbc1d68e310799166e03081930b353c6e1f2836f09da0eb278cc0c71bb93c5e0b9831502553c5628682209e27067c10f4f11805e3bdc1fd80f0856b019c15a4f0f87fa3aca786c4bd09b93c2e02b8e529e133bf4059808b063d3c0e78183029e0f198434c4f058b2a1fb2781c16d031e3c062478e1c8cdf117c33785b2856b01ac22442b1856214c415a4eff80a603d26f5c0431bd5149e28885269dfb023412c80b28b930efc20585c900e53bee06180c7171117262e480e29bbb017c6ee420f8456065c1074ef980ae00ca77bc4cb0aee153a77ac243032a08a41084ef382e203440894ef188720ed26f0c1571bc2040a777c173062a09641a34eed862a364a775c46107293ba619c827b06313b9e0eb82e719e10aa667c82a918b13b9625d84d89dc71a343404ee1891a162a76fc48d083d3b761fe848081f3032c09540f381f2006c0794edb84b20d3a76cc3f7083d3b5e1bc8d789d6b19fc34c439d9d6a0f721c9c393003e0e7276ac61d05153b4e2a584e89da319d4767c65707b93b3624483f708413b2e13a831e9d93197c34184d70a661032763c38d07b911d624a84749d8b07141504ec384ea0a82760c3f508453afe1fa84209d7b09cc14f4ebb8c4e380a75cc219063d3ade26185189d6b1a5c3294eb382461202758c083010e11cc1f886730cc2103a757c25906993ab626384c500653aae2f0814181be0502754c60904653a9e10c851a9d4b09bc1874ea3833e0882750c087010a3a7e25e851688e70fc42394dfd84b20c546fe464580c219143208db51bde002c0ee4e9d8036072274dc05101390cde18483369d330a6402981ce9d2f0ea471a8074866305bc0594247848e0d641984e958aae154c0e74e9389921462748c24706b21b0431b83309d1f123c0a84d1f9d1e349c1df8d1e9d1f0eec1de8d209d1b006c04e4e8b808a0272744c17101a204aa23dc47b1ac9395604a8e5503053a1e0b8810a9d0b058c1578de49d07139c1cb4e8187fa121c24d847e9cff032c0b48143025539f61b88e7b888a35da71dc4d11c7539e62aa858a9cef02240a74e7586fa0dec2a74e73828a027224cc67b093139c6139829a9cdf009c0854e6d805a03ba704c0731c12025a735c179021539a600d8d6a9ccf00646b54e6582da063a731c33d016539861b583a69cbf109c0864e5d9baa396e2fb8e598c72149272bc183012e39562db85e69ca70dd41cc4e518986147a727c5cb0b7139362e981de9ac337dc0c14d5f9ac20fac6af4e4b8bb2046a724c4e30a9d36fe6fa85cb1bbe36fc0394e478b0a0c0a722c293039d051e0a3809c9c4f0a9417f4e2580620e5a0d0c1a1039938762a8858a9c3703fc2e685c69bf310c40824dc58b7637126f5c40b01c5376e21d81109ba7139c1cc4dbf81c6115407f46bd812a1af42dc437586ee0dd42a74d7f80e236f46e546c58c3e184a361c0f50922053216dc2db021916b62d680708d7f03246ba42db8af20b52169c2d30a8e0b6a35ecdf500e116fe03485be8d6f0fac6df4099810202620e9c06103a51ac60308dda8d5f01ac6bf459d80c61672356c1571ba51aa61238e1a8d4f021c71246a587c637aa07ec15701f901ee035807a8d47055c71346a182ae3872348c0531bf101d602e807480e30174038407380ba01ca03bc05d00ed076e03081da84230214108411b8106046a08ec08302390ea603183a8812b020404a43cb810e0f2a1d3c063074d0eb603183ac8757018c1d541e180c207820eec06103b9077e03081de820b017c08240ff80be03fa080c05f0201040e02f81028793021c1e440978102)) (q (ReplayFast.packedGroup 6 0x2f40fd82450b7637742d4800300e11da62158724885f10bc359c41b0b1510be0cc8493056a01ac033806516222c04589843107722c3c0328069161201ac5888025002e0e5c58b850309da1da20ddcadd077e2b4a0cccb15033210bc0dd83bb077a338c35984a51aa1338e21781bb0332311a666c19703a533261488c658e16137a623c3bb077a162c5bbcb7715ad092e1258dd4837710bc0cc806b19922c5462384ad196202ec0348d090376353401e8c6500e207ec68f4c6580ce01ac63284ad1962055c05d80691a1202bc05685af0bd606141a98d270d420d64152834f1a9106ee0cc806700d633246328b15085e311c2568cb100d2342469c8023070633341e08ce10c9207dc34186150376349a664c42f077e2c540cc8c47094a31d4252806b15a6162a656c1fb1915311e0358d5b15be0efc6a786b30b1510be58a8199085e12946238c7596ee162a623cc470b15318e2f881dc988f01ac0328a7314de0ee45364c4183e630325bbc025002e15542a98398885f01ac0328b8316fe0ee45bb842f0d67009400b841d072906660cc84a9095e10be0328a750b15106e01080170aae155407a419983320eec03584a9095e2b7c2c54199962a12a40cc419b8b2e1b8a0ccc025002e06640cd84b51959066e20d8394833301ac03480670042005c05d81991a9e34ec6858c670836055c07a80f1053204d46208ce2833302ec229806900ce016c2578c4708c2119c20d86ef0d8e1c046318d351a0e0e941d0855f085e15fc3598199033609146914c47988a2b642c54c45804a005c1ca4c419ac2388258ac06b162a2a146b88c44962b2c541dd83bd188e31d46204c8d8b0a332263ac0ad095230fc63a8ecd094131d60348c75191a1b42620cc471882009400b83970a06314a623c025002e33b46238eeb188133b63788025002e12a41ca8c3e962b34440328b1500ca33b41dc8b0f004a005c378839499db01946764d1180ca2c54032806716021ae4676c4a91625066e0ab80a70d8217ac6da815703c20a941818353030906660cd81990b4133a62bf85a10d651ae621686ee8c97190c3208d811bde002407f45ed8a92150c22642ad8c961ae20ddc193048a00ec05d86a100e20ab42d485ab051a371c2f681bb19260772672c2511c5d33362738e989997332c0fb820119dd332e65e81fb19a531762ba8c5c99931c04662c5930e09330601280170aaa154c1cc8a82997f2e2c0ab8b8698eb009400b8dd2989f31346274bb7827a32fa591cb2318ea04ec5e34b23827a04dc5db4b058aa6162a581c36f07912bce0ae8f1895e32bc45828aef02722c0a578caf115e604ec5914af1827a04dc5784cbf812e393c0714b6b84a62daa65dc2e70da132ce00980051d2d324e25d84d6991b30b40fb8c22989315cc17b8c48991701ac0348065169e322665d820119d9321e38584d6990b1c8c7724c7f84da06dc25d8ee50ad636da62ec06b00ce0fd42264c4b98963172638c6d118e21b6a2e9c5730b0d04160f085d3020931e62458123029531c60eb86fa98b7199c7014c538df61b941d286ee989f01a40328b4919d6080465b4c4d83f607dc6654c4b83f61b42624c06900ce09cc16c4c0f88b21c7a123c159048d303612281d28b3b16740ee4bff86d60ee41d34bfd84a607725fac491083d2f8627d8e3097b711b408e4bd586ba0c62348c3810a9d09860438511032e098472d81dc84c309841088e590c05098613086910a492f3e34d8674979b1a5c30946bb8c3a1aec2bf4bbf8fc21e4c06f8844976701a40f5802901652ebe3dd80930f052eb61fa8ba58af2153a5a2c421084a0fe41cb4b29897a135a297c52f0a623792593c3fd08fe3b5c2284b258712135a58cc6590d112c3626182150a351db62bc84468ed7014404d475f9a6e2dac1dd8d3c8e872d2467983bb19e91cae25e872989b21c8e76a868a8e3706d426f45998b76166238ac46518011c4e1c686ab8d561c46332840c8e1f19943554505981e2ffc09c8b9486a3141438183510dfe164c39e46c38eda2ecc18486c28e1b1364385c6870c311bfe044808d04751bf6136828c86a3141438183510b261d2a378c48d08c23afa348c67d0d81143e604813917190d466468089011a022c37a8b2706a2143c348870b0de21db46748c290e521c8c08b809317591bc6385801906ba35ac38d8117090e1ca2348c08f011a3944055802903d2089c04486f10d22399c37f835d0e36121c37e870f0e1a024c5928af703f62f52386c08f011a1c3462d87108dff1db436746f18de202ac01481e90032023465986ff197d1bc6055802903d202347338b45011a2ca2287c351164e323437a80ab005207a41138019011a022c0e6850f0e561c4c3a186f11ad6121c3b5811717e9143e11380290032073428786d48de302340458c790e2a0d74378450f811a023c28e80ab005207a400c808b036a31e46628cb319921bf428784d90d16182411886ff83f635ac59b46c38112022c5d28bb286a32c9c37a80ab01521b0c1a883628d8708341138089004e0064014835d0dfe0c243af8b0d1aea072436186fd890e1bf237fc227004e00640148b1918e235d40e486c30dfd2c9e2828bae8e3702ac01481e9011a022c6278c7f1912322c59382af0e352ebe7908300968b2d141008ce4965307dc0f98b528e3707ec38d4b258112) (q (ReplayFast.packedGroup 6 0xfcc23a46a9817e1aa2353c3e10d4d1a9603186a48907122c24148ff834e23fa620c1750741303e0b5810c97fb122c7874bb981a23a1a5bfc275063111ee0ba847a828f01340a34b7996d6027a5bbc3d307a200c41bf8eb304452dae00f83d096d313b42ce44838246120a5a2c123165f12042a6831e965b020c0428ea4963f0c541b1473b8102021439d8775163b06e41194b1b833a07a258acea90d3d2abe33f84d8954f06d41038ee50d0617e2547c02d0036073a53dc01b005e0e5a47fc2b903d922160ce81ec9103153416c487b86ba3c0a439c27506351676659859c90e3014c07b4765871a3c323afc78d0f12116c3cc42b5856a36f463b4731891a1082396c5790aee0eda393c38d071623fa35ec0370d791c96023844e81f305d407c4721899a00ca365c3711aed1b263ff87e905ca21ba363c1a51b211af605a86bc8d7332240fd87648c9b02ec03845b78b6e193444081b7110919360d981b5111916de438887b037221ca07ec0c90576042a070c177069d025e10c823880cb13b45fe405b80ce0384034805b012e01941de8c4b18b10196033806514c22c841dc80fd1639167e29f853b08a1016e02d80e1991a0382217c5030731106e1f8840c874700fc5a24193832631021d0c47d025907660ab80bf1bb906660e484e880b7025c02d819903b20ef41dd8b771ae10ad609e81371771076604b83bd07762ddc07e8d508333124c21882b50ddd016e0cc805b012e10b406e86ef0de2311437783b901ba01a40328ec1169a1ba422d87010a0e1bec2768b7880b7066404b80dd00ca016c1d183a107c21bec3778b8118ba16dc3748b75070e1b9a02dc065033207643638b3300d22d4421782a5055e2dc40ab806900ca2d4402d8b5f048a02fc05385eb015e02b420d442f8d8e055c03280c300b610bc6ec80bf16bd10be034806516a209145af41d9812e019425682b503b22e0a20dc18506a60d3a070c06501c2167c20d85d71b02191c2178b2f0d8e01940338b1b02ae025c0348b4900d6016c5b5875f16b20fa405f80a6885f025c0328b6306d610bc5b38067163601a45a4806b0ebe0fa427683ad086212ac5b4441b80ca038404b859f085e2d9c25a806501c206640338b1b01862cbc0ab80ff084e106a2cfc19901ba009400b83950de2106e032806701c22c6c04b86b90dde2d9c21884a916d103f65bf858a81c3038403786d081c306640708097077601a407e8cf31b92345a07ec199007203840388025002e3a0c62740e181c203f404b83bd00ce106c25a8c5e8837025c1de84b5012e12b415a8d4103b310c437740fd8b5217342d581990072025c1de80dd00d2019c02d86c7162a328c62f8cf90b6e03f40ab80c31a7e0f841b781d90b3d083e0b2843101fd07660ec85ba81c3025c1dd806919e616c430885a90c9a371c057806b00ca008c3af8d1707d213b412481fb04ca375429282271e2a343a04bc09701c20664107841a8b6f009400b859b9ade0e167668394841f03740358025002e0e541cb86f10a123b3427384e11ade29ec28c87250e421cc4393872d181e0f1c6aa41bb9ce6162a04bc4b5012d038620d80e1012d066e0cd870081c301ac6b984b50375025e03586cb193a066403580670d96314406180691932106c05680211b9209142d485fb0b9a3a146528097026a03845e38b231e2e04ac64d8307041d03860cc841b0d9601ac04b813500d232646e485b10c2209140fd80bd002e388c04d409780d6019c62880c300d232646e485a90b5636e42db80bd0072016c07180e1080e0a1c6228ca9070e0e1404b8b2d178e326c7078c950d92166a365c6cb02ae019c035815b18ce2a3c6b84a7b995a01ac645876583ee3342365c41b03322c7c2f48a7b0eca37d405d803900d601a403386cb18ae2abc0618dbf188e3422365c7650176388455386cb16ab123c2c54aa780d6005c0118e95154d29ee0cc80dd1d1e29ec3654b1f883602ec0c18a7b815a04d4010806b03321d94591812d090e04f40358a7b0b151d9609a80170139106e03580650332106c3b28b7d095e2c7a596c085032e167a3b2c06500d6009400b8765080e102c1ca8b72963f01ac0328a6f0b151d96032806b01ba1d9458f8afd002e027422980dd0dd21bbc2488ebe963f01940358067163e030c5aa8b2d02ba386c63a4b55807e01940358067163e030c0348b4f015a00840968133026a038c2e385cb0b9a16e474280ff16de028c18a809516aa08ac5ae476588a601ac0338ecd0eca126c2244c75807e04ec0714bb78b9617725bfc025002e12341ca4b45827a395a359c03f016e2eda20dc19900ca01ac53780dd188e01940358067163e005c5be842b08b211545bf87010dd212942848b4483330664257841b0b16019401080170aae155407a8a5e8837106c0cc84af00d61acc542858a8d430abc350441b8776066420d8cc1188d106e0cc841b188f12bc2c54b1789ce0a820edc19303b52c562578c748ed310bc5b283bf1a6110be1de83b916c506660cc80250042005c247848d072a1da4078842e8ed3008400b80f100d601943b48b11077e30f23b4c3bd07722c3a217c06b00ca2c4c62183bb187d06660cc8c47085d0666035806903322abc2c5419980d6019c0cc8a8f0b1506660358199157e162a0ccc42f03f6066424982b50ed201ac56e858a9603) (ReplayFast.packedGroup 6 0x196c0498aaf0caa0f6a330c04f0135196e6c68a268b3336344aa458d8afa291c2c98ee9131e255c51f89c1070312f40dc826d05ca1ca20e8c13f0b1e0e040e888c10b2622820e8cd61024e04fc2c783810b320f1432d866103a21a44391873b097a06e41c687650d021a5c289858d03960e4c66e473b9b1a22ea391cee9117a22640dc826d0eca1a2c30e8cd1051d1a466c688ac83a30f1434887230b2a227c25e81b9071a1d941e886810062007c1b9869703a233742c685128e471a4469a88c3117a06e41c683d10eca00c400f837f06e61a240e88d0f19b2337433288b507de10a42064691915e165444e46619b1a221a32dc58f1952164c7748889115e22f444c81b904da178e17287230ec9166644885931115163e2458b4487033584093813f070216641e2858f0cb6198404985e31b1a29522f1c38d090e178a330cd8d12c1196e6c68a328c130dfc348458f81be15f42c98a03146a295c774838d0b1d16664cf85930e750e060938381090e049c09f86090cb60f142cc80df0cc2024c4af85e3070e387450e4661827e198425e81b912663ba470e89bb04da1c3414749339c3a28da330ce1d1459196e2438127027e18241e285991266037c32d8661071a25047748e1d127209b44a9828d0c32195c1ec495385c6233a4a0c595024e38744a046619c3a257232dc1271c3a25922f1c0df07ba195432d86610bc610440a083ed022a1202499cd8d12a1166606f85970b2624cc2cc809312be121c4a9495f83720e346c8495381be27f477489c9165e323408a8eab0c3516664f78a2f1dd212f40dc870d0b3124ce2c9859701be250c4af89531dd212f41c6893b190e3232304cd610c110666018801f0331223e25f85210a2518262438609024e0f1470e8997131224cc1c6809307ba195433f8765036a2372304c127078a182425e8593126a262c049838d07ba34fc32a46098b26266209fc13f0c12223c64a89639b1a22c2447c593192a22ca304c13f024e0e0410483c5111e258c304899d9b1a290a304c209078a25fc74f869f0c1236344aa8a270372024c119497f9b1a28f24b1c3c5024e08241c0813f111e24be6c6898c911f0ccc44785931489223e2c98a2912ae2c5451f43338b26263a09fc127070208241e2813f192a0ccc44788a19b1a22fa447cc951116363445688bb18a2221a445cd8d111d0cce64a813f024e0e0419986c78b2623021cec53f09010cce10483c50666121c2c5853f0902048c2c98889115e314445e433384120ccc245888a8667162c29f84810246222a09fc8a1024e37c41c08b6b16f21b1c1048d35026a03dc199839d01be04fc243892e8b1f258c2c780931d9e1862497ce1d0b1625844978a328b1f258c2c789ca92631874147413f81be0f14243813e8b33254c4de858f837209b4147413f86a608242c589310a7e2a1453e8a8914f23a7c240806307ce020434f8115062a178c09f8a81016e056c2c782510b3124c670e858b12ba28b4497c09314f10e761ce873b9b1a26721cec3c51b1a24cc4cb839d13110cce5bc86c7041234d41e2892f01be0ccc2c98963126228d230bc27b06720c6a199c0df0412164c4bf8e9f0d321a7c30b85e30c12323439d848706a60c1c2c5853f150a29f45448a790902018c1f38115062a04fc540815b016e0ccc1288e1892ff257c5178931890e024c53c858a925f381c4978593131626641cec093071a0e7474f492f9262327449748a1824e37c45b58b791b1a25fc6a78e0f1142122c52c4e0f8b2a121c4618a59824603d40a7497f824e36341c08209078a353c52c89ed140225fc4fd894118a312f41c68e9f03723ad426e4a59824e353c6c6838104120f1451b8a0318a216544b28a59162b06e40498b151d3d353e093838104120f142be8d4f140537c601783d09bcb19641ee438196d60f44018819987020dcc0cc4de1872a13a2093cc95024e3752362c2b30d8a1bf26bacd751953165c6544dd98d121a2c30e86651b920a3a644c2ef1911375611c823b1ba7013c04e4dc98a6e10426dec665082536463b28b1907b936362a88d3c9ac3154c69e48fb85c623ea093c213090e34f429f8481024e35826bac8c30b2a228251bc9ed0b2a28da6b0c08f1c5a0f426a7c5930b2e27bc64e89fc9a7f19fc26b4d3d890e162a69dc1b71dc922361c68d8c9117222c4468c9d871a327269bc27b1ded34d61bc83d0992b122c0918c948bbf177c2394c7581be3ac252dc2e505e223a2529c67f165127e64fc85950b2627da4fcc9f90b2e294a523ca470b2a31d2523c9f30b2e291a501ca030b2a296a628cd350b2e314269ac9a10b2a25fa693c02f003e03d2691c01f039d34461ff80329a1f11942b884469a1719943444d0785ae33b60b880d10259338e35a86150cbe0a3429b840e99a3037c3cd4cc180660a0c659c4010a9d32b61f884731b2e103264ec4bd193a135a654c5931145329606f87868bbf177c0a046279d4a189c6ff4c9d9d6a145a64dc19f09d132661c58d8e992b120429f858a991b0b9437e4c8b80be3782644c2e5136131de17282f10f4131d62c989f098cf069412b822498bb14dc1464c598b261fa262bc55b0ac225b2628c5931301313e02b8e82989b02dc72a45f583fa17d21d1c0b70745312e05d8182866f093419b4c4583fa31325edc16117b52eb62aa8bac88eb)))) (q (q (ReplayFast.packedGroup 6 0xc9c4d148eb807201ca471c8eb11e20c9447e48e19436238447149d19d6e088a4bac9d11676311465b48d7945e25d417988d6962b347466b82291a252c060d98dfe955f0b6406a854e9247246420d892294b315e46594a4981ca00ca519c27704f200ca4f8c27d1465262603480af1311271e15d854e8b3316642c989c693a327c44e84a3384fe00ca50dc329065e23b2130c25304c1274e0308b009367274c19789b293f30a8c1508273060527c610081f3169126862bc840104fe153a219c3f3092a10ca4c6c98d13e1237e4ef8dff131d166641188df0b32268246fc2ef11bd27ae6968d1906b2328a1abc35506ae327a4f3c325101d27466758c4516b1271e3f38a33104126c641087fd05ce1ed2174c2e905e61e824d6c9d1065e26b24c6c91705da26324d3c329064e269a4d7c0cd019e153a4d5c2ed10452656245847e9313019c056834d05a5042624f810908a125f64b3832f12dd25de2618ea692e7154c5aa495b8676398a49fc84d106a115442c493d902a204422a88169277210c22b884e9143228442549378f86116c3df491b88b62102450c83308aa215a436cea316fd1c4e632828a8d7b1ff417187b48d77113473584468bc708bc35e43818b260a0e2cb88228047008c0e8c55516a9008e0e8886d004507460e880230b261aec135828304ea09ec4f383810bc624ec4e3896d127a26f22f1c71307e229242f146bb8046164c35d81d08e27256c4ca81b905ca09b466e838b14350e064c789c10702255a35dc84d0d76376442f46bb831a123c0918955029a007404f45e387e212f44b687131315120e1f7891a83a3008c0e8827504f61aec0e8827b04ea09ac01184bd127e165c24188a10bc60fc45248937135624f60dc8d3e8bc724f44d789eb0372178a450c97712ce25cc1f887138ac21c4a0e8c0230afa280c011893f0b2e07442be859313f222844f741d19312164c4fa81d113dd24fe011857d148d1aee2cb897d127e26c40dc8c8904da1aea524c4bd19d1254635a857e804725440114a37871a36f24f3c18d091e048c6284951891e15042c5448384ea0a0c2a6848f02462c5424240239e0221ac51b8f01004622844a88a070716279c241402380463c044c4885c93cf06d4488498989362ff24acca230ecb16544f34483995a106a160cd8919b5008e7808a37004621ac41e88a1071a256452483ef081a198c3438dbb0ec9008e51b8f01058206344c4848f02460c6c4aa831f029a0cec00e802316f212141f6848310d528de780884a8583291c16089f91406228451b42c19406048c18f8b77150a29641608a4694b3123c0918aaf12a90b06091831b063e09644aa8023003a361c4c4855705360b0464a83ed0907123c0918a5901ba082420786630d363a7c1e28b4509052dde247849d16ee120a6ecc8a1107d07461f781d09b7b0e2c5034dbb836a24826dcc3890e3528e61f883f31471239e47387e09b37067c6cd45378a6e259266eccdd05151c862ba854f0997132c3904ce98ac233a26c8c95d006535a601881cc8b3316645024d4f87fe3bda69fc38d0eca342c20d4ce984da0b9467446138cce1042237c46f0c2522260dc88889a1f342c3b24cdd8e163c32656cd0b1e191c3e38784108cf7029c33d849699530e2c3554889911224d264ec38b1451258e2488962933b267417082ed0f41326e25e8514992b3c7c4aa4c8d836a1e7a5e7c1d709dd144e2398bcf0a252ca62088d0b1651321e0dc872891430f1c1c6841b195a198c08a869b11420c7a63dcd0b09bd2abe00e802d155d31460a5814d16d7013407a4b45813e0cc40a64b2f87fe35a258cc3ff0a9d18fe6dc863e88df36542374b1587a2007c557c0f514b1230613681b311812a2615e8318950b0c7c76d831a95030f1c4474a7d8cae198a52cc09f029d295e1f88d6694ab0074018839494670bb43da48fb91f61f443ea82e90fcd28be17782f111e527f602d86e485030a0418c4999906a164c4194989811600a44aa48fb9312266447d49cb82da052a46fc98105e6237a4e4c31b063a023414049bb8116023418e428185020a0c019499f811639da4cec7ed05c61e924ccc2ef05c21ff247dc8fb1365262617282ef0fd9038e0718dbb030525fe1b983d087b30f1c1ec496583660a2a4b1c3f508c6107a4b0c04d0135049e09383d292bf00bc00f80ee92bb15dc266854e92a715242a2895292ab0c7c18d825904411aee2b086bb0515239e17282f111cd254e0f285009123164c448494380aa0e5a4a0c9ef0126250a49cc5750a9d24ce38682908d3309ec1a18318824f049c2448e788d0b1a6434284ee925f154413d85730a9d23464688220925709ec190471187e20e2c3888688913b0e3444e48f787de2922468c4c71935230e1f883ef109d2306171828a917b015c1cc48bb871a3b220e8c38d03a2198c20648b585de23da093c12707a522861048e9e913f31ec209489d81be376478648999b7a1a22445c38d165122260db88d0910f0e3426b476d8c321a1c772473b84da15ac2d0472984da0a2a391c57705b11a461fe876c8cb712f438646558b2a21ba2ccc2ed1255163e2ca88648b1b0f7458c84dc83a31a1c594413f87ba2c645944127827e163c0e881271166164c4b1412783a2049c52285931339049e6b081d1027e049c1e2858d125e25fc25e85990372) (q (ReplayFast.packedGroup 6 0x18e61de84a9173d183609a812a8c0702141268dee8bfb0dd477c452780d229e47598071171a00d40ce803d00660dd45cc432b82f20432133c5110486021477a82290c0617f431c860d0b7a149c1958266999b02146664eef9dde2e227a1c15b1e8312a45d04daf83e614960fd8b8d00922bba0e9c4ed07d219042f883a9002601920c8c24500c2074c3608daf0322065c33e8227172214947768d930a1a0c444aa4f3f82ce057c5d0847d171138be7178b869e7b13b41b583e907590c2e75d830a9a870a6c6d08bb180a603c2282cbb10a09279e4e689e7104527366a187fe9347268c4e64f3b897613c20c0c0bb030131a6634884c9e7315e42254f378f861dfc06f87b893d70d5c4f542ef907a1f6417788129e6b154c2ab819d039d3cce1f585ba9e63015407b4f2b8f3e1eac06f877c8a4f093c293464b9bba192c767c011074d38e618f81730631350e6a187ec98d333443f44c0981ae04aa49fc93f0b2a24f247ec32911f9301e4e089df064a27ca5fdc83517f316544084bbd85c61e9a23bc4771add2eee00e8f2a96471e9457cc5950f6d2bde1fa8938856b0ad4603423d8112023411e47098b261c22116c22d0456307257ac09307bd143e2878bf88ee32eec634813b181108c65808e3904611d8e09d8bbc8e972c8c5fd473d95ee1cf457a822915f11cf6115822d16711c6624384848e131d2c3b887630e7a1c2438c4ecb811e023428f4b538272060a59bc08d01163b2a57bcaf7166e08bc5a94285806200bc1424b1f963e08ea728c08d011e394210ecd7b195a014c10e41879d9e061a797c7d11e5b1fcc06f87829e530bc43d840ff8186059407f4a978b26246234ac1fb152d14d629a828a8b4f169c34a4f038c7a19aa376c593116506262a885550aae3ca442587e710ae037c3cc818905be37b42cc41898aa2114c37685551096102c2ab87e701be1e642ab85510fce154c43187b5036e1c042c48f0303123c92781c5890aa2155c7968f03060206341b1833f01653cb62a985550aae2b1c5518057039e3cae018839a9e533ca42aa859310993ca622d8f278b2620d271ace351cb136de2ca882089af36dc26b425384a609145624f25893e12da791c53b0a7e05bc0b5844a933f1f9c0dc88628ddb03742c485550aae267c3764f1f8aee0b7278cc26f041a0c3a10ec219043a07325e7c56b179d3c5e0658c409e2b06dc171826d0e5510e621c8e3e9c4b00747124f1184ee0a6a52cca5900653c3e1fe8b449e1b075c13882b293f327e41824f038b1638742ab830484c73acc100826281c7030c0ab80e29dd7121c247812c9dc7011404f4c738de212342308055083d31be264851a976331cc5d8813b18dd31ce09e8bb0975704f409b8baa9817096c0f44b6987d22da22f9c42d0be52ed65da813b026e2f125dacbb5027a31ca5fdcbfb17352f065e08b8e980f2e7c6038139182d3016601813918252fee60a813918092f065fd813918152ec65e0813717613b6e14c83669d6700ec75941dd83f6077276cc59310c93b5606380fe9cf3123473c4e1f8356087a131ce1f04c53b3e6fb80709d9313d42a74eb3840201c2758c42d08b93aae01b80729d5315842af89b49d4b069412b81e89c0b0324702810a99bb034466e4ea3808e03d274fc00d0026074a74ec17702213a4606f86fc81d703ac6d04e878a9a151c2254d0d8aae3432742c4970236176c33c4e8386820d9273bc2f51b4139ce17a8e709cdf019c4e480d1006539ae0b4808b016538ae02e8e2a9ccf368c0f64e6389f635b22d5c039018a04dc05d811b0b5601ca5ffc3e717fd396e0468257016539661f0836f074d395e0628155023538261df83d71c11312e0ad8c4a9cab034462045c9807217226fcc1651bf1393e04e801f079d3906261851a8c93197c3244e2d855e34b203ac0bd00e9388e2648ea69c4301a4033854b0a860b622d0c26f0b41386e77184f09c3308645bf433782be0cda5e6c4871799383e2448ed8981f03246074e0780623c4235bc2550d6d37c60ac8e908c97017c32545f382ae31420eec5f30b5e01c400281dc95e7020c5794dd980aa362c0784dbd8d06137a6ddc0df1c050e5602a8394994f041c6bc844c94b327c452c435786ae34741ad8ca68b57176c2d54d89831a3a3a6c3c3f10821350e19387ea9a83071411f4d3f9d5e05b40b9814c940b09fc09949cd939a281268cccf103ee2d82644c4c719112c662bc8b189a271e9417587ec99d305440a680e519d134361398ef6846308341184bcd89363b7228ac4bf0a4208345808bcd0a2932ce2ba8cb299d3022c0194cc799d2351a64ac08f19292f7e5e98d0d17c608b46694bd397a608a41178bde97a72f4c1158cc699d335442c88d52974b0ff45d24cdd82e2043266bc59317f932b613a829c994705cc0994c9f805a3a7264ac37300652ff65fe87e899230f54262837309d1322600e80311bc1314606180fe988b32ac6828b751a4230fc7208c9097fb0bc43db4b7984720d8c5bbc25904492d161bf83ce965f0b6416a8177021928e62a98a390aa629645974b3b96ce34640fd8cf893c7096c0f549cd93c60c944e64a3984e62e923d1c3090f4528be17987b685b70b6c16941218916048250dcd2d1a8216446a14121880a04844d9c3d1090923de51c88f71475269e2bb89f10a9d268e4d389b291fb) (ReplayFast.packedGroup 6 0x1dc6f986030b7d04060638b8f172601bc152800d170e059401681ed03c207a2063cb93174601bc0068b8702ca002c5cd84310756004e2768daf002501962768ba28027191474f83ac800b2e8c03b800b17360fa40098b8f001a2e1c0ae808300be0eac3608db5172636bc0c9806515de00146e8401380ee031c080802d023a095c12d8b91172e2e4c0098190823b031c2e14101801600445cd40c78042009c00080c704b602ca063c077172600345c384eb172e2e8c27a80c700be002c5cd83e902ba0eac04186c10c6e16ec2f281010cfa00b40c88b91023a0c1c10f8c67044e1434295800b17360fa40068b8702ba020c02f83ab064e375a08ec00b173600345c3808302ba03041d58df3085a2e7c2188ba100be04720c8c00b173600345c3808302ba03041d58df3085a2e7c2188ba100be0c2408ecdf1020b12ac5c5410182ba095c5c88b93020a0cda063c00b17362e8c1f4800d170e0574041805f075603040178001054a2e4c0378ea50b7a17145c885db0c8e0c2408e846b0a360f545ce836f17b60eb47198ba0801700345c3802f14f2002c0ae8b8901ae0364357400b86422e3c5c983ab00de077408084eb1cd22bbc0fd8ccd172200345c380c7055e2e5c1528ba30322002c04183531ddd002e037819104d2002c631860e864313ec08041dd864207745cb43218202031c152800d170e0abc5c78ea51e95077608080210002074e77e8f4a82bf2e5c77e8b90820300bc6bc40c78036031c6b58aee818f2e4c037802f1af213ac6bb83ab020236040ee80c6820300345c380c1084e040206acdf300270a940f6400d97462e4c06a80d3005e00b453c800d171e004c5cd84ff076e041c0f6401381a22e24305800d171e096c5cb825717220c240af806f01060eac7348aef00ba0fa40538635005a034c06a80130642074c5ca8355066a23b42c883650bab12b45d041d381a6035401682c30baa07b2009ca79040a2e5416181ed09f23b22006cdaf00de00345d083eb0025064e03784ed032601245c6401382be01840688b8901060eac6f786410d8236d400081d3173613b403286b100260a941d684270221074e06a80d3005e29e4357400d805e00341f48e7b17350036037800d02be01840688b8901060eac6f7802f000239ec5cd84ed03a61ac41de82a51bb62e7a0afc60b01a22e2406a80d3075600bc051816102be2e845cb807d04b62e8c5778b93171e07ec3518b9b0c722da2351ca79088a35f41db460b804e008400080b280ef01f403b8aee89ff13f427f854e8bab29e400081110aea3b222e1c02d03d50eae7a78ba284ab09f44a9895c8007055c06080031df61834705407583f601d20b7c03d06d60fa41dc84eb0752191c2d98b93017a01ca0b6c0bb00e5040e48a8b8e818f13ec5c74001801a00045c7806102a6031c5cb816d02ee05cc0bd8b8b170e2e2477d8ba10176020c0818b9b034a05bc6c086a3084e1b2c5c98b99048a07ec128c03d1ba105be0638b9702f62e840b9816d171602ec0d28b89010600045c7806102a605bc05341a587d62e8a0b7c001171e09145c94103818e2e5c0b98b89010605ec5d08177170e00045c7815307ce10c44e98b92818f2e4c0638b8702d62e2c05d81711712020c0bc8ba100022e3c0fd8001171e094403081530d522e8c799860a818f00045c780c703f62e4a063c001171e054c6728077817a2e4a037c0bd001b01f45774009817a3aca000c00d000205dc0bc8b9717422e8c2c887b6800300345c38ba300fa0004356800880032e1c006815301622bbc00480bb00022e7c03781031b0216bc03b8071077a00ec5cd8be1171900265c5816d172e05bc5d08169171202c400481eb03d213ac1528ba31b96175433e86b680132e2c0b68b9702d22e2400681a7034a1e8c5c8400197462bbc05d800d02a63d3435680090002000c6f44009801a1ab405d8153018e01c4004890c818f0174006815301761ab46bf8dd1171209540b98b9680df2bbc00680b1173e10ac2168ba1173605d40b78b8917162e8c05d8be10d5a35fc01d8b8c801b01f4006401187d22e8a006c0b115de00347188e4c801b2bbc02e815309d613ec5d18b9b07d200345c3817702e205e40b58b9717122e845c582550b22020c05d85c2801b2e8c27d8b9b07d22bbc037800d174205ec0b7801080df2bbc0588f1c8023031c5c5400d973610c45d184eb02a60a9408185d70c8e0eac1d6806f001a00446f4cde91e9f09245c947a386421e8a7a6c3e907d60f945cd8ba108722e721d5c43107551ab61528ea51722093c04280b103d206745c6801d03de35ac57786ad07d213ec5cd40c795de02c406382a51e3b2c6c72640c795de031c726cb8d04022e4a2dfc00d17220eb42758914818f2bbc05d8b97016206745f08b9b174609541f480c7171205d45d0859108621c1c64540c7818e020c0a980b10b7d14a6726810283c313ac12b8b91010a2e4c5d1805f04823c742dd867d0bca14a4082c591174212b45c583590309003e0b1805f055e04146f78df30be2003c0f041058012002c0824c0d810a065c292c1930a4a30327a5cba307d20f945cd8b9d18de34d2130c3e504c13d2611b82290402232a7a3c3590b7617943608637054a0b0c1238e43170e0c1c5c48de9030203043064f4582ae0564166cb87059a2e5a77cc10b170d))) (q (ReplayFast.packedGroup 6 0xed40028a7900062e840ad8d731715000e22284ad197d00060068b9d1746001c5cd800100d600140078efd172214440018b8f00162e4c122807d15de07ec72e4005801a2e7404380071736002c0358b9300062e3c122807d15de07ec037800100223334002815e80232e4c0018b8f048a01bc0068b9d010e01f4577805d0016001c5cd81fb09d635b41288b98800b002c5c98003171e091403e8aef03f601bc00280010d620a94081400f972e059c0ac8ba1095a2e2a006c00717363b5c27580030002001c5cd806b1bc62e4c5d1800d04ba2e5c1bc808f00162e3c122806f000a29e471f83b1084e003c5c38443035600cc01a800d172e001c5cd8e3f00162e4c0378003171e0914213800f170e11145d0859102ce01f457781fb00ba1cdc6e8400d800e2e6c1bc800b00d601f45778b9300062e3c0fd806f00023bf45c88d771dae13ac0c9824b181a2e646e3803d0b5201d41df8b9f087e10e45c381651741002e0038b9b00162e8c1f28ed71739002e0008007173601ac5c98003171e0914037807d15de07ec00580c703a62e5a005c00717360014000810d088a06945d04007800a000400380a50015001e0028001000e0a9477c800d00fa2bbc5c98003171e07ec122806500de16740b28190800f000c5c7806500fa2bbc5c981fb048a077c6e385a90bee191c006806f0b3a0ef45cf8005000201c40038f43075a2e2c213810d170e05942558ba0801b0014000800b8016397c0088b9300062e3c122806f00262e8a005cba300fa2bbc5c98003171e2e1c12281fb00de2da41f48013077a10c47a08b9e8007041412b8b91010a096c5cb8ba304822e4c03e8aef14f2000c5cd84fb1c5235e476b837d173a147c1f28511001622141528b1911fe0b2c5ca8b8702c6168a005cb9100fa2bbc5c6823704020602001c10504ae2e44042825b172e2e8c1208b9300de01f4577805d07d2000c0058b9d12fe0dcc6b7850d1c820e5c79f80570d822e343008ef48017041412b8b911746000c00583e904b62e5c5c9806f00fa2bbc02e800d04ce2e32006c19d00ae139c442850b039e09cc17b829c800701f45778b990776002c082825717222e4c00188851e922e32001c07d15de2e641dd803d001604145d183e904ae2e44042825b172e09045c980031716022c1008205171a2e5425a800c811701bc03e8aef1c56022c2ea400b820a2e8c1f482571722021412d8b97048202ac0348b9300de01f457784eb09f213d40f381e302de2e740c98b99007a0dac1dd800b1d2d064e637897e82df2e8c1f48b91010a01f457783c50a220dbc28f800b11d2241c1dd8b9902de2e3411b8181845223320b7c06f00fa2bbc02e800514f2015c27385fd0302073c0e68275172a089c4778355065a36c2005c4eb07d201bc03e8aef00ba00140008a79040208145c68b9503022e641dd816f07522e7c320800b1bde058c5c3418180ae139c72285fc820b01a45c9806f00fa2bbc02e80011bc62e740438181173604141f0836f040208145c68b95174638c46e78b1b058609242758b97170e058c6f7864107521a940c8c639174106060348001016600ac08ec4fb1af104160348001078a396c0598b911746144428e872e82070abc77c41019b4607aa06ac2491bdd022e0b281670599000e5c9824d041202147a280bb054a01a402e80050002000c10080d5171a3d1c0ce808b020a01cc0808b9900ae040a082c069000a00d401e8b99020732547318b9d07c22e6a045c3590b52022c1d98307048d04061dd83bf034a2e6c5cf8ba109f63bc2045c005000216a42d783b30bd6390c0c0860d1711000e7a282a5172601bc002800102062e5c1ac808b0202041416182c505722e1c2938003121904165c9810301aa2e5a045cb971722022c5c4892b06121c72081cf4500de001415e82cf05922e541ad81030daa149a081c5af0bd60612080cf45054a01bc002830704f6091c31986371bea379c29382d1170d03565c98b9506b608140bf832306ca1e92063cb8702c638ba006c3e9173e092403783bd001a2e4404280c7171e36bc5b440c7973e0ef46e78885172e0b0c5c3842d02c6192a006c24900de003448a8daf171d01de76b8d7906fa1462010c4c309d100361de8b690205002e086810b086e11044e3400580162e6c008860b01aa00845c7800b173600345c383ab000a01dc5d184ed001e2e5c12c8b93172236bc12585f70c8e3c6c79e8b9d1ade2e62002cba300ee00145c480c7174211f45ce846b01aa00845c7800b173600345c383ab09da003c1e68b970a2209645c840d580ee002c5cd800d170e10b45cf80c7174203540ab810481ab00845c7800b173603545cb860b04b22e4c5c88ba3010a065c276852481ab00345c3842700422e3c15780c7174200145c4800101aa021c5ce847d094103565c98021171e00345c3805f075637bc2f88ba300162e6c1d584ed1b5e077a010c0d5001a2e1c0108b9300de096c5cb816303c103560638ba10042095c5c88ba3010a0eac5c9806f001a2e1c02f825b172e058c2e286510202030401680011c660352080c0051712002c5cd846b08fa1a9c5ce4021800a2e2406c802f00360084013802d14f207a40f584f5134d031e0638b8f0202096c3054101972e002c5cd80c1001a2e1c0808df90bae191c6ef80c7171e0594218805f0756) (q (ReplayFast.packedGroup 6 0x146a3b8c579194d1d7626285bc8eb7043416b47358f2620e404987c88e5f22d446d47278062007c0e647218062087a38fcf290fc11c762aa854e868b15541fb854e844b0964112434386860d140594439803e10e2389ccdd10e519fe076867e839f08e40e7823a82a317540a844518a9213f42284569888215a2382c44108c215a61cb85688e03032c09846fb84f60ce468386168d23126c348446f88de380a33fc0e700650d8619c83608c9b032416c441388262cba292c3410165103e1f780df0a4a103a315c3ff0dc9047e06580f0811709d40458eb9023e1932309c3f10c26380a314cf2712b1182e23085688b93126c30543258b2e27a20eec32513520c940ee89ce864b172419288fd1371073e02781ce85bb33b416e46059cea1aba28bc2ed0fad137625e86290c5619fc302869b09ba2c741eb851688df045c23746978d021a5c64d46f787ea1b92377c3011bd91ba60b989ca8d471a8c3c446e7848e0a82201c12d02c6040c7614017802e100a31bc0170c6d0b4600b82d08767005c1d94071802e01c20c8c0170321132e00b84ca8dcb005c390416f802e05ba371c0171bc517f600b85fc8dbf005c4d346db802e3ab236bc01719810a0600b82808da3005c73546c1802e33a2133c01704cd1ade00b895a8d63005c51946ad802e3c22354c01713e11a9e00b89c88873005c21c46a5802e3bf2059c017016500ce00b803287f7005c1fd46a381be1f5a342c38d104919363268ea68cfb0afc74e467191762542333c0d31b6519465058a371439193600b8e3a8bab005c0748a4880d703240864069891a11a2033c26f1909016e6128b0b03ee3072012c0f10541005e37289fd00b6005c38082eb0da1005e15282df00d601a401280170e2a14241cb86f70dce0e242838c5318e2340a02dccc50db61b944fe82df00b601a403382d30672193438086d70e0a1b7c38a8d9f0a12119c13786ef08a6141c37b86e90aca0fbc2ea86fa8c9b3124380405b80b60b7c4fe43b188d6046a146c49b164d066e2a98d72815f07cc5a840ad9b920a3202dc19b00d2019c02d83b11c4224bc4c4405b8dc602bc056834f0db6141c02d83290c99016e3288cbb00b51946034875b1dce1c7a326c75d0e6a0b9c02d464b83f22ce2324c56f0b0d0c5e2a783171c3d109624884248a1f143c3b8813d026e2ea2322c13d18990d360548b37069914662af85188c731234212463796322962202c593115d100e202840300650dfe1bf8d0c849b24c412644d1874a1d2a10bc4d1042e146a31ac219047518ce215815c862705cc1898c088c1f12ec0db84da8c1b06d40db89348c170ff4225422d845a0002301c14902a2122c6514601807219322fbc0bb016a2f1a2f8c38d1132221a1e0c4551b1e19241e045ed89762c922eac4bb195103660988ced01b200bc6bc84508b9323f44ec45c583f606b22e1c8b308b622aa07bc02f003e03da2dfc54b0a92036e08380da8b7b35e42f645a38b4617a22d5cd83168a11322d3c9711136037c4ef45a39bbe05722cecd8b1e6115b642180df0fbd15a61fa8ede8ab713cc6b6453998b619c2185c323061514d6425879901be1f9a295c26f0e55003e1c5800e8a3f147c40d45278a961402292c667051d147e3d882ed0fc110ee21d8e891db9035e06b81308a3315842ad89c28597055416543318ac60cc227fc1550b5506ae01e81aa89f3155457b44ef87c22c0a11ac2351b35125e05a8eaa88f310a45ff415f826e395a0a1c14302bd11061fa8c72887300ac7034437818636fa209c27f155d0986143888880c3018413041098af20422184c30911410f3613e895c85a3014c6ce42cb816e2d4a0aec15d1da907c601780310596042c08780b1075e07c2165c2cb05a239d21d9c1731df90ec62a288808757096c0f743a986e20e5a07ec46301fa36921bbc56d074a12ec0eb84f086cb15ac786435b84ae08fa0d7c1e5035d0d661c6888d18da198a1aac1a309c63a6219bc0df08250cd62ba844c866312fc29084ee865b27cc06f88a286433c3c2a742258992133411243098612116448d4309904e115c41442cf993e21c2166c4c112710b2622680c90d750b160f7825b0631040616b82d904b60402157c29b0a8e161a134c4bb110d03f61fa8ebf083e01541cb802f06ee0dc4223844d02f2042c07e8bac84cf09cc51c425d83721a0c30a853509b1095e0e58e15039d094617387d4849b12ec2b48538849709bc38941e3987630d45fb8b13182e1a8461641ad83c606b44874247803a00b407841ad835a078c1c389048453015472941eb85323bfa0f4c22f0456330a0f1c727035907863ca884701be1f8a0efc3e708520e9c781845c83bb0c9419789e883a70f8c24b41ab877e312c6fb816c834b03142e4419d80a6013c0a7419780ba07ec1228dd083270e345944191819e34420c0cf0d0b4e2f3a0b7c2731a1a36420b1c0cb0259057e065816902590566026809c820b06dc49940c7836e031c1484103805a006c0e6408b81d2022a06ac0e90541031e38584da814b0bd41af408b83863b0a03ac4fb1dad01c6047833080df09ec5024065911e12fc3424013816207aa008cb83170a16445b8400f81be316c209400d838603b4150400b9656320c0fb8c7c800f02fc06a4005939a279c194832f1001000e23c858a8003001c5cd800109d6) (ReplayFast.packedGroup 6 0x414a81391805124643c838710ed0ebe659862b00650c8628585751d26132419042c1976a30ca14acc1307763052005c277001509e658381f31611002e00582f5004a140c2a584e91cf2376415085471ada233213bc557188d002e2ab8c4705ea009400582a10a8e233413c8ec30e260e4c13b835105f6155c28584fb075e124402c8d730a8e0d8c6d985c9079e3a4c5bc80a084c724dc3e6400b804a0bec2858575052a1c4c1c9827705ea3c84243887d06ba384c6058263015e16ac74982c116ee2de44cc87010f76002c3e689610e79002e1df800b0ebe217408b880c90fb155c436cd7306c5098e38981ad1e42121c01282fb0a1615d414a839304ee0bd41a9835d1c26302c2d58e9304c60b044cc8b790f7621f44928921119e24444938093078e04fa3ddc59311d90b0619d833d0d59098e1608263009a089c04d4713804a0bd417d85690a15152e2a4854b0a8613141508d790591098e5ba8d0504c63482160cb751a0a3484160826399b6091413140259e42123c01246b180ae0e5a280cd770a01143e28781f70ec519fe7528e408cfb107479045278d6219fa012c025033f155c7704061969e0ee45a6402580fa0e6401282771ce601841b382fb08d20c240578036804b0e64012836705f611a414c830906c6373c17a8353062a067c29381c5038e139c776809d1399149e18a830908d208d41c98dfd13990c566378e410a150c4e5898b33027a2bfa0a3c67d0e25009603e8399004901866058362806f20a43da402586ce0bec234830913ce018413b8e730aae162c1b18c0b004a00dc76189cf0676051c4688bdf1b5602be6658b5f015e2d0a01bc02500c239cc13b836318160d9c33e82fb08d20c242ab858b13ce088c18984e9006e152c26282a107a2051c5ef88cb129a332c4d943139d362f7c6ec82a106260ad43bf40378a060ed423483090aae162c739835309d20aa42a584c50542051c5ef80370f76075c3ce402580c239cc13b836318160d9c33e82fb08d20c242ab858b05be279c1a9850b09d6149c13a8ec3139e25540128147062a2f7c01b8833128a252c43689468a4f0d9c1b182fb08d20c244f3806104ee088c2938d771352007c14a8313013a0ad45ef877e8a4f0d9c17d850b00c239cc13b8363181627c42a3852693e30d9c17d80611ce626644f382770446142c2758363181619f423483090aae162c1a982a1004a051c1cd803693cf155c6b98061047e09dc2ab8b790b16051c7614061809201824d4cd77076a140c012486d9d5219c2030c0610733155c6b9406186c6018419d8edb06ce0bec14984690612373c4d4886d0d5901861b18edb06ce0bec23483091b9e19f44d48d8506a60e6400f8057009e071c285899909d600de6bb83d1055200dc5998b5f16422d5c5c28b8102ae01821cccedb06ce0bec234830906c6373c4d483530732026c4e68173025604bc6b0810293530d8c0de81c31352070c0e28353013a2c7c1c989cc93532ddc04e823a89ef0ed427b8d76806f347c12289e7006e26a2485c90b0b2624221ccc4e70731272605b8dc285572cec0fcc2ab03f207f45af42ab96a2081467742a993922d42153c2a9054e38b462f42a785560a9c63042a9855234024f3c0bd03f616b24edc1b5167d0e666b4839893af00bc00f80f0939f09d4761895500aa047a4e6c2b5188a1e243c683870f15272e68f81fb139334141dd8d088a232f745f5851117dd13de27b8e74938f081410181fd1969270e25a8366937726bc48749b396ae2e142888b80830b02ec0c249a9807a2fb21a8c2f5166e0d4233fc67f0539269e30b89d6932b24441e389209313262469944fd85360a74029844e85b313f416c498996ce0eec69c495b871631ec64c43c1870e0f0236fc3a507811b6e36d86a9175912161fb895b06e61212265cef709961b7a299c201123511fe29984108253121c24d847f090e2f34740849b025234d425b8dcd089125ee25f8521179d25c611e80b292bb0c7c71c816292b70fdc4d944578f1a115c3c74729836e1ca24acc28b0a6215fa27cc4c109f1254e652881492a3075c4bd4939890e3c82499c1fb1a2924c62c989ee8ad315d41fa84610ad124be2ab8b54808302d40204125804e04923aec4c10eb9022e59b808a88a3150c2284121805e0482495c2f906bd06062b58180923701746e840fd8ae203f20cbc0bd032d0416178810480cb1484032416f8aae05ba487c2731a85061e05d818680830104704490d82c23a1221bc039086d074e0ad81d284c702f41314907937639ba482c80508ae201a47ec389144912462ba854b09221ac21cdc055073523be1c58389106d23b622d884c91d30e2c1c489da8dcb155c1fa86f10882039c372434d81560d32248c3af0a010a062be84530e620c22109c4911e410496017801b05021a9c109812501651d8e5e08bab0ec631aa012c031005e007c0e6802488ff0ff476e847f1d1234d422448db98ee1e7a466c54d04f21aea151c29b054603a435848bb8baa1ac414e417b82f605dc22448b585d61ffa450cbaf0fe11b9e14d829d02062ec213bc2770dcd0f7653e83dc9137037c44f46f78aaa1bda2b4c6f10ad20ebc164489992023622446c595142d21b6058833d10d92226064832a910f26bc07848818c3a317241cc9951d1120a62c987b68f4715f42cc4795922a))))) (q (q (q (ReplayFast.packedGroup 6 0x6e426e40658ac60192141cc69150d09861dd8ad68327164c634410788b614da082c10505160a1c14141059cf210ec083859305160414489887f123224a406f888b03262204345410584c222bc5148a3501be12f40824261836e0a1c12e8a45097a31a4082425d850e0e3426f868b0c3a1162083c28b050e041c2be8261031a08e41b186ef042a0972130c28b0b26127c73c843b098e244c45789dd145206dc6dd870b04c1131e2638519036e1eda28cc3910495131e14388f10b4e277c0db838d1991127e04b81068517002c62c4283820e15f40c6836706c60c0419f825d868225c2083c1071ce610ec2c98e7904ba20fa130c4df0716282212ec7e904c21f3c12e86b505061a2c30e828b0a6221e42bf428389be0a0c1c6891888b331a4148428387221c6a083c8290f260a0c2c98107087601643e785690a320ccc2bf86b504ba262c341825d1b72261221dc59300b22192141c00b050615f437742838016164c02c857d060203cc432860d05050e461c6838914190e3e1c684de850731a460f41078afa01642854101820e040202cc59300b20a0a1b0c5930667216422c883481b315e424380d908761a42196c56d0f210a36196898084431ae439e8b40835f0fd41c7877107220e3c36d4059919a21f4281805881af09f40d74059919a25cc06b85610666154c27484c70a5e016411c858b16ee0d8206cc487051901662b08d6101ae154c19984e9098e14bc111879301e6016400d809b1ad608842a185bf025e127c06c40599ac2035c2a983330a5e1e4c07984e9098a131c050807d00b21c2401940d792e622ec3b587930b3a035c52a856106660d2c2a98221044614be19c886c86c312cc1b142218afa11a443a40d792e63a6c11f84e10ac20ccc2a989731a7a1e4c1e9859d1b16295405080d706c22744098859306962ff443a879b096a141206bc561066625cc05085531a7a1e4c1e9859d0af229541c182df0696088415c827b01ae27442c988750a5e15742bf86b50cbe220c2588b048443153c1f682210b2614bc2ae857f0d6a185432f8923081a255c4c781b311bd14be0f08a410a5e266a441c92305821e6a43ac79317be3cdc61a8b13184608046d443618b16185c1b0818b1dd5158601083378aa634f43b2433392e60ccc3c988db066e0ccc3c988ce866f0ccc172879305d61e7a199c8cd066e0ccc2c989c086670cdc4668a97066608fc7458503119a32240f687930ac10cce19b88cd0666140c64481ed0b26028448c8a291166255c4938a4086671e4c4668337066515862be8910866f0cdc22d85610b2626e219bc891119a15842818c8903da1e4c2be8337047e3a2c29b891110e914de06f852e866f22442b08503066e14bc06f8895070e224a297c52f19c615fa19bc3370d6a15fc298855d1136225a19bc6150cbe0cdc20688750a6e220a448c7930ac2164c4b645618f26158444887930ac21e7c3c98561119a322428181ed0afa24d411f8e8b122124d62be80a10b26262c49a899b0126075c1808bd68ac3233443e85930ac215fc35a86151d221e6a493c1d70366024c5e54911860225d2476c2eb12d1234646d82eb119f0bc43e848cd891a2c12465c41b11711b262be86c891773a6c11f45118a22077245ac915151121f62c9887991da20d243bca2f10451206243848090c3346466a47bb8b2622d43db479380160e023b2cd6f1d6d07de66a8cf116c207dc3da416f8f620bcc40d4017802e05ba27ac4f5110d1d2e42e83c710790ba61748d128e7b1ae45a781f316b91a5e34b8be4844325541108d648e270e1c1d28be88e0327b450083c713ed1bde2b581d71c363042370c6210d06324a36ec2591ba91b3e1558293015d120e1f884828d8707b44428f108a4f003414d81bd0a4d1a8607686f689a31e4c43084d110a1194624886508d0b1b7436786c30dc118ae5da8c05000117265e48be315fe2f645d386a117cd15d61168c1a8acf114c2248308844302c41108e388637287c50383c7143105de5dc8a8502ee0c6a1a7c3191c720d3a2a5c8270d0a20b2228c5670a9611422b3cd4516da0ef46a3454b877e0ee45b7450f8b261d92248c4910a1e28f2288c9a308b60c9e60389ad064e0ca44d2450f870e0e2c516449187120e2c5134325864a288a228cb71077635221eacecb0c6d0e6622883ae86a30e34425400b80fa002a190ce7508990a8e15181bd038622ea18ac56703ae0192005c00b07320d9a16cc2730aae221c27e82d8801724bc0054313865e1e6a160c50f15e104a62b581d70b9100964ca892680170e642ab802506a2002c1498129038e07040e2809b0c560bd41b18da705320bec2738f21090e0c546c283630de20d4c6238d710d6e0b045dc8db3005e35e44cc82950ebe0a541898c4513961242160c4491af200bc09889cd13321d7c01b876315e207ec1df82c0862b1adc6c9831484ef0efc578412984ee0bec2ab802500160a4c190836306a204a40de8dd50d6e2dda094c557004a0bec005829306420bd4094850b0aea0d8c14c86f106a61c9c2a583d5001619841b18557004a0bec14983211b0a0a64378839313321eec131875f10c6212c435883d146e024c288462b89820eba189cb5f15fe0c4c5ab822b1bf517261e380648a970e4c6d381030e4e19844e68173025a0ff435786ba852b1d2c57883bb176a) (ReplayFast.packedGroup 6 0x22140d8800b021a155c1da81bd1ba6162c69e8d73043a054c0598eeb025e1b740924153843a054c0b98451046e24fc0f185c9043e1cd4450813d045a0ca43cd4237844e24fc0f185c9007e191410fccab19620eec599421d852a13443c6895b0f1d079e30481c39a7a0f3a076c00b06061614081829300160c0c086855701da067e53d8e250b0617f2076c1030092002c0768bfa8207067c0f2807d00160c0c2c28103037a04340058ec3072603b61da80ec8207002c1818585001606f4086824703da01e40e181ad15f2040a0f2c00b1e020c0a0e1c93f015d06f60058bfa83273a9411b416f8c120f3a086c00b0a120c0a076c349000a1142075cec5038a3b4a073c769131103964cf87cc81131514211401399ea0f9c67d400d802600ac07280e701120064014800d0aa6123c6b986c081cf004c00680e701ca03ac13982df0aee131c27c8027121d03ae1398013015602a401382df17660d3416d40e78026009c16f80e50dea067c48740e58026039436a870305e21b62072c509001b004c00686f88027004c28180e4802703ac16f80e5002639c46d08053038203b413340e5802603ac00682df00161c5407240939d5e08ea009c0130a06003420680130a0e0392009c0eb002610344b980e680270b7c075810d0326070c330800b1cf2004c27385930b2e0ed40de4013821a03ac0e182df0326004c0b78e790cc2275c18484690f9a0edc41e883310ae219c3cc83a501262fca0e1c0eb05be39c20dec9f313fe27d445189e912821c4c4f74193838a39c2009c10d01d60b7c009416f896203aa009c57304e6368400981c11ce10436075840d01cf003416f806b01cb05bc431406b84e615cc0358da101ce04347384017802e0392075c2df01d6062c2cc40eb8a12003416f851f0c9603aa0c8c8d71319040e47c88f30dbe23d2076c5530a9213140764101832614d2076c5790d52040401940eb8e3e218a06dc27f01b50396492899705da27ea00bc72f05e60bc44bc400d88661354006802900320b7c16b400d886609cc2ab84d505be145c006801701ca353c15140e59b4203a40728e7104e6155c39381cd0b821c8c2bb82d10886095200bc00d0a2e10cc16f80171cf239c40e18da1037a064413984fd0e4615dc2ab82d907320cd4251858a802f003428b843304e6135416f86e704e61b92006c5170aee10cc081852f09aa0b7c00680ed01d639c46d080e501d2150c0d881bd01ba005c47b886b03ce212a076c51701da087416f843304e615dc6d08e7103860794145421d886603b416f82730a2e36842ab84390a4d03b6219827309aa0b7c07686e683cf104441e41e58aae13d2076c517086609cc26a82df1b4239c414580ed0b81003628b8577086609cc2ab82df0992104c0f2800d1b420dfc2ea400d8a2e0b7c219855704e615dc264841303ca079c26a800d13763682006c5570992153c16f83fb068a003410e821f18dd145e08184d50a1512c613982df0539120e07386a0851715dc1454433820614bc38181030b32103616f818b86be062c19f80b285af39c437f81cc851316543ea41039b1a0b7c2b9858708ce1c542a884d50a0e01ac144848302060b7c16b85171021040e461845305be0e2c20686630cba1a1c33482d70b4e040c25887dd08661f8a258c2ed0c1e2072241c2df09aa15cc38a858708ce141c03582890aa216fc16bc3670962162a035c27300d6368400981bd1ce10a2616f87150ae6141c30684830b0e114c32585a70f4e1ecc16b838b097615a420682890cba236433484328c9715cc4e185868c1b0b7c2b9858708ce1eaa2dfc7db05da20522d3c7af0fbe0bb440c459d836e256a2b4c5630aca247216bc7b7020726ac3f4406b84e6150c035829f020604365978d991c620b5c058810c8a8709cc7388da101d203942e08b2e845b20542a18711103101ae12380138026278c3268b2e80270b5c16a801300d50006000822d045e30ba0fac1f50ad115b63d4838d0f5515a64e3864b166907d60ff81f504062d1a2a5c54b0f3a06dc3dc4561867224aa26dc4671b3d108e2a4854d0825106e1c5898687e31a0c772428987e21aac20d82890cc61a1c26d44119a1e10421cbc3970845157626785bc87230e4464e454b837232322a1c7bd0f4a304440e428b8e460324597420d841a0a2c78c40db8802036a297ccd7001614ba263c273004e02a41a6875a86ff0dfc749418b83163a0a24ec381073b002c11a426184c22b721adc0311a4508d62be86ef04690b960e5810484bb08641a7423589aa0e040058234843b32b410e827512b908d612e84d704ba0b9411a84c704ba12140d8854304da164c3958a34846b12142a58c6f1d26072c11a821506b61b8c00f818b079e0d8c2438d3d093a37f41ce454b84ba0b94263825d090a06c42a1826d190a164c51845438b2626f2263c25d0b26262a12ec5930d92164c2a18e79090a06c40e5825d138224641368f15190a29145208e23098d150e2c98e7918ae263c338898508b6263a298c159047d14be2c9887688230e3420844d78b2e24c2242c4850701127e13684d685cb127c17882e511c9146612c851a89bf0e241254485890a04147398cd689bb23bc2a540d99d023b5c06c449f91da2352242c7bb0209116625d86f688771224242440385c61ca206bc4cd01ad04be201812e8517)) (q (ReplayFast.packedGroup 6 0x11ac1de84fe817305540208c27018a315405c8b49017610dc0d285dd19e6046c066c46b1add02e60208c55184e03141a58cf31bd6171c2e685f302ba025667a84271c7d023e0478041184e00fc0668c97096a05a436882410172028c0b3816519e2315412c80d119ce33ac11580cf012a04d409583431b99033e6738cf9008216e42da86410bf611e467983731ade25fc766850d1c823bd445e8cb6817333e404080cf017233aa067c42907ce018c6f7867b0c8211ac23c8d6f19e5033604083e700c60104613815b016e04f46e28183048217a43718ddf02e231542188c5080f70104613803f01020f9c03180c502c204ec03d8cf9096a325c05b82cb189a37142f382270482176c08d811908d60c1c10583cf0e42339a03dc041184e03141f38429121a11ac6b78cf3008f11e431f8dea8083010467a82ff06be01ec023848d0c16107c1fc8d76808f011c62a82ff19e60d7c67c83350e4a2d241df80f880f7010467a804718aa0bfc679835f19f20cd42d7866d00f635dc213860b0e4a2d241df845f05fe0cd40238c55008233d46bb860b0886032455586af052e121203dc33506be0bfc0208cf506f63b7c00f8329008f010467a8aab008e00bc06680cf0d5d011e17f8cf306be33e402383bf05e5011e0238c8102860bcc64b82ff19e60cd409c85af0bd60b2c03d4143828605662568cfa8287011c640835f19f218cc6c085af05e603e619a849700f705645eb404785fe0d7c19a8047028639fc70780f0808f03e467d816506be33e4215804119ea0bfc6798c97008e2d2401e8139065616bc2f5818506a60e02023c04700f503e617f835f066a11ec07c8edf01e303cc07880531af504e601e816c80830bfc679835f19f20cd41dc8041080e123420f80cf027231542168eb10cd618f42e680ed1cb2057467d82a319ed04e6020848d05fe0d7c20f80cf0c16101c679836b19f20ee40ef82ec80830d7c67c82ff19e60ee419a815917ae058c67b83d705b231543928b490082125c17485a9084e10a431d8c0f19f613bc64b817902710b660b18cf7066a05645eb82ff19e60d7c67c83b9085a0b641794163866a05645eb839f06be33e40b18c55085a0d1c00984ad192e0ccc78b8c808667168c165416386be33e417f8cf307720cd43928b49092e16a431e847919f612b40bc8e55192e058c1994347866a05645eb835f19f20bfc67983b9085a398432186470cda16cc22f8497090a01245a442ff86be33e419a834719ea3a6c5eb837f19ee0d2c5a482ff05d10dfe1a38cf506be33e41a58b49077a0d2c5a48373066a3a6c5eb834719ea125c2d785eb0cda0dfc203839486ff0d7c67c83351d62117462a8427085203246078cfb188232041658c96868f35b402a834686bf2aac623434f86962d221a3c50307510d1667e824919d50cd624782ba8667320422983bf0082125c67b85af0bd60b2c64b84ad1c7a303c2bc8f0f179a360c22342ff884e0bfa14bc29710e10cae337816c8653113c62a432589c226ba17fc429085a33ec4448c5485e701e45a442ed865633ea174c3bd05b10b6e1de842d05b338d424b42d7817a33aa0b1c13d02c50aee555858a82c70aec6134139827211ac0b18c8085a310f421a8604857704d409c8c8101960e82151cc41190108d6006823511cd03ae28589731a82056474d80ea851f0b8c748428d8cca11fa145c00d0ff9096e05d8dc484ab124c1f18d5e84a3111c22484011b99091e35188268477139c1c94237947628ac1c38a1884630a44147800d04da1ff2116c47d079d00060008574843b007473642098c2e3ba410d83390da20d8a0facbbd001a1fba0f9c0df0cb60a3a0edc00b064a002c287406780ce260c005888d13c9073e197836480cf285c0ed80670a12283a033c067036e240a033c1f3039e275410e80671421073e0f9821d142e284425d81cf1426148448181b709b21a5c34082090d1a25ec4da8ee903e9073e50b81f51206285c0ed84d5050e087450881a312923044345861d190e15844da41a3843208e40e781a31d4d07ce0f98902843b285c2c98507142907d62ca89e483e7003417189b483cb06cc11841db8b2628520dec7d104a21e7a0d5c3330c1621e20bec3d307aa0f3c01786090b161234438800d011e08ec10a80b3188e05f4163830913d6286c1468c38833f00840cf850912e6049c273800d0a063b5c047855307a60124586858b09660d8c6b88c47016605f415d80e70c51067e0cc83ce804314240a3802106be0e02010c021033e00840de850903b60bfc47d80490a1225cc6e984e70aa60f4c31a89a30336311c6b88d2916c234bc6508bc3035634b20edc19b06c506f64b98127004332446b78020824f067c1e7802f026225dc6208126833f18941e74153801a26720a3c30300160c02097c24503e6076a092c00d05d226c2087c1f316b504360fa897480a3015c028823e8207293c4e281d7124103b62e6863d08620f9c767820e81572384471402780160c0c283802681533a941a7825b16fd009e0f2800b06061614076800b166e00a40f68027185202a40c7848d094212da013c0a9031e02ac1a38027021e0064078868481db002c1818f0100160c0c2c281030526002c181810d0aae067c08182990c72040c149810d00160c0c2ab80ed00ae160c72940ed81da051c08182990092) (q (ReplayFast.packedGroup 6 0x91471e8e7f18c217d4647406f8082011403c806f00860012037cd0103fa2dc2021c2df008501b615387a0808b0b7c1a48039008735ec6568053008235ac0fc8b2280830b7c02180410071010e16f812500860abc02180451d4a01b458a823900dd01b602280ab00da3a940d3831880df231446382e1119101b616f81250c9207b2021c12505be010a022c12505be011410282030086334a022c2df008a19240f6801d1ad5011616f8b5f03fe2d0c021c649110901061a48da71af500462288011198e0eec6ad85911ab900e64ce81bc802b1f243f081b30f61004e03e8b49002a004c67b80870082309c0228cf30072109c0218cfb07c601b41df8cf9087e31540618165068a01ba036c04319f600e40208c2700fa2d2400a807101da36042d7806c80e300e40228cf30082309c67c8ec100e500e601c8c9700f601c40ac407b808a33cc03e8b490072325c1df807a80e300546bb801f00fa2d2401c8c97155601c424b81bb17ad01c6033801319ee0f8c038804519e60db42d4863b0792125441a4071802a35dc00f804519e6004c67b8aab07ae012c5eb404580fa043200ac07d155600e464b8015169201143a18e3717ae04d40e8823b011d01160208c27008a004c67b8cf51cb2191c2d9806d85ae23aa00ac0150072325c25a84ad096633ec0368039192e05ac0098cf70082309c088810b17723afc74080d319020a74236832c80db00e464b84b5002a2aac0368039192e00540b5818f008239dc25a85d30966309c75f810080db0224020873119f200e464b816b0026309c0c7811119ba185c6cf8e7719021c6429a84571276045c48240458072325c25a8cf519f210a4022401580fa01b40208c271692005462a80c3002633dc67a836f07c2021c67e804319f6059410785cf0bae193c32383cb075a148c037c2d71bb901b662a8cf50072325c2188cfb085a12ac67c40158082309c62a80c3002633dc67a83e10072325c0368cf307ae2f5c2e88743002a0562036cc5519ea01b45eb834f002633dc1af82db19f101b601c8c97155638dc74d404b96aa027201fc3d7074500e61af8cf9009633cc0098cf70082309c02280711902021c1f1815b068a00e45a4803f00da11ac676817f0ba23a3a036ccf90082309c0098cf7008a012c67980711902021c1f1815b068a00e45a4836d155600fc03781d30cf2193c036406f82e2124c0098aab084e10a47798cf51aee0ed41bd8ef71a6e20e4037406d87920f5c0364071818a04dc2368deb176e057a025c34b16920174025801319ee01141f1815b010e0d1412d404b8082309c09a813d1d362f5a01fc041184e33e4205801319ee3154061803e808f01746d6816c808b33ec021caab1ae100fe04a83d70d6500e602e83bf017636b409c40138072325c0018aab0232004a01cc4b50005005610784310bae191c7304003808200fc5eb8039008a010c00180f919e5000e023813500860de40018c81002a33ec0b08041184e031467c8deb0b8e176408d846b079d011e01f8bd71d1600e2021c03f17ae00e4022809d002a33ec67c8cf50072010461380031902031409a804701a100e600a8cfb078a2d2416b8038802b010461380031902031401f8bd719f2012c67980150142027c7718135003e2d246f581a5079e171c051846b1c9500560208c27009633cc021800319020314041803f17ae33e411380b5003e011402783cf07a22d2465b846b0a1a01741df84ff192e01c4120821519ce065410885ff002a0dac0a18cf4816b012c679803f17ae027409a80b5192e051415d40b58082309c67c8003190203146f585cb019d012e55584770b15000e5558003007e2f5c0258cfb19f201046138d6f1b060f3c6798cf506d2102c1dc81de809711f40ba822d07a600bc00f84cf02663a9c04f403f99f201046138091007e02d464b80b7027a012c67d80b9190211f46b78cf3081605540718c5482ab3a3c72a40b9816a325c0208c27027a33e40628155019e172c6f580b919e6179c6b785db0761033e2f480ce816b0f1403e80b502b1012e1e280b50082309c67c8aab016e056c09e8183009617a4679864108f2046467a40b5969202d401c41439556046669e8d82812b17445eb4039807233da039c40b104d00e65a4810d19f20104613803919e60efc20580730b5216bc31e866d08f2025422e410d9692046465b8ceb021a33f405e8249001216c430885a504ca2f5c113890082332aac273858b01ff12341c940f986e60e146c140ed8082309c213843f01fe3152047cb49196e33ac08685e280f712d467c401399ea2aac03d8013169212a467d808f00db2f5c5aa8e8a802701ec67a8041184e01b405d80f90b5216bc31e85eb023204d409e8bd7013a393c74d80a1003e11f4679874307a233ec009836b01da0e9c62a842702e23a2477986e304321a6208cc4a90306056c67d40f981760104613803900da1804039874306e6313c086407b99ea05fc0208c271902031409b815500f62d2401c80bb01f217a42f38df50bb601cc08d80cd0e8503e60bf8cf500f62d2405d8041184e32040aa8137030501ee6408041095233ec257807b17ae01140a5809c817301046138137018a33e405c8deb169203460258cf2819f33ac0aa80bf0305012e1b9804b0b3502e60208c27017202ec62581a519f633cc73e8d6f19ea) (ReplayFast.packedGroup 6 0x187405684090e761e846cf8b228187000c3d88e790ada1eac05a80190ab215bc2b885730f661eb43d084bb07de127a05bc0b701ba030c3d686f1006e154405b80b516aa3caa061c03700061ec43d480c30f560d6425d80b88187074405b80b51cf23caa05bc0b70f52000c3d887b3097617c473c87aa8173141c3d940b78a0e00da05ac00b164502ae3b68c86814722140c9409d89921572045c2350f4500ee01d853281130ffc190406984ea022c70c86dd04b901662078066808f0e240db8c65080500a617b857304e6155c1148f0b053d00960db83f0803300643ed87e90fb2000c3f080290fc600943ee87d71932342c2f640198fb21f5c3f48003091a1f840148c590fc61f9c2b184bb0bda03f434087dd00321a341d284db09e21f440eb879e8053316428387e6804b1f8462c87e70fae17b434486590d021a3430f87db071a154438a846505be1e7c2ca87d51b3e1f440e7897b0fa61f942c5848f03461e0457a87b880330a243f4401184120e72001c5531a7a000c28480111406000c73c802512e600440058029001a0062014c0031cf200944b9801100161f9452d80198d8e1f942c98a45020e2882008c02500b2066c00887930032011c03440198052006437f81c8808f1adc1c040118336011c012805912e6374c008839f1cf2140c03e80030112366404e80a3037e2ddc6ea40a380b2139c2848c9f059e04c45788763052a18a41b382df1216164c0fd8985129e07944ec409d8f260092044c19b004a01a61b18380808f009473c89730dda25cc0128e790a06011c33186570d361014034859307b222e2034c3871156229454088a6808f011c20283871c21011e2c985c31195009673c85030a12000c433804712e6009445f88ad115222c445b8089070e223c34e80658cb20f62012c5090006140c73c8867008e01a404e886b004a28ec48b8129137d00960128237070e0f1c4848315136d009601280a30206271419880650b2a1a3c380861500160a3c4c940a38a4212fc1e380a2804b148425f80251242028e447851301461a7409d8de4813b142473c884b00d2000c28485031cf20044433804712e636dc04e8521097e02ac50c831b0a26045408b89a68157000c28485031cf20044433804712e601a46db809d070e002c28489730a6a2174051c3c71b0e3c1c447409d801600345288a1f14861f941d2838701be184c52589e10af209ec30b83390df622d416e40698a1220f2023c50910dd004602385031cf2142403e80690336154c1da80111af2138c00f8973013a311c05580a31632051c442836700260e043fe886703ae1ed2051c9d701563a1c0518ced03e214143af82ab0ef9028e0a38293056e385a04cc1fb0da6274a023ce790a1201f4034819b000602ac05a84b707a6123c05b805909ce374c0238b7b16fa2dcc57e80a307ae116c41b40478bee02646578d571ab235546928d4b17e2056c1f58249077e00f404080468133028c0738d1f01321d7c2b383bf19da1afc5da8c3c8133021c2fb805d1a9a2fcc6ad8cb11aba00f41eb815b04aa092448d809904be272205bc84b106620f403987b5070e2dec69282011a96139c66f40b58aa6311a055c12500160112051c82b10620f1c412409f902a16544264095891a118425b4089917e22dc1e388ac80e71d2c43540698aa635c2010c593035500466bc8d6d06fa13a2001c003003e154c0e18eb6800735ac00185090022076a001c0030986390475b8e0d033239e46f040038022142428180030aa62d540758eb712ee34f473c8b45079e03dc0228833048e20ac3eb882710060a0429c40118a12000c0088069160900460cd8b050a12140c00184c3076a154c2478487091a01cc7208eb7122a35bc72783cf168a1294274802f012a114401080890162086c096809f001a09cc0f38011058e039a008c2d305320c2414a80110f35027e2bd851101561b3c304409584b2130c27485090a06000c1da8e510aa602547898349038a003418280e6812b0d0c188857b03cd02266b784e91c9e24542848553004203ac789887319da0c5c2bd82d305320c2410f85c90022078c09e879a804300c46b784e90a12154c312819f024e05f401040738a120d9c1b180730d4a3902039c341028d000e03980031d6e35841e78977033101ee19e836280e7000c26185530a0625cc19b84e900e615e406c8e411d6e3b5c78781090a9e1a940cf40738a06000c2a98e411d6e01dc6b080210d4a311c0bd400380e601ec75b850309861e547288267038e1424005807709ce02541a481251ad60c0c00180e7011207740474095869204946b58e4700260224002808f92662d82044c34901562d846948d2b0776242a03dc0730a12130c02c84e9001601ec1a489a30cfe04941a5830303ed01ee26184e90aa609cc5d2876480e724bc2618f21091a002c0398ec31bb213a2039c2750382154c72884c3038e0ebc1338f2100f601cc439831f04b20222039c07b0986394413381c71e421234243892f19da01cc2248d831d6d022607084af00ee112203dc4a51e4101ce08f8e47195901c62a982cc802b152c00a406f860a0b52036c56507de1c3a01cc00d0071011600688d10d7a1f9a021c509177d0106022804105be010c03780ab00e22dc4702806c80e30114020804300de02ac6808d1d00e20d5c3d24071817a)))) (q (q (ReplayFast.packedGroup 6 0xfd45d6807109ca08f40d740519c3a0184231805b0af20fd42aa841d06ea01441cb406188c6016c4b18ec11b4a2eb41aa853080b7110413f827d04e6155437f80330de22d544af4043817a0914318812e804b29fc2c54001815615445aa85070002109c1da80b905f6000416f8d9f004a078400c805910761fec423826d070e115444f4025806e00046cf807d00b200941d28a55008607b40eb8b4f04761ae2012c0b900fa00dc00082fb1b3e154400c8059074a160c02181d700c20eac0128e6708a201941f6832f18fe015e001886480871fc41e087f2800300dc2838000804b358c47f82c480033c0405c82fb1b3e019c00080dd00b60094024804300ae3b040f082471e5e075c076806080af139c02b82568087374c012c07b01ba009474d8ec0804b010c02d80b900f60bec6cf81e1048e3cbc07d85710172174417d82df1b3e15440eb856b011a0d8c1918db300320ac420080d30c42188c2a780250d2612e45df84f109c20e7c030408d9d1a3732021c571017201ec06e82fb015a078400c80430d1e00945df875d1d3613a2021c0b905f615c406e80ad03c2367c00c8f2d0ad609b40eb82df011a0d8c19182b30c420094021408d8ae202e417d80dd015a078405c82fb0a1204040688bbe80f708fc06e857101720bec6cf807b015a3cdc00c80a30c322304796407b8172367c07b85511b3e02e417d857100b601ec0578bb9011a0374016801b005e034c07589551ad6241c36b835d09860b0453d85b7014102be06e80f9016200b400d802f080203ac1118d6b1e6e091c0578d790a9e088426183bd07722efc53d89da81632ee46e6810b1b6602c402c80651c3e01f422182c1019602d203dc57101720bec16f8d9f00f62ee407180f900ca03dc06e857101d63cdc077801881d71004017801b01d63b0207cc54d01a60a146bc86ba81c70c7c333831c80f703742b880b905f60b7c0568f37003203bc032807b04d6038c4b2407b8ae202e42a88bd500f60c7c04485bd0a9e0ff46b240ef9602038e30c80a38d0e028a056c3f51d8235b422640a383c23044021405b81720bec16f8d9f1ac623fc0f683ab110a07bc00e802d006206a418c80b10136042c0518c3118d2078479b851b1092006428a80648003019c2b88f0101720bec16f8d9f00b6358c47f81ed075622140f7801d005a00c410e83190162042c6bc844d08920fb41fe84930136028c000801900ca1dfc23787c6813708e404d405b80ce15c478080b905f6367c2a880ef00b602b435d844d01a603e2056c4011b3e02e470e80f701c5016e6cf80b90ae20bec056807d00b504062b88d9f0aa2129c12840f98d76392454740ef9e0202e417d80f900fa03ba07cc95f1af103de6e68db306c503be05c82fb00b603b66bc850906b5033e31582770569032e189878281870ef402c40ad819e03ca033c3b51b3e02e416f87f510a615ac17d801903ae03dc06180cb00ce02b403e806081970c8c3fa8d6311fe216418c80ec815b02e416f82fb00323c046cf87f501ee1bf430c86930d0e214c2b581d701860e0c3078851015a19fc42c897b10a902b605c834b1b3e1fd403382fb015a032c58483bd1855032e191895f00aa03bc42c80cb065e1a9c03240ad8aa230b42c180ac81ef02e4780878f05f6006406f80ab108103b6197806481d71c74270839681c7129422440e1951e07aa030c2a900c20efc1de8d028173154405c405b80b609e410081fb1831036602480791d7903461cf8f3a819f0fd416440c789f62212062c2bf10f5030e13686c480cb030c03288010b2a203a032c03700062024283880b00b2002c00c8065036e2014772895b0d16201c30e871508060be43f5406580ca000c404406580ca030e4068593101d019600c880f0b2a200426d85070fd6202c01b84bb080606dc386403980b200e470e8287091e123424388ef0f823cdc3e187c71b0e198c34385ed0a0e1f2a01cc551050e019416f8039017335cc1b3406580ca02ae2468e1c80cb15445aa803700b206dc26a839311de0a1c079850700ca30dc610858500920d6c61f8b0f077a35e461e406580ca0a1c4a9859518d1019602c80b9006e06dc2a88d3d11de030c05587970f161e445f280650d11030e47781b7106e092c02388050ac21fca05cc037036e135414381a311de02e4055824b100902ae06f80aa8173092c3c240ab836e0a44063828d0c35016606188311e4e20cc2a880b9105a20d42ca881100162d5400c80590f7e39e469e81a303ea209c12384dd1056184c4014059817220d42ca8811001600644168f27106606e402c87ef018a1c5428382df015620ba062ce791e4e20cc05c88350a0e20bc03385951022002c00c80590fde09b42a88b55105a209c12383ef0499016641a859510223c9c419855116aa1e2400580190ac20be46cf84db10061c54229882704de0162061c83517f202e44168037133215440058019036e030c401856116aa39e43f78789104e09b40f940c3817220b401b800b003206dc0fa852a817314244cc40b7836e36f2050c07d1e6e072c05084850a6a141c05b8b3f199e2f440f48915197207ec01b40b789ba2efa05ac0af04420ef45a5810f167902b602a895f01de0c944a14037806e02e405b84530186161c16f80030f6239e42b687ab0f5202d400c84bb04d21a04344868b0cca) (q (ReplayFast.packedGroup 6 0x2c2ab802b005a0d342fe803300aa0a82016c01b06e200b4365402b8d96155c2ad89a0803b006c00e83710aae35e46bb83cd07ea10ba00dc01b005e155c1be801f04e600ac018863706f6132c1da402d805a35e200dcd771af2006c016c2730aae35f422184fb1e3d006e005834d068601b46bc8d7704e6155c025801b006a05cc022804d00e600b42668ba5194501360058092808b00d41d9800b069a006c6bc8d7704e6155c06b84f3075d00d6036804b00160d341a18d791aee00d402282990baa035c2478d3e808b036c30184b3029d00d601a800b069a01b40258e65003635e403e8d770e5a09cc2ab8045090613cc443403584e6155c01a404585ee002c026401b801601b4139804b0e5a35dc6bc82bd057e0d341a1801b008a399403e82f70aae0b4402782990099013e2428022809b033c6ba404581d203540ce84b30291006e00d801d069a05cc651812b091601140a884ad096a3ce2025c00b069a0d0c139804d02e6012c00d804f01aa04aa025c557009501ce1d784c103990136005834d068635e46bb82730aae01cc03f804d053217541d78225013501fe17b800b1aee01cc1a680db0066013c4fc40738aae0074025406d823a35e46bb855704e61c8c22186ae808301fc005806d05d6008c03682e700e6206c16f850700b2020c02084650b0d020e40e881706ee1a3c34185ed1025010603682e705be01fc00685470ae2160414e80411cf224f2040c389083501ce03682eb0a12008a036c08300da01cc00c406d81060204006806d0b2625aa041c08100160034782407f99ae01fc00c4081801a1ffa036c2f100d901fe036807382a60004171800d05be1c5423387f50fe61fbc284859d0ff101b6171828a808b15241fe8500806b0b4427b40239cf20214425802300fe20f43cc808110d60064041889c8047000c41e886300460e2441940238046037432a8821031a01fc00c8045006a0454091806506ce380416f830a806b011401a83f7010210ec24084a917e90116040886b10c61954410818d091e20f40398045029a024409f4045810200d44318655104206344358115008a294c3394045810201cc42e883d10d6359c23883f30926025442b403580460374431865510420634247883d010221ac425838d006a02440a68115008a21746c38d9714ad011632a8821031a123c01a8091029a218c41e884b071a01fc0118d2701ba020443584bd0032048c437806504de01b442b83d11d0100d6011807f1a4e0e6c431883d10960e3406e86551042063409a804501020064043812116d63a8c07a8bc515f62f4401a81b7030d021e41e808110ba01cc1ee8d86804702044358863097a1954410818d091e20f46c4814b01220454011808d03a2212c1c6809710ba01cc043409780ca1954410818d008a020443780971d020f440188b78812f20f4425807f0032215c1f785650b42194c1ef408d8caa2084247818d029604546c48091107a02044358c7910ba01cc04381d11095021e1c68ed114ad008e32a8821091e06340a581151b120244040886b10c612f441e807f00321f34072820d00ca31e4011807308a6163444c842506a102160018862808b06c403f8019010e1a2c30e8045010a01fc0468e790a69023604386811b2a20f404280dd0caa2084040886b091e06340a58c79022a21740e88a571095021e0018863036202045f2886a810b0204435800310c606c403f80190cb608c2022c065008a37fa041c1b70f6902060018863107a1954410807f003202040068209006e01940db84df00b102063fe883d0006218c03f8019006e011c02c407f90de1654005882080f701ec2cb807b0006021c03d807f011a02042c9877880ff023403f807b01060214050839d002200342c987490c4e002c3a0408d800601ec03f808d036201fc03d85931ce6028404b8740814301ec2c980030ee9025e0db807b0b261cda046c39d010f164c3ba408197ca3ad4750407f80f6164c3ac407b8e0e000c04b807b01420294046859500f6020c04380810eaa01fc051408d811a154403d8083010e020423a86750cae162c24685950eaa3b1c3a740a580f616543a640a3811a01ec3a7805b0ea102862ca875280b7123402d40979b1a023603d87570b2a1dea03fc473071a3b4203dc07b1e0201ec005807f0032000422985511a7a1b3463a86f280ff01ec00084670dd501ee046807b0eee3a8434e807f1cf21d9a03dc0970e7201ec39f873301020214790848d0ece01fc3038233036a023203dc0970e72028403d87170106021c040858b1a7a12343b785df0ecd028604080850aae15542a9873f0ece1dcc03f86071639025e73c876700fe18b405087470ec2021c0408ea7012e12e426181b10ee60e342c640a181060214596830d061e1cfc1918271014a1d1203fc07b0e2e020c04380810bc219dc0a084730e7e24e43b7407b81461ddc5aa853d01421cfc700848f031a01fc1b382df0d6e1d1c03d80dd0a321ba405940a381421cfc700848f00061dcc750869f0c5e2cb43a3833d0676162c2a086ac8143021c040855704261d9c3b080a10ca60f6a050c083010e36542398d3d0edd0236001877280f73aec596407184ea02a2033c00d0afe2564296870c80c30cfc292405b960a03f2028c0510aaa016c1fa8ef7119a1c12028c8cd0a160144030846300b6) (ReplayFast.packedGroup 6 0x1c6b94025800e153a010c0070b15007e1c880588013001c5aa8008802f007401340098012005a007c38b00b10026010800900b2000423384530ac2003400f85090032216c0328843001e1e42004c009000600a40128a4d004a27144908059008e28aa014c01f004a00244c94025803e00640008465109e000422980250f221fdc1368509081e216c0dc8038804b0004233884280430024011401f8016005e027885e8013164c42f400780fa001c2a985510aae01640048021077e005c0128179088a39f46bb8e2900da00c4017801f155a3a541b0811303f62a9446e8925054a06e40214017802e0082012c0090106002402c8021077e154c2aa8393151a001c2568a9b02ae01b456d8249017a114c29d8427093616ac56a83e5013200ac01d8aad054a031c5524021801200840428a608043002402c85530aa215540308a6d00420d84248402194d2002422980fb14ee092402f80070a76109c2568055093629942d580bf02ae29c41f2802d15e600fc060802114c50026012800914e50096003802509522b02012c0bd000e005c02e853b095a12a401a8a9f084e11145758a910492055c02a849b0b562b8c1f28af3005a011454a80c1004304d4096401780b2154c2aa8393002e002625480078aa615540038059004200241c9801784c20efc1de8ad2801300cc010801700b2002400385890aa6155425b839300520efc0418589096e14ec2a085510aae14fc213844b00aa062454180c5019200946e085ef031a01ba014c0bd00ba14ec29f8aeb04920fac01a84270896031456881670b22126401440358aa615541c98ad71c5217145584033804201642a9855515820e4c03640218aaa154c1c98009096a005c00380330042016454c83bb153a154c2a885550a1606b427d8694804301641dd85530aa21554248806b02b6154c2a880590aaa12441dd845305be01742ab802115c209241f580450032137403340218aa6155401e802107d60f8c57380750b8a2ad2010c15b006a00841248243156a018c55c402182b602ec02e85510aae0082035c15b0176017455f8ac507d601ac01485eb0b2e01ea035cac504a6093c5548ab700c713ec48a403380660fac56d4033896a2a6c56d815b157a02f402e85510aae0924010c0210bca01ec1a98304802f016400480070aa6155400b8a9300662ba4039808715bd00ce02c80070aa61554019401780b2154c2aa801715d200ce1df807e802f2b0c2a98551002e07ec2858ab309f6022c56f4017896a2a840ab8ac315da092405e80590aa2155c0308ad9007a0eec019801715be0f941a98ae51dae38fc03a84eb084e2acc713852880c3154c2aa8392804b15542ab80f28013018455d8009000e154c2aa8059004a0e4c56383bb159210fc71485c5002500960128589096d009600380610aa6155402c84b507262b2c1df8ac6801301840044017817a16b2004c53b0a7e018c2258007002e109c5458abb02ca2b3c12483eb00ba2aec05e80210b5200a46c085890012314404c8aa3004a01ac0094017959a154c2aa8393096a005c56c408b8aa6155402c8087877601fe1c98ad880c7020c2a8855500c211a456540078a7614fc003806314e6112c04140638aa215540318468802f0d9c00b406388a6001c2a985510aaa155c2cf839f00b20e4c0308a6d14d61944180804b055a0f0a003ca750aa215540428a7308d2109c21f8a6f07ce018c53485530aa2155425a839314ca29b40ad836b14ee001c320807f0759021653485510aaa155c04184270312297c0648b6b1dfe297411f8a67045e098a041c5510aaa0c2203fc4eb0a1501ee0ad818480e715442aa843f08d101b653483bf1579005e2a985510aaa155c00b8191071a0bba035c0531e69019e29b884480c3155c2a985510116008a02ac5891e463c92028c041006d013e2ca8818809b234c4a8896680970e042c9804b009a1bfc0c580510dfe000c00682f5020a038443c806106c638046b984b505050136001800b001a0b92025c361001a012c2c9857f0abe002c4c88067036e247a025c0031db1011603d825a807701ec01d403f80f6371201ac07b032d001e03d8006806701ec48d402d80f60762015c07b191500a603d80a6804301ec2dd401d80b2006e2ab8c4700520bdc005801b009201e44fc401b8052007417b802d00362dd40108022803700a417b801b0532013a00dc02905ee002c4fc801d0c7200b400d802905ee155c2c58d3d1ae212cc68f848f1ba600ac3af856719da033a015c07b00ba007400d802b1a9a30fc6a88bed1aa6056c1f3813d0492096a016c029003a0bdc00d8033006a18e401682730aae000c2c58d3d0a1635c4259848f0aee374c0b7803f16fa2cc457e8b11027a1d7a01fc3bf1962310c5f98d5b1aaa056c01f403380520bdc01980358532000c73c84850ca100ce1dc83bb00520bdc016855716aa2c4c6e98aff00f6018c2ab858b1ae212cc5c28b5f170600ac12483e9017e056c09e8dc4805b002c4fc402b803a006c03e821e8053007406c800d0036155c62380e6803b00a4281801c8053007401482730aee155c1ba802b04e60074014867d054100ae1cd82a0805315dc139855706ea1ac200ec02b005225cc00e402b805600a628582f700523694035402b84e62c5a00ec5570b1610746ec401b803a006c1b8872d04e6))) (q (ReplayFast.packedGroup 5 0x13ac2768045009e32f466d89150052240428d8cd317a602743e2400d844e007400c80030b2a00340344013966a13b45a040118a42165403140018b2a00040018013000e00dc152800500b201b40348065001e0172000c595006614843f2800300920a942b184eb00a6000401f8027042e068c0f6806b0022005c021802d0c4634043498f3b018601f45a5403f80060a942758227007e11640da81cb008a013c061806f005a016465e8cdb177607b2019c287054a00ca014c2c30051017e15c802880a301cc014404d80a20a42005c01d001500ce0198029805a00a201cc595006900a6028807d005201d41da80390006008607f8020807300e402f402980e200a201cc03916ca012c6984039808e030c5b1400180020132006c03900190016000800480f30004193407598020032039c583001901c62b7800c80df000440b406d80022052035c001069101a6000881a80cf00043c340638002207a02dc0011045014e00088d2809300044bc40418002207201ac0010fd900ce00082fc8053161c0064027800224b200bc00112dd0046000802680131234008805b0011004e00b8012804f16544be401b813e000600680010b0a009c1b3400b8016006a009c013004b002c00e80070009004e00580128047008c0128b6f00963522012c047009e2dc2011cd4716da030c6a24013803a004c00dc0070691004e00e801b006e00340208507110a004c024802280370034283801d001635ec002800b00fa00746bd83490d86006c01b4007801a141c017800d04ea001c2c2829b195a014c2c0800b003a00a401a8025006601a401084d3083203c201ac549082e00d2014c00d04ea161414d8cad00a616042718f21004a105401a400784ea002c00e8177001a018c2c1801704ea001c03380290891019e00685071af1018e13a829b00c639e411d40638016007403880510026018c01b82ab00ce07ec5b1804716ca00342838c010769019e5ac804b1a2d018e03c80491d850186283800c80bf2d9c699804f1a710176370804280b7250c20f405980b60032004c0110012108202ac59510d1013e1dd805880970efc02c404787720162022c3a500b100262448008808701041b2403f80822a9a01ec041040d00ee020818080470104047401b80822182006c00d004500461fb8008801b000c76c8011001a1272008ce79093a00442be8a4700961ad43418485036200441c784d68023016402586b50c2a006c08281b1007600446de80811bfe23a201dc04b0d6a36f41c5868317ca23f46de4007800e022201ac007110d00ce00381a0805f001c5aa402d800e311a015c00706e900a60038d70804f) (q (ReplayFast.packedGroup 3 0x8c6bc8d1b006207ec0f68cfe801b0184008800d00a9006e73c801e803339e403c40179cf2270200ace79147d004e73c89de80230184020800d801a015c2ca800300d200360068013003200440178cd0802700bc00c801101be16540334011803200dc69d8019006e06dc345861d0099003673c801a801312ec01d4001800200e401684eb003a00440068017000601f40e58077006e006400a800900262d040ea891500520114023803d0a3617e404e80b710a1002600e81cb00a200b402580c319b2088402f89150056147406680090725005e0068011003a00b4275800300fa00540e58b43002e01dc6704017805a) (ReplayFast.packedGroup 2 0x5001a001c00e800300c2002401b80690082019402d800100690026012800c800b0184002400180020022002c055000a000c01b800d000e007400c8595002a005c009801b00b900160068007003a00140018021001a002c03e801d006e163c0078b6d005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21424 : (runProg 6 (evenMask 217) (s21424,get4 s21424 0) p21424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h104 h112 h116 h120 h125 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s21424 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4813 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,Z5648,Z982,Z982⟩,⟨(R u121 Z2125 121),Z7059,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3524⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4921,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),Z6134,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2344 u125 125),Z7322,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3775⟩,⟨⟨(R Z517 u12 12),(R (R Z5128 u84 84) u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6731,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2665 u119 119),Z7601,(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R Z5351 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),Z6870,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z3105 116),(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4836 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R (R Z5704 u100 100) u127 127),Z1072,Z1072⟩,⟨Z2185,Z7087,Z2185,Z2185⟩,Z3574⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4989,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1339 u94 94),Z6338,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2453 u103 103) u127 127),Z7444,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3818⟩,⟨⟨Z632,(R Z5170 u84 84),Z632,Z632⟩,⟨(R Z1499 u125 125),Z6760,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2836,(R Z7708 u88 88),Z2836,Z2836⟩,(R (R Z4146 u84 84) u102 102)⟩,⟨⟨(R u65 Z845 65),(R Z5417 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,Z6898,Z1770,Z1770⟩,Z3321,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4859 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R Z5782 u127 127),Z1129,Z1129⟩,⟨Z2225,Z7149,Z2225,Z2225⟩,Z3645⟩,⟨⟨Z387,(R Z5053 u127 127),Z387,Z387⟩,⟨Z1374,(R Z6518 u88 88),Z1374,Z1374⟩,⟨(R u121 Z2535 121),Z7503,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3875⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5245,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1585,Z6799,Z1585,Z1585⟩,⟨(R u121 Z2953 121),Z7763,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4311 u127 127)⟩,⟨⟨Z899,(R Z5472 u127 127),Z899,Z899⟩,⟨(R (R Z1839 u40 40) u52 52),Z6936,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,Z3386,(R (R (R Z4773 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4889 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1194,Z5962,Z1194,Z1194⟩,⟨(R u112 Z2269 112),Z7261,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3710⟩,⟨⟨(R Z461 u12 12),(R Z5088 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1395,(R Z6650 u119 119),Z1395,Z1395⟩,⟨(R u116 Z2589 116),Z7548,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),Z5308,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6839,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z3022 57),(R Z7839 u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4547 u102 102)⟩,⟨⟨Z943,Z5582,Z943,Z943⟩,⟨(R u7 Z1990 7),(R Z6983 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3456,(R (R Z4793 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4820 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R (R Z5662 u100 100) u102 102) u127 127),Z1023,Z1023⟩,⟨Z2140,Z7068,Z2140,Z2140⟩,Z3534⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4936 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1290,Z6158,Z1290,Z1290⟩,⟨(R u126 Z2380 126),(R Z7332 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3782⟩,⟨⟨Z538,(R (R Z5136 u84 84) u100 100),Z538,Z538⟩,⟨Z1461,Z6735,Z1461,Z1461⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7614,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩,⟨⟨(R u112 Z788 112),(R Z5371 u102 102),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1724,Z6885,Z1724,Z1724⟩,(R u126 Z3205 126),(R (R (R Z4739 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R (R Z5716 u102 102) u127 127),Z1077,Z1077⟩,⟨Z2194,Z7098,Z2194,Z2194⟩,Z3593⟩,⟨⟨(R u71 Z324 71),(R Z5000 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1347,(R Z6406 u88 88),Z1347,Z1347⟩,⟨(R u112 (R u104 Z2485 104) 112),Z7461,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3830⟩,⟨⟨Z644,(R (R Z5189 u84 84) u127 127),Z644,Z644⟩,⟨Z1560,Z6770,Z1560,Z1560⟩,⟨(R Z2850 u56 56),Z7733,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4160 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5431 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z6918,Z1788,Z1788⟩,Z3351,(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4864 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),Z5794,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2237,Z7173,Z2237,Z2237⟩,Z3653⟩,⟨⟨(R u65 Z415 65),(R Z5060 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,Z6542,Z1378,Z1378⟩,⟨(R u121 Z2544 121),(R Z7511 u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z3931 u102 102)⟩,⟨⟨(R Z699 u94 94),(R Z5249 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1601 u127 127),Z6808,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2961 121),Z7778,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4419 u127 127)⟩,⟨⟨(R Z911 u84 84),(R Z5498 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1893,Z6942,Z1893,Z1893⟩,Z3413,(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5986 u88 88),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7293,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3716⟩,⟨⟨Z483,(R Z5098 u84 84),Z483,Z483⟩,⟨Z1401,Z6690,Z1401,Z1401⟩,⟨(R Z2611 u118 118),Z7572,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5316 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z6845,Z1659,Z1659⟩,(R u57 Z3032 57),Z4602⟩,⟨⟨(R Z964 u84 84),(R (R Z5597 u100 100) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z7009,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3471,(R (R (R Z4798 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,(R Z5675 u100 100),Z1046,Z1046⟩,⟨(R (R Z2161 u46 46) u58 58),Z7073,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3550⟩,⟨⟨Z247,(R Z4951 u127 127),Z247,Z247⟩,⟨(R (R Z1314 u30 30) u58 58),Z6218,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 Z2393 126),Z7373,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3787⟩,⟨⟨(R Z544 u76 76),(R (R Z5146 u84 84) u102 102),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1484,Z6741,Z1484,Z1484⟩,⟨Z2735,Z7654,Z2735,Z2735⟩,Z4092⟩,⟨⟨Z811,(R Z5389 u127 127),Z811,Z811⟩,⟨Z1758,Z6889,Z1758,Z1758⟩,Z3231,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5746 u102 102) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2207,(R Z7119 u88 88),Z2207,Z2207⟩,Z3606⟩,⟨⟨(R u71 Z330 71),Z5019,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1362,Z6434,Z1362,Z1362⟩,⟨(R u112 Z2493 112),Z7470,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3854⟩,⟨⟨Z650,Z5202,Z650,Z650⟩,⟨Z1574,Z6786,Z1574,Z1574⟩,⟨(R u57 Z2941 57),Z7741,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4182 u84 84)⟩,⟨⟨Z864,Z5439,Z864,Z864⟩,⟨(R (R Z1813 u100 100) u103 103),Z6922,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3357,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4870 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),Z5833,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,Z7195,Z2241,Z2241⟩,Z3670⟩,⟨⟨(R u65 Z424 65),(R (R Z5072 u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,Z6586,Z1387,Z1387⟩,⟨(R u121 Z2551 121),(R Z7515 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z704 u94 94),(R Z5266 u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1605 u127 127),Z6814,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7812,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4435⟩,⟨⟨Z915,Z5511,Z915,Z915⟩,⟨(R (R Z1920 u102 102) u103 103),Z6951,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z3425,(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4904 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1248 57),Z6006,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7298,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3733⟩,⟨⟨(R Z488 u76 76),(R (R Z5114 u84 84) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1409,Z6715,Z1409,Z1409⟩,⟨(R Z2637 u52 52),Z7588,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4016 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z5339 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z6852,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z3047 121),(R Z4648 u127 127)⟩,⟨⟨Z969,Z5615,Z969,Z969⟩,⟨(R u57 Z2089 57),Z7016,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3501,(R (R (R Z4802 u12 12) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4830 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1058,(R Z5685 u100 100),Z1058,Z1058⟩,⟨Z2175,Z7082,Z2175,Z2175⟩,Z3568⟩,⟨⟨Z270,(R Z4965 u127 127),Z270,Z270⟩,⟨Z1328,(R Z6306 u88 88),Z1328,Z1328⟩,⟨(R Z2426 u48 48),Z7416,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3805⟩,⟨⟨Z620,(R (R Z5156 u84 84) u127 127),Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),Z6748,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7693 u88 88),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u1 Z825 1),(R Z5407 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1762 u100 100),Z6893,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u64 (R (R Z3289 u48 48) u56 56) 64),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4853 u12 12) u76 76) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z5759,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2220,Z7133,Z2220,Z2220⟩,Z3613⟩,⟨⟨(R u7 Z337 7),(R Z5035 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R Z6490 u119 119),Z1369,Z1369⟩,⟨Z2507,Z7493,Z2507,Z2507⟩,Z3863⟩,⟨⟨Z654,Z5220,Z654,Z654⟩,⟨Z1580,(R Z6795 u88 88),Z1580,Z1580⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7750,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4247⟩,⟨⟨Z882,(R (R Z5453 u100 100) u127 127),Z882,Z882⟩,⟨Z1820,Z6928,Z1820,Z1820⟩,Z3375,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4875 u12 12) u76 76) u127 127),Z87,Z87⟩,⟨(R u71 Z1169 71),(R Z5862 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2250,Z7223,Z2250,Z2250⟩,Z3677⟩,⟨⟨(R u65 Z431 65),(R Z5079 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z6618,Z1391,Z1391⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7539,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z5290,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z6829 u88 88),Z1614,Z1614⟩,⟨Z3018,(R Z7822 u119 119),Z3018,Z3018⟩,(R Z4467 u127 127)⟩,⟨⟨Z928,(R (R Z5531 u100 100) u127 127),Z928,Z928⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6967,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3441,(R (R (R Z4788 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4911 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1271 121),Z6030,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2330,Z7308,Z2330,Z2330⟩,Z3752⟩,⟨⟨(R Z492 u76 76),(R Z5122 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1427,(R Z6720 u88 88),Z1427,Z1427⟩,⟨(R u116 Z2648 116),Z7593,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),Z5346,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z6862 u119 119),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z3060 121),(R Z4719 u127 127)⟩,⟨⟨Z975,(R Z5631 u127 127),Z975,Z975⟩,⟨(R u121 Z2117 121),Z7054,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3509,(R (R Z4807 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z984,(R Z5649 u127 127),Z984,Z984⟩,⟨(R u121 Z2126 121),Z7060,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3525⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4922,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),Z6138,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2345 u125 125),Z7324,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3776⟩,⟨⟨(R Z518 u12 12),(R (R Z5129 u84 84) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6732,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7605,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5354 u100 100),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1712,Z6878,Z1712,Z1712⟩,(R u116 Z3106 116),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1074,(R (R Z5707 u100 100) u127 127),Z1074,Z1074⟩,⟨Z2186,Z7091,Z2186,Z2186⟩,Z3577⟩,⟨⟨(R u7 Z304 7),(R Z4990 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1340 u94 94),Z6362,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2481 112),Z7449,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3823⟩,⟨⟨Z635,(R (R Z5171 u84 84) u127 127),Z635,Z635⟩,⟨Z1553,Z6764,Z1553,Z1553⟩,⟨Z2838,(R Z7709 u88 88),Z2838,Z2838⟩,(R (R Z4148 u84 84) u102 102)⟩,⟨⟨(R u65 Z847 65),(R Z5419 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,(R Z6900 u119 119),Z1771,Z1771⟩,Z3322,(R (R (R Z4754 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4860 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),Z5784,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2230,Z7154,Z2230,Z2230⟩,Z3647⟩,⟨⟨(R u1 Z389 1),(R Z5056 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R Z6522 u88 88),Z1375,Z1375⟩,⟨(R u121 Z2538 121),Z7504,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3881⟩,⟨⟨Z679,(R Z5246 u127 127),Z679,Z679⟩,⟨Z1590,Z6802,Z1590,Z1590⟩,⟨(R u121 Z2955 121),(R Z7765 u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4348⟩,⟨⟨Z907,(R Z5480 u127 127),Z907,Z907⟩,⟨(R (R Z1843 u40 40) u52 52),Z6937,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,Z3388,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4892 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1203,Z5966,Z1203,Z1203⟩,⟨Z2271,Z7269,Z2271,Z2271⟩,Z3712⟩,⟨⟨(R Z462 u12 12),(R Z5089 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1396,Z6658,Z1396,Z1396⟩,⟨(R u116 Z2590 116),Z7549,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5309 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z6840,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,(R u57 Z3029 57),(R (R Z4552 u102 102) u127 127)⟩,⟨⟨Z956,(R Z5586 u127 127),Z956,Z956⟩,⟨(R u7 Z1992 7),(R Z6988 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3458,(R (R Z4794 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4821 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1025,(R Z5670 u100 100),Z1025,Z1025⟩,⟨Z2151,Z7069,Z2151,Z2151⟩,Z3545⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4941 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6194,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2384 126),Z7334,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3783⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6737 u88 88),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7615,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u112 Z794 112),(R (R Z5372 u102 102) u127 127),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1726,Z6886,Z1726,Z1726⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R (R Z4740 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R Z5730 u102 102),Z1079,Z1079⟩,⟨Z2196,Z7100,Z2196,Z2196⟩,Z3594⟩,⟨⟨(R u71 Z325 71),(R (R Z5001 u100 100) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1349,Z6410,Z1349,Z1349⟩,⟨(R u112 Z2487 112),Z7464,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3833⟩,⟨⟨Z646,(R (R Z5192 u84 84) u127 127),Z646,Z646⟩,⟨Z1563,Z6771,Z1563,Z1563⟩,⟨Z2851,Z7734,Z2851,Z2851⟩,(R Z4168 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5432 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z6919,Z1790,Z1790⟩,Z3352,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4866 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),Z5812,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,Z7174,Z2238,Z2238⟩,Z3658⟩,⟨⟨(R u65 Z418 65),(R (R Z5061 u84 84) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,Z6554,Z1381,Z1381⟩,⟨(R u121 Z2547 121),(R Z7512 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R Z701 u94 94),(R Z5252 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1602 u127 127),Z6809,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2962 121),Z7797,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4420 u127 127)⟩,⟨⟨(R Z912 u84 84),(R Z5505 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1894,Z6946,Z1894,Z1894⟩,Z3415,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4899 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,Z5990,Z1235,Z1235⟩,⟨Z2295,Z7294,Z2295,Z2295⟩,Z3725⟩,⟨⟨Z485,(R (R Z5101 u84 84) u127 127),Z485,Z485⟩,⟨Z1403,(R Z6698 u119 119),Z1403,Z1403⟩,⟨Z2613,(R Z7578 u88 88),Z2613,Z2613⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),Z5325,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R Z6847 u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3033 57),Z4628⟩,⟨⟨(R Z966 u84 84),(R Z5600 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z7010,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3472,(R (R Z4799 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4827 u12 12) u76 76) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,(R Z5676 u100 100),Z1051,Z1051⟩,⟨(R (R Z2162 u46 46) u58 58),Z7074,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3563⟩,⟨⟨Z267,(R Z4954 u100 100),Z267,Z267⟩,⟨Z1316,Z6222,Z1316,Z1316⟩,⟨Z2401,Z7399,Z2401,Z2401⟩,Z3789⟩,⟨⟨Z545,(R (R (R Z5147 u84 84) u102 102) u127 127),Z545,Z545⟩,⟨Z1485,Z6744,Z1485,Z1485⟩,⟨(R (R Z2740 u54 54) u61 61),Z7656,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4100⟩,⟨⟨(R u1 Z814 1),Z5395,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6890 u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5748 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2210,(R Z7120 u88 88),Z2210,Z2210⟩,Z3609⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5020 u127 127),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1363,Z6438,Z1363,Z1363⟩,⟨(R u112 (R u104 Z2495 104) 112),Z7489,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3858⟩,⟨⟨Z651,Z5206,Z651,Z651⟩,⟨Z1576,Z6789,Z1576,Z1576⟩,⟨(R u57 Z2945 57),Z7744,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4183 u84 84)⟩,⟨⟨Z875,Z5441,Z875,Z875⟩,⟨(R (R Z1814 u100 100) u103 103),Z6923,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3359,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4871 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5837 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z7203,Z2242,Z2242⟩,Z3671⟩,⟨⟨(R u65 Z427 65),(R Z5075 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z6602,Z1388,Z1388⟩,⟨Z2556,(R Z7518 u88 88),Z2556,Z2556⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z705,(R (R Z5267 u102 102) u127 127),Z705,Z705⟩,⟨Z1606,(R Z6818 u88 88),Z1606,Z1606⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7814 u119 119),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4439⟩,⟨⟨(R Z916 u84 84),Z5519,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1921 u102 102) u103 103),Z6955,(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,Z3427,(R (R Z4785 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4905 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1265 121),Z6014,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7299,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3737⟩,⟨⟨(R Z489 u76 76),(R Z5117 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1412,Z6716,Z1412,Z1412⟩,⟨(R u116 Z2642 116),Z7589,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5341 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z6856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z3048 121),Z4687⟩,⟨⟨Z971,(R Z5616 u127 127),Z971,Z971⟩,⟨(R u57 Z2095 57),Z7018,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3503,(R (R Z4803 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4832 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,(R (R Z5686 u100 100) u127 127),Z1064,Z1064⟩,⟨Z2177,Z7083,Z2177,Z2177⟩,Z3569⟩,⟨⟨(R Z294 u72 72),(R Z4978 u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1336 u94 94),Z6318,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u112 Z2428 112),Z7427,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3806⟩,⟨⟨Z621,(R Z5157 u84 84),Z621,Z621⟩,⟨(R (R Z1496 u94 94) u125 125),Z6754,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7697 u88 88),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,(R Z4132 u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z5411 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1763 u102 102),Z6894,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z3317,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4854 u12 12) u76 76) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5766,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2222,Z7141,Z2222,Z2222⟩,Z3620⟩,⟨⟨(R u7 Z339 7),Z5045,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,(R Z6494 u88 88),Z1370,Z1370⟩,⟨(R u57 Z2509 57),Z7494,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3864⟩,⟨⟨Z657,(R Z5221 u127 127),Z657,Z657⟩,⟨Z1581,Z6796,Z1581,Z1581⟩,⟨(R u121 Z2949 121),Z7751,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4251 u127 127)⟩,⟨⟨Z888,(R Z5462 u102 102),Z888,Z888⟩,⟨Z1822,Z6932,Z1822,Z1822⟩,Z3382,(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4877 u12 12) u76 76),Z88,Z88⟩,⟨(R u71 Z1172 71),(R Z5871 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z7232,Z2256,Z2256⟩,Z3679⟩,⟨⟨Z436,(R Z5082 u84 84),Z436,Z436⟩,⟨Z1392,(R Z6626 u119 119),Z1392,Z1392⟩,⟨(R (R Z2584 u52 52) u58 58),Z7542,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5291 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1623,(R Z6830 u88 88),Z1623,Z1623⟩,⟨(R u57 Z3019 57),Z7827,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4494 u100 100)⟩,⟨⟨Z938,(R Z5532 u102 102),Z938,Z938⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6971 u88 88),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3443,(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4915 u84 84),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u121 Z1274 121),Z6074,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2334,(R Z7309 u88 88),Z2334,Z2334⟩,Z3754⟩,⟨⟨Z493,(R Z5125 u84 84),Z493,Z493⟩,⟨Z1433,Z6723,Z1433,Z1433⟩,⟨(R u116 Z2649 116),Z7594,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),Z5347,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),Z6863,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z3069 u127 127),(R Z4731 u127 127)⟩,⟨⟨Z976,Z5641,Z976,Z976⟩,⟨(R u121 Z2119 121),Z7055,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3517,(R (R Z4808 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4816 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z987,(R Z5652 u127 127),Z987,Z987⟩,⟨(R u121 Z2128 121),Z7061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3531⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4931,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1282,Z6142,Z1282,Z1282⟩,⟨(R Z2346 u125 125),Z7328,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3778⟩,⟨⟨Z519,(R (R Z5132 u84 84) u100 100),Z519,Z519⟩,⟨(R (R Z1446 u76 76) u84 84),Z6733,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u116 Z2694 116),Z7608,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5362 u100 100) u127 127),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1714,(R Z6880 u119 119),Z1714,Z1714⟩,(R u116 Z3117 116),(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4838 u12 12) u76 76) u100 100) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,(R Z5713 u102 102),Z1075,Z1075⟩,⟨Z2188,(R Z7096 u88 88),Z2188,Z2188⟩,Z3579⟩,⟨⟨(R u7 Z315 7),(R Z4994 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,Z6370,Z1341,Z1341⟩,⟨(R u112 (R u104 Z2482 104) 112),Z7454,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3824⟩,⟨⟨Z637,(R Z5181 u84 84),Z637,Z637⟩,⟨Z1554,Z6766,Z1554,Z1554⟩,⟨(R Z2848 u56 56),(R Z7712 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5421,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6901,Z1773,Z1773⟩,Z3326,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4862 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R Z5785 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,Z7155,Z2233,Z2233⟩,Z3649⟩,⟨⟨(R u1 Z392 1),(R Z5057 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R (R Z6530 u88 88) u119 119),Z1376,Z1376⟩,⟨(R u121 Z2541 121),Z7506,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3887⟩,⟨⟨Z693,(R (R Z5247 u100 100) u102 102),Z693,Z693⟩,⟨Z1591,Z6806,Z1591,Z1591⟩,⟨(R u121 Z2956 121),Z7769,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4363⟩,⟨⟨Z908,Z5486,Z908,Z908⟩,⟨Z1871,Z6938,Z1871,Z1871⟩,Z3390,(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1205 u56 56),Z5970,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u112 Z2274 112),Z7274,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3713⟩,⟨⟨Z472,(R (R Z5091 u84 84) u102 102),Z472,Z472⟩,⟨Z1398,Z6662,Z1398,Z1398⟩,⟨Z2596,(R Z7567 u88 88),Z2596,Z2596⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z5312 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6841,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R u57 Z3030 57),Z4554⟩,⟨⟨Z958,(R Z5589 u100 100),Z958,Z958⟩,⟨(R u7 Z1993 7),Z6992,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3469,(R (R Z4795 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4824 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,(R (R Z5671 u100 100) u127 127),Z1032,Z1032⟩,⟨(R (R Z2157 u46 46) u58 58),Z7070,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3546⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4946,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6202,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7353,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3784⟩,⟨⟨(R Z541 u76 76),(R (R Z5138 u84 84) u102 102),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6739,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2719,(R Z7639 u88 88),Z2719,Z2719⟩,Z4064⟩,⟨⟨(R u112 Z800 112),Z5380,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1729,Z6887,Z1729,Z1729⟩,(R u64 Z3219 64),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R Z5741 u102 102),Z1082,Z1082⟩,⟨Z2198,Z7103,Z2198,Z2198⟩,Z3595⟩,⟨⟨(R u71 Z327 71),(R Z5010 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,Z6418,Z1355,Z1355⟩,⟨(R u112 (R u104 Z2489 104) 112),Z7465,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,Z3840⟩,⟨⟨Z647,Z5195,Z647,Z647⟩,⟨Z1565,Z6772,Z1565,Z1565⟩,⟨(R u57 Z2939 57),Z7737,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4174 u84 84)⟩,⟨⟨(R u65 Z856 65),Z5433,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z6920,Z1791,Z1791⟩,Z3353,(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),Z5826,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2239,Z7175,Z2239,Z2239⟩,Z3661⟩,⟨⟨(R u65 Z421 65),(R Z5069 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z6558,Z1384,Z1384⟩,⟨(R u121 Z2548 121),(R Z7513 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R Z702 u94 94),(R Z5254 u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1603 u127 127),Z6810,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2963 121),Z7799,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4427 u102 102)⟩,⟨⟨(R Z913 u84 84),(R Z5508 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z6947,Z1897,Z1897⟩,Z3422,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4900 u12 12) u76 76) u127 127),Z141,Z141⟩,⟨(R u57 Z1239 57),Z5998,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z7295,Z2310,Z2310⟩,Z3729⟩,⟨⟨Z486,(R Z5102 u84 84),Z486,Z486⟩,⟨Z1405,(R Z6706 u119 119),Z1405,Z1405⟩,⟨Z2632,(R Z7581 u88 88),Z2632,Z2632⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z5326 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z6848,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3034 57),Z4636⟩,⟨⟨(R Z967 u84 84),(R Z5606 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z7012,Z2083,Z2083⟩,Z3489,(R (R Z4800 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4828 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1053,(R Z5678 u100 100),Z1053,Z1053⟩,⟨Z2163,Z7075,Z2163,Z2163⟩,Z3564⟩,⟨⟨Z268,(R Z4955 u102 102),Z268,Z268⟩,⟨Z1317,Z6278,Z1317,Z1317⟩,⟨Z2413,Z7404,Z2413,Z2413⟩,Z3792⟩,⟨⟨Z599,(R Z5151 u84 84),Z599,Z599⟩,⟨Z1487,Z6745,Z1487,Z1487⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7688 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4108⟩,⟨⟨(R u1 Z817 1),(R Z5396 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6891,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u64 (R u62 Z3268 62) 64),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),Z35,Z35⟩,⟨Z1108,(R (R Z5749 u102 102) u127 127),Z1108,Z1108⟩,⟨Z2217,(R Z7124 u88 88),Z2217,Z2217⟩,Z3610⟩,⟨⟨(R u7 Z335 7),(R Z5028 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1366,(R Z6446 u119 119),Z1366,Z1366⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z7490 u88 88),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3859⟩,⟨⟨Z652,(R Z5207 u127 127),Z652,Z652⟩,⟨Z1577,Z6793,Z1577,Z1577⟩,⟨(R u57 Z2946 57),Z7745,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨Z877,(R Z5445 u100 100),Z877,Z877⟩,⟨(R (R Z1816 u100 100) u103 103),Z6924,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,Z3372,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4872 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z5858,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2244,Z7217,Z2244,Z2244⟩,Z3674⟩,⟨⟨(R u65 Z428 65),(R (R Z5077 u84 84) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z6606,Z1389,Z1389⟩,⟨Z2560,Z7522,Z2560,Z2560⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z707 7),Z5275,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1611,Z6822,Z1611,Z1611⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7819,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4447⟩,⟨⟨Z917,(R Z5523 u100 100),Z917,Z917⟩,⟨(R Z1923 u103 103),Z6959,(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3428,(R (R Z4786 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4906 u84 84),Z164,Z164⟩,⟨(R u121 Z1268 121),Z6018,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2321 u61 61),Z7300,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3738⟩,⟨⟨(R Z490 u76 76),(R Z5118 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1421,Z6717,Z1421,Z1421⟩,⟨(R u116 Z2643 116),Z7590,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),Z5342,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z6859,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z3058 121),(R Z4691 u127 127)⟩,⟨⟨Z972,(R Z5624 u127 127),Z972,Z972⟩,⟨(R u121 Z2112 121),Z7037,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3505,(R (R Z4804 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4833 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1067,(R Z5696 u100 100),Z1067,Z1067⟩,⟨Z2180,(R Z7084 u88 88),Z2180,Z2180⟩,Z3570⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4980 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1337 u94 94),Z6322,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 Z2431 112),(R Z7437 u88 88),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3808⟩,⟨⟨Z625,(R Z5160 u84 84),Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),Z6756,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z7701 u88 88),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,(R Z4136 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5413,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6895,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,Z3318,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4857 u12 12) u76 76) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5777,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2223,Z7145,Z2223,Z2223⟩,Z3642⟩,⟨⟨(R u7 Z340 7),(R Z5046 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z6502 u88 88),Z1372,Z1372⟩,⟨(R u57 Z2512 57),Z7497,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866⟩,⟨⟨Z663,Z5239,Z663,Z663⟩,⟨Z1582,Z6797,Z1582,Z1582⟩,⟨(R u121 Z2951 121),(R Z7753 u119 119),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4252 u127 127)⟩,⟨⟨Z895,(R (R Z5463 u102 102) u127 127),Z895,Z895⟩,⟨Z1827,Z6933,Z1827,Z1827⟩,Z3384,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4881 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1177 u88 88) u119 119),Z5954,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7244 u88 88),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3707⟩,⟨⟨Z440,(R Z5086 u84 84),Z440,Z440⟩,⟨Z1393,Z6638,Z1393,Z1393⟩,⟨(R (R Z2585 u54 54) u58 58),Z7543,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z5301,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R Z6832 u88 88),Z1638,Z1638⟩,⟨(R u57 Z3020 57),(R Z7829 u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨Z940,(R (R Z5541 u102 102) u127 127),Z940,Z940⟩,⟨(R (R Z1949 u46 46) u54 54),Z6974,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3445,(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4919 u84 84),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u121 Z1276 121),Z6118,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,Z7312,Z2336,Z2336⟩,Z3756⟩,⟨⟨(R Z514 u12 12),(R (R Z5126 u84 84) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6724,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2655,(R Z7596 u119 119),Z2655,Z2655⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z754,Z5348,Z754,Z754⟩,⟨(R u65 Z1701 65),Z6865,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3071,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨Z978,(R Z5642 u127 127),Z978,Z978⟩,⟨(R u121 Z2121 121),Z7056,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3519,(R (R Z4811 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4817 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z994 u52 52),(R (R Z5661 u100 100) u102 102),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2136,Z7064,Z2136,Z2136⟩,Z3533⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4935,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1288,Z6154,Z1288,Z1288⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7329,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3780⟩,⟨⟨Z535,(R (R Z5134 u84 84) u100 100),Z535,Z535⟩,⟨Z1447,Z6734,Z1447,Z1447⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7609,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z5363 u102 102),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1723,Z6884,Z1723,Z1723⟩,(R Z3120 u128 128),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5715 u102 102),Z1076,Z1076⟩,⟨Z2189,Z7097,Z2189,Z2189⟩,Z3589⟩,⟨⟨(R u7 Z317 7),(R Z4997 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1346,Z6374,Z1346,Z1346⟩,⟨(R u112 Z2484 112),Z7457,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3825⟩,⟨⟨Z641,(R Z5188 u84 84),Z641,Z641⟩,⟨Z1557,Z6767,Z1557,Z1557⟩,⟨(R Z2849 u56 56),(R Z7714 u88 88),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4158 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5429,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6913,Z1787,Z1787⟩,Z3339,(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4863 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R Z5788 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2236,Z7167,Z2236,Z2236⟩,Z3651⟩,⟨⟨(R u1 Z398 1),(R Z5058 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,Z6538,Z1377,Z1377⟩,⟨(R u121 Z2542 121),Z7508,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z696,(R Z5248 u100 100),Z696,Z696⟩,⟨Z1600,(R Z6807 u88 88),Z1600,Z1600⟩,⟨(R u121 Z2957 121),Z7772,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4415⟩,⟨⟨Z910,(R Z5487 u127 127),Z910,Z910⟩,⟨Z1879,Z6939,Z1879,Z1879⟩,Z3412,(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4896 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1206 u56 56),Z5974,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u112 Z2280 112),Z7275,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3715⟩,⟨⟨Z476,(R Z5096 u84 84),Z476,Z476⟩,⟨Z1399,(R Z6670 u119 119),Z1399,Z1399⟩,⟨(R u116 Z2602 116),Z7568,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R (R Z4006 u12 12) u76 76) u102 102)⟩,⟨⟨(R u7 Z725 7),Z5314,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z6844,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,(R u57 Z3031 57),Z4583⟩,⟨⟨Z961,(R Z5596 u100 100),Z961,Z961⟩,⟨(R u7 Z1995 7),Z7005,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3470,(R (R Z4797 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,(R Z5674 u100 100),Z1044,Z1044⟩,⟨(R (R Z2159 u46 46) u58 58),Z7072,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3547⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4950,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6206,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7366,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3786⟩,⟨⟨(R Z543 u76 76),(R (R Z5142 u84 84) u102 102),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6740,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2731,Z7644,Z2731,Z2731⟩,(R Z4080 u102 102)⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z5381 u127 127),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1746,Z6888,Z1746,Z1746⟩,(R u64 Z3221 64),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R (R Z5742 u102 102) u127 127),Z1088,Z1088⟩,⟨Z2204,(R Z7107 u88 88),Z2204,Z2204⟩,Z3596⟩,⟨⟨(R u71 Z328 71),(R (R Z5011 u102 102) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,Z6422,Z1358,Z1358⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7468,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3841⟩,⟨⟨Z649,(R Z5197 u102 102),Z649,Z649⟩,⟨Z1566,Z6783,Z1566,Z1566⟩,⟨(R u57 Z2940 57),Z7738,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4176 u84 84)⟩,⟨⟨Z859,Z5435,Z859,Z859⟩,⟨Z1805,(R Z6921 u88 88),Z1805,Z1805⟩,Z3355,(R (R (R Z4760 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4868 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),Z5830,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2240,Z7176,Z2240,Z2240⟩,Z3663⟩,⟨⟨(R u65 Z422 65),(R Z5071 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1385,(R Z6566 u119 119),Z1385,Z1385⟩,⟨(R u121 Z2550 121),(R Z7514 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z703 u94 94),(R (R Z5257 u100 100) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1604 u127 127),Z6811,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7800,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4431⟩,⟨⟨(R Z914 u84 84),(R Z5509 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6950,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z3424,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4903 u12 12) u76 76) u127 127),Z160,Z160⟩,⟨(R u57 Z1242 57),Z6002,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7297,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3732⟩,⟨⟨(R Z487 u76 76),(R Z5111 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1407,Z6713,Z1407,Z1407⟩,⟨(R Z2635 u52 52),(R Z7584 u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),Z5327,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z6849,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3046 121),Z4643⟩,⟨⟨(R Z968 u84 84),(R (R Z5607 u102 102) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2086 57),(R Z7015 u119 119),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3498,(R (R (R Z4801 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4829 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1056,(R (R Z5679 u100 100) u127 127),Z1056,Z1056⟩,⟨Z2166,Z7078,Z2166,Z2166⟩,Z3566⟩,⟨⟨Z269,Z4961,Z269,Z269⟩,⟨Z1322,Z6298,Z1322,Z1322⟩,⟨(R Z2423 u48 48),Z7413,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3801⟩,⟨⟨Z609,(R Z5155 u84 84),Z609,Z609⟩,⟨Z1490,(R Z6747 u119 119),Z1490,Z1490⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7689 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4115⟩,⟨⟨(R u1 Z823 1),Z5406,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6892,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4849 u12 12) u76 76) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5752 u102 102) u127 127),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2219,Z7129,Z2219,Z2219⟩,Z3611⟩,⟨⟨(R u7 Z336 7),Z5034,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1368,(R Z6450 u88 88),Z1368,Z1368⟩,⟨(R (R u112 Z2503 112) u128 128),Z7491,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3861⟩,⟨⟨Z653,Z5209,Z653,Z653⟩,⟨Z1579,Z6794,Z1579,Z1579⟩,⟨(R u57 Z2947 57),(R Z7747 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z879,(R Z5452 u100 100),Z879,Z879⟩,⟨(R Z1817 u103 103),Z6925,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3373,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4874 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R Z5859 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,Z7220,Z2245,Z2245⟩,Z3675⟩,⟨⟨(R u65 Z430 65),(R Z5078 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z6614,Z1390,Z1390⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7535,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5276 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1612,Z6825,Z1612,Z1612⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7820,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4463⟩,⟨⟨Z926,(R Z5530 u100 100),Z926,Z926⟩,⟨Z1931,Z6961,Z1931,Z1931⟩,Z3430,(R (R (R Z4787 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4910 u84 84) u102 102),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 Z1270 121),(R Z6026 u119 119),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2323,Z7303,Z2323,Z2323⟩,Z3739⟩,⟨⟨Z491,(R Z5121 u84 84),Z491,Z491⟩,⟨Z1424,Z6719,Z1424,Z1424⟩,⟨(R u116 Z2647 116),Z7591,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),Z5344,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z6860,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z3059 121),Z4715⟩,⟨⟨Z973,Z5630,Z973,Z973⟩,⟨(R u121 Z2115 121),Z7049,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3506,(R (R Z4805 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4834 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,(R Z5703 u100 100),Z1070,Z1070⟩,⟨Z2183,Z7085,Z2183,Z2183⟩,Z3572⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4985,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1338,Z6334,Z1338,Z1338⟩,⟨(R u112 Z2434 112),(R Z7440 u88 88),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3809⟩,⟨⟨Z631,(R (R Z5164 u84 84) u127 127),Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),Z6757,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7705 u88 88),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5414 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6897,Z1765,Z1765⟩,Z3319,(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4858 u12 12) u76 76) u102 102) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5778 u127 127),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2224,Z7148,Z2224,Z2224⟩,Z3644⟩,⟨⟨(R u7 Z342 7),Z5052,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1373,(R Z6506 u88 88),Z1373,Z1373⟩,⟨(R u57 Z2518 57),(R Z7501 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3868⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5243,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1584,Z6798,Z1584,Z1584⟩,⟨(R u121 Z2952 121),Z7755,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4307⟩,⟨⟨Z897,Z5471,Z897,Z897⟩,⟨Z1833,Z6934,Z1833,Z1833⟩,Z3385,(R (R (R Z4772 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1193,Z5958,Z1193,Z1193⟩,⟨(R (R Z2267 u12 12) u48 48),Z7253,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3708⟩,⟨⟨Z459,(R (R Z5087 u84 84) u127 127),Z459,Z459⟩,⟨Z1394,Z6642,Z1394,Z1394⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7546,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z3994 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5302 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z6835 u88 88),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u57 Z3021 57),Z7837,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4524 u102 102)⟩,⟨⟨Z942,(R Z5550 u127 127),Z942,Z942⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6978,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3451,(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z4920 u84 84) u127 127),Z194,Z194⟩,⟨(R u121 Z1277 121),Z6130,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2342 u125 125),Z7320,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3763⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5127 u84 84) u100 100) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1442 u84 84),Z6727,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2659,Z7597,Z2659,Z2659⟩,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z758,Z5350,Z758,Z758⟩,⟨(R u65 Z1703 65),Z6866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z3095 u52 52) u58 58),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z981,(R Z5646 u127 127),Z981,Z981⟩,⟨(R u121 Z2123 121),Z7058,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3521,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21424 ok21424)
