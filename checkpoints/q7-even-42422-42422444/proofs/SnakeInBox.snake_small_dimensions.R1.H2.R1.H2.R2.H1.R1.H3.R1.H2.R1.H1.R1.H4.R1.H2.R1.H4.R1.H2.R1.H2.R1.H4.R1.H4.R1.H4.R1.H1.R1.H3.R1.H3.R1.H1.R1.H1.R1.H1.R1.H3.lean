import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35100 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 11006574628) (lf 90117)) (node (lf 14966595743) (lf 102263037575208) (lf 14966595743) (lf 14966595743)) (node (lf 1017928978064244931) (lf 8486511200076538052698) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1062975421309026468) (lf 107761266884616) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 352267) (lf 3219847) (lf 101166881374256) (lf 352267)) (node (lf 1035923583015338118) (lf 8412724198492798189612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 137998642053140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 792710505600253964) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 981886982677020730) (lf 999906875724660804) (lf 1812127763)) (node (lf 7449600047) (lf 918834387998048310) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 1130534359494672422) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 8781695095570539806740) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029725442067) (lf 8855247889082935050268) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107859607) (lf 125358956118106) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 8191093047033168429088) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3490133) (lf 999890383049932838) (lf 1204359)) (node (lf 15100813471) (lf 1026930672914726952) (lf 15100813471) (lf 15100813471)) (node (lf 112713432342661) (lf 8855473108646722584676) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365787996386) (lf 666609713483513868) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 112711552868493) (lf 954848891969896476) (lf 127555160834096) (lf 112711552868493)) (node (lf 57727649128485) (lf 102266661453876) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793800333) (lf 1130525562327777302) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090799) (lf 127552744914956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004465157) (lf 15033171979) (lf 15972810840) (lf 29139004465157)) (node (lf 131953275027628) (lf 126456320278586) (lf 131953275027628) (lf 131953275027628)) (node (lf 12618104422856315822162) (lf 1130525564072607792) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1941693) (lf 855766398478565398) (lf 1941693) (lf 1941693))) (node (node (lf 120409073868947) (lf 126454307012636) (lf 120409073868947) (lf 120409073868947)) (node (lf 171527639580724) (lf 15436071014) (lf 171527639580724) (lf 171527639580724)) (node (lf 1008928926708908190) (lf 720650713075810312) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195173) (lf 10738073632) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 8560145025396877279270) (lf 2483134469)) (node (lf 29139809902627) (lf 98967589650476) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729796874309) (lf 1130500272620437512) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257893) (lf 693631313797922828) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695889) (lf 119855827861544) (lf 111063023042616) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 8265060178308352278580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130856783569098) (lf 1130494776672829472) (lf 130856783569098) (lf 130856783569098)) (node (lf 132507192074417) (lf 693635712381304852) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295670933) (lf 918844280247222279) (lf 14295670933) (lf 14295670933)) (node (lf 12550824099) (lf 1053944575842664506) (lf 12550824099) (lf 12550824099)) (node (lf 1549291054346977352) (lf 16845930564) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3252619) (lf 7010483408616565243930) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397517) (lf 1035913684658733084) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 1035937873914544200) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101296800) (lf 7453232278088559411208) (lf 15101296800) (lf 15101296800)) (node (lf 3457325) (lf 8560036937906308562980) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3391851) (lf 855780690384781354) (lf 188423)) (node (lf 1026919682631049378) (lf 112161729380396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127556839309448) (lf 1130500272888872972) (lf 127556839309448) (lf 127556839309448)) (node (lf 1630361895557480490) (lf 738667310071709708) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 12080734260) (lf 127556100358206) (lf 2214731785)) (node (lf 846773498580074636) (lf 8264979114614571089974) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5704933395) (lf 16845668388) (lf 5704933395) (lf 5704933395)) (node (lf 2056403) (lf 8560027921910960783380) (lf 2056403) (lf 2056403))) (node (node (lf 12416376981) (lf 1080992562758418538) (lf 12416376981) (lf 12416376981)) (node (lf 828761849185206420) (lf 131955086458956) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675210) (lf 138003608223832) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 855768596964950042) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 1008905279020367912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96114251522628260181950494) (lf 1053954471447314508) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 8191147077034557440008) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 101166076067876) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3440973) (lf 8191264186018032074788) (lf 155659)) (node (lf 12819095703) (lf 14362001448) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 1026940570264436826) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012188368994) (lf 111059801817096) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1663115) (lf 3539327) (lf 8191183127821809025072) (lf 1663115)) (node (lf 26940786663461) (lf 8855464070661142249516) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 1130488178931875862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 7231952416195958210572) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 1080966172666970123) (lf 1071964470836396100) (lf 10134659219)) (node (lf 12819226791) (lf 1008906380545622070) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 2056234) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2015464) (lf 90170020102166) (lf 2015464) (lf 2015464))) (node (node (lf 85231410240267290920763402) (lf 8264961085922410414108) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617327796375) (lf 14630764634) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 7010429355525432049672) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 747685504979615776) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3424599) (lf 7453277330577507614758) (lf 1335435)) (node (lf 1008894837821505680) (lf 1026937269984591912) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377247941) (lf 1080989263351119972) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 8559955859918876213260) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 6346382602072256233604) (lf 85770362912779) (lf 999895880608383024) (lf 6346382602072256233604)) (node (lf 31339370061833) (lf 112162266251316) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854107422429315212) (lf 1130494776270176282) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317913796814) (lf 999876089399148556) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182981046450943836164) (lf 15436144742) (lf 111056580640842) (lf 10182981046450943836164)) (node (lf 131953275011216) (lf 900822188511789114) (lf 131953275011216) (lf 131953275011216)) (node (lf 135254830145746) (lf 1130514569493037112) (lf 135254830145746) (lf 135254830145746)) (node (lf 8523735103) (lf 10066984982) (lf 8523735103) (lf 8523735103))) (node (node (lf 8043618171440365453450) (lf 900805695837372444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515701) (lf 8265060189303468556360) (lf 1515701) (lf 1515701)) (node (lf 53332690018385) (lf 6789140484234552836104) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 87966836457504) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 882796792335859750) (lf 9463472261)) (node (lf 55528894308389) (lf 8855247897879028072492) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259970569) (lf 1130514566271811592) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 6125039685380314759180) (lf 15638257865) (lf 15638257865))) (node (node (lf 1302663) (lf 128652189450280) (lf 127555697705016) (lf 1302663)) (node (lf 26941055131685) (lf 8412724202890844700724) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 1130507970812559392) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990128) (lf 720657307058569236) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1237015) (lf 981901276059746388) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 119860189937736) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558297154224275530) (lf 16846143582) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 8560009910810986151962) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 819749693805658152) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058221) (lf 963882478899740748) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 8781397851398063046664) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 11006197796) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3285391) (lf 1071957873766367274) (lf 1368199)) (node (lf 1026919682631049348) (lf 123156845821996) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979607107) (lf 137998105182220) (lf 58829979607107) (lf 58829979607107)) (node (lf 1126030764565946594) (lf 7010510422517748121612) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5436088337) (lf 12214919222) (lf 999903577189777470) (lf 5436088337)) (node (lf 1062952877763625100) (lf 112162400469046) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698586323) (lf 1130531060825522212) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 7231979442191768993812) (lf 1728691) (lf 1728691))) (node (node (lf 10805747849) (lf 900805692213231644) (lf 10805747849) (lf 10805747849)) (node (lf 34638441930791) (lf 125358553464916) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 1130534363923857512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 10335420442) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 12214255656) (lf 2214846487) (lf 2214846487)) (node (lf 105015844192430) (lf 1035944470984310868) (lf 105015844192430) (lf 105015844192430)) (node (lf 1603336999258325028) (lf 7231952413996934955016) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440955) (lf 8781478931584518651940) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 999889283538681892) (lf 548899)) (node (lf 1318945) (lf 15435874344) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 1080983765792981082) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400242012121219110) (lf 127552476479496) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 80999653353768227677749252) (lf 85771235426332) (lf 855780692129726512) (lf 80999653353768227677749252)) (node (lf 31339370061863) (lf 8855491092258906521644) (lf 31339370061863) (lf 31339370061863)) (node (lf 42336231399437) (lf 137998775959574) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 855760900383555596) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403111059) (lf 14227767303) (lf 127556905664586) (lf 10403111059)) (node (lf 62125695672361) (lf 8855491097756464660534) (lf 62125695672361) (lf 62125695672361)) (node (lf 120960574963908) (lf 138004279394346) (lf 120960574963908) (lf 120960574963908)) (node (lf 1900728) (lf 747680007421476886) (lf 1900728) (lf 1900728))) (node (node (lf 85232590957989897410068490) (lf 8043618171436002656284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 131956428636256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 82472499068936) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473693) (lf 7010591498306157215776) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597603) (lf 3342681) (lf 101166210285606) (lf 1597603)) (node (lf 2886000675) (lf 123153758814248) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 1130480481410842632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498665) (lf 6493929530858903093260) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7527046286980775231620) (lf 100064886702120) (lf 1071953475720118320) (lf 7527046286980775231620)) (node (lf 89464347826477860678582308) (lf 123157382692916) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6376005711) (lf 1130507970409906202) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 82473304375316) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295408787) (lf 15704612970) (lf 127550328864848) (lf 14295408787)) (node (lf 3959873587) (lf 8265123232001670463546) (lf 3959873587) (lf 3959873587)) (node (lf 135254830145686) (lf 1130511271360757822) (lf 135254830145686) (lf 135254830145686)) (node (lf 1040497) (lf 130851950936086) (lf 1040497) (lf 1040497))) (node (node (lf 18143888236557) (lf 981870489130188828) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 963880279876485192) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338081) (lf 8191093033839028895752) (lf 6510338081) (lf 6510338081)) (node (lf 3457321) (lf 1071944679627096096) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 91265371340838) (lf 10000375941)) (node (lf 99517413499043) (lf 8264961094718503436332) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745161) (lf 1130531058946473992) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145161) (lf 720652911562194956) (lf 16175145161) (lf 16175145161))) (node (node (lf 1695903) (lf 11543085067) (lf 1044936275599687736) (lf 1695903)) (node (lf 1351104630041640972) (lf 1026919679543509044) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901283135817486237712) (lf 137999447425056) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 720657310145576980) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 119855223881739) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387139475112755220) (lf 128656283091016) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610379350219) (lf 138002265997386) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 747682203357724698) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638221) (lf 1035922479140667432) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 8486511192379956658252) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 74772696612872) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 6789194542823244169252) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 720938) (lf 9740205138888510980100)) (node (lf 88858040197222780681601030) (lf 131952938975276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 1130491477332590612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 828739301008556044) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456909) (lf 1080963975456096310) (lf 8560289153779092930622) (lf 11879456909)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 1130504672680280102) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 107762072190996) (lf 8523800663) (lf 8523800663))) (node (node (lf 828750302433935496) (lf 6715389547731715719196) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 93696104730989123407855654) (lf 119861129461846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853149) (lf 6051162634893771505672) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 909811793030365210) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 1026920777309929512) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 8634085150467459645526) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 125909316706469) (lf 828737104132898824) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 8560145024297365651492) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 8781695104366632828964) (lf 1204357)) (node (lf 1297089471455674384) (lf 918844280247222312) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125907840311491) (lf 1026943868799320160) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 999873890375893000) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017453136196747268) (lf 10469212167) (lf 882802289893998640) (lf 81000834017453136196747268)) (node (lf 57728185999399) (lf 8043600170231632674868) (lf 57728185999399) (lf 57728185999399)) (node (lf 1495237412451287052) (lf 16845553686) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438291535) (lf 882782498684698636) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161240211) (lf 14630469643) (lf 15570108496) (lf 14161240211)) (node (lf 11216124826914795094032) (lf 117660227125306) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120960574849172) (lf 16845766704) (lf 120960574849172) (lf 120960574849172)) (node (lf 2056429) (lf 792716003158392854) (lf 2056429) (lf 2056429))) (node (node (lf 120407060603027) (lf 117658213859356) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 131956697071716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245099727) (lf 7010456377123196321800) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211553) (lf 855771895499833376) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 8781478932684030279718) (lf 1409359877)) (node (lf 12013854883) (lf 1080992560946429992) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 1130491476527284232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227497) (lf 6125012663782550487052) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187979) (lf 1138728) (lf 8781505964177399201848) (lf 1187979)) (node (lf 58827026571307) (lf 131953475846196) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 1130525562596212762) (lf 7449862223) (lf 7449862223)) (node (lf 62129454063665) (lf 693635709294297108) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147990677) (lf 16107266160) (lf 8781695136252470034526) (lf 12147990677)) (node (lf 12148170899) (lf 981886981804605498) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 138001460691006) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 8781695096670051434518) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635340) (lf 8855446047466539712540) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1126004373065261234) (lf 8486511190180933402696) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101313244) (lf 6789149491433807593480) (lf 15101313244) (lf 15101313244)) (node (lf 3244331) (lf 6789149506826970382372) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3424615) (lf 1044926379995103270) (lf 13221666949)) (node (lf 125906229502117) (lf 102266124582956) (lf 125906229502117) (lf 125906229502117)) (node (lf 15570903236) (lf 1130491476795719692) (lf 15570903236) (lf 15570903236)) (node (lf 61030076604459) (lf 6493992581253686394892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 1026915282369413164) (lf 882809986475393086) (lf 1140957193)) (node (lf 103915728511117) (lf 102266795671606) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1130494776941264932) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7010501419716539875348) (lf 2023651) (lf 2023651))) (node (node (lf 14429905047) (lf 1053967666459263076) (lf 14429905047) (lf 14429905047)) (node (lf 101716973625493) (lf 123158993305676) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066955) (lf 16845045840) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 10335109146) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 819754091852234792) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823216672799) (lf 1026932873683042380) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007331) (lf 96766150443016) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 792723700276658212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900799099506311300) (lf 3539315) (lf 127550328799274) (lf 900799099506311300)) (node (lf 88859811120685952352403462) (lf 918828890439909420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 1130500273425743892) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177957) (lf 1044912086343565324) (lf 16175177957) (lf 16175177957))) (node (node (lf 792721505079361672) (lf 12483387450) (lf 122058944790596) (lf 792721505079361672)) (node (lf 4228243499) (lf 131953610063926) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 137999850012710) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 127553281785876) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165808402568) (lf 8486276978811053899804) (lf 101165808402568) (lf 101165808402568)) (node (lf 105015777091763) (lf 128657222615126) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832804045) (lf 76974940848136) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 1071941381092212762) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 100064014286888) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1035945570495938646) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 104462731952136) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 8191237164420267802660) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 122056797306916) (lf 155653)) (node (lf 10671579287) (lf 13422362664) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 8634085152666482901082) (lf 1613893) (lf 1613893)) (node (lf 1062977070777794724) (lf 882780299124572168) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 614411) (lf 3416479) (lf 7453313364872084783152) (lf 614411)) (node (lf 1035927981061849222) (lf 8486511174787770613804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 137998642118676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 792710506137124876) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570224147) (lf 1008908577555300359) (lf 1044942872669454404) (lf 5570224147)) (node (lf 11879702695) (lf 8265105215404137693238) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 138000520839210) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 87970996813846) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 810733703289798684) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669479) (lf 126458467762266) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034775) (lf 6051198663690790535176) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 8560027928508030550048) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3539285) (lf 6789194543922755797030) (lf 1335431)) (node (lf 10805813393) (lf 1053952271081603112) (lf 10805813393) (lf 10805813393)) (node (lf 125908377215173) (lf 1035953267077333092) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071984270166999206) (lf 7010429357724455305228) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112710479093893) (lf 963856091224653852) (lf 130853695766576) (lf 112710479093893)) (node (lf 31338833158153) (lf 8412553066105004310580) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886822541) (lf 1130534358420930582) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058063) (lf 130851279847436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801187861) (lf 15301927012) (lf 127558247841886) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 128655343566906) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856248672278) (lf 1130534360165761072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1810621) (lf 8191210135125922136086) (lf 1810621) (lf 1810621))) (node (node (lf 6862900449933387776138) (lf 128653330300956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639157) (lf 131957099724906) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926440472734) (lf 6125057697579801018376) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227941) (lf 10738139168) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 8781505954281794551846) (lf 4630618117)) (node (lf 29140078370853) (lf 7379508371979579588652) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 1130504670667014152) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608659657) (lf 693631314334793740) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302667) (lf 125353654517800) (lf 12348686392) (lf 1302667)) (node (lf 90068884532267570048622602) (lf 918833288486420532) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535523156041) (lf 137999447048224) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057856689) (lf 8559982885914686996500) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516339626117) (lf 1080973869248479239) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 112163608428616) (lf 12550824083) (lf 12550824083)) (node (lf 1549291054346960968) (lf 16845979722) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3260675) (lf 87971265249306) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638235) (lf 8855491083462813499420) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107381) (lf 1053952272424058952) (lf 12685107381) (lf 12685107381)) (node (lf 1859683) (lf 747672310303211528) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 792723697592254500) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3441003) (lf 11811553322) (lf 319495)) (node (lf 1026915284114751620) (lf 116559775957036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1130507969470382092) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 738667310608580620) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288473609) (lf 1026919677798285323) (lf 130854635290686) (lf 3288473609)) (node (lf 1062952877965025444) (lf 8633913996089433210934) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6107619411) (lf 1130514568150859812) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 6494001592850987663380) (lf 2056371) (lf 2056371))) (node (node (lf 10805764233) (lf 774704900767809564) (lf 10805764233) (lf 10805764233)) (node (lf 846776247694688404) (lf 13691240524) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9224371956933029675162) (lf 138004682096728) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 855768597501820954) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615890572) (lf 1080962874132037672) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105015911309487) (lf 1080976069211586636) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603338648727339076) (lf 8560081958509419560968) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227961) (lf 7453313358275015016484) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 90165859713060) (lf 286731)) (node (lf 14966579351) (lf 14630469672) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 8634112174264247173210) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 9127460872) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 102263909990407) (lf 8560118009296671146032) (lf 1155085)) (node (lf 31338833174565) (lf 1026915281496997932) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 1130491477466808342) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 101164465455116) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403094675) (lf 1080966174479351866) (lf 8781695121958818873412) (lf 10403094675)) (node (lf 16040452263) (lf 8634103147273783115830) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 138002265882666) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16510681272) (lf 738672807629848598) (lf 16510681272) (lf 16510681272))) (node (node (lf 85232590831888008332066826) (lf 819740902544556060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642742935) (lf 125359358771296) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 81372987424776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 6789194540624220913696) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3490135) (lf 792724799788285990) (lf 1597579)) (node (lf 1335331) (lf 1008923970718318632) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1053968765098475622) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 6051207673089068548108) (lf 1908841) (lf 1908841))) (node (node (lf 7526974222789667537028) (lf 85771236130844) (lf 1044931877553176624) (lf 7526974222789667537028)) (node (lf 57728186064937) (lf 116560312827956) (lf 57728186064937) (lf 57728186064937)) (node (lf 1062970472097415308) (lf 137999044395034) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317913796782) (lf 1071933684510818316) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10182981059645083369476) (lf 15435874315) (lf 999910174259609674) (lf 10182981059645083369476)) (node (lf 1466419) (lf 8043699252721969889338) (lf 1466419) (lf 1466419)) (node (lf 122060220809366) (lf 138001057972280) (lf 122060220809366) (lf 122060220809366)) (node (lf 8523604031) (lf 10067050518) (lf 8523604031) (lf 8523604031))) (node (node (lf 8043618172539877081226) (lf 8633995046589074866204) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 8633995070778330677320) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 7010501413119470108680) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 1044923081460154400) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 11140726822) (lf 10000343173)) (node (lf 55528894341157) (lf 810742499382820908) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333810761) (lf 137997836746760) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175145189) (lf 720652909012058124) (lf 16175145189) (lf 16175145189))) (node (node (lf 1433735) (lf 131950724382760) (lf 130854232637496) (lf 1433735)) (node (lf 26941055131661) (lf 8486511179185817124916) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 16845635616) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124957360) (lf 7010483405318030360596) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10256632915856606773254) (lf 116556688949259) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387139475112869924) (lf 123158724870216) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224275482) (lf 16846225512) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 6125057707475405668378) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 11543085096) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058205) (lf 8634058123372137234508) (lf 12685058205) (lf 12685058205)) (node (lf 106993846205060452603936802) (lf 792708304429465608) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3309873) (lf 90165322530852) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3408241) (lf 104459510726698) (lf 1122313)) (node (lf 1368103) (lf 125355869110316) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1130525561656688652) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1126030764565946570) (lf 747674509326467084) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 5436219409) (lf 12214255627) (lf 1044939574134571070) (lf 5436219409)) (node (lf 8707709976289488437388) (lf 116560447045686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 1130534359360454692) (lf 14295916739) (lf 14295916739)) (node (lf 1126035161941164210) (lf 855765298430066708) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12416458901) (lf 1008892084880736284) (lf 12416458901) (lf 12416458901)) (node (lf 34638441930775) (lf 126458065109076) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101305051) (lf 5460866824533992112136) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 10335485978) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 918834384642424872) (lf 4228128799) (lf 4228128799)) (node (lf 105015844192414) (lf 1080980467258097748) (lf 105015844192414) (lf 105015844192414)) (node (lf 1603338648727093284) (lf 101164197019656) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473723) (lf 104464611000356) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 1044925280483475492) (lf 77978150488493595035746308)) (node (lf 1297054836638056464) (lf 15704342568) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 117111478853827) (lf 8486529217773582450784) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777123) (lf 130851011411976) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000833945388945089052676) (lf 774704907143184412) (lf 8560145030894435418160) (lf 81000833945388945089052676)) (node (lf 26940786663433) (lf 1080958477025542188) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 1130500273559961622) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 855760900920426508) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013723795) (lf 14227767307) (lf 130855440597066) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 109963645616186) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960574963860) (lf 138004682096682) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056427) (lf 792716001010860054) (lf 2056427) (lf 2056427))) (node (node (lf 87421711769747) (lf 109961632350236) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925158) (lf 15033417824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195679) (lf 675614716802023432) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 101165807632416) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7453313359374526644262) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 125352782102568) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 1130484879457419272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243913) (lf 82472767504396) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 253969) (lf 102263909990440) (lf 104465953177656) (lf 253969)) (node (lf 89464347826474012186542088) (lf 125356405981236) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7449747535) (lf 16845586458) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 675621313871790100) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 16107044871) (lf 1044957166320730192) (lf 99516339626131)) (node (lf 12282405043) (lf 8486484160886587736122) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 16845881406) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040481) (lf 82469278318614) (lf 1040481) (lf 1040481))) (node (node (lf 15944730714125) (lf 8412724189696705167388) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 8265123239698251857992) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288977) (lf 8560027915313891016712) (lf 6510288977) (lf 6510288977)) (node (lf 3522857) (lf 8560289137286418513952) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 1044926379995037734) (lf 11074117765)) (node (lf 125905692565667) (lf 8412535047308448284716) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532535098593321028) (lf 1130534357481406472) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1080992019110461640) (lf 720652912099065868) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1695919) (lf 11543863340) (lf 1044936275599753272) (lf 1695919)) (node (lf 1351106279510409228) (lf 8855473082258443518004) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298487312) (lf 1130525562998865952) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 679987) (lf 8560009907512451268628) (lf 679987) (lf 679987))) (node (node (lf 10671546515) (lf 119856096591962) (lf 10671546515) (lf 10671546515)) (node (lf 101716973740197) (lf 131954818023496) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610379350171) (lf 1130525565817438282) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 91269800181786) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 1053936877918584872) (lf 121506840682637) (lf 121506840682637)) (node (lf 69823216705591) (lf 8634085144969901506636) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 6789194527430081380360) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 7010555471708161441828) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605864921497911300) (lf 3424627) (lf 15570108458) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 11543756844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 1130493676355878932) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726117) (lf 855760899175432204) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805715081) (lf 12482723847) (lf 8781695118660283990078) (lf 10805715081)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1130507971215212582) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 8191237155624174780436) (lf 8523800631) (lf 8523800631))) (node (node (lf 87970997764232) (lf 94568469331996) (lf 87970997764232) (lf 87970997764232)) (node (lf 93696104730989123407855638) (lf 123159664394326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 630578717441228808) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 84668301574170) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 1035927976698888232) (lf 6375596059) (lf 6375596059)) (node (lf 6644392003) (lf 8855446079352376918102) (lf 6644392003) (lf 6644392003)) (node (lf 130307766132933) (lf 8560117987306438590472) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277119) (lf 107763145932836) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 792724797103882278) (lf 1335429)) (node (lf 1297089471455658000) (lf 954873077803057192) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 125908377182403) (lf 1035951068054077536) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288167) (lf 1044909887320686600) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112709673787525) (lf 10470088732) (lf 11811815472) (lf 112709673787525)) (node (lf 57727112241161) (lf 8412535051706494795828) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849541) (lf 1130514567211335702) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438291503) (lf 8781532961585907662860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 14630871130) (lf 15972810832) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 119859250413626) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 1130514568956166192) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 792716003695263766) (lf 2056413) (lf 2056413))) (node (node (lf 120409073885339) (lf 119857237147676) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 15301853284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245099679) (lf 84671522357256) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244321) (lf 855771896036704288) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 104464745218086) (lf 2483101701)) (node (lf 15235080355) (lf 128651317035048) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 1130493675550572552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139051561) (lf 693631311247785996) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187975) (lf 109960491499560) (lf 107764488110136) (lf 1187975)) (node (lf 58827831877675) (lf 12080627764) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1130531060154433562) (lf 14966972619) (lf 14966972619)) (node (lf 7583965233) (lf 7010456383720266088468) (lf 7583965233) (lf 7583965233))) (node (node (lf 14295474325) (lf 1106046) (lf 14295474325) (lf 14295474325)) (node (lf 12550856883) (lf 1008908579568877626) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 1130525565012131902) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 6051252716781923729434) (lf 3195139) (lf 3195139))) (node (node (lf 1279038238836817932) (lf 1008892086894460956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227824150620029082) (lf 1008916276150272072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709958095008) (lf 7010510420318724866056) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260715) (lf 91270471270436) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 1071947978161979430) (lf 13221798021)) (node (lf 125905692565637) (lf 7527109346167288709164) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490487432) (lf 1130493675819008012) (lf 13490487432) (lf 13490487432)) (node (lf 58830516477995) (lf 6789140486433576091660) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731789) (lf 1080958477897957420) (lf 12751339582) (lf 2214731789)) (node (lf 130304007577741) (lf 7379535399074901999670) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 137999715483684) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 90169885884436) (lf 2023635) (lf 2023635))) (node (node (lf 7896026205551422750854) (lf 1080989262411497483) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 125358016593996) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245066907) (lf 138003608223824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 84668301262874) (lf 3326217) (lf 3326217))) (node (node (lf 8117288054694580748428) (lf 837768490630152232) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11732412989545260630046) (lf 8855473095452583051340) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 7453277314084833198088) (lf 15772442819) (lf 15772442819)) (node (lf 3408183) (lf 8191147092427720228900) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138699) (lf 3252619) (lf 130849266401322) (lf 1138699)) (node (lf 127005875298467) (lf 954857687458938924) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314784459) (lf 1130507970007253012) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177933) (lf 6789194529629104635916) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 954865384644313146) (lf 127556503011396) (lf 1204243)) (node (lf 7449468971) (lf 12214845494) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 137999850078246) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 130851816718356) (lf 2023655) (lf 2023655))) (node (node (lf 101165808386184) (lf 774704906270769180) (lf 101165808386184) (lf 101165808386184)) (node (lf 101717107957927) (lf 131955757547606) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803997) (lf 630578719991365640) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 6493992592248802672672) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 12482723880) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 1053959969005453398) (lf 15235326147) (lf 15235326147)) (node (lf 1062977070778040516) (lf 855758701897170952) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457347) (lf 8560172045895129923620) (lf 3457347) (lf 3457347)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 127554355527716) (lf 286725)) (node (lf 12819095707) (lf 13690830888) (lf 12819095707) (lf 12819095707)) (node (lf 42336097181763) (lf 1008926171754922074) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892455) (lf 882780299661443080) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3383707) (lf 828759093828583472) (lf 1155211)) (node (lf 1035927981531652230) (lf 1008900882987483180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478226456714) (lf 1130525562193559572) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8855504637150434525356) (lf 8560081960708442816524) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3422773267) (lf 1026922978950807610) (lf 999906875724726340) (lf 3422773267)) (node (lf 12819243183) (lf 981884782781349942) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522516036) (lf 138001057775658) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577650871) (lf 738672805079711766) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738740763) (lf 100066027552796) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841255) (lf 128657491050586) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 6124985639985762959368) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 7010510433512864399392) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3359063) (lf 7010555472807673069606) (lf 1597575)) (node (lf 15100813469) (lf 954875276826345512) (lf 15100813469) (lf 15100813469)) (node (lf 117111478853765) (lf 8855491123045232099428) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108013067185963174) (lf 81373255860236) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 112711552835717) (lf 1026906486276390940) (lf 909823887121399856) (lf 112711552835717)) (node (lf 57728185999397) (lf 8486340042399976734772) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472097464516) (lf 1130491477735243802) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407411994831) (lf 76971720179724) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801122309) (lf 15301640203) (lf 130856782774366) (lf 46732801122309)) (node (lf 1080961229026328720) (lf 131953878499386) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976631447) (lf 1130507972423172152) (lf 122609976631447) (lf 122609976631447)) (node (lf 137454792966332) (lf 107762206408726) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 8043492070650799079562) (lf 131951865233436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416639157) (lf 15704506474) (lf 12416639157) (lf 12416639157)) (node (lf 1004422578034032798) (lf 738665108498317320) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162407) (lf 127554087092256) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 107763280150566) (lf 2483200005)) (node (lf 55528357437477) (lf 8264952087519248678956) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745221) (lf 1130507969201946632) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145191) (lf 8559982881516640485388) (lf 16175145191) (lf 16175145191))) (node (node (lf 1433739) (lf 126453166161960) (lf 12348751928) (lf 1433739)) (node (lf 90068884532267569981440010) (lf 8265105214304626065460) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192783) (lf 1130500274231050272) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990184) (lf 6051252713483388846100) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136283269) (lf 981896878281670732) (lf 117110136283269) (lf 117110136283269)) (node (lf 6863008549520194945170) (lf 116561655005256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 2056272) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 720660608143589402) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 1053928083168247836) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 954875279644983372) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 747672310840082440) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 828752495148089380) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3457387) (lf 96762929217578) (lf 1122439)) (node (lf 1026919682161262724) (lf 117659287601196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 16845471756) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 8191093036038052151308) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 1080962874132037643) (lf 909831584239665214) (lf 5435957257)) (node (lf 1062946280693858444) (lf 837769594705231926) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839151171) (lf 137999715860516) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 91269397528596) (lf 1859795) (lf 1859795))) (node (node (lf 12416458903) (lf 810733698323644444) (lf 12416458903) (lf 12416458903)) (node (lf 846777897163456660) (lf 119860995244116) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9224371956933029609626) (lf 1130531064717836382) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 8781505947684724785178) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 98964502642728) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 8855401042256591503444) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603338648727339044) (lf 8781442887394336833544) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359035) (lf 828752496758816804) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 999889283538616356) (lf 286739)) (node (lf 14966841503) (lf 15033172008) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 1035947769519194202) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238713586335782) (lf 9127526408) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 24740957921293) (lf 1138695) (lf 8781478938181588418608) (lf 24740957921293)) (node (lf 22542605918217) (lf 8855473077860397006892) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 1130493676490096662) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 7453313345080875483148) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013707411) (lf 13422878792) (lf 13556645962) (lf 12013707411)) (node (lf 16040583343) (lf 8855464076158700388406) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 16844980266) (lf 117112149942421) (lf 117112149942421)) (node (lf 2015416) (lf 7010510428015306260502) (lf 2015416) (lf 2015416))) (node (node (lf 85232590957989897477251082) (lf 102265050841116) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135802505322663) (lf 126458870415456) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658228184424664121374) (lf 666607517547266056) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375389) (lf 96767761055776) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3178841) (lf 8560081975002093977638) (lf 1335443)) (node (lf 2617548835) (lf 1026943867054456872) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1080990362862747750) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 6124994649384040972300) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046280383705464964) (lf 94567328481320) (lf 1071953475720052784) (lf 7527046280383705464964)) (node (lf 57727649128457) (lf 117659824472116) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 1130500273828397082) (lf 1695823) (lf 1695823)) (node (lf 1080995317913600174) (lf 8781695091172493295628) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10537312403) (lf 15436177510) (lf 8781695125257353756746) (lf 10537312403)) (node (lf 3691421747) (lf 8043744288718243676218) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 1130525564609478712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826438225983) (lf 122055857782806) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 8265105201110486532124) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 8043744296414825070664) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338129) (lf 90169080578056) (lf 6510338129) (lf 6510338129)) (node (lf 3309863) (lf 999887084515426336) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11140792358) (lf 11074084997)) (node (lf 55528894275589) (lf 6863008545114027376684) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852041) (lf 137997836812296) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789388489) (lf 7010483400919983849484) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1695879) (lf 11543085063) (lf 909828285167910968) (lf 1695879)) (node (lf 24741897609229) (lf 1008905281033994292) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487368) (lf 1130514567882424352) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132506990739632) (lf 87970862596116) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10256777031044682629126) (lf 981902375571374166) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387139475112869908) (lf 125357748158536) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558295504352788506) (lf 16846274670) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3449251) (lf 738675006653104154) (lf 3449251) (lf 3449251))) (node (node (lf 88521223348365) (lf 900814488306286632) (lf 88521223348365) (lf 88521223348365)) (node (lf 12684992669) (lf 981896877409255500) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 828737101985300488) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 90165859401764) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 107758045659178) (lf 40134926016521)) (node (lf 56628540153895) (lf 126455380754476) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 1130534357749841932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126029664987136202) (lf 747674509863337996) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 9731940489) (lf 12214951990) (lf 999903577189843006) (lf 9731940489)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 137999849701414) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 855765298966937620) (lf 2023543) (lf 2023543))) (node (node (lf 12416360585) (lf 1026906483658653724) (lf 12416360585) (lf 12416360585)) (node (lf 31339772698647) (lf 131955623329876) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853205) (lf 5682227753418909384712) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 127553684439066) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 981884780365135912) (lf 6375612447) (lf 6375612447)) (node (lf 105015844126878) (lf 8412724221582542372950) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108474425541) (lf 7453313342881852227592) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506491) (lf 855774094523088932) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1071946878650351652) (lf 1106053)) (node (lf 10625756950164884652048) (lf 16107044904) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907571876035) (lf 8634103170363527299168) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608643239) (lf 74772696924168) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000834017446539126980612) (lf 810733704162213916) (lf 107763951239216) (lf 81000834017446539126980612)) (node (lf 57727649128487) (lf 6863008549512073887796) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495239061920104516) (lf 1130504671606538262) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076833871) (lf 8560145011103226118156) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161207443) (lf 14228217940) (lf 720976) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 112162668904506) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112082825364) (lf 1130504673351368752) (lf 117112082825364) (lf 117112082825364)) (node (lf 2056411) (lf 10066673686) (lf 2056411) (lf 2056411))) (node (node (lf 120407194837147) (lf 112160655638556) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 126459138850916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025162959) (lf 5903651732698609958920) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522845) (lf 828750298272432160) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3440987) (lf 828753596807315494) (lf 1089541)) (node (lf 12013838499) (lf 1053968763756265512) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 1130485978969063432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243881) (lf 675616915288408076) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647215) (lf 1105960) (lf 855785089639366712) (lf 647215)) (node (lf 89464347826477860678582280) (lf 126455917625396) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6375989323) (lf 1130514567479771162) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 6051225691885624573972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 16107233392) (lf 1044957166320730200) (lf 117110136283283)) (node (lf 12550840499) (lf 8634058113476532584506) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 1130514569895690302) (lf 53332287348821) (lf 53332287348821)) (node (lf 925793) (lf 1044917583902015510) (lf 925793) (lf 925793))) (node (node (lf 18143888187405) (lf 8486511165991677591580) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 8634058121173113978952) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287299617) (lf 747672307753074696) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 8781695102167609573408) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 1071947978161913894) (lf 13221601413)) (node (lf 125906229436579) (lf 8855256905078282829868) (lf 125906229436579) (lf 125906229436579)) (node (lf 12101532535098123517960) (lf 1130485979237498892) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925227) (lf 8560009903114404757516) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 900814492534374444) (lf 107764890763326) (lf 7600842271574581133446)) (node (lf 103915728511141) (lf 1035926878798266420) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553901350691461298454544) (lf 1130531060557086752) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1666396739890462770) (lf 6125057704176870785044) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429642899) (lf 123153758814215) (lf 14429642899) (lf 14429642899)) (node (lf 99517816152213) (lf 13422805064) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439179) (lf 1130531063375659082) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227913) (lf 747682206444732442) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 1080958476085461032) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823216705583) (lf 1008918475173527628) (lf 69823216705583) (lf 69823216705583)) (node (lf 15772475619) (lf 7010555456314998652936) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 96768029491236) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205152083120300038) (lf 3473779) (lf 15972810794) (lf 9740205152083120300038)) (node (lf 88859811120682653817520134) (lf 900814491930394668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509478091) (lf 1130494775867523092) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 9395585036) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879456905) (lf 12483354682) (lf 13153992772) (lf 11879456905)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 16845684774) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 9932767252) (lf 7986798679) (lf 7986798679))) (node (node (lf 101165808402580) (lf 8264916049926136627228) (lf 101165808402580) (lf 101165808402580)) (node (lf 93696104703966975552176150) (lf 125358687682646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101305037) (lf 6493884492663606050824) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 1044919782925271066) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 1053942375476805672) (lf 4228112407) (lf 4228112407)) (node (lf 11880144581317376901187) (lf 1008923972731666518) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 130307766132901) (lf 8781478916191355863048) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309887) (lf 7453367401470543560740) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 828753594659717158) (lf 1597573)) (node (lf 10805829789) (lf 981894675969933352) (lf 10805829789) (lf 10805829789)) (node (lf 117111747322053) (lf 1053965466563592288) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526567) (lf 6051198665889813790732) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 10469212171) (lf 11811881008) (lf 95118293082253)) (node (lf 31339370061861) (lf 8855256909476329340980) (lf 31339370061861) (lf 31339370061861)) (node (lf 112713566560397) (lf 137998776270870) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090855) (lf 9395896332) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1220629) (lf 15033171975) (lf 14898937944) (lf 1220629)) (node (lf 132503030833297) (lf 123157785346106) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106587159) (lf 138000521101360) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056381) (lf 828744800714293270) (lf 2056381) (lf 2056381))) (node (node (lf 120407194820755) (lf 123155772080156) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 128658296356966) (lf 1515577) (lf 1515577)) (node (lf 1008928926708973774) (lf 693629115311538184) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277089) (lf 8191210140623480274976) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 855775194571587622) (lf 4630585349)) (node (lf 1017911383462019235) (lf 131949851967528) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1646665) (lf 1130494775062216712) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 7010456379322219577356) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1302673) (lf 112159246352424) (lf 7453367412465659838520) (lf 1302673)) (node (lf 58827831894059) (lf 8265042163909842763828) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1130534358689366042) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488242360368) (lf 84672327663636) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147925125) (lf 1032203) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 1035930177333149754) (lf 12282388643) (lf 12282388643)) (node (lf 1549291054346977364) (lf 1130531062570352702) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3219847) (lf 6125039693076896153626) (lf 3219847) (lf 3219847))) (node (node (lf 1279039888305586188) (lf 1026906485403975708) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1126004373065261210) (lf 8634103157169387765832) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123709958095008) (lf 7231871349203642138632) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309867) (lf 747687703466000420) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3539303) (lf 8781695105466144456742) (lf 1105927)) (node (lf 125906229436549) (lf 8043618180232095678508) (lf 125906229436549) (lf 125906229436549)) (node (lf 127556839309448) (lf 1130494775330652172) (lf 127556839309448) (lf 127556839309448)) (node (lf 1630363545429098570) (lf 7010501415318493364236) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473613) (lf 12080701492) (lf 12751405118) (lf 3288473613)) (node (lf 103915460010125) (lf 7527109351664846848054) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1130500274499485732) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 738671708118220820) (lf 2023603) (lf 2023603))) (node (node (lf 10805764245) (lf 1080989264223535204) (lf 10805764245) (lf 10805764245)) (node (lf 846777897163571364) (lf 126457528238156) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245001371) (lf 138004279394384) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 96767358402586) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 12080021544) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732696719070832476190) (lf 1035940072937799756) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15772442787) (lf 792708306576998408) (lf 15772442787) (lf 15772442787)) (node (lf 3424567) (lf 8560081973902582349860) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106507) (lf 3449251) (lf 7010591507102250238000) (lf 106507)) (node (lf 127005875364007) (lf 8265105209906579554348) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 16845537300) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177901) (lf 7010555458514021908492) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 963872583899070522) (lf 130855037943876) (lf 1543675923)) (node (lf 4228243495) (lf 8043699250522946633782) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369477) (lf 1130525563401519142) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023639) (lf 81369766690836) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 14362329174) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832738461) (lf 630578720528236552) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 6789140497428692369440) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 981886979388424232) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 1080981566769725526) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 8191210127429340741640) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457353) (lf 8781532974780047196196) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548871) (lf 3375437) (lf 130852890460196) (lf 548871)) (node (lf 14966579355) (lf 14227767336) (lf 14966579355) (lf 14966579355)) (node (lf 55530236715075) (lf 8634103167064992415834) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029942616103) (lf 8560172030501967134728) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 3408255) (lf 828759094365454384) (lf 1269899)) (node (lf 8486322024707295297670) (lf 8634103141776224976940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058123378647646346) (lf 1130534358286712852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 7010591487311040937996) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 1053944574500093959) (lf 1044942872669519940) (lf 5570256915)) (node (lf 16040468655) (lf 8412724203990356328502) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522515988) (lf 138001460477994) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577798329) (lf 6493992586751244533782) (lf 16577798329) (lf 16577798329))) (node (node (lf 50031738707987) (lf 7527091322972686172188) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642841239) (lf 131956025983066) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 6493920521460625080328) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 91270202834976) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3408215) (lf 96768163708966) (lf 1204363)) (node (lf 15100813457) (lf 1026932871938015272) (lf 15100813457) (lf 15100813457)) (node (lf 125907571875973) (lf 1053967665586847844) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365787996326) (lf 666609716570521612) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 112711552966797) (lf 1035913685531148316) (lf 96762929479728) (lf 112711552966797)) (node (lf 57727112224777) (lf 109963242962996) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464460) (lf 1130493676758532122) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407411994799) (lf 1044912086343876620) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182836931262867980292) (lf 15301959780) (lf 130857453863016) (lf 10182836931262867980292)) (node (lf 131953275027600) (lf 12483280954) (lf 131953275027600) (lf 131953275027600)) (node (lf 135804653068439) (lf 16845832248) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523735135) (lf 882787996242837526) (lf 8523735135) (lf 8523735135))) (node (node (lf 8043618172539944263818) (lf 10470015004) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515703) (lf 16107159664) (lf 1515703) (lf 1515703)) (node (lf 1843297) (lf 6493992579054663139336) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 130852622024736) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 882796791798988838) (lf 4630683653)) (node (lf 29139809902597) (lf 8633886968994110799916) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166948361) (lf 16845438984) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404873) (lf 6051252709085342334988) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1695883) (lf 128651921014824) (lf 122058139484216) (lf 1695883)) (node (lf 1417261) (lf 8486484157588052852788) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1130504672277626912) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367919587504) (lf 6125039689778361270292) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7822230220957683957892) (lf 963886877550231636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 2056280) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 720660608680460314) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186389) (lf 1080949680932519964) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 8265105227498765598796) (lf 12685107357) (lf 12685107357)) (node (lf 7181475939) (lf 8560036922513145774088) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 855774093314965540) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3506539) (lf 1044931877552914474) (lf 1237127)) (node (lf 8412526040113556504708) (lf 119858310889516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 1130514566540247052) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234498250) (lf 8560027917512914272268) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 3288604689) (lf 98964502642699) (lf 104459510874174) (lf 3288604689)) (node (lf 1062952877965025420) (lf 109963377180726) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14430150867) (lf 1130525563267301412) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 96766955749396) (lf 1859763) (lf 1859763))) (node (node (lf 12416376969) (lf 10469310492) (lf 12416376969) (lf 12416376969)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 1130534363252768862) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 111061009776666) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 837769590141796392) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 1026937271729553492) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134550210374361710628) (lf 7010591485112017682440) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391803) (lf 828752497295687716) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3539277) (lf 1044925280483409956) (lf 548883)) (node (lf 8191210140627843104918) (lf 15301640232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 1053962168028708954) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012188368934) (lf 122054918258696) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 42334217805837) (lf 85770966990876) (lf 104465416306736) (lf 42334217805837)) (node (lf 57727112241189) (lf 1035922480751755308) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 1130494776001740822) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574823) (lf 828739302619283468) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 13690830859) (lf 13556711498) (lf 14161191059)) (node (lf 1450033) (lf 1026920779055136822) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 138003608223786) (lf 121510330671253) (lf 121510330671253)) (node (lf 16510681272) (lf 91269531746326) (lf 16510681272) (lf 16510681272))) (node (node (lf 85232590957988797898440714) (lf 7527109337371195686940) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 135801968320663) (lf 128657893703776) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025195735) (lf 7010438362724686807048) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440925) (lf 792721500716531744) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3277145) (lf 8781442903887011250214) (lf 1597587)) (node (lf 2885984291) (lf 1035951066443415592) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1080992561886003306) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 675616912738271244) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046286980976582794) (lf 98965106622504) (lf 1044931877553242160) (lf 7527046286980976582794)) (node (lf 57728185999369) (lf 119858847760436) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465227) (lf 1130504671874973722) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317645164718) (lf 7010438369321756573716) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12147925139) (lf 15704342539) (lf 122052099637328) (lf 12147925139)) (node (lf 3959857203) (lf 8265105217603160948794) (lf 3959857203) (lf 3959857203)) (node (lf 135254360342678) (lf 1130534360702631992) (lf 135254360342678) (lf 135254360342678)) (node (lf 14093884494345342271550) (lf 127553416003606) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 18143888236565) (lf 963856090620674076) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 8265105225299742343240) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 738665111585325064) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408169) (lf 1044923081460219936) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 127554489745446) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 100067101294636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 1130525561388253192) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 87970325725196) (lf 15638241481) (lf 15638241481))) (node (node (lf 1433759) (lf 11543830572) (lf 101160975990840) (lf 1433759)) (node (lf 26941055082509) (lf 8855464075059188760628) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 137999447359520) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 720657309608706068) (lf 811091) (lf 811091))) (node (node (lf 10256777044239291965446) (lf 117656200593419) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387137825643986964) (lf 126457259802696) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 138002265931850) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 8560027925209495666714) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638229) (lf 1008900880973791272) (lf 103914654638229) (lf 103914654638229)) (node (lf 851282596235411612) (lf 8412724216084984234060) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15772459235) (lf 9127149576) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 1044925280483098660) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061023700435124228) (lf 3359091) (lf 1071964470836232234) (lf 9740061023700435124228)) (node (lf 56628540137507) (lf 128654404042796) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385855918090) (lf 1130488178797658132) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1126030764498763978) (lf 8781397853597086302220) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 10805715085) (lf 1026920779927552054) (lf 1071961172301512766) (lf 10805715085)) (node (lf 3288719403) (lf 119858981978166) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 1130500274633703462) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 8560145015501272629268) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458889) (lf 6641602571436743295004) (lf 12416458889) (lf 12416458889)) (node (lf 34638307581975) (lf 14228111444) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 5903588682303826657288) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 130852219371546) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 1008906378532012072) (lf 2080595991) (lf 2080595991)) (node (lf 105015575691422) (lf 8486511197877514797142) (lf 105015575691422) (lf 105015575691422)) (node (lf 128108474425509) (lf 828737103596027912) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522875) (lf 855774095059959844) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 8560289139485441769508) (lf 1138821)) (node (lf 10625756950164884652048) (lf 1032232) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747289283) (lf 8855464099248444571744) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726957799) (lf 1044909887320621064) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017453136398098442) (lf 819740903416971292) (lf 882802289357127728) (lf 81000834017453136398098442)) (node (lf 31338833174537) (lf 100067638165556) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495239061920104460) (lf 1130507970141470742) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324303) (lf 107761535320076) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 14362001419) (lf 14898937936) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 116560715481146) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990909030104334484) (lf 1130507971886301232) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056379) (lf 96767089967126) (lf 2056379) (lf 2056379))) (node (node (lf 102814874558611) (lf 116558702215196) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076626847213796245654) (lf 128658162139236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025162911) (lf 6051225685288554807304) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178785) (lf 104464342564896) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3473755) (lf 8560118003799113007142) (lf 872488965)) (node (lf 15235063971) (lf 1080990361923141672) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 1130488177992351752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273269289) (lf 6051225687487578062860) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 81605370723245044590002182) (lf 327691) (lf 855785090176237624) (lf 81605370723245044590002182)) (node (lf 32438747504683) (lf 128654940913716) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 137999044706330) (lf 7449731147) (lf 7449731147)) (node (lf 7584161841) (lf 6125012668180596998164) (lf 7584161841) (lf 7584161841))) (node (node (lf 10537312389) (lf 16107044875) (lf 1071984262045827160) (lf 10537312389)) (node (lf 12148170915) (lf 8855419042361449857082) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 138001460625470) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 1071939182068957206) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635348) (lf 8634085118581622439964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103916399648923) (lf 981894678385999944) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510223393) (lf 6494001586253917896712) (lf 6510223393) (lf 6510223393)) (node (lf 3195179) (lf 6494001601647080685604) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3408231) (lf 999890383050309670) (lf 11074183301)) (node (lf 99517413499013) (lf 819749698637578284) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 1130488178260787212) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076801099) (lf 6125057699778824273932) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187857) (lf 918828891312324652) (lf 882809985938522174) (lf 1187857)) (node (lf 97318390243469) (lf 1080962875072053300) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461164236816) (lf 1130534359092019232) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056439) (lf 6493992585651732906004) (lf 2056439) (lf 2056439))) (node (node (lf 14429708439) (lf 123153758814219) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447589) (lf 116561923440716) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510733373595) (lf 1130534361910591562) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 8191102050933888303130) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 94566456066088) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823216705567) (lf 8634103159368411021388) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007363) (lf 7231916385199915925512) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 792723699739787300) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490069641) (lf 3506547) (lf 5906235434) (lf 13490069641)) (node (lf 88859811120685952419553286) (lf 8265060173910305767468) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 137998641741844) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726061) (lf 76971719868428) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879587985) (lf 12482723851) (lf 13154058308) (lf 11879587985)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1130514568285077542) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 9932832788) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165137297544) (lf 8412490002516081475612) (lf 101165137297544) (lf 101165137297544)) (node (lf 93696104730988573316399126) (lf 126458199326806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101304989) (lf 7010393326728413020168) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 999883785980543002) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 1080963973643681832) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1026938371241181270) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 7231979435594699227144) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 882795692287361060) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 909818389160345638) (lf 1138823)) (node (lf 123705863954589) (lf 1008916274136809512) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840344261) (lf 8634112179761805312100) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941351) (lf 6124985642184786214924) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479126669) (lf 10470121500) (lf 122057602613296) (lf 112710479126669)) (node (lf 26940786647049) (lf 819754096684089396) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849485) (lf 137998776336406) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090831) (lf 9395961868) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801122323) (lf 15033491552) (lf 15570108504) (lf 46732801122323)) (node (lf 97318457409680) (lf 125356808634426) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 138000521166896) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 104463671476246) (lf 1941725) (lf 1941725))) (node (node (lf 120409073901723) (lf 125354795368476) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813353) (lf 131956831289446) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008928926708973726) (lf 87970057289736) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326241) (lf 107762877497376) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 8191210143922015158310) (lf 1409392645)) (node (lf 1351717) (lf 6715425585324827770924) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 137997836435464) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789404901) (lf 84671790792716) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1433745) (lf 116557292929064) (lf 882806687403638840) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 900818889976905780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1130493677161185312) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 693635711844433940) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408773) (lf 1138814) (lf 14295408773) (lf 14295408773)) (node (lf 12282388627) (lf 8855491099955487916090) (lf 12282388627) (lf 12282388627)) (node (lf 1549287205854937160) (lf 1130534361105285182) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3227907) (lf 720660605593452570) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397525) (lf 8634112140179386712092) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126003273486450842) (lf 1026930674659786824) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101313184) (lf 91268592222216) (lf 15101313184) (lf 15101313184)) (node (lf 3375405) (lf 747687704002871332) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3359083) (lf 828759092217905194) (lf 73735)) (node (lf 810742502000967812) (lf 109962706092076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15570903176) (lf 137998104870924) (lf 15570903176) (lf 15570903176)) (node (lf 1630363545428901930) (lf 90169349013516) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957261) (lf 12080021515) (lf 122058542137406) (lf 5435957261)) (node (lf 130303739076749) (lf 8043618185729653817398) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 1130507971080994852) (lf 5704933443) (lf 5704933443)) (node (lf 2056419) (lf 8191093040436098662420) (lf 2056419) (lf 2056419))) (node (node (lf 10134659209) (lf 1080992560946429963) (lf 10134659209) (lf 10134659209)) (node (lf 846777897163571348) (lf 128656551526476) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120410684874907) (lf 138004682096720) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 7010591495007622332442) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939724) (lf 900818886352863272) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11732696719070564040734) (lf 8855491109851092566092) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 8634112179769926238370) (lf 792708307113869320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473719) (lf 7010591500505180471332) (lf 3473719) (lf 3473719)))) (node (node (node (lf 221195) (lf 3187075) (lf 7231952435987167510576) (lf 221195)) (node (lf 819750800901554310) (lf 8634058105779951190060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768067) (lf 1130514567077117972) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676941) (lf 96766418878476) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 981886982408585274) (lf 107758045757508) (lf 1812111379)) (node (lf 7449468967) (lf 8265060179407863906358) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 1130531060959739942) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023607) (lf 1071938082557329428) (lf 2023607) (lf 2023607))) (node (node (lf 50029859676187) (lf 8412526031313100505116) (lf 50029859676187) (lf 50029859676187)) (node (lf 135802505339063) (lf 123159932829786) (lf 135802505339063) (lf 135802505339063)) (node (lf 8265136760400524181660) (lf 5682263782215928414216) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277079) (lf 90170691190816) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 1035930175722176552) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 8412724223781565628506) (lf 15235375299) (lf 15235375299)) (node (lf 1044961022799544484) (lf 8560145008904202862600) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490121) (lf 11006509092) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p35100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30d24ffc2f523ce018464c48cd80fe020465542b786121c5c15b83ec86fb02140e691de857321fc3bc42b785721c7438c8309010a0b8c0348d4d0e361b8c36f86d7017a07941068209040a07fc4ff808105f631cc466827f05020df41ae8c43009201e405680a9035a07740968033082218043108647191a291c16482b7239a3312523c713150e09245258a470d16292215bc2c9198a324c69084b9056d2a1e3898a8715161a2c5444c8d995e0a746564c7399ba32346538cbf19ce039c25c8d15010a06b40d780a900a231ca466cd4d010a27fc17d808103fe0814104820d03ca02f438e871905c623346628cad1926348425c8a3b1882012405481ad1a2a47360748d1c9a2b01849014a3b80c200ec070806f016e47943a848cd9a9a27fc11781ff03ca1c7438c82e30592233407380eb199d233617d808114761f1439c87670f6a0b044668a730d2e02da53fcc951a5a018425c80b694770bec18949ff83fe0814104820d03ca1c5c6818cab1922343c66182f500fe040403084b901ce02dc3b587410efa48fc1f44805861201a439ec37d04fd0ae638e8719010a0b8c6a6871b0e2a1c4c00d802d006247f44ff923b017a03440f2820d03fe02b4054848903ba122c0d682b9041228ea15cc02d23fa08ac38e871905c6020417d91cd00c2201439e8cad1a42346c08084b90a8e196423782b903151e2e434878a8e7b0a7c14e82c90e7a34a40b68c488e7b0bec04087150e2612dc32c8a7f05821edc39e8769016e039c652854719a5201666e8ca7197e339c671810101ce2012621cc4318820a8c68a4c43853e0a7462151cd8e3a1c6418482e30e2e47341f8837d07163254649829d1919473601691fd00621c5438980d1041a08242448c93191a322464d8ca1059219642a38a7e9477492c64849ff80361c7438c8309010a0b8c6a6871707d60e2c13d924d147627fc6489251015a122c8e6924ea4a31c5c05e83eca49f021401887150e26122401691fd061232ac0f7801b00d202a406a81ad041a07fc9254a3b8e321c4c51a8a3b0d1e1b2451c49ff8e2e0aec500869313fd493638989d313ae1a4c4e8524b9986340c6558d0f1a16039c17a807f0202201625c8547100949261248beca48f1c5c1be83e8a3c7478c66b52458f561d163a2877f0295490e17880630e2e02dc3b5874107d21ea41b38270a4830d9c1f4523f86ce052a8fbd1f70f4948f60af8c86a4771c5c907523983de052a91bc1c1241948d601c806ea46721fc3d2523191021e1a917c71d245b1c64173522b8e2e4752914cd57244f12bc6af522581a60fb2911c8810ed120160c587870f161cf43a28769100a02dc003846aa44307fc90fc71724030c141f642b98f1621a440242b78202018404087170e2a1c4c90080b7056e0ae45a08189166a1e142c2921d8e72486e3cb8214a40304040309200a4330204177921781ce48561099213816e47943cb521182be0772907c30907d9483638b87152417021c0d351e1a3c206c40428c6ca41302f418f52078e2e48160ff83eca407040405b92018ece1da43b587390e7a1d043cb87870efa08540c58583029947fe38b83eca3fb08148e951fb8efe21a43d551f9829601bc3bc91f790fe1d428fac8810ee947ce442886ea3e306c44495175811245d28f7c781046209c48f6c7490f5921864418860a3d31eb405b87490edd09a638b871523d10986130801b04d147ae1188270a3d304440d551e7862602dc3e291e590fe1d9a8f1c0e91abd47860d681af0362321c63691df80a202a28eec71723b702f405f83f0a3b301a418491d7846609fa8eac0bd017e0fb242cc01d0062097a3a6c74d10b218228e9c7170e2a474604381aa87d71c5c1f4c3eb019e0fa28e7c7170e260c3435891cd81a20fb28e5c41d0fc315e4288474f8e9e1f828d5d1ab0fc9472611c823b0dd5471e3248708a38b060c0db51c3823a05ca8e0c8830f9d46fe37a8520a37b0ccc1af51bb81a6168a8dcd177006546de1e3813923691f6644287d8a36b0cd48d9c3a906bd46c632886c4a35f139c8d6c57b0276144a8d5c8850f9946a619a814106bd469e26e8506a34b0cb4136837090e721cc36a481d90fa2072419c833110a1e328d1c54b076220e442287eca3432214419519f8c8a1c228cec0f7063d466e3288708904b148440c888510490ef638b83bca3331e3c3e8c87d0fa1465e3608708a32b15e433f84290949464e2fd871f0a21464629b918f89b614128c6c019005e10ca8c5c23523054626706917f1c15461e18a91858f4a21fc3e243bf8e2e0f141df51838e2e0efa8c0c0bd018216828bfc44b1c2145f6434877ea2f70f0c19a835ca2f3031c0668032a2ef08d411b86eaa2eb12ec24451738dfa16728b8c6c50d9a0c1c8b7c4bf01a945b608784f8a2d715d425351698df61c3a8b3c4af09a545962ba84aaa2c729cc1e28b26a2c3033c114515f8ca6457637d870ca2b7019407a8078a2b3019422b8078a2af03dc193515590fe20428a9c12f04a200ca298c3070d5d14ae29886db0a55167e6248547189d16762cf80d10b39454612e82550065453e34186e1229b15f41e68724a29715f4392484b9106212a8a4c5750e49451e37486db040608141ca514588ca15328a1c1190349450637286db0c4a1884185827ea27f13ac2768032a27b160c89dc4e30a91) (ReplayFast.packedGroup 6 0x1cb465d92f719794c0e38987f10fea21ec42087a90ede09e405b860509723534980c3070d614bf697e8cbca5ff122467152fd875a344a97dc6c122ad4be63608326a5ef0c1c97ac6c10d59455605b84d522aa1d9a979c3070d891dd63ba8126a5e31c5438b8c6f0296021c07d81a8a5df340c1d68d16a5db03c418f5277a4ee084a975c23310094ba602b92e78466097a972c3ad031149d693a8760a5c704040a552e1875a0afa96fc4e30b06152a96cc0f725b14b6e38b92daa5bb01a495752db840a480296cc1fb23a600840168269010e1b8c36b922107360c0c14080d525aa0c9a96bc081057d4ac695880b6a5ab1a8c38c86c48f9f220c3e741a7810e1c7438d87150e2e0c0c18f80bd01e2069c969d1d30216078a968c3a506bd4b3e181831e8fcf220c3f352cd80be03840f4821302964b2e621879aa5931c6c38a92c4a55b1c6c36b87130dc24ab23b2c7bd10821d92653cca7258f03c416b831ea58b17042ce52c381ca32da960d2bb074e49a295fc7311749496604280f105ae496295ed22119594aee36b870c8e971d2c40b52b9860609fa95bc7d30f6321b43d852b58dae1b8429452b3803201240f181a8a56321a43b65269a53649a2957c30323ad4aae14f8ca6a54f08942e052698e261c5c591871315ee1c4c38b8331254e08fc1f492ab073a4abc9348ab6a55f0ea4955d2ab1a494ab62d5851f0b0214b42dd8bf0a54f1c7437192a706c61c54389871707d224c4658812f027206a2953d2ad254e1b7c38c87130e2e0fa455b8cdf04922e5c2fe864b0e622e8a956c71317494aae36b92a9873a1c32953c71314254a963b780b6a54732c41348c969037220c40d52a1865e0d3294fc32f07614a6e389871725352cfe35a8b3ea5374a6c591529d80c647ac655529b8e264a6c1e98ba4a5371c4c57b5299865e0d2a94bc10b035509a61018268838b021c38a871703894a4e04387150e2e00dc01c8c6318f6071608581c50351493619883d307610df6077837c8eeb1dd44408752862f0c3c9498d4d056e0c5c9264d2b9956196465a4317861e4a4c15b8d4d0dbe1b5c38c8d2b05221b2418b8cf89a570c3c94982b71a9a49e418786df0dae1c643648d2b062f1ad43148316a5271c5c186929307d9167e2cf8c36a52b1c6438984bf0d9a1ab2949c30d24f21b5c38986e101a2082410686b1151a1864299871514e6272c5338a650b124a4669682ab1ac94a3e0769252a51b042c8fe51df817a030c8ef528b86b2097a944c30d23fd498666681e9193532269308c8903ce322a943c1e51986079c0f48cab04d23242637c14b020203f4637528580c61db43d580b70d3209e2941c0e7199d493636f86d70c524932940c2c1244702dc91187b68f6b21fc3da52798e2e0e9c1f44c5ba4f2316c62f527f89663512921c231248549f643d87a8a4f7038c06e8c30a4f30b3c1658cdaa4ef1e6c93ac87b0ea948d60318293246949b6073926d198149ce0d68212a4e312cc67c526f80c202dc5238150a4db038c0b78c3ca4d703ac05b5269869646ac1d847e5910a1f92933c3f70955499607380e31871498e0b78c3ea4c307a40f78ca498b70b2462d47cf8f9e0d2a92fc8810ebd49761b391eaa4b717948f9c6d523e6212292cc0530151484690892528f4f1e9c92bc8810f6d49560318a90a30f33dc6248a9101c6461a929c085009202a2908c71d0e36058c90852518e3a1c6c024804b03c1493e25b8d428e9702dc3a58770a47f018c67a520589761692548c23104e52a3638b86e30dae0e5c1f4473da46e3312134c08704d10c5e3898a8d15221a4c54942b7856e0c246a687170e7a317c9028316a3cb01843a2474181f604048fe8caa862f340c06e807d05ea0c2438b8cc307d20fb41c581e5041a08146488d0f062e32aa39ecd4d056e48bc184871d0e361c5c04082fb0e7a47941f483ed06ce0e2c0f2820d040a077c91f82cb24a212e406e82cb0e82322c9278c88a4a3334c65c924f836225ca3a0c06105f6020405b876b0e821df4030924b82960404659523f98b231546358c5701ce0184901c4b919b947961849206a39b01bc001814a8f971f2c05b47c791021f1a39ecd4d056e0c2438b8c61240a1cf266ec1010e8932be3a0877d02953236030814a8e7b0bec04083090e2e33141f483ed01b60e2c0f2820d040a324c6908cad062f06c425c8d14856f0c2403482b704661cf415b83091a9a1c5c928923b03ca0834104820503fe0fa41b3831698e7291c05b47458e8a02da621c87b0ef91ce63898ba717461a4c5cf43178e722334119805300d20a04621831718e629fc31f8263058e32346a484b900c20bd44668caf1872038c8f34caf81ce479a646cc8b1942039c25c89fe94ff1c4c5098a170d16285218bc6df0dae1884029806900f210f41198085062d291e3be887b0ed51ce604288cd0466014c0348281188631cc5238079087a0c5e321826304ca05d416381390156122c6598c9900c204040a587790efa1ce43a087c510221dac18b8cd319a2333c25c85a901d6133a18bc2f501ce0c5c05b86b50972356a523c8cd148e311c03082f501c60aa46578a7f02021d163a2876c98e71b7c36b8620988723346628cad1a06324c69082fb00c2040425c814b0efa1d043b591cd016d2a1e0728d1c8f971dbc18b87498e921f2a523cc950552)) (q (ReplayFast.packedGroup 6 0x27ea671c003195203840f2805f19c533a60018ca901c2079402f81b119c7338c1d68cec99c7040403f82750311329e28d92c4951b0dbc69942758e2a1e243c3887b11021df43cc814d042a146c2d3859c8017002c67a800581c2000c0f280d1017a033c061871b0e2a1c643898a8d04ea001465692c119560bdc4f6829b064e32ec3608cbd24ce34aa002c1e504ea001468c427581c20a4c17889ec800b017c0f292e30efe21a43d5877910fe1d443ae8a8d01c203440678713194e00144f6827500dd303e30286b0800b038405e80cf00be0a6c18f8327058e001460782ff1a261b04688400580fe001462f81b10121303e3b6807f03ca02dc3d580d1019e1c54389871704f218143588d130d2a4a146078b4103062712653c05f03ca4b8c3bf88690f7601fc07080d1017a033c11882f7063e0b1c98882c0951b03840f280bd019e017c546807f25c61de43bf887f10d21d443b687ab0f76329c149828d0536346418f8327258e0b1c66d8ce904620bdc36082c1016e09e434a8cea80170844001871d0e36077c67a8a8d00fe1c7438d82110006077c02f81e5151a4b8c3bc887f0ea21dfc43487ab194e0a34149877d10f61e2408081ad0016062c0c4854719c6348410692ee99c7033c9638ce719b608349858cde994f03840f280d1019e017c38989ed00de0bdc13ac2ff000a09d430286b11a252a36070800303ca2a344f682f719552a3600180cf05260a34653400b8006079402f800b10d21dfc925400b8e3a1c6c108800303be06b4070814903ca033c02f8757151a01bc149828d194e002c0809308994f329c6564a8d8f561c7438d82110006077c06880c30e2a1c4c01e8a8d090a12746a04a8d807600140678ce323f20a4c54651f981c2079406880cf00be1c4c4f6827505fe1814987400b8e3a1c6c00181df03ba033c02f806f05260a340058ce3151b4b1c68d400b80a2034406780c30e2a1c4c242848919c2029c01892c725162a34977400380164cbc8fc9313000547e60408d088007342499c9317263608140f2805f23f2000c949814b05f231ca8fcd339262e4c6c10281e50186017c38a871723f206a407d814b0efe21a43b69332a3f307ec035933723f2081499b933b035a4cbc98b931b02fa4b040fd81e500be02dc3b3876b0eda4c6443f887b10d24cd43cb877d0fe60b2c15d814f198a345c10a858707c14cee17c82ef1a2d4cde10281e500be4cdc99c933326334c5c98d81fb03ca017c3b3876b10fe21ec3cb877d029603f498c8c59038a31c299cc1fb263d4cde0d681fb266a0b1c0d3533581b208140f2805f01221d7c4408769266702dc998c2f91a654cbe1038d48a62f081c6a493170017002c67a5317a6264c5a996c3011a254cae683836b1a094ca669a836b1a514c9e8eb8cdaa62f4c5c1b380d1019e032406187150e2609fc01884891a854c5e0be92c1262e4c9632c8d08a3af033c06491d6a62f0d9c06780c9262e4c948eb8ce0a64b4c6c0fd820503ca020c6998ccb1a120be451d5317819e032413f82331a9a4bd65828ce1054e352a922c5af09a92c1606880cf0e261864358400ba63607ec035800b160a47e6070926519892c16005931702fa4b040fd81e501a2033c02f8b0505263314681931110d21dfc3ce9318960b4c5c0f28b0505fa27b28e6d1eb198527b602f91cd10821eb4138800d000a47e2005d317040e079402f92f5160a0bf44f6800b239a21043d691eb1a1d473602f87590f0247324f6d2f5160a0bf498b81fb03ca017c07080d918b207146388cc301fa49148f5400ba5ea2c1417e931703ca0344067805f0e2627b4434876d0f5609c413b800b0c0a02dc3589321897235324f6d2f5160a4c5c13482050dc61b5c135839b13da4c844fc86d704d607ec06880cf0dbe1c4c3968cd726471ac4356931d8d8218924f6d2f5262e09a410286e30dae09ac1cd871513d92c1698b8269040a1b8c36b826b073607ec10381e50186017c38a87172526332469d80e100de1d443aa875710fe21ec43487790f364c840a5814f160a03ec2c3931c99ab33543608cd6a6431e743bf81e50186017c38a87170296053c07d8583263b06a40d68214a5eb033c05e832703f60a3414d931f262e09a410286e30dae09ac1cd820700be1c5c56c8afb263a0f5497a8cc32642339c674872d0d8233aa990c1fb040e1c6c6878d1126421b046898d0d0b7a1cb42d78b08a643079406880bd019e1c4c19186ad05ae344c62f84b90e5a01f405b83df0eda21a43f9531f81c2039466752f585fa4c5c0be92c103f6081c0f280d1019e017c389931110d21dfc3ce87f307be4c646698cd50e5a4bd466b531983ca030c02f87150e2e4c6298ed31702fa4b040fd820503ca034406780c300be1c5438b8cc901c2341c98888690efe1e7498cc14b042603ec98c5317a62e4c6a933c48524ce122298dc26919314c5e1b79316a63306b40d45317840a34ca98ac4b5016d4c4e2588d44a6230bdc11880810e261db43d580b704f2181434a930f8d623532986c1e9241a1c7438a8717010e06ac085871b0422078c07880fb05ee08c4040814b0efe21a43b687ab016e09e438a8717010e06ac01084ad0d2a03541838d4ca61704040f78081075a0dbc984c18925c64c1e6218788a60b21043de53038d821aaa97bc71304624c0c1ed83df075a) (ReplayFast.packedGroup 6 0x1da444087b71a122e160d68ccb035e06c463e8c6524b2477c64b8ce0947706b40c38003000223340f28ccb1932342469981b105f2319492c92f51476338259dc003119a079402f87171a1234fc695820f22aa353417d80b70ed621ec3be8b3b19be328259dcb3b1a1234ac8aa8d4d05f634fc00188cd03ca332c68a8c989677352400188cd1a7e079402f8d091a5645546a682fb016e1dac43d877d0302060c0f2871b0e2e32645c285830b122cea8aac0010006083c9238d3f00be2c140028d4b1a4e20546a282af10f6113c03ac75500e934ae6958d3fa6263522695cd09041234cc17c8003119a079402f80b70ece1db443f886910221fcc0028d491a660be41d683dd9a9a1cb41ee4b3b8b762cea002c00101a2033c38986ad160a1acc6a48ccb1a9600146a24ce39a0e0bec69f4cdfa4824b8a66cc2a3147532f62458484992f08bc6714b8580be0532570c0bd019e0c7a53fd2c11a5632f2238c65908e127fe17c932c91070d9c13f46918b5e45520c3c1871a310f7e32c87291681003e17c83ad001e00440c8846905890f6e018827e830f000406880cf0e321c4c0c38ae10d59061e00082b71a66061c00187171a9a1a441ed8ca519860eb44418b2687b708040c38001056e1eec6a68003119a079402f80b70ece1db443f88690f8a1fcc1ef872d19b2343c1d683db06ce475c53f8ce687bf000c00088cd056e1eec0f2805f016e1db443487f307be0d9c1ee876710fe1d440fe8d4d13fe4c9c01d829f00dd27fe0018001119a07941d692c10576475c95589fe94ff0a7c164831291071cb46a4820119951a4666584b9040235220c3d1850002034438980cf0d5a0adc0c38a7f0f76220c6a68003000223340f280d1019e0324061805f0e2a1c4c34891e7053e2e1413f9327253600c4119865925fd2e1600188cd03ca017c34880b70eda21a43f9876710fe1e5c38a871306ce0f7c1ed868b25822e140c182129107000c00088cd03ca017c6588d3f0d2202dc8f3876b053e0aa444146918e261a343488ba494ff034438980cf0d5a0c4464b8a7f1a7d325e188871713f60c440688713019e1ab40018a7f25f9061e00080d10e26033c8c286ad056e000c38a8717192e2e9c5c38b2517460aec6898cab1a0e1cb40c3818307a6343c10592cd1921325e00080d10e26033c8c286ad056e1eec00181e500be233438987170f962e9c5928ba30d2e4bf469f488399be220c43d91d7192e1df41b392e2a30b1c648c286c8a3d3493c91451cd80be00ec14f806f0eaa21ec3e48318a30b000438c8ae099771d9c05b4c0f875a2962570cb050d99220e66f8d250702475a3ddd33b05e6341a000c00119e900162d7844f09a9000600081fd199603843dd800500be359468c8cff046234223ddc293000a359468c4301875a2cc217fc7bb05fe0c0467947bb9a020bf469f40059a9a00146a4800319661eec68447f18b1a16bc68647bb800207f46658005000207f438d85bd04121c5c699872d075a2cec2d78d448f4b1cb41d683dc843f47a4139400180023262002c00104163262000c6e30dae05240028cf511060f441b7839b043e00043d2836f05fa0f440a4800303ca017c10787bb25c647bc68747bb82020dbc17e80d1019e017c3898ae1075a1eac13b86050d62344c3968afa8f5707943d687a9108221ec3c087f102a20f7c2c4800a8f4b0dbc10f87ab00030bf400181e501a2033c3898cd9253a1eb43d287a9108221fc43d876f0eb21f143f883df0e5a32f435686b3000232b407183188003034438980cf0d5a000c0f2805f0d8232dc65d80e50962113c05b800100e5087e1b782fd00060794068805f05260a6c10f8cd9195a4b0c47592f71955087e1b782fd03ca0344067805f0e261c5c03f821f263e330c11883ad15ca0f6c3f887f310f621a43d4928504f2303c66b421f86de08043dd8ae100162bec0c18585130a087c5784ae18e2a1c5c5708ade9107220c6994d6581a21c4c06786ad0d621b7c36b931c99ff0bc406880cf0e261ac435686050d6609cc8c283189107033c00291cd19fe33d40019207194a35940018ca500fe079405e80cf00be0a4c14d8cc51986220c1f551cd84020834664488386ce0c9c98f82f724063352438c88310e21b526b2ccf5000a033c38b920707d20d9c6b282f71985359602f81e5239a1eb4420878125c533fe69d920719a51eee03f82fd03ca02f4067805f05260a3414d8d2119ce359418f8327258e1b041638d0f18d6359c6ad8231075a03642599223057d1eae03f836f05fa079405e80cf00be0804971877f10d21eac3dd91cd05263314661831f19d308c41d68ce3858e0afa66cccb904023292570c71715ca16141108ae080171c5438b8aef17120f4c58d40058e2e0014920800a951b017c146803b00dd00165468cd9000a000c659400582024b340d6800499b32a3400181e500be32a467992e30efa21ec3f88ced05f231d61d683da951b08440a48003041e1b8c36b839b01c2079402f8a8d195233cc03f810119d2317467181ad035e31d48ef82c719da0be41d68cff24b2336401d822f19f60afc3dc87b710f622043aa877d0f3201c40a68539043133fe0018ca919e633b41d682f9058e01fc0f2805f0e2e33bc94d8b2723f20ab467f924b1a0249c434587caa497034406787130d62191435651f98e2e))) (q (q (ReplayFast.packedGroup 6 0xf4699871701a602d201ec00300791aee32c8ae289af01a418180d4807b0f6c0008715181e12ec2d091d7007a47346a280738e321c4c2598d271a9900f604487150e260f6c25d848907ee350400085a10b4e12142458cf5192e2a1c68c8d45052600f402f844300e61d5443d88150d76135a8ebc71507b6000460784bb0b42169c044871309120fdc242848b1a120be40f8807f00be02dc3b3887f102235046a28443099d473604487150e2612241fb8025090a1c6418180d501e24592607cd43170a342460783df1a85303e68482f900fe07c402f80b70ece21fc40883db230a35348b38c0f1a85459e38a80010b42169c389830b0d62358c30c92949ac70c0c3898d450d5a1acc36084d5089e352a607c71507b600048c285a10b4e342417c807f03e2017c05b876911021edc3b3887f10220eb43898cf504620b142328d4d181e087c35486b322ce351210fc05f0c0a087c1498d18981f0c1c60747a583e201fc3d24c0fa30a017c05b876710fe20446b18d4d00be1c4c35686b10d8218146078d5c9ac71c5400091850b42169c3899167099e1acc22686ad1ac5461625f8d4c9a570304069831e9a4f0c2c35686b10c321b324f6c29306de27b25c2c4af1a892cf617982fd19dd2ca625f8a878dbe1b5c389830726451e96080836f24dd0f6e1ed8d4887bb000490f43db9a120f6c3d28b8507ba2a1c15b8d32950f0f6c68487a5170a0f741818d2687bb07cc03f83ad16520c0c54383dc96530f7407180e51abe1cb468e8b3d01ca0364044806918d21c4c38a806b0e2e18141408a01006201b42438b29093a116a59ec0d70dbe1b5c38b8b3d0c4228040368b290c8e0c9a1eec2f92642017c05b876d10d21fcc1ee4cd981820c9a5c2cd090f4a0f6c5c28cd91a56038c0728d37060a3472695c3db0f4a34245c28cd9264207cc03f8d33060a34aa66cc0890e2a1c4c069848907ee121424582ed264207cc03f805f075a336400180b699b30bb436b86df0c5207cc38987170eda21a43f98d4d0e5a0f8459e8b410d123364500826d19f145569108cce9a5734cc67a8cdf1a312e165c28d2780021c5c1f68d32970b0f6c68481f300fe0eb417c8d4d00061cb4990805f016e1db443487f3170a0f82670c3f701e212aa5c2c72d0e2e1b5c36f8629167a1c5c67a826d14012a1e0718a868f4b0f6c2a3932103e601fc02f8d4f01ca2e1417680b70eda21a43f98d0b0f4a34d4184830519ee346c66fc29324851e962a387a51aad2e162a38d4f01ca0f6c6ab932103e601fc02f8d0b05f602dc3b688690fe6000438b8b850f4b07cc17d87a4981f0a6c10f43db87b635223a0c0e301b231821edc3db06160c1c17680d3018a151c0f9807f0e2a1c4c6848741090a122424583f7181e181435486b31a8a33660f9807f00be039425880b71a821d9c221887f197b20442684c0f9a8a07cc03f805f01ca12c467a8d1904620a4c10f474180be1c4c6a78d1b19ee03942588231052602dc10f87670c0a21fc35487c506331acc18c43db8e82000438d87150e321c4c65e8cd90d5a1ac46078089090a12240188025003a0fdc06a84ab014203c4366863f04c60f6a607c7410a8e303a66cc547097a350a65ec0010e2e0fb46834c0f80021c5c5c2c3ed1a691d06000871b0e2a1c643898d0905f21d0404484bd090a122435686b10062009400e83f70d66035425580d7014203c4366863f04c633848e68d189677319c17387f18596303a3a0c5471a850f6e6998ce11a320b2418b4275861a0fb20c3c001251102d600083ec80eb0eb468440018002000e0728d448003000c6598003119a079402f80b5000207f40ff82011a2a34fc05b876911021e1c002cc991a1234cc08083ad032100060008275000a325c6848001041a34540c38003119a079402f80b70ed222043db8770800b00041068d151a1209d469983ad00e9000605a8003119a079402f8717000a0f6c68a82091a9a0bec64887410002062c3c4887b0efa337a000c00107b6001468a8d4d05f6330c1048c91030e491c68281e500be1c5c0d681b118be496466d803b054601bc3a8887f0ef2337a1edc0050002061c69f80b5000623340f2805f016e1da4440878707b6491c10487f10316040464c47f1835a061c00188cd03ca332c64c8d270362319492c8cd919c10f6e3b488810f6e1e1c46681e507b606343f88a3b875a34ca3f8c76d10d220fc6838cc31a1e344c39687f087b70f6c3b8cd33075a2e121edc7151a0e343c689872d1711001669f8003119a079402f800522aa205c10487f71a2a1dc405b40b58006000446681e501a2033c06480c300be02d40ff82011a66345469f80b70eda21a43f98a3b07b50f7e1d687130e2e0f7a582cca10a8e326a1edcd09075a1c543898d4d1a92151c3968d4307c212241b383da9477000c00088cd019e034405a81ff1a2a079402f82011a7e02dc3b3887f1022030c38a87130d5a2c143598d4b1a923514227854709a232f46a140b5967602d413ac20b041a000c46681e500be332c64c8a3b020209d268ad3311a1128ee64c8d091a66040497240b5830628ec05a8075192f49fc6a64075835a061c0018001119a017c5828d4b199634246a2844f03622e1463287b924b221ec97a807494772cec105820d1476325c671c9ff19c5325e0c18187000623340f2805f016e) (ReplayFast.packedGroup 6 0x52c4418cf486034cec3dd8d02820b34cc08280010e361c5438c871306021d14181807308d20224242848919c2135a3a2c301001e000438a87130e2e1d140448489196600bc0d54745820a0bfc00792c1056e353441f82691a1632440fa87150e2e021c00081ab01f609a400792c100be020c25b865919da32441b7814b0efe21a43b680b701c20364661923718bd1cee1b7930c80e71c7438d87150e2e01ca234c00f14fd0c061808d44863319646864301895a03340638105001e000402f87150e2e039418c803d060227fc15b8269035600b407d8d091932020405b92b90ed60d9c6574301801e0c6401e810505fe0c0218cc00f2582461425d883f1a110c0607284ad018e000402f87150e2e0adc13481ab01f6342467a8c9901020dbc3a242b7801e32ca0c3c659192104166998307001e000438e871b0e2a1c5c0c382b7030e04140078301150e1c4c18386ad001e000426b8cb301ee0c740d343018e361c5438c8087010a022462b84a7128a32d20c3c00f097e00f425680cd018e000c000805f0e2a1c5c6848cb301020be413481ab016e326407d876b10f61df40a5818706de33d2082c1051a650ade65b8073810e48340d58021021601cc06a41058006041400780010e3a1c6c38a8717056e32cc043920d0356135c0858072856f000c5438105801e12fc01e84ad019a031c68482f90102017c05b876b10f61df40828187801e000402f87150e2e32cc13481ab193200b407d814b06ce4ae2082cd0901020be400784bf007a12b402f80b70ed2220439d84bd018e020400792c10002017c38a8717196633d46a181ab046211a407d810b002600e463e407381e203dc0f1403d83ea07e465082691971003e00780e301ca347401e800f01ca03848aa403d800200f400780e301ca01cc38a86df0dae1c4c38b8d1d1a6e357c68683ad12022cd459c8d5b0cb21a4c6a78b330976254c3144073801e039406c80e301ae00f400087150e2e347469b8c691a1a0c1c1d6808511fe035425f858d007a1c6c95a85b91659003e6a2800f020a12b42598d4d00e6061c68c803d0e2a1c5c67a8d3305260c04684421f875a0dbc56f4105801e041410f82b723be353210fc9fd1a66003c38c81050d9200f438a87171a9a342435a83ad166d041e38a86b50e5a3042082c187001e00f438a8717020a319464b41059a8234cc4fe8687001e00f403f805f0e2a1c64389871705e602dc3b488810f0e0c64366862b1a120eb459a8b39032200340838105043e2ccc2e486ef152318243e2c87110ad0c6603f805f13fa0bcc05b876911021e1c18c800f007a1c4c3548d09075a0644006821f843e33d218cc07f00be1c4c06984bf03e633d469982fd052602dc3b3876b10fe21ec3e287a91522181418c86aa952333d402f8a911a1127f60078d1886030eb44fe400f8002003c18080751a89254e38a8d5b1a9e47342d04075895a1c5425780750b4247346a1430186023512480c7150e2e0eb43968b388b1b12fc6ad4301801e0c0c000830103e232249108d328603351c674800f00fe017c68a80b70ece21fc40883010b1a34cc01e80010e2a1c4c38b8d490b4235348e68d09075a2cd441fc6591a8516368b38d48860301fc02f8d15016e1d9c43f88110b1a0c04699458d99d2003c1818069007a000438a87171ac634cc68485af075a332c4808d26860333a4007830300d200f40be80010e2a1c5c18080f701aa24044a9872d25f90c063b68869107e160401e87150e2e0c043968b390b1a0eb42d78cc2928b123c4a246918b020af43484ce9801e0c0c000871707da33a28ebd2cb0431351e0078001060647fa596c7150e2e2ce45988587165933a66748d4183e234ca674cd331a82338c03f805f016e1db4434883f007a1c5438987171a9a33a468483ad166a19646a484bb1a85350601e87150e2e319625f8d331a120f6c6a441f383e207cc69d42bd8e3608442d785bd05790f5666482f919850af638a87130e2e2cc46028c03057a0f54683400f80021c5c900800e90070bdc8f543db875a1cac59c400f9a8a34cc00784ad09662a1c6a6400f801e319454382ff0e2a0004543807f03e2017c05b87691102200c3db87870ece21fc40885a10b4e1c4c6a68d47089a133c24583db1a8611c6044848487b700f403f83db08e23422632c00f097e0bfc67a807f03e2017c05b87691102200c3db84bb007a46146a18c65264a11ba007c00f1a6501d62588d48801f003c01e8a8700e9349e07b80d488d70c7406a400f9a6600f402f800f08d533a639685ad0b1911ae01e80758e2a1c5c6a48d4d0e5a01d459c400f83e212b403f84bd1a8633d417e80b70ed222043c387b710063194007846a98cb0bf406080c700fe122c246848f1a82319402a8d0919d202b21edc1f100fe003e0078d0886031c6c2de803d0e2a1c5c6b38cd71a2616bc18040b585fa33b201ecd450e2a0f6c00080b50b4a00f469391e723de0adc8eb51ef816a0f6c38a80010b421c6c8eb92210b81479e00086d70e2e1b841858d3307e20e2c2974d278002349c6a691d7243e477e38c86c90dbe1b5c3898cf51a3218a414986b50ea9475e01e8d32948f02dc523814c9a4f00f40c38d32992f1c643898d26991305f438b81e719123324607c38b07e128e638a8713146f02242444755946e28e43498a3c816b)) (q (ReplayFast.packedGroup 6 0x34840d885471321167e38a8c5f1986343c0d885471335121600087150e2e30fc2cf83ad1635063600186d7090a254c0c68ced075a1c6c38a87171636151c2348cfc831b000c24289870319263e257926a930f1b5c4a9c16f0e1923fe07f81888e8b1c7438d87150e321c5c17384a70e8a0eb44a988ff1a3a356c165854714b9254e635854702de240637186d70726002a47fc7150e2e123c52d8b2b0596151c69047458e2a1b8c36b871718be343c6868547091e2cac5e683d302de0e4c57e418d8006121459e871b0e2a1d1423480ed00c607c403f88ff075a08c44a9876911021e1c3db82bf058e494c48081ad031a06240808b0492a7251468e8ccf1ab6039c98a4945895e02dc07580e919892406076921091ff1c6c2de87151986343c68688838a8e1eb62d78b7e8e8b1c7438d87150e32129c0ef84690e891a361cd868c8e8b1c5438b87ad075a1d142a38b1a8f5b1c6c2de8c5f1986343c686848f0b5e2d62242cb3d03e201fc0008c3d189630fc620806301d612bc1d68231016e1da444087870f6e0afc16382cb059230c461d808500a612141be80ef186602a407f81ad031112161d6871b0e2a1cf4234c4bf0909000e00184691aca29fa3d4cd371a6a1c7438d87190e26318c25381df091e06c44d547a58002314c2cf8c4f120230fa1edc54712020f6a3bac72d0b5e30120a8c36f02020bf403187150e2e0eb41188adf15ca09e42c481510f591d06100871b0e2a34346618ced192212bc0748ca70f491a3638e871b0e321c5c25381df0eea0eb434687a906de33e4660874118b91ea638b8c8b193a1d0462a47759a1a330c6768c5f1922123c0d8836f130d1d1638b8c6b19a6356c3a0c1b1091e263a39ec71b0b7a000438a87170b3e313c6258c390d7716bc598468d8e2a1c4c38b8ae315be119456e44699a66350c00180d1150e1b5c371846907363534346873d07be33b2346c7130e2e34241d686ba88d3000c0688a8703fa082c1eec4691a11000e00183dd1a8229fa1eec3dd19622ca401e43dd965207ca0a8c8410f020542001cd331a8634241ee8a7f0dc61b5c001839b075a1a3438987170e7a340432c8b228e7b0dbc64c469787be3402346c7130e2e2b8c2c6c6591a990f76659800307b914ce1d688f887bb1b8c36b839b1a662ca400583dd1a851226647836919290f762a38d48843f1b8c36b839b00021c5438b8c3d186a31142cf821e800734240018a7f07ba12221edcd670e360f6a244c27502c634cc6a1871b0e2a11a4242c5c10b4111a61d687130e2e11a432c8b410e5a3522234c71b1ace151c1edc5bd07b6357a1eec27502c6350c00188cd1a1209d405a8d331a8a0eb491f83df095a03046808cd7046203a405b876911021e1c3db82bf058e47840c480ff24790f6e38a8717075a240459885af19ad09d60008c4680072a1c001800104ea058c61b4275897e000c00083db04ea058c62743db8002058c6244275800634240b1854700021c5438b83db1889000e05a8275196e32940748003150d09d65438d09016a12fc00182b7062e09d466980e90b190c5e6a780e919990ade69b80e9199109d62a387150e2e0f6a0c8c001187203a4625410781d2343205ac0b505f20bdc67940b5816a341a001c8cd00063422007ccf706d234a2001ccb3095a48fc05b876911021edc3c384bf01820c1c18f82c714760afc0068231032233dc2a38cfc80031c5c0008003241e000c00087150e261c5c0078089056e06ac01792250911003e38a871704ea021c00081ab003200b413481070006003c96085331a9a1eec2349237245e0c5c62d825f068e0f7432c82cb18cd0f7638a8717010e00040d580fb241a06b4001928d020e0f740598c770e8a00e43ba446987ba003c96092870cb2498213ac00300021c5c13a846887bb0f7404480010e2a1c4c38b82b7035600bc24480d309090f7600183dd000248ea1eec00307ba1a3496d873c8d1b038c0708003001e4af465243dd8006000438b83dd05da0fb21eec3dd020e003c960805f00d61c5c2998d4d0f7612dc93886950d1a1a5c684829314020aec8c345338e2e000413a800287bb0f7404080831a150f7600792c1020e000c1ee8485061a1eec6a6805f016e1d9c43f87510e8a196466f8cf6890b1c5c00083ed00050f76083800f195a32d465483dd095e32da1eec293001e32d404180030002017c38b80b70ed611a4655887b061a1ea492e83f0820f0f74001c0031a65041625f8c968007041400780030e820c0444184850e261c54044800f0002017c36b87190e2e1b846a68d19196634240718269035602040178489090e12b425d848b016e35143648d490a661d9c35a81070e5a21fc5fe88110b06134a441c4bd192d1d06001800f0e82121601e84bb090a09a46594741820a2cf40078d19196633d407182690e81000e6a18003001e4b049928d4c907f12dc9134187830e328a3ddcd1b1a0619646914003820a000c64b810500060adc134873d167a346467a84850e8327b464c4485801e000438a86d70dc2121401e473d80020384071873d0e811d1638a8717010e00040d5810b1a0631dc91a8cec890b14bc2d24003820a003c000805f0e2a1c5c06380cd01a612b425f8003007a0adc13481ab005a03ec08583011a32350c64c8c7d010602dc3b3876b10fe21ec3a8877d246a) (q (ReplayFast.packedGroup 6 0x2a5454c87730306049a083c16f020d07ce00280010dae07cc4a98c4883e7000c082800501ee0c0c0f888cd00d21b8c36b8d0905f209d40f9808502c605bc0b4839525720a14115831f064e002c16392d525c203543dc820110f62c1410f877d00c231ba10fc547160a0dac69641f38e361c64253816f020a03dc18180690e3a1b8c36b8719020e0ba419181f30036005c95c8281072a4b540fe80d483e71b7c0828719020e17f407b80690e361b8c36b86e102c601e41ca81692572144c22c80310871041e03486e30dae4abc0b18394820b0c0c3898619260500160828d350006341c00281071a9a196468b87190e261b2469b86b51745041e664871b0e2a34dc64b84bf0b7a220c69d4105800a000c03480010e321c4c38b81071892342c4f683ad009203b45938b2313fa04146ab868b0d262c9459084690d8d06361198262820f000c0028107031a47a410f83ad07ba07c438d87150dae1b842e0859d0a5e057c0f9874107be335c64381af2431087e38c86c91a06344c68686b50e522e9a0f9c71711e50636001830b000a1c7408388cd00d21c6c38c8713192e031c06084bf0b3e063402481f30d561b3403c828108ae08cc252899083e70e4c0f880690c3207cc21e807883e72e146a48d451996352c2a380eb0d721a42083c485020a09da002c1071a6a000c68380051a9a19640008c4501ea3324034871b0e321c4c0f98d370f521b14024807908ae34e42e084a51a6216d42468bd2820f350c002821f020e0f7c8f14107820e330a10fc003119a001413b81f119c61c6468483ad03e61b1410f87130e2e47a405b858d120d087e1d680f5060601a43b488810f6e0c7c16382c325c208ac117828108d2013432c8cea83e703d41818326800b34cc6a18003000a12fc466827501ea34241d6821f03e6332c15ec0e91a89087e25f871700c2222c64c820b09ad07ce5c281f2842f085c66780df18b1085e07480db18d107ce66582f901ea07c403480b70ece1da43b6887f110221a43cb87b70fe631d41b392b90052135c3b88212800b34cc0028d0b075a27f2002c1f300060c0c46680050f4a03d419380690e32085c362804d046611a41404217857a085c66980e9095e087a15ecd5b07b6343210fc71b0b7a27fc3898717043e085c6b38d0f075a1964117890724460b1210bc71b0b7a1c542a383db1a261dd4661400580060c0c46686d7042e03d469f83270d821c2c15e839303e61a5c05b876911021e1c6a481f30a8e002c1c08004857b0be41ea8d0f1a1a151c15e46978e3616f436b86e10d76356c34b8d0c8d771b5c37080e91986334c34bc3ad0a8e14a459643938e3616f438b8d091a92351466583ad0b5e240a10fc7150e2e336c6738cbf075a151c35d4217800230fc1d6873c800732cc0018d3282a300040b78c44801f01940268078800701fc001800103e22cf40a88217043e312467b8d1b1aae353c03184b301d602dc3b5887b0efa058c0b78c9b001e4b8a15fcb25174e0f4c57c421f8006054410b82bf0dc61b5c10f874507260f7c67686971a091d1638c86c90e8a0afe59e81f100fe348c6808d5f00c612bc07580b70ed222043c387b70002314c07981f100fe344c97e8231057e0b1c1658c6d24a60df40d688ff190d1d160b780010e261c5c61f8c4b075a196459f469786d21a5a3a0c7130e2e1eec9778b228e7319646b342178006054410b8d570e321c4c38b8d0b075a2c8c593868b0d922c9234bc72915f5085e0018151167a07c403f86df0dae1c6410f8277042e1b2491f86290e720eb46a2898f0ed222043db874104621a5a3a0c0ed0092021438d87190e2e0afc16282c70cb202b42529159164a1ae46b447399a26343435a8738842f000c0a8871d043e1c6c38c871705ce077c10b87f10006054438e821f0e36077c10b823100c62cf40f8807f0e8222043b489451a891d061d6807f0f6e0f7c15f82cb18d9085e59e8ced1986317c03181b1042e1a3639989a684ef0004389871718a630fc32c83ad1645087e68183df1a45063638d8715198a34842a385bd0f5a34720a8c1f100061b8c36b8713031a033c06886b10c0a087c67b8d0b04ee07f4100839b193605446a942779a1608c40318d1b0002312438980d1019e1ab435880bd0192333407389ed19fe296c14a8d54843f1c4c0c680d1019e1ab435880bd0192000c37186d70e321a340fe820107361d0413b8a01043d09de10081fd0c0a02f40648b3d000230fc6818ced1a1e324452d806302020dbc68887ab052a09da3a0c00312021d1410f468d8e26063406880cf0d5a1ac405e80c900061b8c36b87191476082c1cd868d0e820eb450080010e2e30f461a836f15b1296e02484688e83082c59e87408d1b1b8c36b818d019202f40688713019e1ac43568a3b04161a323f8c7f118b928ee0018719090a167c500c0490d9a11a63238078831b000437186d70e2e06346248d0b075a11a40b78393001e2b62234cd0b075a1c6c38a846913fb1c5438b8b1b164e1c6c6a985850b762c724f6cd0b1a361c7438c8717167524066878547120226ae000926293230b8c056421783e201fc38a87131a06317c66181b101ba085c4d1899b0f3a119c95849878eda02da2cfc71d0e361c6438b82e703be167c1d689871322151c3f88c6a93231c5438b8b1a930f1c5438b8cc518c2) (ReplayFast.packedGroup 6 0x42c61882e723a60b2c1038a730e56313a002c03d000609a40be8001000a01d49518c451a6a33cc6648d1703d205b404180e705e231ec07e8d39030e48340f2c2071a764c4c28f8a46830f34e46648cf305e207a400280b5835a34dc0738083131e16d490e876680eb000c1348005007a000403a8c4919ee346c9308ccd193605b41b780e718fe01cc3bc8d5110fe1e5c10c85b51a9d01d600182690dc61b5c1cd803d00162cf40be9269000a020c23380b503ea01d405e80d703ca02da03ac003007a09a437186d70736002c0be926908ce01d40b6834900ca119403c843d04d2001459e8083016a07d40d387670ed621fc43d88110efa07941038217035a061c07e8c791902320c64285a9099e039c638421783ea09a400280870e2a1c5c0d492f101f60dbc0a68cfb0a3e33f20f2c269000a021c38a8717241a06ac0d680fb030d069e0418945016e4a0c68e418783ea1d9c3b5887f10f61e5c3be814b06de33bc660926d042502d61348c8b192607ac07380b70ece21fc3cb82190426327c2d581ad1942081c9064075801605f4934846701062cf41348005010e000438a8717187a31049328c3518720dbc0fa80b70ece1dac43f887b0f2e1df40398c33021649cc0d4407381fa052a01ec073060601a4001808700021c5438b803d03f603dc0d5802d00324ae414092d9064e11a4623403d9a6601cc034800304d21c7437186d70e3200f41ca81a7255e09da01ec00300e601a401e92b9005a474c10386d704d21b840be926904ea006c05e852d02da07940688717010e1c540d48031255e1c6c2de8075199a326c6a88d530b56147c5818b2f07a62fd203ac06900f210f40d6830304d201d4671818700c2085c19340758e3a1c6c0f186d704d21b84296851300d201e421e81ad06061b7c38c81051a7e326422c85fd0872342405382f91a92018438986ad0d66020c38d85bd0e2e351403a8cd10a3e16a459782bb14f901d607480b4807b01cc001826906ce09d40b6803d24c2342c64d8c7f05f2018407e814b0efe21a43b6826919360184685808124c20c5c6a780b7096201d41038d52842f1c64362862b0d660adc10b8cc30cb2335210bc83f0106085c05a42b78e72343a10bd1e301d20c6205ac0b70ece21fc3cb8811042a49142d58d58807b09d4001834900e601a407a871b0b82020c18181a7058e05b43708079087a0d9c134817d0e2a1b5c5c2852f0b3a00f415b80b5042e4b1c64c80610586342442087bd058208bc6738cbf255a339215bc2f91a11085e38a871b0b821b5c13486e10a5e16745c2808306060c9c3598c9900c2085c43d876b102a20f405b82bd19a2333c669851f0b52162c23284cc842f01843be814b01fa31f20f9c02f087102d6134871d0e36078c10b8c9900c231cc9784073800601cc0fd80f7246e05f413486e30dae0e6c93480010e361c6405a92a3188a34d46798c631a0e19640b78d4d1a4a0c1c1b683271a6e129c360848f1a7a0a644f540b583f648dc0be926904d202d40a8817d24d21c6c38c84a71a8607c60f9800a82a307c424440b582de002c000871b0e3230f46248c3506de11942538ae880e7000c0398d35010633240be92a303d209a400280b51a6e0adc25780b70ece21fc3cb81e91a7216d410c4107820e002a039c00304d21b8c36b839b04ea054417f807306461b7c371823d07aa1c64362839287ab019407a834900f209a404386df0dc2115c0ba8401021600ca1a4c04b06910e4e07a82690e3a1c6413b8328864709d407a817d24d209a438d8719009a0e4c3629159094a0c8c6a14393810e1c5438b832707b6033c94b4349810e1c7438d87150e2e4aca191c00b030e11941918ae880e709d40b680f500ca09a4002817d24d2021c38d87150dc61b7c36b87190dc21704039823d0726012403c87092336115c193852f08021294067859d006600f407d834919ee333468583170e76326a1a4c00b030e0d2423291e315d219641b78cec87271c7438d81e307264832039c2750e3617040b680f504d2021c38e87150dae1c64370804d07b61b148ac852f094a16742608073063e02b406783d480e70c6c16b839300e50f6e38e871b064e0ca406782d707ab078c9064393840e07940be926904d2021c38e871b0e2a1c5c10b81e3035203ec1a48cf7199a355c64d8c7f1aa6319c1b7872d036a262a1a4c0050106061c41f80b70ed621ec3be814b06470dbc67686591a010b0e3b78781016e052c07e8c7101d23202083c465020e07c4574427785d2087e0e2817483e7119457441f186d60dbc6784151860e09d407a86d7232e0c9a083cc8f192a0da4574400580c2018c647400399664aec00181510009000e0f883ad020e001400186e30dae1c5c13a816f02c60e540f9827707be087c64d42778e2e34bc651836b15b107ce18580690dc61b5c38b839500160a1430c9295160a07cc10fd32915b107ce38b8547043e348494889e683e3001436b89ab0e19041e0f880050006233403486e30dae07cc671810704ee0b0c163816302de0e5495c822b25c21ee443d877d06460f7c64d932900c24b8a191c1f11a5e328c030836b25c50b0e07b92ce84ef000462483df18a5041e002800300021c7438a86e30dae1c5c61f810719b6058c648816f02d20184080932b25c634141ae839518ee1de4022834910fe))))) (q (q (q (ReplayFast.packedGroup 6 0xfba406c8372279202e0188434900745dc1314801829a1ffe15c87728ffb1e8490d47fb8f4232f23fcd18b04bd1fde18686ae8feb15e4392439987321ee2172c67705c50b86172872105c10b7602980ef05ba1fce0e880a88fe30c341f747ef8bee10da3bcc7790e15001608081e70ec21d746218005191a06241b383ab07cd1f8e2fb82608fbb19dc17347d783a2074c39247c78aea08a23e1c3fb07f21baa16fc05305be128c05642bd85be0af2335c7d90f990e6693e866a87230e4436e83988f8304f48a947bd81024b823ddc62b231101ce0f480728f6f11348bf406f80be01ba038c05f00e1062603f818884e3018c138409580fa025204cc07d01310b0604082c0831701fc0c5409180fa0242236c08308d909e6031827884e7018c139414d80c205320a7c061029d11be041846e812701f4049409780fa025a162c0810589063e03f818e8f6721f443947ad90fa20a23d5c87d0fb91ea643e884c8cdf21ec33747a590f61f8a3d1c87b0f451dde43d87768f4321fc65d466d90fe19b23cec87f10011e563fc87ee8f271fe43eb47878ff21f0a3c2c7f90f651dfe3fc87948efb211441c4779908a20aa3bac84510411dc6422880c8edf21143ff476d908a1e4a1fac86d07e91dae43688648ed321b442d476790da202a3afc86d0ff91d1e436884e8d2f221434b4745910a217a3a1c88510a91d063fb88428e7f1fdc418473d8fee205a2e5c8410b951cee434882e8e7321a43ce473791021e8236ac8790da91c2e43b86d48d7721d436a469790de1b522e5c8470b950fd63fd83f480271d1c00946918e86004a337c73f002519b639b8012856f038402f82b68cd7018c40146698202018491c427783ce09da333c069257116ee37d91c68b3f1bf4386458d878646d22b4c3c32351120604484808163021405840ad810a02b213fc06904fd120e0448482890f022424345678e2619a2143c069050d0a0e0348282850301a4140428580d20a121ddc7170775158e38a85628acb1c4c33645618e2a159226bc7150acd133638a856082b7019c0ad40ab810a02aa054c085015102be04280ae896b1c4c33544898e2619ba242c7130ccd01e6032807887831c5c1e043b98e2e0ee2234c0872285069604381a48347021c0d141a9810e06a2233c7150ad100f6231803c88031bec8cf43df809a456a1eec00118990f6e0008c4a87ab0004624439b800231021c9c001187d0d260008c3c8647000461d4319800230e218bc00118690c060008c3685ff000462242c38002314215ec2dd0e490ade93b806e84ef01fc07f81af0311087e2ed8032842f19d439241f185a21f4c0f2c86d0f81076e071923483b319c436641c58cfe1c920d5c1db0e4607620d3c68305c5061e37e870882a31f1c3db414ba596084a083c2010b4902de2d085a309de159a05ac8410fe901d614882971bb500f6001871707d21c5c00183050dae1b8c01e839704120fb201ed2790005002e3ae800590fe1e12001c0010e3a1b8c36b87190e2e000c0be8269007a00141ca92690016312468d8d2919364ca40328ad900ea342c15d8a4f05ce0b8c0e2804901da08cc1af828300f227a413282ab0c86355203ac6e30dae000c1348005072a00f40058c9b1a3634a405b8cf6801734cc0018269000a002c0fd923702fa1b8c36b839524d201d464c87150e2e021c0d58021005a02d413f81f106160dac99586591a5d01d6001817d0dc61b5c1348005072a49a400581fb246e1c6c38c8151094e07c2005c003007a001403a8301001501d60be80870e2a1c5c9518cc91a2e01840f480751a0e474c0d48207035a34fc90c40b786da0a444f4400b800600f4002818702fa1b8c36b8269072a49a40058467020e07c403a91d3019e081c05b836b0296331a03ac26900e9061e001800504d2087c05ac71b0e32129a03ac10b02e9001601e8003000200140b78c49188a020c0fd920d037e06b491b82690002310461a927b186230cc179806103ea00fc03a80910ebe22043b4898f189501d600082cb187d001601e800302fa000418080052546311469a8cc91a2e01840f4816d0106039c63d80fd1a720794001817d2546332401e8d171a6a07a40308301016a4832002c03d000609a4000871b0dae1b840028c491a36333464d816d01ce354403a82071aa616ec296818680eb35441348c9b18fe03f40308ccd24c248340d682130f3621ec3be814d0a36147c9648d52800b00f40028301000601d40b680b700c207d40d380cf040e34fc0a58c7119a2334c07e851f056d052e36b82690dc214b438d85bb03ea085c07380610106021c38a8717029606a40d69214842f347c69081878a3e16ac5b9414b80c201a401680fb04fe0d9c0c3814a834f000c01e871d060201d405b81f500c2021c38d87150e2e48340d581e301f603b410b81a704ee0ade0c3814c84ef334428d851f2592334a10bc069095a0354185883e834f000c90681ad007a0c0405b81f500c2020c90b803d1a31061e3bf88690eda069a05bd31b000501d60418269000231049328c35187201840fa8075186603f40c38207189e12d405b87670ed621fc43d87970efa08640a5814d06ce160c0054187800209a461a806101061c5490681ad04261e6c3ce887b10d21df43b6814d016e146c25684b50b4a313a03ac001187e310438e8719038a) (ReplayFast.packedGroup 6 0xe5a69bc5cd0c4934d614990809a6701a469982a905463eda699c06900ca36dc14e8da28ef31bd43bc91be9a631b94374823c9a5f0f141dd4c0f8612303a696c0c1017e1ac2694c3f70901156e2ad91d09a4f472413f4d25815202b4691c3c72295062617781889a4303bc0e080a89a3f02ec05c83f700b200ca68ec0ed00f1346e0e38c5e8ccb12f433283ff090534663b588369067118c32e41b9906606e268bc40d1a2b171c2f14c7f874631fa689c7210e3e077c0ee80510159190e2e686429a2318bc2e285e3092a343e3b8885098a317f42fd805b18a134362e7856698af171c62b865c9a170ce409a83629a1316142a44d078b8e21243a2865c9a0b1a242e4865c9a070f3434180a705cd340620a8427006507ce00c81f299ff015405848658112219267ed01d2066196481c4cfb8b8e1794626cc4d10a533e637d86490e1d33de0428cf58d0209641744cf18cb240ba677c0c7018a022436c86fb19b5190e32185fa99db09142f542b783ce0ada675c02904fd33a606380c30112021c36d85a308cd339e2638409220133562ba8cd499cb1c2c671c7750a09338633c872499bf15f42534cdb8aca122433886ae99af19c425a4cd58cf6330a669c5e519a31d1c3e94ccf865a0d32666c5731681332676281b11c39331e16682c91cf9331672e82cb1fa5330e0448085094d32ee2e385e4996332ec65881b103663b22658ccbb010a38840d78e4a995b119432e4cab8c72179244ac089010e15b444a48ab869a225e3c98822912b13a426b4893995a32c447c80270186056c0a480c5017202141f388970662167c1ce8cab0dfa0ea4448889511560dcc3ed91c1069608fc1248243114a224c17083271983192c38448ab8de622aa44bc0270186056c44b859f195705940b08caa997f1d1c2f14cbd848a31ca65dc085010e38ec79f81b51d7132b647c8cb511d9329e6538f5e9957021404385cb995632b2009c5cb002532e677681b31d2532ae6558ecb0366393265bc7e70fb532d61e9893e995b32b47a04cb38112021c27784d69963009c061815b196205942cf4cb1804e030c0ad8085010e06ac0b0859e995f06d40d78e40995b3aec0da8e3c995706bc0d88e22995306cc7294ca79d0e06c47c84a2986063292512ca29144a102c50d4ca584660a02336c063045a19b2651c101148d328609e8364993f07fc06a4c9d81ee080406a4c9b9936378c14b902c99370aac14882a91b8d2cd62778b348f3b171c2f4476580b6211a3aec08723051d6e2448675090111be39f875a83130b2c0c4446d889a110c793418981221d9496b401183de04040c44007896e196417d80df091e024c3ae87b50f3a11b4237800700222c0c0c282c4993303942578a46951b03945464c978cea159a64ac0e5089a01c2649c30507dd045e08b91d0948f01845234c9181fa06cc0f78189260e0532647c2cb04624b5a645c05b0065322611782cd25ad321e2eb8c858e061baa0a8c2ef0626054496b4c838c0219fc34080b09903080c088815a98ff0ccc1e5835e98fb1bfc1d2870c86530b6c07880ac86430ca405f832098f715f405381e298f30c141f84c778ae6170263ad03506d63c42639c5c50bc931c626d85350a0d31be3058c6d8e862122635c5c524b531a61d48c6782720d7a632c5730a21318e37f864b0e1d3186277856298bf042c0d14c5d89d2144262dc6710e49316633e865298af178c62ac7a910c510ee33c86cc886310c400e843a98a7015424e8c5187ee10ca627c7090db217f2626c7930695312e37386009893163c2dc4c4787521c32622c6d90e11310632585fa987f20dc3b38498987b15b4274851298770cd48c14c399036212c2f186cf0a0930de20784988a9f16242a74c3589d2145a619c64d0bf530c62738514982303dc2dc820122e12e1637285fd0bf6016c1fc84329683139c28947bf8e8a1efa59fc4290c012cf68d592a08cbf1a2c32f4b3b8b9e121259cc56f08f6133259bc571166b066c2b14b338846464a598c835103a141a597c5d30ba200ca596c6d90c0111ae18d846a96570f143924b29824606ea1d9c32f07652c8e04180810cc3171c3304b0589ba1532581c083096e1e8257ec08501de0352571c01904bd2b7e390872309492b762b784d68f8b1f143054a99842621340484a8780aa02aa53fc471146e0fdc8b24a7d86b2015c1324a5d81ca03640718e8094b70ae43ae4a3b836a0242500c049015527fe1018111034527f62ad846893db0dac64649eb81ea279e0279158935707d41b78c8c932309841e5898f84c2098c19b835e908319cc420421f8bba087a4c5c7210d89254e2bd8724928b0b643924907860a0c92481c2d5063d240633d832491ff0f2c1ae48f38aea1292445c1d10e49221641a8548910708b454691f704e1220625887a090ff0c1418f487da4ea024a43dc6750ac921e615c921a90ef173c2fd486f87da0fbc1e3886e90eb0c1c18f487387de21be19d918290db083442148698d5e1ab4432c5d50ac9217e27391ca90b71a7c06a48558212056a427c2150126213692f8798908f1f0c21b42b7806e06c415b4845897e1fda421c30d22dd21062e78564907b024409387770ec120e68fa8128906319c42b2482f8d66194a415c5790a2520a60188264904316d410a435386a60992348c14d22fa1a4240bc0bf017a)) (q (ReplayFast.packedGroup 6 0x26425084a304ee10dc2f0824f058e222c0544277813202ec00a84fb085204a40d680a9058e20bc18a40998176009400a80ab086606b404c40959c76070c07e80e3007210f46ad829303b61d4c92f91f50e6e04ac71e80951d3a07462268e9e812b08b40128015012a0b3c245824f0bc210d204ac095128a0b2c7e4412b802a008c3f785f704ca13ec1a3812a8387019c795844d1e51049e0938010819b103429b90f6816702cc21e80cb1ebe03340e18443089244620e1d0f5089e43ea066c0cb0176009400a8d6d064a1a0c3408434816704740598e3b01964bec21e80cd004a00546ad8127086610d461e85f70bda120471e8485051a231c45e88c108ca4434226910e824f049c226844721e9049e87b8443222902ce059806504ea047406680cb004a070c71d872525f6467425383cd07920b546ad8e3d051a22bc4478123117e30f42898a37016b1b942b340b3816a049c05981c3819202ec2be87c6824f032c05d82db120102d605d801501560ca405681d3079a3b22059c06504ea1d2a04cc4fb0251017602e850e808f15bc2534021851a3f52008c50f00220082022c1b501b6024a010c0651c1a019421e80c90176009400a804509f6140c7008433008e01743e3802080bb019403391c2804338fc03282750e4a01940338d9101fa01a46df80cd01960324010902f029a1dec3c09257016a47b402e8d9b03463a041d58df91b9e0bf41b783e104620b1413c86930caa18143588e1280bb01940338d9101fa05343bd91f524be009400a8433091601a46df80bb00fe01746bc8c530152382470582d9095e37647a080eb1945017607e803f192206cc04c812707560b1c1a383ce808f10f402284fb004a005403285031c0210cc2458e3f0a76019c6c880fd023a032c0d6857d008e35e401f805d0166366c0f081ef079a05343bd925f0126037413b405d80ca35e408e8d9f03c6036c02e40b380ca09d40e18724808f10f40128015086615f471f806900ca36fc0338d9104ea314c0538e091c16020c257874b1bb20bc40758a4703d207bc6cf8d211b3501160328067023a032401081d1016635e40228d9b034a07040b9404580ca04740e880b31af209d405d8015008a02ac0548683008e0ae416e894d03062cac47e42dd8d06378c4a48183165623ea15cc0650942382c21f8e00808f228c6f188a0808b01940338d9101fa07bc0a6877b23ea02cc6bc811d035a04a402380451c0236b40b980bb05be019413a87d6816701940338d9101fa02cc6cd81ef10021e22059c03f00ca019c6c880fd0196032401081a5035a04a43b9877705721d840a680b303d202446cf8dcf058e0b2c13bd19d1bb107460338c3d128e14ac2c78d4e8023143c03280671b2203f40348dbf04ea047421e80c90176009401080150a36353c7058e0d0a3e14dc21f8e0f1c0209dc2e08e530e4200446fc89ab0ef647d40e882dd1b363cfc0d18c3d0aba0f14692916b08650b7603280671b2203f40348dbf13561dec8fa81d124ae0bf405d80150f1235e416e80a91b5a0b1c6e7822d0f791e2601f81b30251074603280671b2203f40d681d1025200fc6bc401180ca032c0648e811b360fb4390806500ce364407e8275017600541d583c51a4a35e401f81b3002204a43bb87889d0303240108e80a05f01940338d91019200840fa81ef1bf2366c740c1c3076a068a729c27700ca09d408e80cd01921c9471f8c3d0b4909de01280150ae63a0202ec06500ce36440f480fd00d236fc06580c900ba394c10a879b0f32310c918807313560d9c6fc83e707560ed413b8d9a9ca701940da8d79019202ec0328021002a06b40d78e530151213e0da884ea03b17ec7c8c6e50a2d3d7e36191569e830bc417b8dca928b0b3c04a47418b9a17ea2c5c58b0e821e0a3a5c0cb0176251418f44d38e96134a79fc0c900424744776c3c703493b2e411879306a13b2603282750e4939f622690c299130bdc6444e2399a217aa287ce231a9e39f421e8ec9088e113487a850f21853b2621e90c5222a110c28790f69d730bdc92a4883851a220a73ecd4f1c4610f40328e7d1c1a382c21f8e010a1f143c743c16b0b81143e01280150a1e3a062ba84329cfb01946f54e539b360f140d14e4d8cfa1c92725c3e71bf139060f48218807b00f41ea4e3f804a005421b867f0865356e034904d1ab6412a71ed001089a3ffa71dce3b089a113c88f4e3ba22a114488c4e2380ca362c77a844d1ded38862e685fc9b8f1b9436c852e9a9335246e34e1d8bee29f2313d1c106a1188e31386d90c45378e2bc8b408fdf009400a87ee9b2b36547a181b31c9d36560da81af1c7d360625089449aff11ec2424d6f8d06029c2554d6d804a005433d8679086935ae6b68d811ad606c46bf4d6d9ada35bc0d98d949adb06d40d78d6c9acf359c6f54d47878e351a6edc6790bf535a62e285e29acf110c85d4d658d021c9269cc6ff074a34e26b1c6ff074e1c326afcfbb053e409a6adc06900ca11346df4c4d989a31ca6acc32d0492171463986f723e5355e273852e9aab0ea41324d538dfe1c326a8c2491ff1353e49d8733123d35261448de298f70f3463d4d478ae2066c0ee4d4587861c926a1c5710e49350644b92a09a7f01a40328db920460a7c7dc4d3d85260a347e84d3b8d020964625cc4b06b934e603480670666) (q (ReplayFast.packedGroup 6 0x9244e7480f873e273a2d9ca8b150a295c207880f069a1f4c3ea87670eea16ca407c39f13ad20263a0880714c2048c0d6880914d6103c8df87410e2e3b2c3928483003a0ff41fb81470ac63bcc1da872b1dd120268df874114c2048c0d68a8b081e3b2c241801d07ee051c778449982461264404880f103a1dfc2848b2909b205f42b14d0f8496103c68748078e82201c903d1e31d96120a8f1c031003a478a765c0d301823b2a901c5c90d261972403c8070ad633a2403c7410e2e118c3928ab30b8e2aa42078a41011e126440488070f521d142f1865d0c561a1c4c551ff8bc6474e8e9865ca3f70c3c36449b78e6626da8fcc3150f8d26ce4de873313652f4e5e9873317c147de3c9834ea3df2c043998aff23de29da580ca79160247be12591ed865a0d3a5e7cbcf0e662f628f5ca4b0e662912560cac30e662b028f4cad10e662b22765c31f1d95478e1ff83f70129310602980aa8e830f1438b91b50e821c942ab83bd23061b9c1a0833b1882478c1f74c41817a0344241801d07ee02ac1748c4104c919ae1b8866b199d479e42888530f261dd48ef834ea3c702fc069831b09060b9c00e80aaa3c31a4c55a51df8da614228e9c6870c561b12687c7c71a1e12622efc3ff0bbd473639989a716c6048c20785b38a1616cc24a51c78bfa199436251c38b9a18fc2fe51bf89ee06842b151ab849231ca654c4c7195145f632290329ab7103c8c747418ae2356a24fc3c522fa2cac24f849b05ce192c3a0831b0d8a12f4358517da36a45f41e28b2b093e0b9c174831b115e46aa8bec3c507721b9c595849f09360ba4620917ca36b0f1438b856f0e4946ae43980d1040a28dc8c5915890e70694439517d87720ef41a0917d04c946a65c4913d16f9465e1dc82050349464e18686c8a3231ccc49e4b2b8e2e2caa8c4c6fb0c51461e0608a36a1131a4c844518581a20fba8bfc02f146d45f600c801d034a034451b516f87ee14428b3c5750b71456e37f919aa2b300741325155843a03528a9c57d079a1c5c392514b8a12450e3ba8850a21f0ffc1fb85faa203107c3214203840604440d2509b8c82173481947418c821d02844c589224940e637e8528a0671bec310502f97461a3c5ce4f8b8fa20d427afca15073e2be27a3d0851f1616bc8444ad38d161a4c5694d0989ba34227a0c03306861e0627986ea8ee71e043b94f3f81d61fea765c4bd0d913b263f781789d032e6c3998b8a9ca72c9c3998b1c87670ecc8d5929896db2dbc3988b6c9c8733dc5b346638b921a4c3314e3f9c7e1ccc3988b909c7f2e9c39a8b929c7b2df43998b7299d333a45584e3b881a46426b7cab10e6a2ae26b6d2bf1745357e06580329a7f34fc5c74d5b8e2a2caa69fc733174934f62168d3b84b6180222ec64d083e1172699cab91a4b1cc455d4d1d885a12aa60bcc190e62305a688cecb0a1533de3998b6e99d31ccc55d4cc78e6a1ccc5d34cc58c7e1ac265ec1fb045131363168c4c99731c5c69242778c5a09da059c0db0165062606e81889957331c6624ca988163442651c6e707811d2e042874a8f1303fc3c4494580822512648cd331a7d31fe14b8d3c947700fc51d454f89c6153a637c67b0d991ef617c87bc928f15b44a3437b84720dea251c20709450266103809898cf0f2c6334045807e0112634c57d1add314e37e8ce8981f08246074bdd879631a25e0c62d18e51fc610687f0966b15c459a407380c201ca59dc7150e2e06a401787132416034451b82050005230619a88c0953319cc59d455b840e156a523c3c919ed280609c8c7e93fb012468e49ed840e27f24d5c67d0ce219ec4d580c1015e02b44bf801d090d26ae33e86710cf611c4241897f003a02c24bfc7210e3e25de0cd896f8ac625b6374918292c701fc04083b2929b1c7c2dc49498e6224f24a3c19b0d552406119827e91fb092465548fb8db61c32463c6db0e1123061e183b8917f18c465e48bd86060a12457c02d00320992451c02d0e2e0f041dc91c9078e13bc0d248a1850a0a0c1858303003600c4364867b08691fce07787f286f70dec141488f84660a0a445c6e70c49213e2e786730bf91d6e3ad856690871ba41cb482f809a4b9a400c33507860eea3f7c85502f51f5e02b81468f8f103c3ce47bb99723d8a012c02519523d1a3dbc5730a251e8e38185cd0c411e0671d87ba8eef03d419347739c76385c3db8e1a8ec3103c2068a188eb32f042058bdc8ab704642ad474b80ca03b4421414fa3f6053a0a5c1010362036c0a5474981da280239bc7230e3e0ba2355c4e90ac51aa61038c5e8cab1bac3e1850f8bb200ca010cd5f05260082037c0e100dd052e0f4814b13d9128e25d855d0b410f861e48d3a86530ea438743258cea176c23c8484862b0c54192896f049225da192c243048a25fa18ac96312da092c4b242df863e19f419342dd8aee0b161e68e4c857308241f742798d52034c35542778b8a31cc3478c6e849f0c0c14041db80aa02a20e1c7610f46093a0e0c5790a2d04ae0e080aa824f137428240b3807e213a04cc55d0349025612f860080bb036c54c4025836a06bc721401180ba004428780b3004a4274226909a804b10f4093805d0a1e004401c806504ea02ec012801501c6070c07e80951c76356c14982f103b61d443a98759246647d439b8749025638f411682730c0a) (ReplayFast.packedGroup 6 0x2f846158ca91785072e22e87170396127c2ba8b2b12f5127e22e81cb0e2e11c424380d301a200bc4bd83c516560c562bb88728397191c22e846303962bfc24f89d11366171c18a86870cba218c433881d0efa26a4399899c935f0e7c1a549a9937626c44d4913d0ca2061c4d743159366171c36291b10c560c542f288510eea26a43998bc8935326ec4d889a909ba14ec206850483971174238848701a6034425e8031003a201c13281cb1d952f366028bcd176e32a460641cb878a2cac2bf82e9039629fa57fc7171a452b362be849e929b46843a2894c958f2b345688ac315aa32a455f4a7f90de0ef2537d153093d191e53f864708ba1c5c69f897b9d9625ec238464794fe117432389d1a3c63b2c51b464793a229fc537812308ba1c5c2318ac70e6625ec7408a690496191c1a78bcf065a1bfc5784ac793a229fc537845d0e2e06b47658a37006200bc00e8267028e25ec0918e8114e6092c76f8edd0b5a2e4a541cecb08e129fe0d6845d078a127c238848701a60344017887294ef03bc0544a6f835a117438b89d1093e33a44bdcecb12f527460d6845d08e2121c06980d1005e3b2c1e2887292ff12f4362497b946e29fc2ba85bd0e4a00743f94873834a21ca4a6d203158e3424565487390e60ef224cc62b18e5117622e84990ee1203e1ce87108ee32534721449988ba118c4bf8771134619ec38f8ab7101e25ec24c8b5e92f719e46138733129a3052407c67d14dd1dc622e897f08c62bfc4bd8a77101e092c20787c713a221443b8877515061ccc4a6899c950719ec4a691cd137529e63288710915722ac285480f88ba19e438f880e94ef117453b87330cf625345ac4a778cf62d8a4e8c12323ce1e724bdc45d15fe25fc20086790cfa118c6608a7713a225e462a897a93a319f438f8463024629e439989d110921d1490185b91505274620785c70cfa1f1c2f182490c563314431920313a133163e8881d0a121b4c388839d069929e633e8a7293af09244eb4a778cf619f453c8733129a29da660c6790cfa2a2c399894d1501315690188630f5247e257fc45d129a33a23dfc5c70496197462a87be8e830cb437b8696892f09b4813445d88ba125c2b785b91c851c2e196834a8a0f33441a8445d892e15bc239874115fe11744bb868d0b7a141c3854c63a5e61b325f3d3010d99247e373918288bb125c2b785b908b91c2e325880710ea1b32283c0bf01ee1b3466286c888bb022438b8741092e15bc8df8aff035a117423b846319d234fc39281230c961c2c399891f0a0e13bc37e8c610e1e0edc1ce86eb0ba617340198b8d085a480c3018863047e3e2a283c7331696192c71e8bd909b61bc429b8af10a0e0cb440c88230d2e1e4c5f3470b8c9633a409181871726192c71e8bd909b631c457d88230eea0cb437c87930e162f9e1a785c3047e17f25ecc3a718c52f1637e8cc088bb107c255928f08b92bfe24b856f15fe2f142dc868d8d1a26725e4c5c70c5619142f289b510921d149014bc58e2e2d6e1e387248f7f171c3ce85e5080618ac25586c50d9a022c343830f0cba1efc1694aff892e2bfc2b785b91a7d2bfe3a0849715fe15bc5ad8bc9178a092c2dc812308c6191c1a7832d15f62f4e3998af09793171c0918463178a092c37f8bcf0fa61d1c3b591d30bc9191e2e387d30ed6197434387470f3a10345e4873324062e343238b4a979f4aa41a84bc99726171c3e987d50e8e1dd42f28c710c56061c71e4bc58e2e0eac39291630e6616e45344b5b8ade203a5abc6450e1d2c1e1d3870e9603478455d4aff8ade16e467446478c8e1b124cacacd0d262b2a24cc40f011e1262395c5c70e8e1dac8ff449792ee125c4cb8741240e125c555872b132929ee18786870d911cae4bb87410e2e390c5318ecb16ae2da42b58483011e092c3928031003a0ff405882670ac639941da872b1cb9265624b8741155625dc5e28a7b17ce023c1258ecb090600c400e80b104ce397a24bc977092e268c3a092070e8225dc24b897d12e6118c4ca8aff133e171c125840f1d961f1c2418849006200741fb874504ce3fe4393865c95ff26544de8ecb0496103c2418031003a0fdc1338ff292ef15c41e38976892f1d0490384968b6f12f440344978e82125c55b8123035a118c2db8a6f011e34fc5cb856b081e1262528c56b0e4916de3a08bd314c22f5c5f0856b0b6d125e3a09207092d20261368e6e900f192c36245b38c7e470c31186cb0f464b7224bc80702461d0423185b3092e1ccc40487230ad615542ab83bd23060f4419586dd0dce0cec528808f1a1e2c1c3798aff069a1f4c3e6876b0fb2480c1b88c1304d619143124aff873e28b2528c733179e2bfc8f785c70de61f3434b84db20722f1a404c807092e16cc2318123035a29445ad85b7849646fc3a087171d961c942418031003a0ff40a382670ac63b7c1da872b1db1125e2d984630e82201c09188090e4615ac2aa855723060cac19d8b01011e343c60c8b0f17920d343e987d50ece1db424b85b703792f261cf8a3296032f645ea8b010faa1dd46389039179120262d984630e82201c09181ad237e2024528c08f1a1e203e2dc8e8090132f641258ecb090600c400e814704ce3b6a2d9c4630e82201c0918a6110121c8c2b5855723060cac19d85b30e662a04528880f069a1f4c3a387c714af)))) (q (q (ReplayFast.packedGroup 6 0x29cc5ea840f08ca171c1258b550bd22ee45da88488b370f1c38b857d0b3325b471f41dd81461eb205bcc131109028e59a8d4f078e066c8c1833b0b3215c42cd8717016e2fe405f8b350b320f1c277819b0dfa460c2b88cb30146120c297801d03ba02b459b40a38ae2066c1e3847701462a12609c32d0df21eca4ebc9d714952ee637e919a92f71efc5a08403023a25ea4b6c67b0e491eb60cd83c712da1eb259bc15d03bd1eb62b8819b078e2cdc26b87ad1771028e09b80a303c130361258cfa824f10340934c0b8b921bdc3448c0984da182a32ecd190cb92fc601884f8824f049c5e84b098c5e31ca48fc24b0e1523561968c4c901b049c96f47f9a28617aa24fc2310311025604a877911aa0f1c38b8d3f1c7e390c670857116fe137424f8b5908ca46dc674880d236e38fc3258679078e247c3fc480d82fa451441a88370fa21dac2008bf1101a2c2224fcbd91c7d025646a8e43236e1de404a87331a7e38fc5c48b63093e11945ea8b55180a38f42ce85350b0644aa603c30b1a4d29fe2fd805b04bd25de06085a2812b0f1c0cd891f0ae225dc3d691830dd21b741a084d70976120c2d1801d07ee0774297815d14fe0252602c64f030d300e1888a0a980313c4375481da342152a093c835103a049a4d7c32d048626ba518cd010bf526ce18f86cc901b0cb44d989af14611fe640687f90bf92ffe5348311141929fe1e387ad1a2602fc53f4bf987de0ef25f7c4bb09052fb633c8c3297c319e48e147f980b61fe25eac4dd08ca14ec20484c70a0a12543b3881e97a313742a541dd83ba078407780ac979f006c0188432979b17346424bc7883218025dfc57d0cfe028c68e4bb98976168a5d4d1311f5e16bc89a4b0f950a0ee2565c08707792b1e0cb9182958b2b1487485b51f392b162d585a91f312af67cd90e70b5e43b2542c341068600ca517c087010a078250fc0831931220e17e888292ab0fdc24149478e2e0d042e986ea91ab15ec1e387170e4a19e471f48a180c23372431c64122d119862bd8660901b247c2fd47bf89ce14423d6c20d07791ea633f91008ef319fc57f47598e2e00cc1a086548e9b0fdc243472b89ce40e234ac7ad1069072e02880a8811b072c5d5808c8cc304ec28c408d811a34fa2efc67d165516b66688c72811b072c5d581cb08c602342d68471090e12f4018801d07fa0ffc1fb877122fa40e44ca85df0e3e1b14315865104ca1d3439587330cc21a543ac8c0117de2ee45178589081635423acc5c72406218c3d48c730bc609242058a1e8e571dc436286510e9a2f3456387790f7e1d645fc872b10191de65ea8bbb1462102c1248ff28e9b1de45fb8bbf158e306429c874c8bbf02340e585ad0bbe121a3dfcb5519522d8a3bcc73317da304c8448bfe8e9b30245fb8c23161e30642c184e30b920cb43bc45ad8cf615e42d68a370bbf0ff48b7408d839613a42b6808d22de120c25e87710bbe29ba34acabd15961d345624661978e2f443a68ba88bbf194461e871102da117a2d6cb2b1d95023667481cb09d215b42b18bcf0e2e19ec39283b71656472c8df808908c63a0404686450df61c3c1ce851108561b1432a868700221efc46a408d8cf6072c2b689470d1a13a42b18bcf0e2e1c941db83b51656472c239819f237e40e404689950dd6056c0fc842b114107e62b68c5c811b3a042e3867b09161acc23185df046e14442018be10c56345442488530e8a1e1c59186610cba1a1c17d86c9061e023413390030b5a3ffa046cbf1150a306c4aa89b305a61a548018feb1ffe02340fc84d297e3480c5c648a197c21c1c13088a1187a08f468f8cbd00f205e25f0cbe71315295e1258a5697af0c0c3634bcf8ada13a45e5c4290a212f2638185d90dd52ef602880f101512ed68d091a8975715cc2dc4acd8896111487a4ac18dce0ee23a6c6f10b8e1a4c901862f0e9a218a541c11d037529be2b684e90a2230f44e8c3f7136f016421a49b3950a090c51849b18cf2173431f85fa93572d8c0478a7293531c04375497b8a0e1e72403c33b07c60ee222ec56d09d20c5602d80570a2d072e40383150396117438b867b12f6390a403c3150cf629ba3b8c679100d0c5622e8471090e00bc0e583150ee23b2a18ac0d101a619f41e28b2b062a390a4cac71706761bfc375494d86760f02439c40d1a2e338c42847c78e4615dc323c1a52305127e33c89d084cf092c12489ca839711740e5871f0e4219ec13385bd08e2034c243802f01a2089443942679a7e11740e5867b090e0ffc23884bd22fa19f4018801d0cf2099c1fb89ab08c6127c32387331d022e345348b590d26092c2078ffc8c8f2534424873323d247ac5608995081e1f1c83782cd1d35127e33d848707fe11c425e917d0cfa00c400e867904ce0fdc23186471d0219ec33e8a730496127c5ea840f1fe5127e5b1840f093d191e56385b78ca2116224fcff90b5a3fda0e5c45d093e1c5c4bd849f0396191c59585771345127e22e849f13a229bc2db8470893f11740e586471352127c4db8aff1505127e23189c515fe11c424384bd07fe1b148be8651093d26a622e81cb08c62cac5668471090e12f41fe83ff07ee1b148be8651093e26a44d889b321f216242c2903917e126ce207840d175526c660a8bd7177a161467349a9980e300c5e58c0b19522ed224fcc27183a) (ReplayFast.packedGroup 6 0x3b4c71481b11d8521360da81b31e91086e10d8a9b0486294a10dc249048a28fa0e1c0db036a0114426821a8083010416781c3128933ae67580d4a4eb0c343565273805610d20a6c101029949c68bb8a7ca4df1a9c2b3526d8a8a0692935c03700e149a608a815aa4c7006493143b186620ec2933c207034549962598e9ca4c700bc21a4345806200bc1a287c2a3af07a48eb8c8ca4c3084463b525da4ba40c41b790b2a4bb0db41b5903aa4b71a042fd4ac5873e2ac2410c0e910412af65628abca4ab26244b5826d1369494e2e686410bf9493e1838cd90a610ffe1ff84d70ac617fc1fb8bee9a1b19cc686406380c2018c1ba524b8e421b32272cc430cde1394804524788f62b72922c30b0509490e0918ccea4831bf4387523f9dd200cc097835ea47b0d7439085fca477050428a43ff8dca158c26b83ff17dd48e638a8d42a46f428475082cb20e548d689f8510a46711fc266523180b63a0a914ca1715760e7c57d522783f6068a912c6b501d60bec257807f0f95488e8e48282915b021417088ac831703fc0f3818aa443044404c4073808a296c03946ab8ada1aaa90fc36f216d31c6667889718e1487612485ea989b0924626521b8baa48321ddc3c7077548662118bec872f01a403386e70db20e5a34bc32f0d2d485e636860ca42b212c639823f05c548461e283b8a41f2b04906c6770acd190e2118642a40f099413183c906664b4213bc6ef04ed422e338908a9a3b0f2c68e52038aea170269ec6831a792cfe33f8b3e8e9708343a542e5878a0b924a2c0dd128928ee06d8a3a98c315ac6304cdd8ae2337289ac681226940e61e1903891470d0445151ff83d240228fccfcd012947be42585eaa3d7048c95051e787921c92219c0590865478e1838c9c97cf2f9c36251e1810a022425451d3810e022426b4f8b9dbe3e2a1bfc37f0dd5473e36d86dd023521be1e38087018603144378acaa39b03b405651c38ba2106c2fd51a9969e1a4c5a84d5f818a357a8bed221000545be5d085c91749458e918875280bb00fc0f5805ca2ab187c37551538cf2173c6288faea28b13a427691d0a287121c0014a2f8af604ec51751358ba6094c2fe512b82ca14aa0acc70502b214ba832c033032e0ef2600c705180104ce12e8132a06b1a842b34c618b1e31827e6c717078e32a2123c24725313f1620d84eb0a2d1e0638087809ce3417c7e282cf1ce139ce65590611ce60b3c7e34e83811240d2111c3cb0272088c0f14e77841a0eea731ce6320ca3a0c1668fd89cc7398c16482cf1ced398e73182cb1f99440605c90f9818a0c7a66ec19919b943b639292d303bd43a61838566a1171a742b3508980b617ea837cd2d10e929fe373823514fd40e619a835ea06f08148e84ae3805a2b8a81ac3f70065408e33c86c4a01303f40a64ffd81e236e27fcc65905813fd651c80029fe70ff42404feb9be2421c149903497f302f45fc4fe989b621c2099c3cb02653f8e18482809f730c343584faf8b9e19e42b24195832a158a099d1511dd204ca74dc7031dbe1baa099c13306bd326e74d89e898ff326c6d48c7f1f713e7612182b09f3742447f782c920d53e2e38287809de704cc0194ee9866e0ce40194edf867a3b7a673c0690196339a6dccd2d0d9116f62cb85bc993736e464d4edf867e00ca76cc6b10d953b2e8498dff0526410274dc3d313f539be18582809ccb473c0014e5da06a3f9c1468df09a17342c1b183370065388e57b869315e92c065808ab69b730a7c1448db89be737cc8458293206d35463998a0c9a9f078c0f0821d23a1348e10e820e9a3f029c66f4d1d82720d9264dd02318fe374a157cb1707a62baa14ccc9b055e0aac14c8db69a33043408786ea9a2f19dc38987249a2708042d14d0f84464552662ccc520460a6c6e94b078dfe2c1a684c1130a5d339e03380c907da0e4266ec4f70ac5331614a82ad1b71330654b8cbd87a62a824b7c3cd0b9e19dc2b38cbd033615c44b783bd061a08344374cbd8ef2173c33b85670aca12f424083f70bf6192c71f8cb38cee0f343898ca98aee1c9264cc43908b53216539873114e131763448ba098ab388c1a54c338aee170260ec16908b5306e7e28fe90cb23f8a60cc4dd09b62dc260ac095182715dc9534bf9818216925facb8917ab1cc45c34bb5a3e62f025abc01112192cde2bd85128f5b1eb41a54b358e021bac287c5d70a1d1b4e01882628a971b4c2a549d78e7a1e7a4bdc3ef061a0c2431147b3865a1bcc3d948858cf612aa3ced1a117a1166e33d8afe8b331bec5ab40b7816e2fd20eec8970a1102de3988bf28147092c4eb4095812a3a0404a85990b3646dc05b80a31a7e38fc5bf8ce91772295c0ee857b12f507765ac8e3f1a7e390c21884dd081e11943ce8849234215242c0808d081e11941308ff4816f46dc2cd8599012a0f1c38b80b70af61c9434281dd1a7e2d645bf859d19d21194046826116e62e4c133858920111eb6668879c816f46dc2cd859903ba34fc7218b5916fe13742328d630b8e33a45bf8b9316e62bc42c480b68b3302541e387170e661eb42bd87250b321a140ee8b8916c634fc5398465236e2aec125888512f7167c1ce897a910b1ccc5398abb04962e2471e859d0b06023413090088b331eb42bd83c70e2e16623d6c7330b36390c0ee91b717122d8c55d8d3f1c7e)) (q (ReplayFast.packedGroup 6 0x331633e86c4996b03f48f248ef810223ba441c36f110532c602d8438995301440a34c9d80b2051a644c1550a5d286e94b8a1a98a70efc10283b8983308842df4299853233146f94b31840e154c9054a7f94fe0982537c4dd16621522481ca0d11a71ccc50b428f9a920a3c46989031a920a3c4698da692bb27741338a0e851f352415082a7051e36da481c2951b451b1e33890e90d421b1a008c0110ce21c4c36686c518c61a7c38486db0dfa33bc64e895d18321c8c2e091730b4602f410384d7248e29bc481884e98331c948c7857322e52576389867119121c9436287090dfa1bfc36e895d0d3e1604629856b1952169473b8b5515ce2d14589899316920f4c1988c19195b060c8d14c89802219c4362869f18c61b343848cef193a257439185c11875314e4ae8c3b96aa1ccc5a54a9b9eea43ac8688f351f56052c753495d8ee6257488c86710d9a03d454d896121f52a6e21f911e92bb19c4366877312ba294e07a8961809e01e24aecacd12b343dc2209114927f3144218490d803600c421b4011921a203c00849318b9232b248dc0891061242e33f890a804b009454d490b8af210a48f04905802e00a4132465d88ca19742a448ef85f24792432c67710c9236e341914c91b31b743738620850f21a425a401f803e0a1a462c0850a660b9a45dccc91d69229e7238f3b03663b12299c085002e00a4340826505c1007e46c88b9003e030c06380b9018a33ac00b802907de14cc3d387bd063e097c46945338a6618ac45d88ef0e1114ce156829b003e030c06380b9018a33ac0448029010e18ac29984670ac21b948a0871f118a409c05c80c5018e229a299c01f0186031c05c80c519d60a6c46d8089010e14cc7a8901f0a8e246a299c01f0186031c05c80c519d60a6c0438f53018a030c1f7829b003e031c05c8ceb0a6640ea46dc0c501860fbc0439021207e14cc7ab48d385360ab41538fb6850f2364143475d86761d72465c08706760efa316c1b31c910a1e143862b0c5a031c06280c3003e02e467588b18df634da316c2870c5a440434092ad018e031405c862b114f2f9c19348a59b2a294a316c62d018a224606183ee874b0e944488d71059235d2448c2cb059a369a316c2870c56224431688f89123021c1de87bd0e422242316d2ad126223b4315862d11a60aec4488679127232d435b90609123005c0148711189e0ea412f462d91da0cc40428a4705c2238411f88b9073e0d2c38487cd127e1bb437d87d907a636cc4964287850e2364316488b8dba222a316c0b9002e18ac3168079233633bc95a88ca8c5b031406180b9010a005c014808707de0c9c45886dd0df633bc46d83c102de05b41d481ab04ca18b465888a7114a18c444848ef8112021c36d8c530ad6135a46dc62b0e2123663158b069197031405c86cb05be1b12464c0df091e1342462c0c7018a022466d48c39b6a19646e442158362085245dc0c70186061c2d248b38df61c22458c62b0e1122b60c385a28f7b021c1e283bc8f4f021c1e18c3a8c5b0214170862d0f4e18e44ac88d9057624123d3c8c9115a0aec459462d91b6258415d890a874b35cc6d282cf1b950a1e143862b0df61c3c1d38605018a00a413f8dbf002e35546e7828f074a1e9c75c43a59b9e08c40438d9b010a35e406280c3059a32243de83ab1c950a1e46282870c5a0e94318862f018a030c0138029050222ec6df8bb9074e056c4588d9106de0fbc6fc43a5850e031400b802911860a046df828f04da36b447783a504c918b64ae86310c5a232a4aec95d0c6a230a143c62b0e1e031c062802919de1bfc35882871c26181c6df48c58c561c44062801700520a044628dbf051e35566aa8daca56b031c06286ad08021ac291ec6d90dba48f27c8c57908523e4459f5267805e13d456e926709994ace1e283052306081406a52b1878a2c3a957c5cf005e0d0c9068841077e12f40d08480a55b02244204d3b8d0210bc69d52ab878a0b94564c2e901e202aa540c5d304a62cfa52bc5b90e3e1b12522c4bd0fed27864f08ac9048a2912414c05b105210da516ca571502090c5165249a49228aa368c6d106951f3e3e787daa3e747cc2f1427385e209ca951c0a105d54a762e28740a53707d480445bd844216f28f1d1e30d8930463668c110b814a5e4ef812312d1302637b8c08a52b491445e86c6a5274adc7ce52918e861f32946c3cd12a54a2e124839f065a33ea944c62925120e1437552898612349a943c3fd0ab228da942cd190065202e00d880aa5070cdc1ae527f8d0217f293ec44321312f2e2bc8bca9f173e2c01951e3897e478a73bc2071ced49ee2778ff29b6709b419883709a9349ec6a48db2a4f749ec149828d1fb949ee7e0829f2059401e02f80611b213e3e80384b31ffd039607280e11f1d49de01880290046006c1e38b0ea39b08cc53e415989ce05628c7c7150ada1c92845c56b0aee06927a4c71f0e460b9a769c04923993b467fa83f700053b3602c8510904b463c26d8824875f0f4c19883ae9d8f12fc93a47c98baa422a189c2cf01ba49f43e483129d8719fc3014ebd8216043c2b14e39836a06bc71c4eb786be1c743754e2997422c841e98af4871708cc1c58e27861209fa70fc40b0bc5294e5298e24947f28fc70f4a9b9c4e3b040d88ed094a73b340d88ebc947f3adc0d88ec6928b) (q (ReplayFast.packedGroup 6 0x1ecc3be8889253236cc2a4872f048209241f98657002504860db82af16ca2aac29e814d03061cec0908f611b321d5c64a41b78a822a5c5778123036d150619883d3029a13fc0918cad155d053675d8eeb1d5e36240a6844d0a821e0a47ccad924862a8247ac45f16ad16f64d38b2715762e2498081b7830606da0c0d2d9030114b618d86c883031c8c2e082270b7216542c083c50a160f342de851b07920fa499e859f02d605940b78ccd0302350447a8985152e2bbc57581230a5923d61e990dc8303482c58b898d11ea23e45508b1b024603547608d8d1d663bf453782ed030205fc50f4d4197122aec5b793010a5931264c6854b8a96269a3c7d18d1939152e1e98984836f06dc3c7878d0fa246842a5834c8a5b35048d3450b879a0f1428586fd09de31842c7852c8a171c8c1e283c9079a312499c86fd1c8638fc674868d1ca6048c5dc8c3b0b3e0e7495087d30faa1d1c3ba93430a16142429d86cf0e122f145ac862b22023a029a1cc3b08122d2c3998b6296972d642048b4aa16b264c29d899c9893061c1e283c9079a312269fd0b520fa1ad485c4c498e4634fc3228c491c7d3fe61978cfa9a7f167c1ce872318924d0c37e84ef266e14bc4ff924719d234fc5aa8b9316de2c9c4d3853b1ff238fc2068bc51d0134fe31587331c8638fc69f8e53171a26745068bc50b92048c7408249069d4d0e3918c49177238fa9a0cab9142a4a2c5d1533f8dce0cfc518533d873a167a296c9ff0a594cee54382e0a67313bc99bc6fd266b2d04973d2e70b3d35566aa8b9aa5e32c9457c8b8725e22692999c1131c254cc651284d6a65f138c2c48520a65b04c409f8032a65708a40b8421583ce0852647c2f1191d09c617e8270a4cf11dc9334fc38d063f0a960c04d031923ce33d88f2a4df176493740e581c60392935c0d924d5062e0d7818aa36319ec8d852bf839a4afa832c1bf258121de3398876a06b15cc28c5009868208f25e4c3c720c9028e1a380a28f8f15ac3e34bb78ce240d25d9c33d179116ce33c85b2975b2eb45db85871765162e2c59008a6533d24130532781a208a2992c0ef150d04ae077812aa373015c8dc421581b608520a6c1ef02994c8e02a83f7093a10d22a9c207021607242a950f58aba45d2421c6db1085408681090f5088e10fc70550f5a1ea11347005021a04243da6b3cd6721854c861848284a63f19f494651cba3961b6c8cd531d8c761be42e2826d0c192bfe3418afea6371bdc6d953198ba617f298bc40d1049388637d909b1a6e38841858900a62b0794169409d80ee027407c5313827e109428a427b84f608f2988cd6302b5215693488550a254c3e2098510a61b1a0c5954d5b8b8a302265fc40f1ab632fc40f530b8b8a18bc30453098c6e09b48275021a0424452285c1230a15334609181b68bcb00445f3434f8bca33441a753078ade19fc23b841909510c4e1448312a6070e8c91f813d23794c065b78123134d2b3e1218245159d49ee37e927b0dd54a0620f8beca3c7478c3664f0581024a02675cf0519d638ba4d4c5cd13514bfe14283090771302e31a8c0aa5fb192c97d434f865e0d3a5e0c507178116b62d68350a5f719e42fe52f98752167a97bc5f30ca54bd61ae92f38dba1c32978c18307614bbe2e29100a5cf058429752e58cea2bfa725c6731c954b8e3d782b2a5c30cc443848fb91f646b296fc24b1096470436885e4a5b73cfc3729246a5b30e9c2cf52d58af6078c0d583c722894b4e10f88308d7f1afc39246d58b8a1bd436a4c55865e3152789c5cf1e7d3b0e30c9244944f107c7614a25834606a410384cc8ec31d845128a269e0b022c6758f05059e3c4a968c08b059639c2512ca250ec2102451047618ec22892057c0ef015d34460918d10a59b0f4c5aa52c98172030c11452c59f720ee2685c3c904b2342a961c10b03494b0608581fb03494afe07792bd80a202aa95dcee91fea1baa6bfc6751afd4ae612490eb06a14ade016801904c54a5e33b9287878a0ba291ec57912d9468e53d82b0a2e719ec8a44c5b8e26316a42dc69d24351a86350885aa2ab193c91e870ea29b0f247748362a203103c2f141c188560702875ccd10bcd16f639185bc99f7092467d4f35844e16fa776ceed07713a1633e86cc9cf33cd47428e67059239e2868c7030729419e36d86e9072940862218e0ca03f01a475c4ff9824635042854fc38e2a15bc8f34f818d0218021ffc84f07fd3d5e10685a29ea719dc2b24f518bba3cfe23d887a92a70f1c38b89529a3f1a0c68f4c9f861a327a79dc49d0e993cd679a9067059a3f7279ac2cf05963f3a440c0e911013c1e13c86af097a1592762c0bf04fd09c61b782709d7308cc64545538aa606921a9c05b0bee0d4c6454eb5a3920a02725c5cf0c01392651b84830ade158a718c61d22a938ae17d8ff88eb715643ad92869c2708240ad4df3860e4be26e7c0f313cd372635a8f3e9b6b019407a80d499171f0c645473f817e030435745418e7e15026d2c4bb250d2cf659e929e9b2b144c8d68c5e9b2316d42d48f809aeb3dec2da8fd69ae702a42554d5595e60f4c58f4d49949e29641e98a7299df2bc41e98b1c98a70f146294ceb99d60b341648e3099d738ac1658f0699b702ac17041958ae2065232ec4e30cb90be617c8fc305e63f1a17cc2ef05f23f4a664c6c108b1) (ReplayFast.packedGroup 6 0x93e11992dd04fe42841859127029712cc35a84d4812f0014119809702964b7413f91d9061644647d28ef9224e428483990e102de03f425980eb03ea43241b588ee829744641b3800504660134032814b049e0a047f18e6f018a481c68080fb224e428483990e1096603ac0fa88ee82970e0c30e827d06ce025c002843d009a08cc0328d4b1f4a3be490384150bf2107c19f8f6d0a6607bc33487830e7a4444257856501fa447c032814b0a3e1042299c089097a120499f899a829703f488f80650aca44440a58411a24612fc299820115fa104406f8ea08a671d2c7638ea10d66232219fc415010e340408c8e9a8297151c2d4858a812f446419f814b194a0e0c1b380e903d208440a48005009a01945d88415083e05d49758ef901fa104404b84bd0e2a1202208d07321c2444425788ee870700145e8414b8296446219fc23304fe052e176830b223e03a40f480610b6a41cc89380810966043e9098e40812f08cc741833f240e05d42f8841f070626343758d0d09ee1d32002c233009a05a464a8cd10292001419f810b012e35740b6812f025a043c1328fe3083e1d2454d4097800a042c07d802f004e307466881e9192a0d9c119804d00ca3234621879b223e3db42da8821042a06b4750928f01da4af43e0841f04c900166a58065046648c464a804d195a10446088533223203140618085010e05b46688c1d01d243e416390c91d4244447b6814b091e06c48708005012d14ce032804d0466104460880c5194a48c460e853306b604e40a0864325821ea441e8085246e3a84888848f11ad20f60428087107a3a9c8f88f748c870214015825905ce1a0c443453384be099446285330c860f3464e4411992a01340b68065046648c460e8cd103d2052403081690dba1c0c1c68a29050239bc06280cf1a0200cc0c6826508220b1c5b381390e92317c54d90a1224e41cc88892251ed932b6026823300ca02e405f8cad1821043e087812f179a0992668c15f1e5d32b63818ca4992b08cc96e827f23b2057c185816d1e5e1b2c89391192142438486486b506d62be260ec1691f4930466458d0106aa09925e8c7a3176308cc0269206945328a40af90d096cf08cc02680650f7a0f144608b0f0772099401785d106761a04090889a9697043c3eb4b3f8b8208042dc4b1b8a1a45b258bcc1d0b8118063eb8c9d0c011b5612491f70da92ac63a3875f0ed2179c22a828d0c1929be2508a8694973d4c25e920c80df062c8b1806e946319dc2ee85668fbb0f143ee4a1f8c9e49024d1ceed0781266e0348033050209fc27b8bcc931b12f47378d2909ee38c2138c1a109ee046a0a7c1f506de053c13848f99f9639841658fd6824f17141248126913f16142c18bb0912f225c7d585a91751226e7628078913301940259284912f16ac5d440a38146279412282491495222609681aa910f013c21c48478966372241ed0791d4e0b2c855483587d22a148c1437f9dbe0dfa411c03f01ba0b2c07f81b3107901be01c806e8f570ccc8de86eb0a1a211a3cec71f254d19362ba86cd094e03c40ed41258d02193409291351a011cbe2ad86a91662144a2d8c51f1e3d076e25381db0949152e3908be10c7e142e16a86cc89531c8c3908c10869f092431c8c54829b18bc2e28e1e824f18c42f3408b97961b9459f4013824e20d4009850b079a0f143918721029a2c745bf899d171a060c4268b6702460d3c5c58c0501164cf48f5408b824613743e687d523421db43ba8b0516521424231808b080612a45a5434f8b8a0d3c506414d8a160f340938835078a1c8c0a6899b17062c6c4268b650246152c5c08a0b0b8a0d3e1248631069d152e0a6850b030e192c397414d829a1c8c42680131c8505360938013079a0f241e2814d0d1a1c8c09191a71032208c8d0877f0a96060c8e285b117a1053639a812700260f341e2853b0dfa167c384839d0f3a0534589865116491e7685a8651134905360c1814d23d616ac3ce87cc8a974b6499e898d0a9623e444b91a6824f004c1e48d6f0a160f241e683c5024e2abc4be81831541049e009850b0792049c55887ab155d049e5dc80130a160f243918bc5109a47a45588aaf154e2aac29d8126909b139c99b483580261f462008e3e8f57161455d472f8e6a2e1a32dc17300f203d4853465781e6003a2dec84d1caa06bc7224595802e49ca2a5c11d131a2a840918b41162d15262008d328a831714306453d87da0c148c9452d8e4616e21f9c3c524020b82092c1250bf506f6017801d028d004e3918013199a3a1c2cf41b7973606063988b9880271c8c00985b8829b060c8f5919919a10496597825b0c05048689a8a30823f1cc455c40138b02142c1e683c9078a1c8c2e0821100264cf42de4013878a4b6439185c1044e08442c0850b079a0f24390859f073a05ac0b2816f002626345508b1b162e23e409184dd0f9a1f548d0876d0eea15240de850908c6022c248916b1629004e1e483cd0a16060439185c10422167c1ce83c50b2e0fa490585950b02169c28d87210242152c4cd889d130a25f444c889b113e265c4b3814d09ba1bcc06a811f024a004c1d783f3036e152441a87d10f564a646d9823f04922684929899e87e71bcc1e683c50e424b8444387310e5e4bc4343852c836f118c2e1865b0aca268a009c6f30fd21fb43ca87d10f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c45a80150bfe24a449a84d11a72193c474892304da324411f82771275005606484d1019602ec0348065002a008c03387110c9e22d4193826518fd019e03388e911ba0e7c45a406789a201a40338843072e265467345ff8c92162e06484d1019602ec0348065116a0c9c14c451f8cfa479a064c4d10196032403480670a3e2d5c2c586ff07de23a42ebd25d1e3e0da4787458b89a21c3228fca7909a3134449d44f587463c82268c731126a0e745ab80650ca223d225bc3c322e512ce274846888231b9c36e86e30dd2189460388d8872b19fc214857920390e3e32787088717171431d8ab08713193c38486d90bfd0cce07989610a310bbe36c86db166508563258c4e83e7174c11985fc831b28b44f04097812e22ea0a5c14b036606c4767414b9c4a06bc728410f8a8e3dca080c6592105025e45381b5035e38da02ec05d1d1e03ac73d405d81ba037c84240439f6616d4899400d8592396a004c3c323050016002804d00f2002405f8ca50c3208cc583889a801301940268233000a226c03c80b900ba02fc652809703e613d406080bd0cae00247d0800d0b4e16ac2d19116801b013400280790012446c32b8fa100ca02fc65280b90466226c04b81f31e5213d41b380d7018202f400684b9096e445c88685a50aba475c0808f68801b0194026800500f202fc65280b90466226c04b81f300123ca432b8fa103d227f474e807d00c20bbc06b810e80130194026800500f202fc65280b90466226c04b805d03e627f41ef87030c2a0634177836701ae195c0068e331c9e3a8c73f8e9700c207a42da9265087e052c40a881118861e840048214801b0194026800500f202fc65280b90466226c04b805d03e627f41ef87030c2a06341778657001a3c9421f84931e063cc4021807d0b6a0ccc35a8847128625041c2c67b0d9107ce02680050466226c03c80bf194a057c0f943339e2e42540af849301663b9a021c00d009a0014119889b00f202fc65280650172025c02181f38c82481a021c05d009a00144fe823311360f7c03c80bf194a1c0c03280b9012e18540c680c1017a195c0af84f51e4a3c0c21f85b503da0e24796838507061692006c07d00ba013400289fd0466226c1ef8079017e329438180650172025c30a818d05de0d9c06b865700c205240068fa71f1a332c7cf84b30d6a10fc249804309a21fec28f881303ea3d0c92f8f9701264bac1c29289035a162c0ba400d80c201f402e804d000a27f4119889b07be01e405f8ca50e06019405c80970c2a0634177836701ae07a42da838b001a175c87e8d4d1df6010c68c91d71c8204043cc87971ede497c3d0888101260cfc1c79124801b00144fe804d00f2035c119889b06ce0bbc1ef80bf194a1c0c03280b9012e18540c6838b00ba16d40f4814900c201f425991e50c421e8495280fb001a1e5c4089305104206b40f98ef11dce10fc0a541f3809a00144fe823311360f7c03c80bf194a1c0c03280b9012e18540c681f304be1f5c7a4923483e700140b6804d00f202fc6528065017208cc44d80970c2a1c0c1ef865713fa0ccc1ca8705245618747ac81f31ece0b2c715405d85de0134002807901ae0f7c32b89fd00ba018488a8e9f213a3e8c890807d03d2104425987cb059641c21c5c1e900fa03f403991e50966175a101c65702e9063611985f7031a099490391cd079248b43d5405d800a0f7c84e804d000a01e405f8ca500ca02e4119889b012e185438189fd00ba0b1c4178347066628041c1838b02be080c77b8e9f20e2208c7b5438b9c660b2c78a405d9e56001432b89fd0716057c77b8e9f21ba3e8c0da805c85df00141ef82ee8c3b08cc0268005113601e405f8ca50e06195c1c592eb070a18740ba42ef85de428c17d906285df0bbc17a90748e0b47f42c592888c8707a40fa8f988c4301fc450461d81121bac1fe88988ab3156425d8ff28baf43f42498ea28b17021c8a383832585147e259806100fe07bc08088470a3e4792299c67d0d91147e0748f8c87db030c3d383ec89eb1c142978dc70dc21ba427a44118822445228bd13f0a2d13de1e98b2489eb30047c544d58a3e427a208c6b521390e8e86f851f21b90e563818394800b0e8c00284588747192444786ff04660134324888f1fc6104426a439586660e8c1ca44d5874e193c1ca833304c912be5be873116f510461198649111e01340af864f240d0e3e0d6809887133ca47988f031e3e3c5c07481eb0296275c10c43838e2a1bac13fc4f709ea00ca127c68322c908560f48c8c800b115c1278457160e00120f9d09d1f1a3d7473f85b50429025e38182330f4618840c682650bae0f24981400588ae001400f804d0466019413f830b012e143c819409788ae47640268383031a2d9c119827f06164b7404b804d04ca0f2422b88d9019e01948a0812f02360e240f9868305ce1274067812f071207cc68f8fc324150e268d68c3d24150e0e119827f0616426a19fc4b3095e444a04bc45702ce025a13ec3c906bd093e583888e812f2c1c8b4888e80f70fdc20f8d0d09050016002843d012e019488c911f1df23cbc0b1838b1f4a438407485b503d608643cc879f0e72497c39e807b01ea4b3c16b82c714763a8203dcfa501d2093c1c7838903d6352c11990a105e6052c8938e6f1c6204549188eb9222201ec44684af130d) (ReplayFast.packedGroup 6 0x24d4523825907c20d7409e8d649b9b021405c80c5064e0b9a5e3c6cf0a1124d612c868306c624d43738bc6926b09645238363126a1b9c69e44fd89fa21c26a1c5c90d2630223a5c40b0e95347e3408d428e0b480c1be8704914f229c68f80329b9308949014d8d8cfe107c6c64dc79bda37d432c8dcc9b2b27f44f582ea9b1315cc6c4851908ae36526d9c08f1cd9366612c8a4707920f841ae8415084e2232599c90b15022ccc5e54a3b9e6a28ec5fc4d958ae6362419985c09b1b4594947845a9b131edc0bd817709da08840ad4d6f878a35ba6c3c429072d35be1a0918318a64b0a6b2c419111935762ae820724093566124870a9a9f22341ae4d4b862229926a0d175011934e645e92450d91348e1368ab49a3f065c41a4d0f8e2a15ac28f4d0b852641f2133c26712ba09145204d0986622a82680cd31108504d65238681238644d4301842f02692bf633d8afc904315f44104ce78de24cba1fec4bb07f91e8e1e287a285df193c1774b1b87f22c6a672c56f24cd0e1e1c3933289cb494400c8b3b0e3a1c6c38b87150092012c6a7410382061392189c2f10625232638b88c891bb021446e4cd58c8238823adc30f25a10ff61fe875a99a345146ca48bb8cee4aaa3dec7bd11b1050e56588ba826704cc0a14ccba1fe426435a9108995b1f0c652c059087110ce37587c30a1a10ca542c67b19aa2a121f6c0c507d9327e14a908692bf257c591895a992b05e46468e129923342437543958cfe0e52647c68b184532360bd810902f1153638b854c99170cd461a4c5b8a264c3c4c641938326054c6914c57833e2f4261acc5308d528fe0468560945b0cd451690388c5b28fc71c862d1e792fb63738337067223fe4368bec84e30d0c1384143879623fc1b28143111918963128362983b02f40ad4c15841a08242954a3994720b8a455c1231155300607782e68feb1a0c3fa46cb85ae1b2a57ec579094d24ee1e68d648d4700c435141218d020482351c02f003a21643408c00826b04d449d454b8ae612fc2dc453d8cf22bf463785750a7a152c25e8be7109e0b5462d454ba2d6399416c91728a7b2bf44d88be10d46152c20c91730a7a3fd2608cd2b17cd301e7548f7703623eb2600c01f0c5621b446785fa97af0a047378bd697e32fbc0464a3998820b9a101c20302ed0e5600f862b238610a41ca85fb0ba62632419c0c1264d14f633c87170e3628e429e843b094e0b5c570464d95fa19ec419864c896f1c5c25b48338d0e20ca058c0b101f12f4613f8466979300c400e8262976b419c75a413782ea05e409b807897634cc408584d692ef02f44bb4baf8dd61c6c2894b67993a05ca04ec8a101aa11ac04e4b5787c60f9406a4b3980260ba20a2c67b0c9904d60a28134966b15e459985130a22105c4c64b338af213ac421898d08561462597c5a3040e135a587c56f008e133404d827e95fb19ec3624ac19d9a144a558c71f0b812a6e00f862b0cf62a168b38943240523a611388e8826b04d40194a3b8ad61702516c7c106b924a61e2920e89e313c44944a2988fe3d4a511cbad0b0a16245d741df814e15f40ef482f8aea20ba352c6a50d4e0352510cae7259a2c4a50ec2e722ee014c13245ff840a1aaa2bdc4e309a1153698f857b0bfd06e60dc854c8bff0f1c2ff4a1989c64a724efc8430a25124e05f9160891b277c249848f091a3a22249d0bd09263a324efce8f219a124485f49cd939a277a3f0ca211432288c3f08a1c94030c9c17049cd84962732310c3cd0c412786078832693af15ec953481189b6204228bc6450651005600a8516870700541c1427f802a09fa4cdc0152371263600a932c824b0054092437f802a0dfa254c015095120d600a8834824300540904943802a478a4a0c01525a524ee00a8d0a926b00548a6450f802a143a494c0151669248e00a92ba8d43005435048f5802a322a1a9c01506a523be00a923091d3005464f48dd802a4aca46cc0152561235e00a8e9a919f005459748c9802a3d0245dc015161d22d600a923e914f00545e448a1802a343a44cc0151d0504ce00a8132911b00547744881802a2a123acc0150eb1195600a865490db0054680446b802a11aa430c01510d9211e00a91708f8300543e04845802a454206ac01501a900ce00a80329087005489f483d90c2215a40ec81d109120be34191e69047087c9064821a61a4b9460a481589b61bd42e28ce49023171437a8bb48ff7358c57346218d0618823f0c46518ad1eae0168bf08f53005492381a1167211ec33892d3096a21b404d80468f472b047a9479f8cea11ec79f84b50baa21123cccb390dca3cfa3cbc01504fe48cc01947838dd6087e00a821e8e97103c5a2473d8cfe4592382c67b22c91b4620b87e087330e646474625802a050c7794621814e0ba230ed0111c320a3482b45ff98b602522c5cee31b0e0a3476b44d18c6235621d1c6311ad10e5e2b68c3484ef1c2436d87b68197151424040c9a3be0d3205dc84b23821b4447e406987463c8a032c65108bd008e09c9038802b008c46e801516ae22d41cf8d6311d1008e06580c901760c9c45a801516ae01a401182970552409a011c0230196032405d8327116a00545ab893509a2019413b8259119e0c446ec427780ca324414580678522369a011c58b002a0324268915e802b162c06580c90176)) (q (ReplayFast.packedGroup 6 0x32c63398f1496372c6c22d4629897e18a2657cb6f134e2d544d58cb116c5052e0a58f45029632bc75f4f2d9fc60ee2791c5110836263269dc6e51a76210a600cc0114713c862bb813b0852146278fc4b325861eda779cbf91de53c760458429258e12aa78ac5cf1c553ba60298a76959b2b348914de1859a418a180c301053a0aa46d64db78afa19fc8764a2394460a8c14e8de08f570a043d58eb49b631a3c6134a298f8e17022edc5db145239426d1c6711dd12ed65248a14948709241228a4294931cc450b40a1814203e21c5ce3b0716207a4e9cab70492274a4eacbb5149227525dac2450496278a51ec7350e6628f24e9cab70496274a1c8c6ff176a0e42511cfdb055236c2033cdb71446019c6d14db7853a0a2c1518db69613212c5844f0f905610d428a487389b614dc4394f078676484277ec53b0dde161c4124efb8a961b2277cc5790949396e33d8e5a9b2336448064ef3a40a076a643c33b190d099e2f0826695a72b4c55b45d58e261752127c0a50842093a776c0cf01a21ac2775c04f086d3ba635086c48f2f15c466e87969d9f45fc8e84e658f9e266a6c4c249156d2c5e36b87248f9f00c48ac47a3878a0b9494b86d1010a029444081431c0a1f3a20ec41d162d1e6623d8f530f461b943cc46a7a4361a9c6be4d5b999a36226acd1a314591e9e1a087a699fb109428c4c8b80260f3a62bcecf05d119762c4865c8bab175446b4b0f8e922a1c22d483d8b8a20f2516c6311ab51e9e2ee823c8f3f0e7c6ac45d98f4e1e7a13dc5d904f504d612c813487fb1b941fe46d18bb633f21c7c4eb0da10bbe177838e8207018408148dd81722c3a45dc7a719151ea60618c568f3f0f1451647978ac21e5a3ccc7a90f3e1e62199c1690665225e2c088968f9f03c446e4397865e1f3c98d41a591763ae47328019003a0e5c77386e7034a0efa773cf5314961202771ce770b4529261248a489dbf05b428c4ed78476159a147d321051d3b4623e808c8ac3021c04485609d9f01445644ecda6022aea747c7230b8127160108e8f1b59180634789c482f7051c0bd433d9a32180213dc33d04f53b1e2d184bf0d912a061e68a8083bb048c0ee92429d8b4c543e94df19fce37c414f90869d832ba45f14ebb8e460baa75cc8bb00aa4a5a380c70111913ace3648eaf8442089c3504e9382f605dc0fe815a8c4b0c1419345d387961b9c2e885d30c491eee45e823c800f3a4c877906b21ca3d8c3dd800721cd1e0e38987829d530a6c8154ea19d421baa753c3111fb1280604280b9018a2802751c5791986210a750c23d10853a6e0688482815f02bc2e04e9782de1702747c0211b7e0a246ec41c58ade0712746c12f027a00ca0d2cc53034932c62048e96994b100c8f9483d8dee09b43189217117d0d8e6528cb106c50e8e3ed884b07451196232883c9a0b118c420483d9a0a20f46054d878506223c941490b9b0e242a47fc255119e23fa744c26d1cd93a0e95b8e2097632ec42418bef01a2317c2b14e7d8e6a2e62732c8bb00a24a5a730cffd0151396e35085669cab022405c81da9ca7394c48d4941806611fc4a04e538dca474a677ccef172539468c182052585045e2b881169c9f103c8a591008aa7154c8c14d7d87720fbc102c3b9040a460a0e8c1d11af939260fe88549c8b1cc45aa4d659aaa10341574ae995d20f4c58a442d885a359270bc8a51891381e86e90d5087e436a702c0d3230937a6303903a9bbb2df457683d316312b3688b844f1c1d25664ac8acd1bba43ea4acc959223d377621f91189baf07fc64a4ac995920b8a157c2af16dd25fe2b184670e3e25fc7244dc795f6370e3988af89b7b4394835865921dd085e389821694a31c545284cfd88f221ea678c4bb0969323e3448c8e97771c6c38a87190e26000c7688bba918711e4420407580ea33c467e82a91185359e6e18d669b270c046de8291052637bc21f8de883a3074475243018602364c223844d212d364e6ee843f1bad0c066e38dde84d3079c0f4830104d20c5a2cbc3031a4d11162e085bf0b2e422a220cd9308821144222844b1c051e0686a8df90886436a278c78109e200ca6c2cd83051236126c9c4411b26111c21f8e169b27381c226910288db00bc21b44499e6611b46c944419c0a112422084431c35112670a8449226139063a68003245e47746204e399d861b226f6cff120820a346ff4d1f9a3e43126e1cdc1052237b46ec4dbd9b7a370c22390469b7b113421f8dbc9c6f19c43624e2b9e0e159a710c567096a022410f4e05a20e43fc2278e049c3f016421b4dc7a4fa429a080c5f70da501d603a82910526371a03ac07520be04048464075852e01d26facdbf089a412a6f2cfeb1b97372c14882971bbd372e6e282a9205531d663a8dcb243e3c726e5c36d06d23c8263acc75207937066e08dbe8da71b4c21b4bbb895611c25d6c37d1cc523be47783f704aa10da511c2a905460a5c7db489f94462eb444f8bba9a0f341c65d407580ea379432c8dca9bdb0a5c6e0d04b0886411201cc039006e3892678d01b19e240a2461c8c31b81347e73e8dea90331d0c40c49bb93721cc44dd47f9881a1fe471d4a818e2a347a485cf91121610a42bc867f1f8a12ac0298015150202a40608a3723292c5e2b98b170a31321e643850f11ad06660cc803285a308fc16849358792) (ReplayFast.packedGroup 6 0x974332840118fa1a741f48a2107620e74386859f0dba2d1c1af815d00d10ec634e8a210aee15ac5a48a0316aa264c5a78b1315ce060c2408cb707611a7639183350aa646ca27acbc9193109760fe85b90e462eac8b385bf087a097427a86698cae05a40b7836484bb10f40fe85b90e461c7c2df825d0cd2192c3b9466981e625840b78c4a8bab17546fc425d83fa10f45d585bf0cae096412e877302024082312c3351af9146e19a8f4489eb10f410ac431204107f633285b90aee1c8c38f8bab22ce16fc0fe865709ea085432586c10c4913d681084310bee1dca10ac5b90e461c7c2df8c630e121c440c381650dba1bfc27a41fd842a19948b38bab086216e4391871f0b7e07f463187090e22061c36e86ff02ca05bc81084f5968e30641f780691afa28820fec6650b7e19a40fe8b472256167a0fec6650d8216e438d866909ea10042b5871f1756146c0fe830d0d3a191e4e28a0283fb199436085bf0b7219a427a862b22ce2eac2b587230c8e07f234ecf490dfe1eaa323c4010d0e358c9228a2115963abc4e287610fc107f628d86650d8216fc33484f5080201a40fe9311005a39bc2df816518fe280a27ac5b90ad615dc39185bf01e601e40b781631ac60064386859f0dba2d1c32383e9144201a603484f48cd316fc2dc86650d8218ac8b38bab086215ac2bb87230e3e4084079874900f20bac60c816f1ac6005c00c86a10e1a167c36e864707d2381c6ee8d55055e21cc4e987f8842b16e438f82148ccb16fc2dc871f0cca194436646658d82149a312cc0104c1046e37286e70235175622690da8ab337d482645578a8a1672023c04722d646022aac01d04ea154638b89fd00f203048ed8bba8a9700ac20884f08a2f39145a944a387924bd2234c5cf1a7a0f143cc920d1ea6230c0a18881148a0efc62986a708d21752241c635062209b494989ae89030f4c98d445d8df6145a183c8170c49083e36d8c46820f041c3e841d1a0023ffc2268dac820f139c274820f060e15cc28c8bab0db61c341d4839d0e12373c201822504423c7c2768d6302ca18ac2dd84010dd21b9437084fb020e12ec2a5862919b2381480f82e10912268c22e81d112ba2a5c62a8af283a30b845268adb03a20e9222ec2e107fe257455d8b9b18aa2c9a1ffc73126822e620e8c1d11ed23a7479483ff1de9074622681d11ed63cac77b83ff8f121ffc33443579732283c1888a6a860f1b6c7b6420f8112083c42092b52135083e06384e709d2041c5d5801700524b2451786610e4216ec7518594832b073c1e7417184b61ef20a9c64b00f7022433c910f00f6121c24080c101a2368a03dc43b0e2a19e4887808902a6157c107807b1362173402d88d725ba05c434e862282e3120c25e862280f705c410781530abe12a42518679221e022403d8cdd032a095469584830b9e43a4183915284ab096c129803280f7083c0a985570e2a19e403d819d85aa1c9203dc171041e054c2ab8715033a2b8433c910f00f6454c12a407b8cf2443c1ab89ff0346317c03d435790ee0956695848280f72b8c2f88679221e34ac241807b21d21afc8ce835702e906760b8820f02a6155c25484a30cf2443c04491bf033e21140468ed10b9e43a46da845f18a105c610781530aae12a4251808908ba05c48df88cf1bb648645298773187505c610781530aae157c25484a3011219e41ff898b18c612f433286b124320f7c33c8c6305aa117412a89410f2e3af40ce8111079e03541ab80f702e1095616a8255235a0f3a1ffc1530aae1c54670420f8cf2471a0a9c679041e17f410786790112054c4c583ff097a1aac6288c6305aa2b84183cdb508bd083e33c910f0dca173c5f7897e82a7408c33c84bd231e31441ff8089060e04842358153041e149e22f816f0e210c1e8118679221e12f48c78c510e2a1afc2aa9239060e376c02d8089063e467457080f50a4e00b4571892317da154474691ce8aa304248d9452780b61c540448845006645dc5b386ff030e056a1ffc7150aba15642a883ff0cf2318c67086c50cca0b5404484a90976376c1fb805b0a4e4824528452785aa248c1ad8845063e473c29389769c2322041e04a5185aa12ec25486790b4629fc93d44a98cf21b1433284bd1bb634a404484a914a137561e78a7f07810a566ea8ecb1c220a546df4ecb855a0a4c8274dd5a142376414d902689ab135484e461b8a6a33ba2f2cecb0bca0ab414d90248bcb375414a8dba862719e432585e484e722f430d8596845b08b4189828904e52576133895d1566090c5354ed98a5e14ac277918083b3076476c4f75a12240f41498dfa9edf1bec7b6c6410e1131fe0338c7e990f016c02a82e894871c5c3ae8c86939b290c4e64f67971a3d8e3998ba09e2f0a341448deb13d64202605cc0b2522333a2a0c6310a8137fe2ca926310160d4a6d5d1af1bc62a1a26ac4d51e2d16c60678daa80d316c40344dab817a0c9a153cc9b142d0a861508ff121260a7c6ff42a1854237541538fd29a9728246a58b7a85430a841568daa9ebb35f418488c08aa715ac2a985bf20ca460a66cc0d319b13d662278df89e9322f471c497984da25e27a2cd7d060a23027a1c2951bbd3d0645e82e088db00642364f3da07e37f414d90f09e6b231c28a4ef3967e3bcc2dc4647840a191a798c77120de10ea75fc67f2291))) (q (q (ReplayFast.packedGroup 6 0xc346339039047207342ec85db13d204ac09b915f0c4507361ce809507d215a419a83c3207235f4633881722f6003c0a88517061a394405680570472098c3698237039a35fc4f4812b231204da0e6c76108923704665836d13ed05461ce83e9012a0cd463383c3207239446be8205025e15a440b917b015a1c5c1d5823902a2003c0bc84931a1e1f1c8b980af19c21d84218906d21323c9c8248e9906da0e620a8c39d07d202541e183351afa319c81c8e51025e15a48bd805707da1c5c47f815102f2124c687917309e905461ce809507d240e440b8169037d04de0fb87548257416c1b68f36815b0f0c28d4095873a0fa440b812b012a06fc0a883c7015a167c1f483871902460a056c39d102e04ac04a81bf02a204dc67c822f073a381440b812b012a06fc3fb9229047202b20dfc7110b3e194403c80190096384c0ba4151812a04ac1ce88171c0a054443187f7037e057c6868230837f0e740ba804b045e01e20a8c12b073a48a440b8e0504720544025807919f21fdc056c0ad07fe0a94347868b055606fc1cf8af482a30254095839d24520fa41d58817047208c424881cd07aa05d415c830503a601e467c8151093f1a3c50841cd825602542488239039a0a92248c39d061a0ae40ba41cd87fe0254095839d2452205c343868f037e0e7c0ba8af5057245a4324921b060a003c4fe81cc837f0e7491483ff0d1e1a1c0958817156a45a4324921b001e241c0df895d1d4d08c609592291c0a08e493a8231054a0aac34583ff9ebe2ae2155cab7073e2bda118c39d1c0a49d404a812b24520fa41d58817047205d415c830503a601e467c83d503ee054682d8fb120f642c415580e704624a3c163815087ab3d7c4f142aba0b63ec477f8eab20f642c40da803f093d0a9615283050eed0256095839d2452205c11c81ff07de0c3418281d300f233e404a87110e1a194436c920d015a0a945698f5f0d1640ba152d05b052242c2056d229015a1cc44f140ad8e623d7a04ac12b073a205c0ff83ef060a074c03c830d018a0fa40df822f04c2398c94780ad0fe634841128095106908be327871083a7012402682e1039b398c0dfc9cb14820e7c527412b873a0fa411c822f060a372c0df82ab039a04ac00c81a78b3e3a4a095c2ab037e08bc182839d07d21c5c15283c50256099434081a7014e452424941a7845e0c14152839d07d20f140df82ab0256099434082e70e2e205c05581d3127504ae1e282e1034e1c3409586dd23050a961f4822f060a08e46e581bf05560314186881704be272c73180a9015a1fcc11288a7012b0c9404a41cd854a073412f8bad1395073638b83c5039a099417081a7257d073634082e7039a4afc75f8492855708bc067839d0b3e3b22152c05700a20b8431041bf805a006c11c822f060a372c186839d24520fa44f4933d192a3a4c0df870d0e22124c0a386db0db218ac2b98511201217dc1308a310bbe0ffa0dfc0310052006c1f483c7037e20d2117c39d07de0ae41174239873a08e440b93211c4e0c241f791690c92006c60a807907a908e61ce82ab054a124411c88c1054e3e6c25189ca847312441ce82ab054a48a411c8f9b13961c3438886fb1d860a0c8778a3103ee14cc3aa4239854a0a9c11c85d28c43398c4e5423989220e7415582a5047249dc90889cb0036398c054870d017e1bec14245d3873a45741414491873a1242154c2a721b90a961ce82ab054a0aa415184911fb10aae8ae88bc854b0e742e9915d05560a7415290af05060a1400d80bf00f2279c2db8dc705560a749909091050a033c1418239005a00141ce839f06d63c6c0af815b06c21bf44518cbd24510aae0028fd90556404c76190150c420a0c1429321003602fc7f7807913ce16dc80586b51ebe2be45d38ab907a623045924621873a45722e9c39d1bbe0a746d78491a2ba223a20fc3e923b245ea20cc2a71c520abc6aa8ddd0a6e0e2a1eacd63073a375a1cdd2951f81010e44b8043175107de347868b1469079e780912d1e72442c89c8fb51d5a44dc0fb85ab03cd0e4e6e28f431c35046e0618207023600ca0f3c491016506be597859c81c301fc0f381af01c10d562a28a3686470f3468b431980320d0c1df80a8862f15cc218421381ce084a17dc43b07be4bea161c49d257909fe93580d910f909a65bb863116e908be0ff8178843b0d543eb421792c205e20f0c9051cc9077e2a28d28833306d443c91fe8323174c97e410595ba34c413f403d8dbe029c340803d24fe17ec20f810524b227f421d839b07b60b0c35c8b5308960f72082c71d04ea294c173403d8dbe34f438e87150e261c5c0538681058e06641748c83034e3cec4f5917d000600f41c983d5064606440ef8c0f020a08bc41f8d4d062e196417d80611e09066638d86810bee066425541df84d20c620ccc275025b193c4fe40a7879a029c0968c7b03be042c57f88db150236dc81b80d1177504b62be83cd042e029c2be83cd0d0208745df8c6919be330c20c812d03c218841298255032e066406984bd1a061dc48ab412d8d0231a420c857d198604b412a862083333b3c983819888d325bc2344797a3d61f348d08d0516091e268748a388d7f15e478e46a78342250234ec311135e090c76246958eea2f1a1d8d13d0d2a339a070c0e10ff909762fb843083fb16fc2dc872303fa) (ReplayFast.packedGroup 6 0x35f213dc631117e31b46a14273941a358c5628af084e30f1418d82e684c70e742eb42318622285a10dc3a91a39086694086d9233507461248b088017002c6a041c18ae621320dfc5752619063e87489e0831728b46368d6881ff13a45c2405380a615ac07f85c0828b00a400b88c504bd041684485fc80a7014c07f85be80a7192c5e2810500a619e40a284011dda1dc20a2cbf9108d04165e280c70186169207fc6790c96014c3b892b5128607f2051c64b1889014e33c92ad01463acc02980a30b9e2edc8ce405380a6173c29e86c1192d028e90180538c96014a04dc1830f2d014e2548fae808f342c6f3400b846219ec2b787151a8a002c023826115c6338478980530ac2023451f84cd15be0edc36d85f7203e34dc131406f837e27e2029c56f0e2a002c118867b1a8a011c1308ce100a62b7c2fb843b24b2129a029c0530ade1c5400582310cf63514023826119c23c4c42c847321ea3694325826114fe37547ab89a917cd014e33d82310016011c38a856f1a8a0984789885900de014c87a808c80a708c4005867b008e1c542b78d4504c201bc6708f13147e16442c98da500a629fc5f38dd5179a25ea029c67b0bee18fc44280531cc101be0a285f711e5011e2b7871516b5002e0058f130ade19ec00587150ef22f846a2823100de011c0468262808f2f842ae804680df15bc33d800b1ac61c546a2806f147d024e1468fe080df4bf43b887f11945011e2b7826280171c542b7867b1a8a011c0828477011a43d46d2800b00de0cec4a6838d07c608643758e310c2a1b12037c08d1b4a19ec037929518de165c30f86c480df19ec1398e3880a319147a44035843627644e4824b13e1002e118800b0e2a15bc33d8d4512b900660518a331516090c568400b9ac60064152856f0cf6011c08287151a8a023423b90f5046247e415183ab0a8a122c44280510fe2384401a842100b2013c04d8943108e025c06b800b01fe01bc76e8ed50126360a07fcf4d1e96365c049c44f053625a2037c0ff031e1e2c3b180931cae391c6b8829b00dd002e7708f831e9e399c0c5800b0089026e36081d10c8d014633d86c90462014440b887e80a319ec2b78019110a1c5402381051a8a023423b90f508c608c48fc82a30782384421086dd065619ec362856f110a1b244f592a900a207445a640518c5619140e881c080330a9433d856f0e2a011c0828d45011a11dc87a823123f21274947809b00a209ec36480f119720064138427b846219ec02391f9251e1fc41e0834304e3056c2c7902108b630ea04dc1050cf615bc38a80471a8a023423b90f50e4a11cc11891f905460cec4a68b571ffa026c078827b0e060e0c92586130d910146118867b008e47e49478105054a15bc38a8d45011a11dc87a82a300a203c443f8bbd108e37cc1e08271065605cc315928f093a11dc87a846304523184749839d236219148108b4d038307048d48d0716a1070653a8abf181a2f0a028c2310cf6011c8fc928f020a12742b787151a8a023423b90f51b4a0a8c36487f11c2201440e0845b03a2271450d8eda854b15bc33d8047020a1c5439284730462033c570924b0d9219143584105846219ec02391f9020a0a8e33d856f1ca90a2e1db8724820b19ec2b784a70462011c8fc81db01e21b2436682630c3204142668d3111b9041633d856f094e129402a8231008e47e40ed80f10d921b341318619020a068430b871513da1c941db8654808f19ec2b7847b1ca64b6c7a8887b096a1a9c0cf86e50d42133404d804684c719ec2538ffd03b508c633d91b484330e3475a42098d4a486a0fbcd630e662bea0e9c0d10182034c06382df108e0c9a0e6d0e11eb2436a074c4ab0152461c77c4095812a073415481cd012a08e41ce80e903a608240fb815d18ea2bec0a08dc315f60e74388859f080219443258ddd14421bc46b28418841308e404a80e903a6073409c82111b960e7462482091b8a0a8c7df925902f239b44ff81b11ea908261ce8369052e2b646e883ad1b3a27fc0bc40e9812a43740b48fa30472082409c821901b603a48288ea5051649648054219839a0e7404a823902be31d456c8afb07ae0e7404a823918ea2bec1a383a10f4a1e6c3998218841308e48268291213907de7c482971b41074e81e82971bf5073604a88c0837f1ccc4f74151861a1892095c67110463a0a04ac151073a0fa404a90390472205c8bd80ad025637940af8169001e04bc19a8c6700ae0fb47028cf9037e1fdc15281cd0e6224cc4d28b9f126e09b434986990d363e248158f11205e039c0f4821f10461f2c64b81cb1b662d820e6caf90d1e2bd20a8c39d07d2025481c8239102e45ec056812b1bca05a4007812f066a319c02b83ed19f206fc1ce8de5102e38140a887f7043e208c64b81cb15f6269c5d089ab1d1105467029275054a2e9c62e8ba48257285c04a839d07d240e4095815f041205742cf87ee82570e7404a83e9066a319c81c83c3047235f41868151039a074c2ec85db13d204ac67c813683a707340a8839d07d2025419a83c31afa0c346339039102e02b41d582390396074c1ce8cf9093e28520e9d05b20f642c409583991d5507360a8839d07d202541e183351afa319c81c8205025e205c8bd8717001e145c0bc84930f8e07343b985f50e4907361ce83e9012a054419a83c31afa)) (q (ReplayFast.packedGroup 6 0x1562148c38b1ac638346df85370522376405683e9055e37e21cfc39f0843358c57d439f9ac62f4a1c5cc4702821b6c36e85130e4646ca1afc73515e107de095839f03ed04ae1cf83471ac60e741398afb0e1a167c38886db0dda1bec576848506be15ac2e084691ac60e7c57a8ae70c560e74579915f02560e2c210412b9ac60e7c57a8af30b8a09242b58ae711da30f46328ac1066604c4201812710921d0c306930b052e1a1c711812b1b5912166b186511b850d7e6b1839f073a2bec388835f08d3192c6e1435f9ac60e7c1ce834704e6167c576870d0df62bd45738afb045e162427186ed0db21b7436d871115e60d7c210857318ca356c2e08403023a419409386d510920cbc8d0874315b244ec985918308c61a1c711872109090d7e29b931685a3138c635422f9ac62bbc5c48bd5045e0e7c557839d0b324aa45c186dd0db20d7497e83c9170220f4533422f873a1c341cf8aaf1ac60e7436e86fb111e2e0c1af8b81095208bc5a482d10c964c22168cb8706420b4424b435f97120e74398835f170e29e45a4435f8df62e0c31885c50dfa1b7411f839d08d20e7c5b88aaf263a20f442b8a6710960f242f3835f081a05045b244699ac62bba1d9cb890e662dfa168cc0314cd0b3e136863703a2092497142cd87521c4210ec3c90752113a0f8c2cb059e3f220f2ce710eb60b347e841c183820a4c156905883833aa485741bb9dae0a0a041c631235502068e18ee680ff11a424f407d916e01fc46f8d6311d6020c468807d010226bc12181f080ff358c475808311a201fc03e8081075224f40dd87910f1a07943f2924d11ee0b448bd41bb8d4601fc03e919112422a0c45b8d6311d60ea438686fb125609b436e893d01061a2c03e858d06c246cc1f4866b111e1c8c7348ee90b8106e61d48e8f25e9020e10e868b00fe020c03e81c112a222a40dc894b160a20ec3bf8b290376239c08e83c907524bcc8d941b9a32207044ab868b115208744a8807f010601f42b9884d129e138c93081b88383464449081c100a6252449b41c1843a246432391910bfe0ecc03f808300fa249431f81c0876701fc041807d0a9e20dc3b383b31a2e15cc4928c3712250ece03f80830a9e20ec3ca83c9078a0ecc46f45ff8cee1a2c2ff807f0106243c8a483c500261a8448b87ed0efa153a323c07f0106191c433877d0cbe2c142a781c19226070448b465f843a2462323c0830102191c497865f0cc6257c200892a8c8f24bc04180810cc63dbc495421d927a464410e86770d1617fc03f807d113a24842b58b2b23ce23dc46f89630fda1db45948913150630f210ec92f1292087449b91911242343c46f421d843a191c1d9c96311ed08763238949010602043f5876b1646198c49586950766087420089088d2b2494340869487672394471805319d1087637d821d233e256a10ec07f01021a04929823f07660e742cc821c8d471a2c44e46a18d1617fc47b890f1242258c41788de8d2b09649294647878a1a2c2ff8949126e39342b586468d17304c323466b87a623da323d191124118fe582840f187d18a61538abc83fb19442e0894303f917fe59d88cc87e3173c6ed86711f5e3cfc03d893f0bfe0fc230cc6191cdd188619a8f5c8aab155467442878112031406382868c2f287417143999b5630c20acc1590f7e1c7c2739313235e217c0098ac902b230c409884e724760e6437e8c0503c1056627391af10be0564989801315921c7c4264159802605641cc86170c42104c27393130dfa45dc64480328c432b2c44986fd1aad187e44083be8c2f185c60a91af10be056440b8c932675185e60a81590e56187c6668c3d0c2d187e21184e7262646bc0ac861f07d205046b782648c3f04c4209839909ce225437e899a8c2f38142d0439990be056400984e70e261c6436b86df0dc61c5438d8baf0f7e1d3400191dd235e0e6495e82e887331c4c38a874d00061c5c1cc8c1518f118564ea8a888c270a347fb45db8a32013c4ef45ab8b5636422ecc8bd05c5175e37a86f913e517561bd9321242113ce2798c908ba717d462c82608aa317dc3b244e5865a1bdc3ec874106ea13640a4c1490a5d0bae99482ea86930d2427285508b2709b41cf84908b1709b41cf90308ad317541b48d1e88db11b4931438b8a6e10341c5442996663c84074413f844e31da074c579071e242c214867f027e07e407445618e420f247794555a5422c721b1c5730aea0d8a2a5c58b1b0a0a7c1498ed48a7b031c28786288a370f2495b44f5817a2582278c6b7142912a61e4825906b9128e39a8a68893f173c9068f150e7e1e22075d15f0e21037652e80eb01ba35ea236c02d004e2cd42364491865a19aa12fc029002e097a241c5c50f3e09243188cd2889f361c8184449824609241a892b90d2a1f52210cd63073e2baa20cc24923dd0ffe6ee8781168d0f8e2bb893a87af1cc450a400b80162fc213fc03704fd084e0f5821287ab0e7c24143b7911e3d021d6c6a30f9d07f60fe8a568743358c914421d9ac63d7a086c10d04390e6638a8e40871b115c6ca410180b604021c3c05b11dd0d0e105815a860b1c5c2e68681226a041438084f10676152a16fc7130e2a15548a142b98e622d4a155c64b04e62c7467487090db21bec97e8cef047e2e3457892990f9a1f6498d8a0c854b2d5c78342a3878a) (q (ReplayFast.packedGroup 6 0x2dac48a8a070c62358c575826d043a2aac124805100da2d14328919b1d0a07f43628c130cca117c94a839b0dba250c0e9816d24b230d44cb8b310c5901b60298b69140e100417983011ac62dac575826d043a2aac12486f70c620b1c2e286b312220b3c0e88b6f00da1ebc3ed885705620a7460482f507b21a640d34051940e100417983011ac62dac575826d043a2aac33e858b00a21c42180c023140d0bce0298b6914c60bcc555840116d6281c45f88530f2626bc6b18aea85e7014c5318b6908022dac5038c7d107a2baa14ec02323490a5e6918a96838307041c9422383d60bcc1098739044509f6011826d0dea1c2c3e987690c21095e1ef8a530c0509462c48d4a80fb01f4348423980fa32d2081c07d020508c603e84d2845f01f48f2422980fa19b2111c07d130d083e03e87a0839701f433741a780fa1f2a0a8c0b912c105365d3823114e5050612c8602826710ac421412b9abe0a0208bc0c124562eea056c88f0bb1009e69d8f230a25008e6b1839d004608bc013915d1b0d009e1ce92f3073a008c6b18027050605344318cf901d5009e11783c90e46358c011839d083e2304013812b003600c411983610282045c056836b055e35242cf8ddd026633ac0ae82390b82186a099c22f02820f241e580231ac60542056c0230466045c11783c9028200c400d83cb073a358c20f8027015a04cc6558151839602fc1428027029a0e744318cf9086e0c0428b4133845e0f240a68c84822f08bc1e483cb0e460e746b18023083e009c0a6812b02d24a3c0af811719d60dac65580ac822f29c42e084a2815b009c830829d1f8d009e1178023029a358c1ce92dd0cce006c014803108d2353a011c22f004e358c1f483c302a2008c117802707da0e746b183e922f640e402b812f0a1e4622011c39d045e009c6b183e9004608bc0138d63073a0fa481c83c3066a04cc38686d9025e08148c18e510f8e02b42ae85b8815b08bc0138d631c0a05343fb811707d20e74056848904f904ce11780271ac638140a687f7022e0e741f4917b2072015c40b80ad07860cd41f6812f0a3608148c18e510dfa08a427781790f0614a4910827c822f0e7411780271ac60fa481c814d02d238fc1e18335073a40e4084c5530b81009e01382630255019e05e8c670046045c1114027873a019c117814d004e03ac1e482590d0224d468e8c5706c9009e1ce8027029a358c08485b10b3e056a089c1130792353c12888b482270f2412b8ca0821b13dc5d34109845e0e74033802711824bcc6b18893101e19241ce83c9029a319c8d9815f027a04240868677043e1b44906873f147104364078649029a0e7413c81a700ea0fdc22d4067845e0e2c0a6839d0642044c099815f02ba04e4033810d06b62f2410780eb0b820d8c22d427d80ea069a107c14d1c7d069e0a68d6c82670e7409986d90e1904ce0138133073a358c0d3413382260e7411782911792358c81c8893004e058c026820f131e22344c88eb70e4627fc94786fd0b820d0c13e4113829a0c84117839d022604cc148d2f306c104ce1ce8027029a0c84407864f0bee167c099427d825609f42e58abd133909f66b183690c5a3122099c14d0a2e358c1ce815b017a003c6b34113829a203c3278517045e358c1ce815f012a019c2fb8d92821304f43e08d4e804f07dc084839d0226009c1b08132804f0424089839d004e09f4117c1f7026705346994027901e053409592b70bee009c327849f0a2d009e1ce810915c64adc2fb8027005e04cc81c814d02c64a3c11781090222358c03b8517114a3124703422f8c9e003a10ace051ead05361ce814d0e21080e05683e8829b0e7453c814d090a0a5c9548d6305221b7437e8203012a04f41cf8bdd0db21b5c36d838b0b3204ac10a87210e460f241e1835b0b820fa4110837d092e3b0c1428283117a159c0188385086a2ec41ff8caf01a608ba10ac29122e60852242d2a9029a358c14886dd0dfa0e7453c82030b3204ac2428d8706ba12dc007815f102e098a25bc14d25521b741ce84851ac616646c382910dfa29e41018095073e2f7409584b70a37358c1ce83e9192a124c31244b7873a125a24fcdc106d21e02242d2a9029a358c14886dd0dfa0e7453c8203012a0e7c5ee859902561c841e183e9090a125c14280cf09263b2224bc5691be912161ce85990256358c0af8d3904c5080e6b1839d06c246cc24282030792003c95b8c1c873f0e7453c8c3b073e0e7453c8599169e171495486fd168e05341c58b4509b618ac36e8bdd0dae0a4414b8485023a393c5a1867b105e452425b85750e0a15846728e1e890b358c1ce83611d26146c8d9439f873a29e41488b4d02560a441ce8599172a09b495486fd16ea05341c58b691ac614dc11c904c83171a4c0c54377a63a206471d414d901e194409581f70522358c1ce8ab3154e2aec2cc859f0de62ad4556826d0b8a4c7441e885710ba2904425881b0e9e19f40a68aa91c762aac2bc8b2b07d22a8419883d325c20ddc28e90dc85230e7432587108257358c1ce812b14f2371a095c7fb1ac60a441cf85a702562a5a234c3c9064108be11785a50b12288a148c39d0b3e358c576839d087a0e7c14b838b1ac60a4411c853715d50a5e38686dd08d21704391829688d3195c0b48360852f167c97a86691476003a148c291052e) (ReplayFast.packedGroup 6 0x1bec19441158c6601b2082c4c900d9014e1d98105155e358c5778bf500a610045c08b830906282a088c40d00d902061248080820b2fd40828651059904161c58051141601b408283a90222167c5b8837722ba2e0a088cc7d15dd04165c0800517e9005e2ee802d0682005c79f919681ff177464b4045a3fe296c02240c7887e01b2038c43d00e103162e292b88147028c34986891851030e60f8c8f184102ee30089c2814736c4612409d992a2002036c06d0802145a036cb4f00da001428b406d96aa2d3404e8a030c62008c63e860500da1cc45a98ae704da028c639884910a61d0c3c28d588147280c0118c7d048a087452f409d969a2a9c50184830ff501fe14383c512de01fa036ce4516a619f452f8e4516a619c45a8806d140639145a98c7d013a00145a68b5515ce09ec5a7409d9c8a2d4c22e806d954e2d5438f87210e3201b45a68ce1057101b65aa806d168619ec15c406d868e01b450189cd00461cc45a9867116a202743d6832d0ff502763388b510b8e1c7c201874b109a2d1c20081f9235219745a44081804602ea036c06d16a901ee047869c80db1c8438c871f1c9a0ae201ec3211fa1005e1a091828027215c306400d9ce207940068e7a802332340bd40058c96005c10c8401000a004c0088f30802f004c3258053002e1dc425f88ac802f1004009864b0cf2083403d88411dda1b12009c64b160e192c0c38401007a004c0028ae1192619e412b8053189e1c2438886dd0db20ea42fd8ae30806056c03686c7108201ec3b986bf1e7e2d1c4d1801700d101b600980050c9619e42008c10807b192c33c8401002600145708c931a56086403d884117cd00ae0d390e2802f28841578e2919de2b3477e85831711004e325843a800b028c32586810bfa142c5ec803d0e2a0714029808100da001432586810bfa096400b925b080608fc015809d180a1c241f486fb00f621040098be710662af46248ddd055e14d43998d111575027607f8c51231a33543b8843b035a119c4208eed034500f6040806d000a192c340925b0056014c5ec809d05f600f42bf849b1082004c1f4809d00a61c2437d8be710661dcc5108abc807b1a04325806d17b20274002872507d200f416f409d8e120bfc58b40818c960bbc17d8681231e2f14002913500a610043848bd70b3a1bfc1f487731406288444f8f3c800b192c34085fd04b2177c06180050af215b4040406d8d0201b44a980c280db014c325925b00da2c1c0c38681247217f4201802b0b3a0fa438880c5013a031c21d845f05ae05bc4448abd02fa377415785350e6620345c440c78c96496c20a84010d02041489a917917cd027632592ad0d8e343434f809d03260492062c4010c960fa434086cd0636054a036c8c7235900ae32580530d0201b406180c50bfa096401540c58c961a042e785cd018a031c52383c904b206440a081d119e9031e32586d90e1e014c03680c3018d031603680c30c961b6438786df00a60314063c3a70555031632586810792050428f84a119e9030e32585df01861b642e7870f07520012061c64b0d0217f492d8259000a4ab4090849b1ea501b63258681026a470c0368717078a00148c7923d0b9e3b9a036c64b026a014c015cbd90555005e029802311a609ca009c64b030e192c89a806d01a2030c009801700a61a042ce871519c200ac12d8be70b9a1bec1c1406d8c96014c3408bc50b4612fc362402b841602f489a868124fe180c17485d1190e29bc0eb811a8027192c0298681002600ac5f08be701a2074c763402b8c961a0428540178c960732002c06d022a005c01586e7000900ae1e2864b226a014c77184bf0b663cb200bc0530c9644d41e2801700561b9c2e68f2c80570f1489a86810bfa0c141408807111d005e00b802b018a1d7408880c3018e168a08ac0530c960f140368bc502321a045f380c7022904664458623097e3b8a08ac06d00a62f144bb864b0d022f9c0688846822335f437386dd119222440a1406d8c960bcc00288b10c960f1403681cd077101b60368e051f721dc2036c06d0c960bcc92d8f0702220fe44ca411187ca0cec46586810c9604142fe83c50e2e014c12a83bf032e0464088810b06fe0a6c18e8d2d0d960b9a002c64b078a44d4002828306763cb2002c64b078a44d40028e2708220ee2002c64b0d0217f4002925b0e2e44d4465833b0e062f3447a8d19023204541e092eb02ed01b632582f324b610543408105078a01b4437812511022b1a036c64b05e6496c90c92810d020414046913502e2068440b8a8704e20fbc3d4806c83430bcc90c92810d02192c082808d226a232c092806d03422f420b8c64b24b6105434081710bf90bce37382f324210bfe02982ef043215fa179c2f317b23812179c5cd0c961a045f342cf852e277214dc00f265509fe18e92a283a33ff454341218d02173c9578841024231420d6c64b03a60c4a0a9c6790c96095c0a981ad14420f1c6be81cd8dba1c220d6c6790c96095c3b941538c96054c0e68a02834f37a487041538c9619e494a8053030e054c2b8859d1e7a073444f41538c960bfc33c9295030e014c0d6893b0e4a4bb46958ae11e620f1c0e681a70b46173c41883f102a6227c245827f1bf9069e74a8e69053635da036c3c50e2e3934029857e80a32db4721830105e619f40298b690802))))) (q (q (q (ReplayFast.packedGroup 6 0x18c4153411b86423f7408d90168937098419089c4892f120432884528903125c012831b0ae6155c2408080892f15cc1c58ce91ac60c6c0128453090f1004002848581022e2c5068af10af62e32240c58307ca447203dca6919d22e444ce8a0d16b201ec578447f84e20ffc5b0447d99d21ccc5c68af10906283223dccef00d22dca23cc3e9004618a41394477957a377415383e50046431223ac0051c7d11ce0b6828688e305b40c844698ca238fa232ca9f15aa279456b84651585016e02d8515009611a202dc05b1582015439b446980b20642044c9670492267a043c0870111083610683b28007000c25d8ff4840b1ba410284b3230511564408782889713ac421898d19f9110e1b583a284ff0c6c13f43eb850e17dc0c843a384ae110a04bc09704ae45da085c31b04ae042a1cdc0cf23750e661b584a686ff0e8c17943418246112a04dc5cf01360dac2b242df84ae0c6c22085110826042e08581fa84ff28941bf42098412430a10bc6fb0e1a1c6c370851302da09d2104d0bb083a37aa0fdc37f17de014a00bc3190bbd00560fd86e7241a292c33b8565102e1fdc10480150b621f7200ac677002a005a0fdc677078a0a8c9088c53017e324c1868a390fba12d400ac4790029064e7f383f11b5105660fd926c82ab030441982168217042c5128e9b18bd052e1f582de824b0c8407c4097805a0d048c5820524d900966b184e70dfa052c1c58455199a2d040c3859f18622cdc6f1871b063600940ac8bb90c9210940928cff244614bc0aa815702ca49b44ae8321012e09fc7dd9255032628f213fcfd91f6e35d492a402588aa2d0418d8ccd0dfa355c0ab802507361caa012c14b08aa167c37e8d5702ae2d0418d84e7166e378c618926324da059c13f8ccd01820e64012868c88cf3f5c1f88da688bb35e41f88e9c88b73da41f88d9a88b3034c693853c874b398c1d283f111f1115637e84e725cd052e27386fd08aa4cd2012c0251ad60fc40a54455800a114e2b98e3e811302241bf4451897a032a226ce77076502ee05d89be8897136c284401d83b600741fb8d72888f0714088881485171c5c18d828b06fd110e18d81f88883095c18d8512822b04542058a14811b0dac046443d887a133a21fc43d0a7d10ee21e854280db1154036442b88a601b2202c40500d9107e261806c883b110c0364411888e01b2206c44b00d9102e31b806c881318ec0364407880e01b21ffc4cb00d90fc6226806c87db114403643e58a7201b21ecc53b00d90ee631e806c876715142d2439f8a8a13e21cdc5450b410e5e2a284708727151424343838a8a47420d4c5450351014e2b1805286ff135c029437d88ce014a1bbc47300a50dae23d805286d311f4029419f833e014a1b2c55f00a50d8e23f805286b711dc029434f8b22014a1a1c55d00a50cee2c780528337066c02943298ae2014a18dc56d00a50c662b58052862f13bc02943158e2a014a189c5f71bfd0c160118cfa80ff19cc03f418b8c62062a108c2110b55066606d819885c713a4171430180463e7214ec6f705390826432820885ff008c24042fb80460d3a179c02326350ac601182b0856b008c15a42b380460aca0d6c3f90359037618780dc848f008c123407d80c201f2070c05f01c1024e011809285d7008c60542e980463c5a171c4e71635078645781e083ef07dc95c40478046011a16dc2db1b010b5e0118c4c8597246c72d42c9804639720f8c0231be106960d281f11cea0b2473f41f183e23782066c06d1bba0abc0668d5485732c849778b148557284455a8b9516423fe45ce42a5881601b214dc45912b201b2143c77300d909fe0b28d5684f745dc10c425188c209420d2cfc91cbe0b2c7ea40a599d22cf458e40179882069200ac3c5002e0224052849d00660054085831884e3131c0364135878a19f413f81350f4509a63a482ea84b718bc03640c38016076a051c0a30185095e274805284470a0c990927681cf039c111425594da0c445cf4251888201b20c7c67705c6063c1744219862a099200ac57923c2005209ac8cb054a04d423a869f0981082e4828a0083f3133402941e58d56014a0e9cae916c507461e892111aa90736204806c838b14dc03641ad8a1a387a0d3c06d0ae631dc19990208343041c3db419792ba27a450789dd11aa28420c9c193062226920c9c97912e10646810845b00d905ee810806c82ef1c7c75d4171a4060c5c2e04081832238f40b88b7b02ee2dd40bd8aad18fa11745048b7d15da2ddc134826d03262994122808104f61ebc42b8b79056228b43388a7a832705c45bd817b155a31f45768a0908ba2ddc136821c82f705c45bd8177080205ea040c84b048a22fc0408b7682f705ec50441918046282208cc57703f90206040884b19762de43e484ae81030204556862b0231020637d80810c7618e4036919b16f502060118249109632ec96f8b7914ca216c0408b7a82f709a45bb8b750492008c0bd80530326008c08e8c3d00a2048c4cc82251ac6351c5768ddd072e2c620bdcb7716ea06440288197023a1edc26c817a832f2dd413482490046064e2d68b7683232ddc26e817b89a2358c5764177800a12ba0b8c73116f9054e0c18b3c828310748e58e3e826b19dc4658f07054a2184678412582b2139c40140e9966603a2090c56f00a5046e128814c8233) (ReplayFast.packedGroup 6 0x21c18a8025142e008c01b800505de053419084410a222b04098841b006600f4199896102da06ac4bb8f47172500f617780232102376484e83ed214217dc38391c9004100de131819302aa0c6c12b8511028233fc220801904c200f4108816b00ca098400c84fb029a0c8412e8e591b4e036401b80710eae1cec6ba843a842305b401eca17004629e40a6803c83270c6c12b85110882009450b802302aa00641308193066625840b685c11efa3f9c5c989770421064e0aa82610032098c18d82570a2211b42208025142e008c10d89b7101627441fd83a304fe26541488401050609c42e0816b03263f92138ca17073625dc18f89c48437055418d831504e20dac10d427182aa098400c831b074609c433d81db004a04fc4bb421b871e0a4410d896c8523098400c8271829a0c84233825c84c7095c8d6425d84c200640a683211fb107f633881fc84b30fa4154424590ae150210ec3f11bd508662258c5a83072aec0bdc17b030633a4699857924060ccc200867b1ac634e410c421b80160f3a10cc2cf209641341f88dbe841316045d541b988c644ec1b5418399d2060c69941ab8ae60ccc2e0418382f6069c00281ab02f62eac6b185730b2a202c93182830b822cfc19982270306110412b834f02d626dc4e8821901aa0fec13f8bb70bbe2adc0dc89dd10ea008c8188c1b051a37aa0c1c17b0ae617041998b3f000a498c20181ab004a2eac6b181590766034c70284bf0976082466b8ab70436060c22d8f5b1ee219647bc421b954a276c551818b152908262ef919d04071b2439083bc837327144ee41ab82f6066c67441a180863a1c81a419b8df61c3402185c1034e4c940b581a082f70e2c699804314f2466c36d85131d0e0e2c674417986322caa0aac3a9001104f62de8944827317b419e412f8dde1bc45bb4113865e0cb457241018202383a084c2490145040670485471b3502562048cec812716242c289ac801b066c1dd400998fa002400687330046285a004c00d00460024506400d801238fc53c800d216601bc1f4404b97f630ac6138811185d003663e810110c6044c04a8101000a012c1538023001a0c8412c80930439003602582a70202044c09780950046042409c826b1b0e223c1428283043a0f2c05f801b1a9202a40064139804640c463f82930bee41fc20e90848213008c084412f800a008c6cc864f19f20c84084c1090531044e025838b055e040400282a700460024677802f1b32287c32788630642377408485352062327c869410984d6113c44782830e424c6204ac101012a0f846cc84a9148e10b408440958202001402582a700460c846a480951ba50426080800500960a9c011800919de04246f74101809600240808e290b3238fa084c27107fe3b02080c59f0202012c6aa82a700120e2c6ee86f519de0f942e28409055e044426d8505103e1d1c3af87690bce01b4146854082030024234804b248237741538023001233bc080838b055e14d486941018096127467c8e28809701bc53c8e3f001300241e888c1020231f402585bb111e29e400482a71c52008c818826d1b8d04060048c7d00de0a9c011859f1bba0e2c15781c52189002663e804b0e220024037802f07d204042fb806780ce37e420890dc82030024017870d18fa01bc1f490b300461b5c388838b00960424417810102f50426218876100cf43646fb83f121ad002653c8bb50012008c859400994f231f4025870d0df6223c36e86d90b3e080c1f48e050fee163403385c102d200242dc8d5d0912027403ac0751ad9027653c8bb480cf31f41f4858d07861c3436e85528097019c97a83c922aa354c8bd83e914f20274190870d0dba0d84084804b176904260b481b8813b0c848bd82a71aaa352401182451fa2025618882be80cf31f48bd83e9005e167c68e829103720e2c386813d044e4bd437687210e460f2403385810322100c04e80950212001421b801d0861042663e917b07d200bc190804b010207145034095812a42da04ecddd055e071441240678a5a4bd2025c0231bce3f7c14f907c805f0ea44fe802f0796086c09c8669001e019c0d5402f805e003c03c804b052100be2cf80f3018202f4017897707660c642e0402f81e602f41c589fd00de16fc017815f18be027463e806f07d22af415382af1892008c1ec8c071f2a16bc867409d98fa01bc1f48cef00d226b45158023194d00be07985bf017a02e44fe8c7d00de0fa40ba89ff02b600bc19c811306c24adc0028e1708ee172c4dd406f859a31f403783a9013901be1e1833518fa0ea48db835d00de17d408483c3066a46cc38b85530e4901be1e18335236604bc2a9838b0e2e0f0c1d480eb22e610c419a91b300de17040b48208825f0f0c19a83a906ba31f48db810982aa35f2037c06f073a31f404ed2f92072057c0ae8c81013901be097806f03220cd41e1839d207219a4084406f873a31f419a83c306ba18840bc800f102e098c0374179825e06420aac0bf0926003c0bc412f873a40e409791b707160cd41e1835d0e2e15442fb810104ba0e1c36c86fb1ea620bc341915f02aa22ec96286c880df008c63e806e8087009418d8573092e155c38486ff0df61b7438887230e3e114c002848102de059c6318d7d07d211ec0218abd093a38a224fc71f00ee318c4d944818902125c22f449d9aaa)) (q (ReplayFast.packedGroup 6 0x5f40468cef0149071e0aa814519d2004c1d38484837b33a41a283f70f86121c1454139837a04e20a2c1c7028a33da0dec6530862387c2cd8344828b051401d83e5004a02020a2c01300763bd40b682870e0e04ac1d3815507b638540a290ff037a14340e4900b053e0a34853859720a107262fb81e0838f00ec0098ef502da0a1c09583a702aa13ec1ec8e15032206f612e900b053e0a3485390510cce088c45e412b9dea004c0aa803b02da0f6c0fa81c702560a1c38380e5027306f409c8e1e82573bd4009816b156204aa0e3cc13141a304c77a8013025605ac0b683db046638547d481c90e4a07540e3823a8393004c0b58fa903ae072411dcea5056e3dca119c03b03ea07ee1ec8cf683eb004c77a816b00861704481412b8fa2015e02b803b00263bd40b68287074e05540c885f3142e11f4740405780263bd401d816d07b60e9c1438707025607d40a2805683eb05b4141837b047610cc0c84057802605b414381550ba6015c97b86c3138905160098ef502da100c0c8412b8cf619fc32940e5802611c477a40e3855e04446aa40579c06184c823403b8076015c705406584da2bea02bc0571de9017e58782e080af05b4009403b828a015c77a801300ca0e9c009816102d6412c324864f00261c1c000805f117a4734761922326420a147eb8f1901ca42b4176803b0c8601c43a8820f160612e485283fd2151019613880e302aa1924032829681f70c841308fd681c709c4146801300ae0e7407180fb0a0e19243288499173d03ee324864f0ca2004c610826d074e2c32071c39d01c6189c43540e38c920e74071873117822e82071c62b0d7a19243278b950d1e2e6a02bc057052607ea02bc0571dea051403280e30026192438380012446412a071c06b05c501961d3801280af3bd414c805702aa00b464e8c1300d6019471f40579dea0a6402c805701c60c3c000801303f60ab414f900f1f7a1c1c3248619100a0dec1418f8f1fda0be43e18367070204ac78580fb03ea08ba0fdc271028b01ac22f405780d6064477a823300260d641878001028a07ec82983ad00ae0014278405780ae0d6413088af0872340c0a341fb86b207ea119c01306b20c3c00082ad0532051482981fb8e0e38743279271046a07ec5a5414586b208cc8e692e90d0217c420a82cd0df60cf468c83cd028a21b2166c23300ae223c09586ff1a310a66035819084e319445da42638c72308a12ec5f71051094e4f380bf009e226c14282238c82243210dc3b9157210240028ab283f717dc656914f04c106be0aa8ce900260e9c2a481fb00a22a5c3798d3313ba06bc55a800507d22a8455990e705fe0cc41bf85c509fa1f6a0fdca97198215240d7c1af00a207ec04081c5222907ee55a89dd03f629043988ab9000a20f455941fb8026061c37e82cf035e1c5c6098051037e175455481cd208e0c4c2188eb9000a09e45699054835f004c2dd82cf035e05bc032811e835f004c2dd85c10e46412c1bd92fe82f705ec4b240138026430c004802307ae0e820cdc7311725004e86180231ac600240028a790b324cf404087111422277450789e90bae18ac2e2832d222a0f940e2827300a231dc6ad815d1e5214741b688710025064e038846f087d042e7a98278807b161450b402780860f143408b331b9a009c00d8253007903ae329886f044646b4330842f0bee340201bc653142e15cc0128b3f07d60ecc0698cd9050a271200ac025062a0c6c12b808704c600dc08584410a222b04098801501d60f14726819303f61bec3ac841707ee0e8c22c819b035d07ee131803702160c6c220801501d60f1418a8e4d0ca607de2398710833f00c446c4193960e290c32940eb942e098c01b810b002a064c6b180ea83270ee420584091852100461140eb942e0c5418d8257010e098c01b810b08820054288813104fe0fdc99189d10d060ddc1b5819f026205542888b3f0b82064c235816b01d5067e50b8263006e05540fd810b0882095c098827f0636144400a89d106d61a0c560889926460fdc2018087062a064c08e8a1703ee2e4c50b83e9004a1fd416a819f0e1a05ac10d8ddd1aaa0f94124900084372af44bb839b064e10048b741fb8306260a0fbc1f71d01067e36e86d90df61eea0c9c403023a01d437d83b7032605b44b087111b72457a0c9c047050d01d64cd82e0808f1bec023401582aa042c22081310636095c0438a17028208640c981fb002a0b7c5188d630636095c28884130282100c220811d1582021c18a85bb248a117c32880470e7e266c66d404787d2008c31587072062011c6248d551c5203140c140158636095c560844102621444209821b010e08640a08315078a187c0cf88d91c9a358c1f78015102e0c24186895501560b8404b845f0e0e01d210dc31b04ae021c069821b078a22046b18d7c8437050412b82df06d209fa0fdc193088204c418d8257158214440fd806519b107ee18d8257010e086418a81fb1462086c36e919b0b7614c210dca31043e1e0c37d86ff117a493c11e82d51c9908461e28881132a35f20fdc31b04ae021c209814105be07ec4409211033e358c64941938636095c288844108ae05b4388410b8636095c043802701b30c6c12b851108362f2c56084410d02001489a82530c8200f40858a31249e1cfc66d403d878a2b2201bc31b04ae) (q (ReplayFast.packedGroup 6 0x184073c02d02b61bf40b3870c813f00b401e801b005e051c40b927680c3018404f88170195027e016803d014200c400d80291102027c0298eeb0bee233c129823c80c300b405e8047007a0284018801b00522204514809f00a603d4017822b00c2039c0638f9f04a603c2073c0471f45018601e80f501da00b405e8047014200c400d8029110228a41e8927700a600bc0a3809f01663cac74f8ef7213a01840da80e7134a13144ce40b3818e16d40f583d1005e00b400d807d19d2390c93b8147016603fc07d82531de103fe72181eb016603ec772836f15e103ee0f5819902464a6c73f92cb042502ce7928e331d622f3c24580b280e73cac82681eb05fa0dbc74f8ef700e6107c11c40f99f4603c6063807d1f3e3e347818f87029e09741448f7e808b011c7d0803d01da01147358ea51c6a0dbc02883d915e1011677a8045222a01f60e28e42808b00fc0da81eb007a03d4115804509162f3c794929b01fa01f462184050f36084c84b404583d6011405981fb1e65033609083988177033406540a1817a02fc1f3809f00a600f40768047006200b4050816d0176190477580e981960abc07190f707b207146778ddd1826111470b40cb81d2437205dc03d0142059c04f8707005a014c0b680bd017e0f9c0768047018200c435786530162480c2e08c13179e422c18c88a50196312442080bb01d3436c06390d4817743bc6de80ba816302fc06080bd07ce3b642d180b7157a0abc1ec9115223a16bc7d140a1807a006c02980ed022e00bc02380c1017a00b42cf870d02b61bec0ba81471826168c03a409f80a6011c14d8bcf240638fa03ac0bf23aa0e4423b80b680a7010c02385c11c7d00f6018801b007a014c3398675086a0642029c075007a006c014802d043e014c05f8e2a812742540ae909c80eb00f400d8029005a087c0788047000a20c40a28190807b00f401280f1012601bc060803100a6011c05e802d00ea027c00280fb0a9a002c69685a3074649b4101409f812601d493b801b0052027c03a80930062236401e80f1008e03a4058409f80a6027a03acd63102d00f601e800500e9027e3298286807b0a1c029865303220a1c2fb8bcf080603c4049806f00a6011c05e80bf005a006c07c80a1013e32a425085c100220e74383894709b20e9c0b9828502b614944e28059062e00f407b40f1850e024c078819101fe243400285f70be64a1c19040ff818200c40c880f1050e024c0378047017a009402185c1024a001436186c10b46202c25380ff06aa0232092c04300a60644143809325ee2cac19040939ac6024a04fc005014e027c09240938126001471f804718ee011c0a94171956e33042324153a4062f3c0c8409382aa02f4016809303460e0c1948cd100e9024e023809301f705c40c84093817a03ec06085a3005a056c0238ec902e60e7408e803b032203dc09c890d0b5e04ec0f28b93163a33bc67481530125014e0298401008e2ac471f405380a622cc1d386410802457a029c0531166190402380bd032224340d68025008621540b9418f9bba31242e083b301ca301c1f28cee82fb24040d2415d8822376209ccd9f07e23e8a095c12b1d3e06c47b5412b88ba06c422d40ef830625f2029c8b30c8200a4016801b0a1e100437d8047018202f405f8031102e3fd48e486eb22ee2204095815b23121ab44348173023a04e419089e1032205c401d818f0e6e168c0778d1b01b2014a09cc8170272051699180f88273019c4e282a6825722cc32080fb804a01d64868190808f03cc14380f3008e089c0c884751219011e03a80f30322011c2fb808b044e001401280f30322030405f8d1301ee03641d18cb112a903de88b80ef9c1e0fc488e40d981ca0202023c07501e60644077811701ee030405f8031005a006c32984350cf648f457e86c90d620dac023882b0db61c341d380d881cb160c2c48b9281b301d432980f3032200c400d8435005a03bc08b923d15fa02fc06080f70cf61b24358836b008e20ac36d870d073a136405e802507662eac343846302aa010c3158029102e0a140b28d31114208fc13085df01b231246778d551c5237740c185c50dea2a441f283b1022503660aa8191080601a47408ce918aa2c62023c0bd018200941d9815501e6064420180f7017e04740ae816b039e1c3493686dd0dfe0fbc1e08285008e0a9c034808080eb03cc0c880ef022e03dc06080bf006200b4014801b0df61004320850f121a10d402180d902aa144c5d991771a4e1d6408e8075032a205c4e291890076285415386ad07fe39cc33a9149139d03660d68106814b0ffc50a405999d2390c02c81dd12d626e44da83d512e901664f789890246152a02bcbab1c7d00ee0098ef5007605b40aa816b00ae480c6098c770f1e064202bc12b1dea004c0aa803b02da0f6c1ce82870c561c1c0a28ce901ca100c02c80a500ae17cc20081ad08da0364105865506560d343e98747243a305a052c7d1014903660c680fb17fe2e42052c0a51c7d02de1f48cef00d202da061c043010e00cc44080d9079d029677a80e500b205540a28013007605b4143870702c20e9c1ed839d000a06b4236852f0272010c09d81bd086a330c0e380a512ee08540be8b2b08aa030a0bec13b002611b40d6816b074e09fc67786a9133a4c8c7cc8e9103623d82052c1e50746) (ReplayFast.packedGroup 6 0x2ec067d0c514a6033a05dc009000a02ec073c00f009a00f413240bb93fa0b82042d15d01d202ec6a980e7010a01141419321111e491400d8a31033e1c4407780f1008a002486590811fc242cc569829f049237ac0968d5481e3011409b82a7217103be9229321004604dc15390e281d3354c200867d1a71039e18188bd0802278205dcd5322ba0eda032c023141d011605d804519f200241d08a171aa622f48188065174102ee00483a1218a004c02280090742031c0298a53217501168ae8ba1142e00241d080e7017602fc00483a1142e0c2c074800514f21c3437f83850506223c405801b00f201140f840e980120e8484080bb061600241d0801321961ad45d340bb8176285c00483a101cf40c4136870d0dfe2bea06fd0311a6a37aa06bcbdf17c61a4c5ed40bb9aa60a12052c00300fb29e471f4003a18a02844fe80bb0006004c20690c900fa25846e780b9018225dc01e8f931d16431c2da8b59020a123c0528bf32182010c2ed80e512aa0d8c4c640038142000c03ed0c52176031c0094003a18a00244b08013017203cc4bb803d1f262cd42da807d000620a467492491fc102ee05089fd218a1acc20087110e1a004c02e86ff019e279c6e780bf12ee205c8638f9301760a1485984b10b5207b4245903105fa247411840bb81421c448628013019e279c4bb804f0e1a1b6c00284311016498c05d8043113207e2067c0c7217502ee2ab90c500261c3437f8401000a002421888fb218e03bc2d48484814b01f45f283d917e50286029801281331cc45d0407583062602030ce050419016610a911c80a7087486240478086009472440459bd6104485d403f816603dc0728ddc80070044001804f0026002400289fd12c202e408b87110bda010401f86fd09e614a41fc80328083008c0528272807f25845298711000a218c2fb8003017e0a04008903100a64bdc4b089fd022e03cc05e838d07e60f341e28d6308ee01d4677925502be32042e540118b7e16e438f801102de00a607987110e1a373c0078b2c802300442dc83190aea15dc3918f6f0b7e000c0148d53050606441f5918d008a05648c14029850e00442dc83190aea1c6c2df8707032246342f686eb0f8644ac1cf40119ede16fc00286dd0e1a0dec0b783eb002207fc1bc8c93005100462dc85bf0aea1b74386816f03223dbc1f5837b0632001400881df19b200a64e28bb4802316e42bb86dd0b7e1c340b28f6f06f60c642ba819101ee0fac059918d264a05640088029021e44a2014c45b0a8e4432008c01107e20402008ce9f01be3834795904d11064002001c01100061bec3208d36802300f400d807903222f3c33f81f30c82000e6b1803d006200b4014801b007e24345e785e1000a122c33f8079000622040238779050e17dc0089203037e15d453b83210b72076c020809926420f02008c01b007e24345e7867f000600f4018802900b2236465c8005064200b40378779008e220403c848b119e17842fe8041050a4bfc1e080cf09261c8c936801103b61c1c1b28946808300f400d807904561e9c4e28279142e04dc74f90b10082405202cc02d0036000c01f890d007a01e401488cf26420162023c03f121a011c001803d003601e40599321005200b44678059850e17dc804404787a201441ec81c5007e2434001801b00de00f403c8bcf0102006c3bc80310052001420186fd0b3e1c244a385f709b2011c4f68e10808f0e7437e802d0036051c018802911b20c84440852b2256055c51488a300b1000e01e801b007e243403c8bcf00620fa405982af008e07140308ddd0dc21b5c0018528808f00fc486803d003601e41f480b3054e2f3c33f800507ba011c89a81f306420702023c03d003600fc486807907d202cc5e785f70142011a059d0db21ba0fc46fc40a1855e018415388bd1c1a027e84e829f200101860e283d91bba33bc0aa8c1319163afa023c90d0bee0fa401e801b00f22f3c33f8005080601841ed90db054e0abc023809e80c30fa401e801b121a01e45e7867f000a100c03090dd013f00f400d8079008a0e74014802d119e001415382af138a0c8411e80a706560cdc62488ab00e7330455d406187d20fc413a8df9054e0abc023c9c5038a0c846ee82db167101161f48013008a0fc46f58df900460a9a022c3e905920aa201fc03d003601e40c8403d845600c40168029003602fc05e80c101ae011c01e802f01ea03b401f8005080207646b18817050a01840b68167013e3bac07480cb110228a402280f9016601ca04fc03d003600fc060806102ce05b46b18817006200140768047017a00b401480251e1e31dc22092d50b4649b44528e11189201a455e89ac80c300fc20080c1007a03d405f8d63050a205c00280ed005e011c05e802d0b3e1c3436d86dd0db2018402188fb18ee14442d1880b0cf61b24358823d0886098493685df031e11e423b9031194e4952030c03d007e011c01680bd1ac6167c0ad8175102e00c40028eeb013e02ea01fcd63007d014e8408d4b00fa431201fc04700c23e8401e80530142027c0308ef501e200fc00d80bd008e039c1d5822b036a03ec32d818920ed03ee078803d00a6028404f80611dea06d401f801b017a011c073802d006200a44408a2900fa3ca40f480fd23fe06643bd83d9107103c601e806101da3a72030c0bd007a)))) (q (q (ReplayFast.packedGroup 6 0x772063ce970005030e0088cce8183004438540bd8022032205dc011248502de008891e815f004462a40ab86a6000a031c01100c502a653e8002814b004495040a180224a6204fd279000502760b3800281270594001408b82c2000a03ec16d000501ee0b7800280f31c1c001407580220d32037c01106a10196008834a80bb00441b8405980220dca020c01106e90076001816b11661924320801d00ba202c2ca80590086144c02089de80bb000c02c804302d6146202cc003003a22cc324816f0c8210c40c8402982d6000a00ec1550006016402e88b30c921f4400e83a7044e0fa40398084803b000c3e88059003a0e9c459805d0c920fa415382270109007600180111166190400e805900ba1f4402885750c9205bc31583a707d200a40598403189211246aa405d8fa2000c459864900de00740b786410c8a18ac0df82910e6228540288b990222269400884491a6501664598645182638fa00ec003074e000c0aa88b3042e010c32486410c8a18ac0b58017003a144c28c930d0fea082c083813308060b6415e8d3104d60fa404282a700e6355412484190f5e0acc7ff83f1013d014e8208e951fe208b48494045800a34ca020c055020d00de02185188053000c2e0816f0321005e00183210086005c02280290a3205b402c80928053000c0228041002e010c1d380530be633540148e9718ee05ac2208731006d00a60018053085e106c02085ed0be605543f1808b008a1c1c0218029062a110412b8725026204ec06184328053000c02980410be60e9c66a8045005200942ab805d01d60fa405b8167007d0176001802902aa01043f1805301160e9c03d4037806e2eaa029c15512ba01040aa87e3002e014c02cc7310299014e1908fd4808b010402280498006010c22b8ede808b00a400b804517fe0c840aa82ef04c206347ea404580060bbc0208649002e010c01283a702aa2cfc2e085b902d611041d980d3050a126c52440418006010c0208e8704ed0106014819b002d00a639a80168047000c021851309da14642208025074e32040ac84b309ea05ca00ec141017200f459a4017802e275c71f4017998e000c0aa8075190a28541d38af9135e1f4c3a380170b760bbc5cf88bf1731005e50a801d002e10241ca8b98803b000c50a815500ea32141d38af9135e1f4c3a38b910486010c19080af03560684201809517320a1c2fb83a4802f000c50a815500ea32141d38af9135e1f348d08b91127200940408321166a082409f801b015201e400b826117324a2c2418ba30cea27145cf926f02f9005e21481b91081004e55d915b023d00461ce800280170ca41624009959e1852001d15d002600442cf8009002e008c00180811396002c0208273000a0f9413080652002092c4ee400b802e00242cf80030102008c00889cb008a004c388870d18261b6c36b86d900160fc40e28051034e31dc0bd8dcf003a00145e58a15020a012200ec26100ca092c6d6400b8c56304c03e89cb0052194c13080650b8a002c0248cbf00a205ec12590008017304c33d92030aea45cc8b38201044e0f3c16581db003a002a014c00507ad000e0098017004600a40028a15020a014c001871113fa01646e792031409016639e8a048053004c00b805300120044026895d1fc1000e2cf80028047005c009859f0046014c0148003819e000a014c013002e008c004801100a600a4026c00f04be2164571804d007a00ca014c023218a004c00b80231fc2031c85d8711002e004c01180531aa6373c1748c7704a640c200bc011001229e41908d530e22193c1308029013a005c5cc89d51fa2095457c8483157101260118a04802f1cc402240119aa6167c02280090022008c040805d0092001453c870d00ca1b7402c80a100a20714088801721ee16048b38430814301243868009008a167c008805d14f21c4436e80590db6008c02185110bbe17046e783e9054e02ca00bd11d04b20f14226801680b30204011827307ca161c88e80590b4643741038d2f054d01f60118a1080bb01f4702805c80fb3814060801100460a9c03e8cd914f202160598961019501f60088023054e3814068859f0102011403e84bf097a01a4640926906fa162486f407d8a66012203bc0430a250126008802980462ed2008c029002229e40428049060e037c04e4049810a457402480108053004453c915d010a00a42d88c930093012402ed2f32421012653c903101760112014c01114f202142cf802914021c4422b807d0e1a1b7436c804922ce480c2ba8683049e058c0b48201094a357425d823d239e0ecc1ad8032809301f401482e101da012460980aa80531c4401480a51826017438f87230aea28e202ec011009a00a422b80a50b4e1c3436b80090c9e099411b82350456004c3e78a7904164574163859f057a170459f85b900ba01dc05080d507660bb405e83ab078a0efc0a187dd068623a4246833f087a204c92b92d720d2417c35a80d6817b004453c80852062457402283e9017742cc71482a704da370a050c6db0012004453c820b01a612ec25f8211091a02845b040a58b3e029203ec07d002102861f481d31a7d01de34184aa805301dc008d15d0b3e02844fe80bb01d2000c38886530d0200a42e08043063205dc00780bd01820ecc00840e987be294c38687110db23e0432940bb8026) (ReplayFast.packedGroup 6 0x20a466082af00aa092409380cd1ffe214426e83f119c5003e347803702aa00cc01b800f047e358c01c86930d0e00bc4fa8057006900be343868f0d2600e402c8d63001e01d401b802f07d20a9c6fc402f847e00bc50a89f5000a19c401a86c900ae27ac1f482a7019500de03a800f047e358c02c80390d261a3c3028687006e00bc0278653006a19f436489eb00ce015c032406787d2032c6aa82491981013e017809d00f627f403e823f00f200144788b11153a392c121804f14a6279c52a82e502ee00f42e089df016100de6b180390d1e00dc0028af8806f003c6b180390d2600dc585824902aa2ada01bcd6300722bcc007823f1ac600e4124803702aa00d201bc68700ae0fa40aa80731bf1003e01c868f00b201b40078d6300e1003e0aa86870c0a1a3c349803900b2358c00780931c460014457890504c201e434387131462024405480ab07d2019c700803701c5024e3298d0d1621003e017800f01ce174c05f80050bde38ac58840759ac600e4347805900e3194457c406d9ac6016403c80390d321a3c34d806d23362be2036cdad00fa01ec04e89fd1db63dfc7848e5f01fa036c0f4822e80cb362458540639ac627a202ecd6315f101666b180390d1e18143438e231c6e2be201cc15500721a3c55c8693156e1a1c020c005156623841b386ef0c0a2774167883d148202446608aa105e61f7c3b48540807301c401c85e10d1e181402084d10126194c19686ef0072171402088710fb6018c347807109a2024c3d987e9253a1f3435d80650bc20d1c1b386930d361a1c50989cb117202443388c9b13f6017402c83af0142029413780fd0582093425a87b908c6072c20383f4808301c401c832d09b2010402880430a26144408e840300da214c3c98074808301c401c868f008101b63158d688083136c04084d900f218ac2e2832d0dde01b4306885d0e9e0524020406d8b8a09b4049811109be138431580ef049a08a43a885e310a2214c3b787750f2602f427f806c8127194450a407180e2181c01c85c5065a1bbc049872d06de026c43888270a4602da04dc0d7004a0204271809b1e5d024e0388607065a1bbc06e87db00b2061c0408093007201c430380dd0dde0cb40c38081104e171494e87cd018604748f984030e4e14842818f3500a103be87580c081bb01c430380390dde0cb42e2887109b2470413680c3023a037402887b71aa103768e0832d0dde171443880c30a0213fc61c406d88562a34036407180720cb403880dd00a2111c05b40dd807201c412d85c5065a1bbc01280810c1a215c42e88710e9e0104049c51d223d01c603280390b8a0cb4349868f0dde1a1c03880dd07a20f4c0498bb92362038494e884901e201448cd86db01dd03c630292ef05722d7c4948a6081df010c652851081c3020427184db00a21104045911f0a3a3cba06ec6ef00ba1f7c3b4860c8137022c220407180ca00e42e2832d0d261bbc343809b00ba1f6c8e0887109b201c406bc05109b602de0c3808080e30d1c1b3804300e21444289823f0e66001c08e85c101ae29a402b8b8e813700e431880650d261a3c3438093198a272a049c3d1174629c4494810c80e317140128043010201c42f484030a22146426c811d253a1f348f640719092214c50c8793088204748f6406580720cb437780b704961f4c3e687470fb231cc303872900b900e6349868f0d0e00e40388b99172e38dc33882c7065a0d1c315895d141e019413687d30f6247ec18040718d261a3c343809280731a4c34c868f0d361a1c01c8071012700146868ba280e30d1c1b3826d065a1bbc3028b99124e2e5c5358a310506024458f8d5505e603543ed91c10fce03041238071075e4a7c12082c103de48343dc85c3020621c2048c6710e2624a490683c51c0a1b9437386d9186a185a038ca6b172e0d9c1968075018208fc02b83e9163e3554786929f012602743998f8501c236ea02bc2e51252483464986e718a500e63478a0f0067001450a40078826050401484410086144c36d919b002e109427681550846082c019809b146208ac163809300f6358c26c802509f6100c00e80070e1218ac01c83e900ae160410085570766156c2d3822501a612b466c9325050a0b8411f80f3200e423c5da807105ea0bc4821407181ba00747ba843b105a083c03885eb103a07bc0bf81850122363a038c99f014605fc7b240578086144c36d919b00ad00e602185130db61c848cd82050f3a38fa003c413028200a422080430a261b6c8cd8017084a13b40aa8423041600cc04d8a310726024c6b186e90dca1b8426c802509f6100c00e80f101de1c941e283cd0e120fa499281a90c560b8452e8039047e01c43ab873b01e6001c0c9843b00d2169c2ab40f39c5235541538171015e134456c40f1808622f40ce8ea081df050401480430a261b6c8cd80170dc203bc946932481df00a402185130db6466c00b84ed00f6358c17383c5079a489c0778d8b1af206cc6cd40ef87d231246fc409b808600a428984130db6466c00b86e50882050400e84510215024652e803900e21d443a987b524be47d40488e25025203f47168e2f05ee4b5a008c011013503b600882aa81d700440cb40c580220312074c01118e1037e00884e481af00442aa40038baa000a06ac011092103460088448819f004431340c98022)) (q (ReplayFast.packedGroup 6 0x5544ee81551572086c31a85bb156900260aa80091a6500860aa8d328013002400c8d6300421cc415f402180120f4438486dd242200840aa895d200900260108e3f0e121bec6b18009004e0094183802300f6480a012c7090db21b5c37d8ff1004a092446d802d002a02246f6812300fa3bba013c0091c7e1c2436b8d63004e06fc46d83e9002a00ac7778029240500ae0918966804f285401081550e121bec6b180ea8013008471f8bb50e121b6437d8009004e3fc4124802d20820a24849924f005500b66b192450057483405190f2804f055438486fb1ac60fa418383c5004601ec2e0871f0aee09a2004c7090db21bec6b183210046002401280c71c0a1fdc38f8566804b0c847f8909304920d5a004cd630e121bec19080231da601f403d86d704f21a140048725004a3fc408490f2804b0c846b183e9076a0f1c09e8e7912e5002638486fb0642358c0118ed304f2009404e807d00f6061c18c80091c0a01841cb811b0212079a004c01902aa3fc43988008804b001c03d81871ac6031c4438319006216fc14180610056014a010ce3f0e121b6437d8d6324fe313c190871f018e00845da8023851e0a82010c7090df6213c13c86d924fe00643988c850e5228541219018803305546998e3f0042108450b8155030e1c2437d80270642053413080191fba008c012802d07aa098a013c00700a200845cd8a17084200840c387090df600b40138cb3065a092431c928b009500b65fe8c2d1852136c2684027800e1c2437d8187004210841968a1700a2009c05d81230fa61d1c016803317fa30b436a8c2880671bec1968b9b05ae2e82016c6cf09b62fdc47e8bfc804f26f44e382d713810086003842100421a0471f81870e12313c36b86d9047e0f8c92d8051080603043ea877501020d044d34025800e2fac31a8be880472a4c31a8a8e80433dbc50b8421174e32141ea8ba08037071488f400d801a269200bc295142900560288007802a001c03e8076800f001c22f8007050d005646380078086001c024807d0042054428c40078086009c6b1815500f2005438b8025004605048cd801704160f1410c801b005a067c7098007012e00ca003c13b0cc2001c0b940339ac6205c183805e8047010c0138d6302aa01e400a8717004a00cc20085df04c2008c01b803504ae144401c897707360c7c4819223138900e600a83a3011a274201ac15504c200d201bc033002a008c0aa8043004e177c1308025088200d62ab895d01b2400a011c03313ae00540128c770052088422087b700461ba48c18721006a3bec1d98baa806b358c64983c08067010c0138653003a31dc71f4027802a1c5c00280171276009a017c47f16b204145c84021808601f42ed8519007a258200acd630066005401085a707d200940148441005e0202019c0330e660082019c0210b4e00cc23a8d548067055403981130bc200540aa8073004a377400e8e290dea00a424e82a70882092416840158042169c01280330aae1ccc00a40338066010c2dd82ef00420fa401b82570882144408e8403157a3554714815500e6127401a4037806616ec177802107d2009455e8ddd1aaa38a427181550dea01cc24e82a7049231ac39981128067010c01987090db607dc28940338042169c01983e9004a00dc2ab8abc806f0fa4220807d016500ce0198079008600940aa80211bba0f9401b831504ae021c2208345023a01f40e482a7027604c44c6827f189200f48e482c300721cbc01d812b027100e6010861d0b0e005201bc021004a377401980430b4e155c2c180370072258405c803d0bb500e601080250b4e155c1f4803e806f00840128ddd07ca358403c8155011601f42868e1903920a9c30e90110b2e0a7c26a4033808600842d383e9004a144428c825700fa155c55e8ddd07ca160c70c9105083a44ba010c02119de00cc63b4035818a0a9a019c02119de15cc0198035003a008467780250ae616e459f8037005211041d980d322ae01ec1538653050a0fac4e24037850e01f413b4035804a0084677801d1c5200146aa825b0b8a05540398ddd0dea0a9c01481a70492110420180ef23de179c271885710921a5c304800115c900860128021010100ce00380290a3100be2ab80e521bd00861f48021005e089c03d8085000e0642017c02107d2011c017800700f602ca017c043004a144412b855700d1008663b8e3f08020014740815508fa2e4a007c40100022e540008a11005e055400780010d0e11f455a892d00420cb43cf824908121f4c1828747173a17ac5188111054a014459a8b5c805f1a1c000800f02aa284455a8a6d0f3e1f4c3a3847d004202540888403034e0142010c6510d8a149c558400f9b8600042008af480031a3c01c80591ac601c46b1805900721a4c34786050d0e00040028092800300e46b186051c46016430280391ac6003c329800100f21a1c33881550042010c01780b504f500be0aa867100d60644019846d006a159c71086e500b5008601c8d6313d2003c0aa806b004220a40c840218d0e18146b1803900b2003c3298671037605540358021032200cc2188035005e00dc18e8d5507d20212017c03900b2358c00781550c0a194c017803780d606444148135006a00ce7ff83f1200100be343832500b2358c00781550c0a194c338806b07d206440598403086e) (q (ReplayFast.packedGroup 6 0x4e609800b080200460038051022200040068a11134210240684003800e10c400580510222000c000801108022e32008c40100023d8a001c00700a22e440178002801700045ca8401036d000e1ec90fe8003358c001801500020f3400c80130c0a2bcc136800b0e2e1c6404f8d55015a33ca005c00700a2002c0018013002a000457980171716181400c826d002214d40408bb91cf9005e16e81b68017005400080190026000c579826d0c0a06dc00883cd0cfa002c6098bb9173602b45c585570b0a415a008c3cd003619f4056834905ba3a02001c007002a00041e680510032181400280170d02029c0018d63015a2be4136834907c600bc0108b908007358c00a8001014e005c001814b1275000e00c80150002000c2bb835e800700140538681002e0f34302836704da02b41a483e3005e412a000c0270032005400f800d0022001c0008005001201e400b826d06ce01443028029000601fc13c905b038a0204398800700a226945d180bb0b92037c3e64029800e001413686f700a21cc44d2810d02460352008c007004e001400c80090c5600543408017003e09b437b80510c0a00344d38ecd174e02ec17587d3174a1d9c3b4807f0c1e2c9c343801115322d8c23181cd020a1252013c0131736001c009800d0032007c028899f0246005437b826d01aa02ec3e9876903020d9c5cd8001004e466c36e81d0804f09b437b840b0c1d007e009801f000a358c6e340239ac62612010c3d920a100660098020802b004c0108015001a00640118d63004e26141ea89a4804f001c006802300a2358c00c80290486048c03787d30ed2002431586ef00021cc457c826d0c1d008e642801980260014535800700322ee432880151ac600341218013000a01445cd8af3124e267c04080010246136c074827d01922e2c2e48403172e118424f81fc8033358c0098005001a102c01186ef00022bcc1368018802b358c0138c85002a285c006802700532bec1ea8ba6804f00540098023800a2e6a00ac013002a00865da8005141d005600a8021000a358c6e140218026005400fcd6315e50056009801518263a0200ac00d000209b43778005001218ac00a8019935e1f4c3b4860e802b00146424013802a358c00680190246004c4c2801315f61814609847c8033003400c8083001a006412488530f2601ba00cc063002700340098a170b8a18c412480ef09a209b412486f70a02033c1224013801a0004009863104921344516801f0a02033c42b4013802600345da8bb90032008401184db0101008e064896718263542010c40f140a2a6c6a840198032100c2db40198dee0cb42e291f3177219440704013801a004c05b825b02220064000801f0dee0cb42e2808123e601e426c84dd0a520cec6a8401f8832215c516401b8ca6002200cc11104b6171450b824901dd004e006832d088d003e2008bb4801b003c2dd89dd001e005c559800d14822ad42e28631117e21243a1801915722ee43288abb025e01643058013052d00664ee8ab5001a29040078017156622fc42987850c62257418882b11ac60a5a00bc0050c9e0022007c00f008a2aca007c00713ba086c0068a4100a21784133811104c217ac4248745001e005c0048ffb0f9210c455b85c71f9e0aec55088210c9a33a200bc00f0c8a34ca007cab51576001c2e289dd04360144088800d04ce17ac42487430002005a006c045000e003455d89dd1566003c69987c9156a000431880190036358c54b82cf145a010442e86c11d861e140d7902b07e20ad200dc9dd15661f2455a8631000e014438486fd0036020200cc9dd1566003c69987c9156a18c42e28abb00021bbc8cd8bb90ca21bfc36e86d90d8e2a5c16780e1054634243e2400f9a662adc0078401156a2c0400c400b862a002a00cc0071566277420480510222345442487430b8e005e6048d63152d003e55b8ab3001a2aec4ee8d63152e34cc200800f0cfa194455a9295059e18c40c5905d205a100c664400d95760114006854915690036559830f13ba00043188d25157219f46b18a97145a215c42e874f05fe2a841e292148013006439881551a66001c028805d0012003450a81870e12020437d84db09a22e7a004ce3f002e0174004815504c2285400c8d631ede223c00f871f0e4219cc2fc827904a201ec03e8ed303c62d844d28a71173e023c0008808803f001c6b1800902aa09847b7888f0e121b6402e83210bf6100c05b801f00a2136c0038051157203244d2401f942a358c2bb8fcd018e0fa415f85e4802f005c6e48e3e802f38fc004815504c20c846b18f6f1b1a223c0268016801b01744598021001a2e646b18a15001208fc06087cd0fb22e7c14e82bf003200045b087d30ed61a0403f8ba3126205e471f400d8042001c0068051142a00646b181b71c7e061c7b781bf15f226940978b9f057e048c2c9400d814e06da004c0190e6200340138008801b22cc00f81b7000e28540aa800d001200646b1884f00a22ae457c8b9f17460cb43798115053a172460287db1fd20202006c009003200a4398800c803f1cc400c400d80460f446b182bf173200347b78b9e801b001c4278ba31ac62be4028801f0032000408a85c9180a0e245138427082a02042018b611102136c064865d001900a600480190e62009e50a84090c6200962dd8b9e8047) (ReplayFast.packedGroup 4 0x1550002000c00280090c822e7c00180050012190400b4003801a002c0018013001e004437d8709000e0924028862b0c8a192408880d1134a20840578b248023002c009800300022e7c00c80150ca2004200cc0070002004c5cf800d0016003c124800300a215f44108b2101421f4c3a380190222102467680ed064629b200ccba10cf624b408c8733171900560008ba10e662a145c6400f801e000450840138d662ed400386b30012002c02880150026044200ac007001a002c12486b3001218ac001805100020bec2f588530f2600543248b2110422684091806e802b003400580030d66002431582490bd6214c3c9801b003a0054003824900a21e7c037811d024631ec0114015800e1acc00d801d00160024315800d049217ac42987930f0e0bec001848b00a20c84130806f0246005452c882112e50056003805106220b4c7ec8f7b07b2070a001c0070016000c35980090c56014400a8111001a006400782490bd6214c3c987310f3e108200cc003002f000404c40158d660024009c0010c920262001c00100060094001800b0026005437d919a802b00047b34013800e0144000800d0b762e7c5ae8bb922b6103c0408af509b6032460989a08007001c0058051000200340888003002600245cf862b001e00740688c331349)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35100 : (runProg 6 (evenMask 217) (s35100,get4 s35100 0) p35100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h32 h35 h64 h76 h84 h85 h96 h99 h104 h108 h124 h127
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s35100 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R (R (R Z7548 u35 35) u99 99) u108 108),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),(R (R Z5114 u84 84) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1706 u99 99),Z5818,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2611 u122 122),(R (R Z6856 u35 35) u99 99),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R (R Z7690 u35 35) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z966 u84 84),Z5292,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R Z6152 u104 104),Z1919,Z1919⟩,⟨(R u126 Z2816 126),(R Z6987 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4392,(R Z7809 u104 104),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5463 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,Z6448,Z2145,Z2145⟩,⟨(R u121 Z3058 121),Z7172,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z606,Z4949,Z606,Z606⟩,⟨Z1375,(R (R Z5626 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨Z3428,Z7408,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7575 u85 85),(R u65 Z25 65)⟩,⟨(R u76 Z791 76),(R Z5132 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1751,Z5854,Z1751,Z1751⟩,⟨(R Z2660 u99 99),(R Z6889 u85 85),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z289,Z4082,(R (R Z7716 u35 35) u99 99),Z289⟩,⟨Z983,(R (R Z5327 u32 32) u96 96),Z983,Z983⟩,⟨Z1968,Z6224,Z1968,Z1968⟩,⟨Z2855,(R (R Z7020 u35 35) u99 99),Z2855,Z2855⟩⟩,⟨⟨Z457,(R (R Z4443 u32 32) u96 96),(R (R (R Z7829 u35 35) u99 99) u108 108),Z457⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5516 u32 32) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2210 u35 35),Z6524,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 Z3208 126),(R Z7261 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z644,(R (R Z4986 u32 32) u96 96),Z644,Z644⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z5646 u32 32) u96 96) u127 127),(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R Z2451 u127 127),(R Z6789 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3489,(R (R (R Z7469 u35 35) u99 99) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7603,(R u1 Z41 1)⟩,⟨Z866,(R (R Z5195 u32 32) u96 96),Z866,Z866⟩,⟨Z1830,Z5988,Z1830,Z1830⟩,⟨(R u124 Z2694 124),(R Z6927 u104 104),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4158 u84 84),(R (R Z7748 u35 35) u99 99),(R u71 Z322 71)⟩,⟨Z1046,Z5366,Z1046,Z1046⟩,⟨(R (R Z2024 u99 99) u104 104),Z6300,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2911,(R Z7064 u108 108),Z2911,Z2911⟩⟩,⟨⟨(R u76 Z482 76),Z4469,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1279 121),(R Z5583 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z6604 u35 35) u99 99),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3322,Z7298,Z3322,Z3322⟩⟩,⟨⟨Z680,(R Z5050 u127 127),Z680,Z680⟩,⟨(R Z1499 u85 85),(R Z5701 u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6812,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3531,Z7499,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R Z7634 u85 85),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z912 u84 84),(R (R Z5236 u32 32) u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6060,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6954 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4264 u32 32) u96 96),(R (R Z7780 u35 35) u99 99),(R u7 Z339 7)⟩,⟨(R Z1123 u85 85),Z5424,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u57 Z2093 57),(R (R Z6376 u35 35) u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2959 121),Z7093,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4712,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1338 u122 122),(R (R Z5605 u32 32) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2342,(R Z6692 u108 108),Z2342,Z2342⟩,⟨Z3375,(R Z7365 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z703,(R Z5081 u84 84),Z703,Z703⟩,⟨Z1579,(R Z5749 u127 127),Z1579,Z1579⟩,⟨Z2560,Z6836,Z2560,Z2560⟩,⟨Z3579,(R (R Z7524 u35 35) u99 99),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,Z7554,(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,(R Z5827 u127 127),Z1723,Z1723⟩,⟨(R Z2634 u35 35),(R (R Z6863 u35 35) u99 99),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,Z7694,(R u71 (R u65 Z233 65) 71)⟩,⟨Z971,Z5300,Z971,Z971⟩,⟨Z1923,Z6172,Z1923,Z1923⟩,⟨Z2826,Z6993,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),Z4411,(R Z7814 u108 108),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R Z5493 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z6468 u35 35) u85 85) u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128),(R (R Z7208 u35 35) u99 99),(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨Z620,Z4959,Z620,Z620⟩,⟨Z1381,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1381,Z1381⟩,⟨Z2413,Z6739,Z2413,Z2413⟩,⟨Z3445,(R Z7419 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,Z7582,(R u65 Z29 65)⟩,⟨(R Z808 u96 96),(R Z5151 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1755,(R Z5861 u127 127),Z1755,Z1755⟩,⟨(R Z2665 u99 99),Z6899,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z294,(R Z4119 u127 127),(R Z7724 u104 104),Z294⟩,⟨Z987,(R (R Z5341 u32 32) u96 96),Z987,Z987⟩,⟨Z1975,Z6244,Z1975,Z1975⟩,⟨(R Z2872 u127 127),(R Z7031 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4450 u32 32) u96 96),(R (R Z7833 u104 104) u108 108),(R Z462 u12 12)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5531 u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6548,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u64 Z3220 64),(R (R (R Z7273 u35 35) u99 99) u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z650,(R Z5001 u127 127),Z650,Z650⟩,⟨(R u124 (R u76 Z1436 76) 124),Z5656,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨Z2459,Z6796,Z2459,Z2459⟩,⟨Z3501,(R (R Z7479 u104 104) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R Z7608 u108 108),(R u65 Z62 65)⟩,⟨Z879,Z5205,Z879,Z879⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨(R u124 Z2700 124),Z6933,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4176 u84 84),(R (R Z7752 u35 35) u99 99),(R u71 Z327 71)⟩,⟨Z1077,Z5397,Z1077,Z1077⟩,⟨Z2042,Z6316,Z2042,Z2042⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7070 u85 85),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z493,Z4558,Z493,Z493⟩,⟨Z1302,(R (R Z5590 u32 32) u96 96),Z1302,Z1302⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6644 u35 35) u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,Z7305,Z3326,Z3326⟩⟩,⟨⟨Z685,(R Z5058 u84 84),Z685,Z685⟩,⟨(R u126 Z1544 126),(R Z5724 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),Z6817,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R (R (R Z7505 u35 35) u85 85) u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R Z7651 u85 85),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z916 u84 84),(R (R Z5240 u32 32) u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1888,(R Z6084 u104 104),Z1888,Z1888⟩,⟨(R Z2767 u85 85),Z6962,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4318 u32 32) u96 96),(R Z7788 u104 104),(R u7 Z343 7)⟩,⟨(R Z1127 u85 85),(R (R Z5432 u32 32) u96 96),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u121 Z2115 121),Z6396,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z7137,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4909 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1346,(R (R Z5611 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2347,Z6712,Z2347,Z2347⟩,⟨Z3384,(R (R (R Z7378 u35 35) u99 99) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5782 u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6840,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3593,Z7530,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R Z7561 u108 108),(R u1 Z17 1)⟩,⟨Z758,(R (R (R Z5122 u32 32) u84 84) u96 96),Z758,Z758⟩,⟨Z1739,(R Z5836 u127 127),Z1739,Z1739⟩,⟨(R Z2639 u35 35),(R (R Z6867 u35 35) u99 99),(R Z2639 u35 35),(R Z2639 u35 35)⟩⟩,⟨⟨Z268,(R Z4052 u84 84),(R Z7701 u108 108),Z268⟩,⟨Z975,Z5307,Z975,Z975⟩,⟨Z1931,(R Z6188 u85 85),Z1931,Z1931⟩,⟨Z2833,(R Z7004 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4429 u32 32) u96 96),(R (R Z7821 u35 35) u99 99),(R u65 Z424 65)⟩,⟨Z1195,Z5503,Z1195,Z1195⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6488 u85 85),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128),(R Z7223 u108 108),(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨Z625,Z4971,Z625,Z625⟩,⟨Z1388,(R (R Z5635 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2429,(R (R Z6757 u35 35) u99 99),Z2429,Z2429⟩,⟨Z3455,Z7444,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R (R Z7590 u35 35) u99 99),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R (R Z5177 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,Z5956,Z1759,Z1759⟩,⟨Z2670,Z6906,Z2670,Z2670⟩⟩,⟨⟨Z298,(R Z4132 u84 84),(R Z7729 u108 108),Z298⟩,⟨Z992,(R (R Z5345 u32 32) u96 96),Z992,Z992⟩,⟨(R u7 Z1986 7),Z6260,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2877 u127 127),(R (R Z7046 u35 35) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4456 u32 32) u96 96),(R (R Z7844 u104 104) u108 108),(R u76 Z470 76)⟩,⟨(R u57 Z1248 57),Z5559,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6572,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z7277 u35 35) u99 99),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z654,(R Z5035 u127 127),Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5679 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u64 Z2464 64),Z6803,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3512,(R Z7485 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R (R Z7623 u104 104) u108 108),(R u65 Z66 65)⟩,⟨Z895,Z5215,Z895,Z895⟩,⟨Z1838,Z6024,Z1838,Z1838⟩,⟨(R u124 Z2709 124),(R Z6941 u104 104),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4203 u32 32) u96 96),(R Z7761 u104 104),(R u71 Z331 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5407 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2053,(R Z6336 u108 108),Z2053,Z2053⟩,⟨(R u57 Z2946 57),(R Z7078 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,(R Z4647 u127 127),Z519,Z519⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5594 u32 32) u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2323,(R Z6660 u108 108),Z2323,Z2323⟩,⟨Z3351,(R Z7320 u85 85),Z3351,Z3351⟩⟩,⟨⟨Z692,(R Z5068 u84 84),Z692,Z692⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R (R Z6825 u85 85) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z7512,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3835,(R (R (R (R Z7669 u35 35) u85 85) u99 99) u108 108),(R Z163 u12 12)⟩,⟨Z938,(R (R Z5244 u32 32) u96 96),Z938,Z938⟩,⟨Z1897,Z6112,Z1897,Z1897⟩,⟨(R u126 Z2800 126),(R Z6972 u85 85),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4360,Z7794,(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z6412,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),(R (R Z7145 u35 35) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4922,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1363,(R (R Z5617 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u126 Z2384 126),Z6717,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,(R Z7384 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z5096 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u127 127),Z5798,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2596,(R Z6844 u108 108),Z2596,Z2596⟩,⟨Z3609,Z7537,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7566,(R u65 Z21 65)⟩,⟨(R (R Z783 u12 12) u32 32),(R Z5127 u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1744,(R Z5842 u127 127),Z1744,Z1744⟩,⟨Z2646,(R Z6878 u108 108),Z2646,Z2646⟩⟩,⟨⟨Z272,(R (R Z4069 u32 32) u96 96),(R Z7708 u108 108),Z272⟩,⟨Z979,Z5319,Z979,Z979⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6208 u35 35) u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2842,(R Z7012 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4439 u32 32) u96 96),(R (R (R Z7825 u35 35) u99 99) u104 104),(R u65 Z431 65)⟩,⟨(R Z1207 u32 32),(R (R Z5512 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z6508 u35 35) u99 99),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u126 Z3197 126),(R Z7243 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z632,(R (R Z4982 u32 32) u96 96),Z632,Z632⟩,⟨Z1392,(R (R Z5640 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2438,Z6770,Z2438,Z2438⟩,⟨Z3470,(R Z7456 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7596,(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R Z5187 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z5972,Z1763,Z1763⟩,⟨Z2679,Z6919,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4140 u32 32) u84 84) u96 96),Z7740,(R u71 Z318 71)⟩,⟨Z1027,(R (R Z5349 u32 32) u96 96),Z1027,Z1027⟩,⟨(R u7 Z1997 7),Z6284,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2897,(R Z7056 u85 85),Z2897,Z2897⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4460 u32 32) u96 96),Z7852,(R u76 Z478 76)⟩,⟨(R u121 Z1271 121),(R Z5565 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,(R Z6588 u108 108),Z2247,Z2247⟩,⟨Z3318,Z7292,Z3318,Z3318⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5039,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1495 u85 85),Z5688,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6808,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3521,Z7491,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R Z7628 u108 108),(R u65 Z70 65)⟩,⟨Z908,(R (R Z5222 u32 32) u96 96),Z908,Z908⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z6044,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2735,Z6948,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z4232,(R Z7772 u108 108),(R u7 Z335 7)⟩,⟨Z1116,(R (R Z5418 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2083,Z6352,Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z7086,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4680,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1328,(R (R Z5601 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2332,(R (R Z6676 u104 104) u108 108),Z2332,Z2332⟩,⟨Z3357,(R (R (R Z7336 u35 35) u85 85) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z699,(R Z5073 u84 84),Z699,Z699⟩,⟨Z1572,(R Z5742 u127 127),Z1572,Z1572⟩,⟨(R u121 Z2548 121),(R (R Z6832 u35 35) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R Z7518 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3841,(R (R Z7680 u85 85) u104 104),(R Z190 u84 84)⟩,⟨Z943,(R Z5267 u127 127),Z943,Z943⟩,⟨Z1903,Z6128,Z1903,Z1903⟩,⟨(R u126 Z2809 126),(R Z6980 u85 85),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4372 u32 32) u96 96),(R (R Z7800 u35 35) u99 99),(R Z386 u104 104)⟩,⟨(R u7 Z1143 7),(R (R Z5440 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,(R Z6432 u104 104),Z2131,Z2131⟩,⟨(R u57 Z3034 57),(R (R Z7156 u35 35) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4932,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1368,(R (R Z5621 u32 32) u96 96),Z1368,Z1368⟩,⟨(R u126 Z2391 126),(R (R Z6724 u35 35) u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,(R Z7394 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5101 u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5810 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,(R (R Z6849 u35 35) u99 99),Z2605,Z2605⟩,⟨Z3620,Z7543,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R (R Z7549 u35 35) u99 99),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R (R (R Z5115 u32 32) u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z5819,Z1712,Z1712⟩,⟨(R Z2612 u122 122),(R Z6858 u104 104),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,Z7691,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z967 u84 84),Z5293,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1920,(R Z6156 u108 108),Z1920,Z1920⟩,⟨(R u126 Z2818 126),(R Z6988 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4393,(R Z7810 u104 104),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),Z5474,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z6452 u85 85),Z2151,Z2151⟩,⟨(R u121 Z3059 121),(R (R Z7195 u35 35) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,(R Z4951 u127 127),Z609,Z609⟩,⟨Z1376,(R (R Z5627 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2402,Z6734,Z2402,Z2402⟩,⟨Z3430,Z7409,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,Z7578,(R u65 Z26 65)⟩,⟨(R u76 Z795 76),(R Z5134 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1752,(R Z5856 u127 127),Z1752,Z1752⟩,⟨(R Z2662 u99 99),Z6892,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z291,Z4086,(R (R Z7717 u35 35) u99 99),Z291⟩,⟨Z984,Z5334,Z984,Z984⟩,⟨Z1969,Z6232,Z1969,Z1969⟩,⟨Z2857,(R (R Z7021 u35 35) u99 99),Z2857,Z2857⟩⟩,⟨⟨Z459,(R (R Z4446 u32 32) u96 96),(R (R Z7830 u35 35) u99 99),Z459⟩,⟨(R Z1231 u84 84),(R (R Z5517 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2215 u35 35),Z6532,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u126 Z3209 126),Z7262,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z646,(R (R Z4987 u32 32) u96 96),Z646,Z646⟩,⟨(R u76 Z1423 76),(R (R Z5647 u32 32) u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2452 u127 127),Z6793,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3491,(R (R (R Z7470 u35 35) u99 99) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,Z7604,(R u1 Z42 1)⟩,⟨Z875,Z5196,Z875,Z875⟩,⟨Z1831,Z5992,Z1831,Z1831⟩,⟨Z2695,(R Z6928 u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z324 71),(R Z4168 u84 84),(R (R (R Z7749 u35 35) u99 99) u104 104),(R u71 Z324 71)⟩,⟨Z1047,(R Z5372 u127 127),Z1047,Z1047⟩,⟨Z2031,(R Z6304 u85 85),Z2031,Z2031⟩,⟨Z2917,Z7066,Z2917,Z2917⟩⟩,⟨⟨Z483,Z4501,Z483,Z483⟩,⟨(R u121 Z1280 121),(R (R Z5587 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z6632 u35 35) u99 99),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3323,(R (R Z7300 u35 35) u99 99),Z3323,Z3323⟩⟩,⟨⟨Z681,Z5051,Z681,Z681⟩,⟨(R u126 Z1533 126),(R Z5704 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2507,(R Z6813 u104 104),Z2507,Z2507⟩,⟨Z3534,(R Z7501 u85 85),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R (R (R Z7636 u35 35) u85 85) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z913 u84 84),(R (R Z5237 u32 32) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R Z2745 u61 61),(R Z6955 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4291,(R (R Z7781 u35 35) u99 99),(R u7 Z340 7)⟩,⟨(R Z1124 u85 85),Z5427,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u57 Z2095 57),Z6380,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2960 121),Z7096,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4904 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1339 u122 122),(R (R (R Z5607 u32 32) u96 96) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2344,(R Z6700 u108 108),Z2344,Z2344⟩,⟨Z3376,(R Z7366 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z704,(R Z5085 u84 84),Z704,Z704⟩,⟨Z1590,(R Z5751 u127 127),Z1590,Z1590⟩,⟨(R (R Z2581 u54 54) u58 58),Z6837,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3583,Z7525,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R (R Z7557 u104 104) u108 108),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R (R (R Z5119 u32 32) u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z5828,Z1724,Z1724⟩,⟨Z2635,(R (R (R Z6864 u35 35) u99 99) u104 104),Z2635,Z2635⟩⟩,⟨⟨Z247,Z3918,Z7695,Z247⟩,⟨Z972,(R Z5302 u127 127),Z972,Z972⟩,⟨Z1924,Z6176,Z1924,Z1924⟩,⟨Z2827,(R (R Z6994 u35 35) u99 99),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z418 65),Z4412,Z7817,(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),Z5495,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6472 u85 85),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u124 (R Z3119 u122 122) 124) u128 128),(R Z7210 u104 104),(R (R u124 (R Z3119 u122 122) 124) u128 128),(R (R u124 (R Z3119 u122 122) 124) u128 128)⟩⟩,⟨⟨Z621,(R Z4965 u127 127),Z621,Z621⟩,⟨Z1384,(R (R Z5632 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2423,(R (R Z6741 u35 35) u99 99),Z2423,Z2423⟩,⟨Z3446,Z7434,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7584 u108 108),(R u65 Z30 65)⟩,⟨Z811,(R Z5158 u84 84),Z811,Z811⟩,⟨Z1756,(R Z5865 u127 127),Z1756,Z1756⟩,⟨Z2666,Z6903,Z2666,Z2666⟩⟩,⟨⟨Z295,(R Z4120 u127 127),(R Z7725 u104 104),Z295⟩,⟨Z988,(R (R Z5342 u32 32) u96 96),Z988,Z988⟩,⟨(R Z1976 u104 104),(R Z6248 u85 85),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2873 u127 127),(R Z7033 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4451 u32 32) u96 96),(R Z7837 u108 108),(R Z464 u12 12)⟩,⟨Z1235,Z5534,Z1235,Z1235⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6552 u104 104),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u64 Z3221 64),(R (R (R Z7274 u35 35) u99 99) u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z651,Z5008,Z651,Z651⟩,⟨Z1447,Z5659,Z1447,Z1447⟩,⟨Z2461,Z6797,Z2461,Z2461⟩,⟨Z3503,(R Z7481 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R (R (R Z7613 u35 35) u99 99) u104 104),(R u65 Z63 65)⟩,⟨Z882,(R Z5207 u127 127),Z882,Z882⟩,⟨Z1835,(R Z6012 u104 104),Z1835,Z1835⟩,⟨(R u124 Z2703 124),(R Z6934 u85 85),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4180 u84 84),(R (R Z7753 u35 35) u99 99),(R u71 Z328 71)⟩,⟨Z1079,Z5398,Z1079,Z1079⟩,⟨Z2047,(R (R Z6324 u35 35) u99 99),Z2047,Z2047⟩,⟨(R (R Z2929 u104 104) u128 128),Z7073,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4587 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5591 u32 32) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6648 u35 35) u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3328,Z7307,Z3328,Z3328⟩⟩,⟨⟨Z687,(R (R (R Z5060 u32 32) u84 84) u96 96),Z687,Z687⟩,⟨(R u126 Z1545 126),Z5728,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2530,(R Z6818 u85 85),Z2530,Z2530⟩,⟨Z3550,(R (R Z7507 u85 85) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R (R Z7656 u85 85) u108 108),Z141⟩,⟨Z917,(R (R Z5241 u32 32) u96 96),Z917,Z917⟩,⟨Z1893,Z6092,Z1893,Z1893⟩,⟨(R Z2769 u85 85),(R Z6966 u104 104),(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4319 u32 32) u96 96),(R Z7789 u104 104),(R u7 Z344 7)⟩,⟨Z1128,(R (R Z5433 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z6400,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7140 u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4914 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1347,(R (R Z5612 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u126 Z2377 126),Z6713,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R (R (R Z7379 u35 35) u99 99) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R Z5091 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5787 u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6841 u35 35) u99 99),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3594,(R (R Z7532 u35 35) u99 99),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7562 u108 108),(R u1 Z18 1)⟩,⟨(R (R Z779 u12 12) u32 32),(R (R (R Z5123 u32 32) u84 84) u96 96),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1740,Z5838,Z1740,Z1740⟩,⟨Z2640,(R (R Z6868 u35 35) u99 99),Z2640,Z2640⟩⟩,⟨⟨Z269,Z4056,Z7703,Z269⟩,⟨Z976,(R Z5311 u127 127),Z976,Z976⟩,⟨Z1937,Z6192,Z1937,Z1937⟩,⟨Z2836,(R Z7005 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4431 u32 32) u96 96),(R (R Z7822 u35 35) u99 99),(R u65 Z427 65)⟩,⟨(R Z1203 u32 32),(R (R Z5509 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6492 u85 85),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7227 u85 85),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z626,(R (R Z4979 u32 32) u96 96),Z626,Z626⟩,⟨Z1389,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1389,Z1389⟩,⟨Z2431,(R Z6760 u108 108),Z2431,Z2431⟩,⟨Z3456,(R (R Z7446 u35 35) u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z7591,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R Z5182 u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,Z5960,Z1760,Z1760⟩,⟨Z2672,(R (R Z6910 u35 35) u99 99),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z304 7),(R Z4136 u84 84),(R (R Z7734 u35 35) u99 99),(R u7 Z304 7)⟩,⟨Z994,(R (R Z5346 u32 32) u96 96),Z994,Z994⟩,⟨(R u7 Z1987 7),(R (R Z6268 u35 35) u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,(R Z7049 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z472,(R (R Z4457 u32 32) u96 96),(R Z7846 u104 104),Z472⟩,⟨(R u121 Z1265 121),Z5561,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2241 u99 99),(R (R Z6576 u35 35) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7283 u104 104) u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z657,Z5036,Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),Z5680,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u64 Z2471 64),Z6804,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3515,Z7486,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R Z7625 u104 104),(R u65 Z67 65)⟩,⟨Z897,Z5216,Z897,Z897⟩,⟨(R Z1839 u35 35),Z6028,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R Z2715 u84 84),(R Z6942 u108 108),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4204 u32 32) u96 96),(R Z7764 u108 108),(R u71 Z332 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5409,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2054,Z6340,Z2054,Z2054⟩,⟨(R u57 Z2947 57),Z7080,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4648 u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1316,(R (R Z5595 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2325,Z6664,Z2325,Z2325⟩,⟨Z3352,(R (R Z7325 u35 35) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z693,(R Z5069 u84 84),Z693,Z693⟩,⟨Z1566,Z5734,Z1566,Z1566⟩,⟨(R u121 Z2542 121),Z6829,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z7513,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z164,Z3837,(R (R (R Z7671 u35 35) u85 85) u99 99),Z164⟩,⟨Z940,(R (R (R Z5246 u32 32) u96 96) u127 127),Z940,Z940⟩,⟨Z1899,Z6116,Z1899,Z1899⟩,⟨(R u126 Z2803 126),(R Z6973 u85 85),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4369 u32 32) u96 96),Z7796,(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z6416,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),Z7149,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z4924 u32 32) u96 96),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1364,(R (R Z5618 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u126 Z2386 126),(R Z6719 u85 85),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,(R (R Z7388 u104 104) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R Z5097 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1678 1),Z5799,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2598,Z6846,Z2598,Z2598⟩,⟨Z3610,(R (R Z7539 u35 35) u99 99),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R Z7567 u85 85),(R u65 Z22 65)⟩,⟨(R (R Z784 u12 12) u32 32),(R Z5128 u84 84),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1746,(R Z5846 u127 127),Z1746,Z1746⟩,⟨Z2648,(R Z6879 u108 108),Z2648,Z2648⟩⟩,⟨⟨Z286,(R (R Z4070 u32 32) u96 96),(R (R (R Z7713 u35 35) u99 99) u104 104),Z286⟩,⟨Z980,Z5321,Z980,Z980⟩,⟨Z1955,Z6212,Z1955,Z1955⟩,⟨Z2843,Z7015,Z2843,Z2843⟩⟩,⟨⟨Z436,(R (R Z4440 u32 32) u96 96),(R (R (R Z7826 u35 35) u99 99) u104 104),Z436⟩,⟨Z1212,(R (R Z5513 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2189,Z6512,Z2189,Z2189⟩,⟨(R u126 Z3198 126),(R Z7244 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z635,(R (R Z4983 u32 32) u96 96),Z635,Z635⟩,⟨Z1393,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1393,Z1393⟩,⟨Z2440,(R (R Z6772 u35 35) u99 99),Z2440,Z2440⟩,⟨Z3471,(R Z7457 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R (R Z7598 u35 35) u99 99),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R (R Z5189 u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,Z5976,Z1764,Z1764⟩,⟨Z2682,(R Z6920 u85 85),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z319 71),(R Z4144 u84 84),(R (R Z7741 u35 35) u99 99),(R u71 Z319 71)⟩,⟨Z1032,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z6288,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 Z2898 64),Z7059,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1274 121),(R Z5571 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,Z6592,Z2253,Z2253⟩,⟨Z3319,Z7293,Z3319,Z3319⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5041 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1496,(R Z5692 u127 127),Z1496,Z1496⟩,⟨(R (R Z2503 u108 108) u128 128),Z6809,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3522,(R (R Z7494 u35 35) u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R Z7629 u108 108),(R u65 Z71 65)⟩,⟨Z909,Z5224,Z909,Z909⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z6048,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2738,Z6949,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z336 7),Z4244,(R (R (R Z7777 u35 35) u99 99) u104 104),(R u7 Z336 7)⟩,⟨Z1118,Z5419,Z1118,Z1118⟩,⟨(R u57 Z2086 57),(R Z6356 u85 85),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),(R (R Z7088 u35 35) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z545,Z4683,Z545,Z545⟩,⟨Z1331,(R (R Z5602 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2334,(R Z6680 u104 104),Z2334,Z2334⟩,⟨Z3359,(R (R Z7339 u85 85) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z700,(R Z5074 u84 84),Z700,Z700⟩,⟨(R Z1574 u32 32),Z5744,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2550 121),Z6833,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3574,Z7519,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R (R Z7684 u85 85) u108 108),Z194⟩,⟨Z958,(R Z5276 u127 127),Z958,Z958⟩,⟨Z1905,Z6136,Z1905,Z1905⟩,⟨(R u126 Z2812 126),Z6982,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z387,Z4382,(R (R Z7801 u35 35) u99 99),Z387⟩,⟨(R u7 Z1145 7),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z6436 u108 108),Z2136,Z2136⟩,⟨(R u124 (R u121 Z3046 121) 124),(R (R Z7157 u35 35) u99 99),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4936 u127 127),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1369,(R (R Z5622 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u126 Z2393 126),(R Z6726 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,Z7400,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z5813 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u122 122),(R Z6852 u108 108),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3627,Z7544,Z3627,Z3627⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R (R Z7550 u35 35) u99 99),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1713,(R Z5822 u127 127),Z1713,Z1713⟩,⟨Z2613,(R Z6859 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R Z7692 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z968 u84 84),(R Z5297 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1921,Z6160,Z1921,Z1921⟩,⟨Z2821,Z6990,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z404 1),Z4400,(R Z7812 u108 108),(R u1 Z404 1)⟩,⟨(R u71 Z1163 71),(R Z5487 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6456 u85 85),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),(R Z7203 u85 85),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z615,(R (R Z4953 u32 32) u96 96),Z615,Z615⟩,⟨Z1378,(R (R Z5628 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2404,Z6735,Z2404,Z2404⟩,⟨Z3441,Z7414,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,Z7579,(R u65 Z27 65)⟩,⟨(R u76 Z797 76),(R Z5138 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1753,Z5857,Z1753,Z1753⟩,⟨(R Z2663 u99 99),(R (R Z6894 u35 35) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z292,Z4100,(R Z7718 u104 104),Z292⟩,⟨Z985,Z5335,Z985,Z985⟩,⟨(R Z1971 u104 104),Z6236,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2863,(R (R Z7027 u104 104) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z460,(R (R Z4447 u32 32) u96 96),(R (R Z7831 u35 35) u99 99),Z460⟩,⟨(R Z1232 u96 96),(R (R Z5518 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2228,Z6536,Z2228,Z2228⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R Z7265 u35 35) u99 99),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨Z647,(R (R Z4988 u32 32) u96 96),Z647,Z647⟩,⟨(R u124 Z1424 124),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2453 u127 127),(R Z6794 u85 85),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3498,(R (R Z7472 u35 35) u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R (R Z7605 u35 35) u99 99),(R u1 Z43 1)⟩,⟨Z877,Z5201,Z877,Z877⟩,⟨Z1832,Z5996,Z1832,Z1832⟩,⟨(R u124 Z2697 124),Z6930,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4172 u84 84),(R (R (R Z7750 u35 35) u99 99) u108 108),(R u71 Z325 71)⟩,⟨Z1049,Z5383,Z1049,Z1049⟩,⟨Z2038,Z6308,Z2038,Z2038⟩,⟨(R (R Z2925 u104 104) u128 128),Z7068,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z486,Z4524,Z486,Z486⟩,⟨Z1282,(R (R Z5588 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2295,(R (R (R Z6636 u35 35) u99 99) u104 104),Z2295,Z2295⟩,⟨Z3324,(R Z7302 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z683,(R Z5053 u127 127),Z683,Z683⟩,⟨(R u126 Z1535 126),(R Z5716 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),(R Z6814 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z7502 u85 85),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,(R (R Z7639 u85 85) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z914 u84 84),(R (R Z5238 u32 32) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1879,(R (R Z6076 u35 35) u99 99),Z1879,Z1879⟩,⟨Z2757,Z6956,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),Z4303,(R Z7783 u108 108),(R u7 Z341 7)⟩,⟨(R Z1125 u85 85),(R Z5430 u127 127),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u57 Z2097 57),(R Z6388 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2961 121),(R (R Z7100 u35 35) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4905 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1340 u122 122),(R (R Z5609 u32 32) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2345,Z6704,Z2345,Z2345⟩,⟨Z3378,Z7369,Z3378,Z3378⟩⟩,⟨⟨Z705,(R (R Z5087 u84 84) u127 127),Z705,Z705⟩,⟨Z1591,Z5758,Z1591,Z1591⟩,⟨(R (R Z2582 u54 54) u58 58),Z6838,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3589,(R Z7526 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R Z7558 u104 104),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z5831 u127 127),Z1726,Z1726⟩,⟨(R Z2637 u35 35),(R (R (R Z6865 u35 35) u99 99) u108 108),(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨Z261,(R (R Z3922 u32 32) u96 96),Z7696,Z261⟩,⟨Z973,Z5304,Z973,Z973⟩,⟨Z1925,Z6180,Z1925,Z1925⟩,⟨Z2828,Z6995,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4422 u32 32) u96 96),(R (R (R Z7818 u35 35) u99 99) u104 104),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),Z5496,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R (R Z6476 u85 85) u104 104),Z2171,Z2171⟩,⟨(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128),Z7218,(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨Z623,(R (R Z4966 u32 32) u96 96),Z623,Z623⟩,⟨Z1385,(R (R Z5633 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2425,(R Z6744 u108 108),Z2425,Z2425⟩,⟨Z3451,(R (R Z7437 u35 35) u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,Z7586,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z5172 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z5867 u127 127),Z1757,Z1757⟩,⟨Z2667,Z6904,Z2667,Z2667⟩⟩,⟨⟨Z296,(R Z4124 u84 84),(R Z7726 u104 104),Z296⟩,⟨Z989,(R (R Z5343 u32 32) u96 96),Z989,Z989⟩,⟨Z1977,Z6252,Z1977,Z1977⟩,⟨(R Z2875 u127 127),Z7036,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4452 u32 32) u96 96),Z7842,(R u76 Z467 76)⟩,⟨(R u57 Z1239 57),Z5551,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u108 108),Z6560,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3231,(R (R Z7275 u35 35) u99 99),Z3231,Z3231⟩⟩,⟨⟨Z652,Z5022,Z652,Z652⟩,⟨Z1461,Z5672,Z1461,Z1461⟩,⟨(R u64 Z2462 64),(R (R Z6799 u35 35) u99 99),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3505,(R Z7483 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R (R (R Z7614 u35 35) u99 99) u108 108),(R u65 Z64 65)⟩,⟨Z884,Z5208,Z884,Z884⟩,⟨Z1836,(R Z6016 u108 108),Z1836,Z1836⟩,⟨Z2704,Z6937,Z2704,Z2704⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4201 u32 32) u96 96),(R Z7754 u104 104),(R u71 Z329 71)⟩,⟨Z1082,(R Z5402 u127 127),Z1082,Z1082⟩,⟨Z2051,Z6328,Z2051,Z2051⟩,⟨(R (R Z2930 u104 104) u128 128),(R (R Z7075 u35 35) u99 99),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4590,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5592 u32 32) u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6652 u35 35) u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3333,(R Z7315 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z689,(R Z5061 u84 84),Z689,Z689⟩,⟨(R u126 Z1546 126),(R Z5731 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),(R Z6819 u85 85),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R (R Z7508 u85 85) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z160,Z3830,(R (R Z7663 u85 85) u108 108),Z160⟩,⟨Z926,(R (R Z5242 u32 32) u96 96),Z926,Z926⟩,⟨Z1894,Z6100,Z1894,Z1894⟩,⟨(R Z2770 u85 85),(R Z6967 u108 108),(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4320 u32 32) u96 96),(R Z7791 u108 108),(R u71 Z361 71)⟩,⟨Z1129,(R (R Z5434 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z6404 u85 85),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,(R Z7141 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z586 76),(R Z4915 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1349,(R (R Z5614 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u126 Z2380 126),Z6715,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,(R (R Z7381 u35 35) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R Z5094 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5796,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2589,Z6842,Z2589,Z2589⟩,⟨Z3595,(R Z7534 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R Z7563 u108 108),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),(R (R (R Z5124 u32 32) u84 84) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1741,Z5839,Z1741,Z1741⟩,⟨Z2643,(R (R Z6874 u104 104) u108 108),Z2643,Z2643⟩⟩,⟨⟨Z270,Z4060,(R (R Z7705 u35 35) u99 99),Z270⟩,⟨Z977,Z5313,Z977,Z977⟩,⟨(R (R Z1945 u46 46) u54 54),Z6196,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2837,Z7007,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4432 u32 32) u96 96),(R (R (R (R Z7823 u35 35) u99 99) u104 104) u108 108),(R u65 Z428 65)⟩,⟨Z1205,(R (R Z5510 u32 32) u96 96),Z1205,Z1205⟩,⟨(R (R Z2186 u108 108) u122 122),Z6496,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z7231 u35 35) u85 85) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z629,(R (R Z4980 u32 32) u96 96),Z629,Z629⟩,⟨Z1390,(R (R Z5638 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2432,Z6764,Z2432,Z2432⟩,⟨Z3458,(R Z7449 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R Z7593 u108 108),Z35⟩,⟨(R u65 Z845 65),(R Z5183 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5964,Z1761,Z1761⟩,⟨Z2673,(R Z6912 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4138 u32 32) u84 84) u96 96),(R Z7736 u104 104),(R u7 Z316 7)⟩,⟨Z995,(R (R Z5347 u32 32) u96 96),Z995,Z995⟩,⟨(R u7 Z1992 7),Z6272,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z7054,Z2888,Z2888⟩⟩,⟨⟨Z476,(R (R Z4458 u32 32) u96 96),(R Z7849 u108 108),Z476⟩,⟨(R u121 Z1268 121),Z5562,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z6580,Z2243,Z2243⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7285 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z663,Z5037,Z663,Z663⟩,⟨Z1476,Z5683,Z1476,Z1476⟩,⟨Z2472,(R Z6806 u85 85),Z2472,Z2472⟩,⟨Z3517,Z7488,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R Z7626 u104 104),(R u65 Z68 65)⟩,⟨Z899,Z5219,Z899,Z899⟩,⟨(R Z1842 u35 35),Z6036,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2719,Z6944,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),Z4206,(R (R Z7769 u35 35) u99 99),(R u71 Z333 71)⟩,⟨Z1113,(R Z5411 u127 127),Z1113,Z1113⟩,⟨Z2055,Z6344,Z2055,Z2055⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7082,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4669 u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1322,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1322,Z1322⟩,⟨Z2326,Z6668,Z2326,Z2326⟩,⟨Z3353,(R Z7328 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z5070 u84 84),Z695,Z695⟩,⟨Z1568,(R Z5737 u127 127),Z1568,Z1568⟩,⟨(R u121 Z2544 121),Z6830,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,(R (R Z7515 u35 35) u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3839,(R (R (R Z7672 u35 35) u85 85) u99 99),(R Z166 u12 12)⟩,⟨Z941,(R Z5257 u127 127),Z941,Z941⟩,⟨Z1900,Z6120,Z1900,Z1900⟩,⟨(R u126 Z2806 126),(R (R (R Z6975 u35 35) u85 85) u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4370 u32 32) u96 96),(R (R (R Z7798 u35 35) u99 99) u104 104),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R (R Z6424 u35 35) u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R (R (R Z7153 u35 35) u99 99) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4930,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1365,(R (R Z5619 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u126 Z2388 126),Z6720,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,(R Z7390 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R Z5098 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1680 u35 35),(R Z5801 u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2599,Z6847,Z2599,Z2599⟩,⟨Z3611,Z7540,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7568 u85 85),(R u65 Z23 65)⟩,⟨(R u76 Z785 76),(R Z5130 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1749,(R Z5849 u127 127),Z1749,Z1749⟩,⟨Z2652,Z6887,Z2652,Z2652⟩⟩,⟨⟨Z287,(R (R Z4071 u32 32) u96 96),(R (R (R Z7714 u35 35) u99 99) u108 108),Z287⟩,⟨Z981,Z5324,Z981,Z981⟩,⟨Z1957,(R Z6216 u104 104),Z1957,Z1957⟩,⟨Z2852,(R (R (R Z7017 u35 35) u99 99) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z440,(R (R Z4441 u32 32) u96 96),(R (R (R Z7827 u35 35) u99 99) u108 108),Z440⟩,⟨Z1224,(R (R Z5514 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2193,(R Z6516 u104 104),Z2193,Z2193⟩,⟨(R u126 Z3199 126),(R Z7253 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z638,(R (R Z4984 u32 32) u96 96),Z638,Z638⟩,⟨Z1394,(R (R Z5643 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2448 u127 127),(R Z6775 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3472,Z7458,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,(R Z7601 u108 108),(R u1 Z39 1)⟩,⟨(R Z859 u85 85),(R (R Z5191 u84 84) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1818,Z5980,Z1818,Z1818⟩,⟨Z2685,Z6923,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z320 71),(R Z4146 u84 84),Z7742,(R u71 Z320 71)⟩,⟨Z1038,Z5356,Z1038,Z1038⟩,⟨(R u71 Z2019 71),Z6292,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2901 u54 54),(R (R Z7061 u35 35) u99 99),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u76 Z480 76),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1276 121),(R Z5580 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6596,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3320,Z7294,Z3320,Z3320⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5046 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1497 u85 85),Z5694,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6810,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3524,(R Z7496 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3792,Z7632,Z88⟩,⟨Z910,Z5227,Z910,Z910⟩,⟨(R (R Z1867 u99 99) u104 104),Z6052,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6950,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4262 u32 32) u96 96),(R (R (R Z7778 u35 35) u99 99) u108 108),(R u7 Z337 7)⟩,⟨Z1119,Z5420,Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z6360,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z7090 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4684,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1336 u122 122),(R (R Z5603 u32 32) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2336,(R Z6684 u104 104),Z2336,Z2336⟩,⟨Z3372,(R (R Z7346 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z701,(R (R (R Z5075 u32 32) u84 84) u96 96),Z701,Z701⟩,⟨(R Z1577 u32 32),(R Z5746 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2551 121),(R Z6834 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3575,Z7520,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,Z7688,(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,Z5278,Z961,Z961⟩,⟨Z1911,(R (R Z6144 u35 35) u99 99),Z1911,Z1911⟩,⟨(R u126 Z2813 126),Z6983,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4386,(R (R Z7802 u35 35) u99 99),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),Z5456,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2138,Z6440,Z2138,Z2138⟩,⟨(R u124 (R u121 Z3047 121) 124),(R (R Z7163 u104 104) u108 108),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z599,(R (R Z4939 u32 32) u96 96),Z599,Z599⟩,⟨Z1372,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1372,Z1372⟩,⟨(R u126 Z2394 126),(R Z6727 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,Z7401,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),(R Z5107 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R Z5815 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),Z6853,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3656,Z7545,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R (R Z7551 u35 35) u99 99),(R u1 Z11 1)⟩,⟨(R u71 Z746 71),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1715,Z5824,Z1715,Z1715⟩,⟨Z2620,Z6861,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R Z7693 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,Z5299,Z969,Z969⟩,⟨Z1922,Z6168,Z1922,Z1922⟩,⟨Z2825,Z6992,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z405 1),Z4405,(R Z7813 u108 108),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),Z5488,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6460 u85 85),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u124 Z3106 124),Z7204,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z618,Z4955,Z618,Z618⟩,⟨Z1379,(R (R Z5629 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2407,Z6737,Z2407,Z2407⟩,⟨Z3443,(R (R Z7416 u35 35) u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R (R Z7581 u35 35) u99 99),(R u65 Z28 65)⟩,⟨(R u76 Z802 76),(R Z5142 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1754,(R Z5859 u127 127),Z1754,Z1754⟩,⟨(R Z2664 u99 99),(R Z6897 u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z293,Z4104,(R (R Z7723 u104 104) u108 108),Z293⟩,⟨Z986,(R (R Z5340 u32 32) u96 96),Z986,Z986⟩,⟨(R Z1974 u104 104),Z6240,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2864,(R Z7029 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4448 u32 32) u96 96),(R (R Z7832 u35 35) u99 99),(R Z461 u12 12)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5520 u32 32) u96 96) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2234,(R (R Z6544 u35 35) u99 99),Z2234,Z2234⟩,⟨(R u64 Z3219 64),(R Z7268 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z649,(R (R (R Z4990 u32 32) u96 96) u127 127),Z649,Z649⟩,⟨(R u124 (R u76 Z1430 76) 124),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2454,Z6795,Z2454,Z2454⟩,⟨Z3500,(R (R Z7473 u35 35) u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R Z7607 u104 104),(R u1 Z44 1)⟩,⟨Z878,Z5204,Z878,Z878⟩,⟨Z1833,(R (R Z6004 u35 35) u99 99),Z1833,Z1833⟩,⟨Z2698,Z6932,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z326 71),(R Z4174 u84 84),(R (R Z7751 u35 35) u99 99),(R u71 Z326 71)⟩,⟨Z1076,Z5392,Z1076,Z1076⟩,⟨Z2041,Z6312,Z2041,Z2041⟩,⟨(R Z2926 u128 128),Z7069,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z491,Z4554,Z491,Z491⟩,⟨Z1288,(R (R Z5589 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2310,(R (R (R Z6640 u35 35) u99 99) u108 108),Z2310,Z2310⟩,⟨Z3325,(R Z7303 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z684,(R Z5055 u127 127),Z684,Z684⟩,⟨(R u126 Z1536 126),Z5718,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2512 57),Z6816,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,(R Z7503 u85 85),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3808,(R Z7641 u85 85),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R (R Z5239 u32 32) u96 96),Z915,Z915⟩,⟨Z1885,Z6080,Z1885,Z1885⟩,⟨Z2766,Z6957,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z342 7),(R Z4311 u127 127),(R (R Z7787 u104 104) u108 108),(R u7 Z342 7)⟩,⟨(R Z1126 u85 85),(R (R Z5431 u32 32) u96 96),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u121 Z2112 121),Z6392,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),(R (R Z7121 u35 35) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1341,(R (R Z5610 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2346,Z6708,Z2346,Z2346⟩,⟨Z3382,(R (R Z7377 u35 35) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R Z5088 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u96 96),(R Z5778 u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2584 u58 58),Z6839,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3591,(R Z7527 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3679,(R Z7559 u104 104),(R u1 Z16 1)⟩,⟨Z754,(R (R (R Z5121 u32 32) u84 84) u96 96),Z754,Z754⟩,⟨Z1729,(R Z5834 u127 127),Z1729,Z1729⟩,⟨(R Z2638 u35 35),(R (R Z6866 u35 35) u99 99),(R Z2638 u35 35),(R Z2638 u35 35)⟩⟩,⟨⟨Z267,(R Z4050 u84 84),(R (R Z7698 u35 35) u99 99),Z267⟩,⟨Z974,(R Z5306 u127 127),Z974,Z974⟩,⟨Z1928,Z6184,Z1928,Z1928⟩,⟨Z2830,(R Z6996 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4427 u32 32) u96 96),(R (R (R Z7819 u35 35) u99 99) u108 108),(R u65 Z422 65)⟩,⟨Z1182,(R Z5498 u127 127),Z1182,Z1182⟩,⟨Z2180,(R Z6484 u85 85),Z2180,Z2180⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),(R (R Z7220 u35 35) u99 99),(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨Z624,Z4968,Z624,Z624⟩,⟨Z1387,(R (R Z5634 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2428,Z6755,Z2428,Z2428⟩,⟨Z3454,(R Z7439 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z7587,(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z5173 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5870 u127 127),Z1758,Z1758⟩,⟨Z2669,(R Z6905 u85 85),Z2669,Z2669⟩⟩,⟨⟨Z297,(R Z4126 u84 84),(R Z7728 u108 108),Z297⟩,⟨Z990,(R (R Z5344 u32 32) u96 96),Z990,Z990⟩,⟨(R u7 Z1981 7),Z6256,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2876 u127 127),Z7044,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4455 u32 32) u96 96),(R (R Z7843 u104 104) u108 108),(R u76 Z469 76)⟩,⟨(R u57 Z1242 57),Z5552,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6568,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R Z3237 u61 61),(R (R Z7276 u35 35) u99 99),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z653,(R Z5028 u127 127),Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),Z5673,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,(R Z6802 u108 108),Z2463,Z2463⟩,⟨Z3509,(R Z7484 u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R (R Z7616 u35 35) u99 99),(R u65 Z65 65)⟩,⟨Z887,(R (R Z5209 u32 32) u96 96),Z887,Z887⟩,⟨Z1837,Z6020,Z1837,Z1837⟩,⟨(R u124 Z2706 124),(R (R Z6939 u35 35) u99 99),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4202 u32 32) u96 96),(R (R Z7759 u104 104) u108 108),(R u71 Z330 71)⟩,⟨Z1088,Z5405,Z1088,Z1088⟩,⟨Z2052,(R Z6332 u104 104),Z2052,Z2052⟩,⟨(R u57 Z2945 57),(R Z7077 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4619 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5593 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2321 u61 61),(R Z6656 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3339,Z7318,Z3339,Z3339⟩⟩,⟨⟨Z690,(R Z5066 u84 84),Z690,Z690⟩,⟨(R Z1547 u96 96),Z5732,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u121 Z2538 121),(R (R (R Z6822 u35 35) u85 85) u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R Z7510 u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3833,(R Z7666 u85 85),(R Z162 u12 12)⟩,⟨Z932,(R (R Z5243 u32 32) u96 96),Z932,Z932⟩,⟨Z1895,Z6108,Z1895,Z1895⟩,⟨(R Z2771 u85 85),Z6970,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u71 Z362 71),Z4348,(R Z7793 u108 108),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z5435 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z6408,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),Z7143,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4921,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1358,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2382 126),Z6716,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,(R (R Z7382 u35 35) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R Z5095 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5797,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2590,(R Z6843 u104 104),Z2590,Z2590⟩,⟨Z3596,(R Z7535 u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7564,(R u65 Z20 65)⟩,⟨(R Z782 u32 32),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1743,Z5840,Z1743,Z1743⟩,⟨Z2644,(R Z6876 u104 104),Z2644,Z2644⟩⟩,⟨⟨Z271,Z4064,(R Z7707 u104 104),Z271⟩,⟨Z978,(R (R Z5314 u32 32) u96 96),Z978,Z978⟩,⟨(R (R Z1948 u46 46) u54 54),Z6200,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2839,(R (R Z7009 u35 35) u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4435 u32 32) u96 96),(R (R (R Z7824 u35 35) u99 99) u104 104),(R u65 Z430 65)⟩,⟨(R Z1206 u32 32),(R (R Z5511 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2187 u122 122),Z6500,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7241 u35 35) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z631,(R (R Z4981 u32 32) u96 96),Z631,Z631⟩,⟨Z1391,(R (R Z5639 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2434,Z6765,Z2434,Z2434⟩,⟨Z3469,(R (R Z7454 u35 35) u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,Z7595,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5184 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,Z5968,Z1762,Z1762⟩,⟨Z2676,Z6918,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4139 u32 32) u84 84) u96 96),(R Z7737 u108 108),(R u7 Z317 7)⟩,⟨Z1025,(R (R Z5348 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u7 Z1993 7),(R Z6276 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2896 64),Z7055,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4459 u32 32) u96 96),(R Z7851 u108 108),(R u76 Z477 76)⟩,⟨(R u121 Z1270 121),Z5563,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,(R Z6584 u104 104),Z2244,Z2244⟩,⟨Z3317,(R Z7289 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5038,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1479,(R Z5686 u127 127),Z1479,Z1479⟩,⟨(R u64 Z2474 64),Z6807,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3519,Z7490,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R Z7627 u108 108),(R u65 Z69 65)⟩,⟨Z907,(R Z5221 u127 127),Z907,Z907⟩,⟨Z1860,Z6040,Z1860,Z1860⟩,⟨Z2731,Z6946,Z2731,Z2731⟩⟩,⟨⟨Z334,Z4212,(R Z7771 u104 104),Z334⟩,⟨Z1114,(R Z5416 u127 127),Z1114,Z1114⟩,⟨Z2056,Z6348,Z2056,Z2056⟩,⟨(R u121 Z2954 121),Z7084,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4671 u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1325,(R (R Z5598 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2330,Z6672,Z2330,Z2330⟩,⟨Z3355,Z7329,Z3355,Z3355⟩⟩,⟨⟨Z696,(R (R Z5072 u84 84) u127 127),Z696,Z696⟩,⟨Z1569,Z5739,Z1569,Z1569⟩,⟨(R u121 Z2547 121),Z6831,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z7517 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3840,(R (R (R Z7678 u85 85) u104 104) u108 108),(R u76 Z185 76)⟩,⟨Z942,Z5261,Z942,Z942⟩,⟨Z1902,(R Z6124 u85 85),Z1902,Z1902⟩,⟨(R u126 Z2807 126),(R (R Z6978 u85 85) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4371 u32 32) u96 96),(R (R (R Z7799 u35 35) u99 99) u108 108),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R (R Z5439 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6428,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R (R (R Z7154 u35 35) u99 99) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4931,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1367,(R (R Z5620 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u126 Z2390 126),Z6722,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,(R Z7392 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R Z5099 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5806 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6848,Z2602,Z2602⟩,⟨Z3613,(R Z7541 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R Z7572 u85 85),(R u65 Z24 65)⟩,⟨Z788,(R Z5131 u84 84),Z788,Z788⟩,⟨Z1750,Z5853,Z1750,Z1750⟩,⟨Z2657,Z6888,Z2657,Z2657⟩⟩,⟨⟨Z288,(R (R Z4072 u32 32) u96 96),(R (R Z7715 u35 35) u99 99),Z288⟩,⟨Z982,(R Z5326 u127 127),Z982,Z982⟩,⟨Z1959,(R Z6220 u108 108),Z1959,Z1959⟩,⟨Z2854,(R (R (R Z7018 u35 35) u99 99) u108 108),Z2854,Z2854⟩⟩,⟨⟨Z450,(R (R Z4442 u32 32) u96 96),(R (R (R Z7828 u35 35) u99 99) u108 108),Z450⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5515 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2196,(R Z6520 u108 108),Z2196,Z2196⟩,⟨(R u126 Z3207 126),(R (R Z7258 u35 35) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z641,(R (R Z4985 u32 32) u96 96),Z641,Z641⟩,⟨Z1396,(R (R Z5644 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2450 u127 127),(R (R Z6786 u35 35) u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3475,(R (R Z7461 u35 35) u99 99),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,Z7602,(R u1 Z40 1)⟩,⟨Z864,Z5193,Z864,Z864⟩,⟨Z1829,(R Z5984 u85 85),Z1829,Z1829⟩,⟨Z2693,(R (R Z6925 u35 35) u99 99),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z321 71),(R Z4150 u84 84),(R Z7743 u104 104),(R u71 Z321 71)⟩,⟨Z1044,(R Z5362 u127 127),Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z6296,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2908,(R Z7063 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1277 121),Z5581,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6600,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3321,(R Z7295 u85 85),Z3321,Z3321⟩⟩,⟨⟨Z679,Z5047,Z679,Z679⟩,⟨(R Z1498 u85 85),(R Z5697 u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R Z6811 u35 35) u99 99),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3527,(R Z7497 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R Z7633 u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z911 u84 84),(R (R Z5235 u32 32) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z6056 u85 85),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6952 u35 35) u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4263 u32 32) u96 96),(R (R Z7779 u35 35) u99 99),(R u7 Z338 7)⟩,⟨Z1121,Z5423,Z1121,Z1121⟩,⟨(R u57 Z2091 57),Z6368,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2958 121),Z7092,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4711,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1337 u122 122),(R (R Z5604 u32 32) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2339,(R Z6688 u104 104),Z2339,Z2339⟩,⟨Z3373,Z7353,Z3373,Z3373⟩⟩,⟨⟨Z702,(R Z5076 u84 84),Z702,Z702⟩,⟨(R Z1578 u32 32),Z5747,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2556,(R Z6835 u108 108),Z2556,Z2556⟩,⟨Z3577,Z7522,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,Z7689,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z964 u84 84),Z5288,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1914,Z6148,Z1914,Z1914⟩,⟨(R u126 Z2815 126),(R (R Z6985 u35 35) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4390,(R (R Z7808 u104 104) u108 108),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z5457,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,Z6444,Z2140,Z2140⟩,⟨(R u124 (R u121 Z3048 121) 124),(R Z7169 u108 108),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z603,Z4946,Z603,Z603⟩,⟨Z1374,(R (R Z5625 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2396,Z6732,Z2396,Z2396⟩,⟨Z3427,(R (R Z7404 u35 35) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),(R Z5110 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),Z5817,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u122 122),Z6854,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3658,(R (R (R Z7547 u35 35) u99 99) u104 104),Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35100 ok35100)
