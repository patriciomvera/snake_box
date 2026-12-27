import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s34970 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408241) (lf 8191102043237306908684) (lf 155653)) (node (lf 18143888236557) (lf 105563317338136) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 954863184614424630) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195727) (lf 1103478675795738646) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1138699) (lf 85771236016156) (lf 7969885233938512265236) (lf 1138699)) (node (lf 123705863954585) (lf 774704904525938716) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161584323) (lf 2080888) (lf 14161584323) (lf 14161584323)) (node (lf 62129856897103) (lf 12349390886) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805715085) (lf 1785995) (lf 7305631313796454940698) (lf 10805715085)) (node (lf 1368201) (lf 1008892086491807772) (lf 1368201) (lf 1368201)) (node (lf 8043708269824413548682) (lf 139652204724308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3293443) (lf 118760812511306) (lf 3293443) (lf 3293443))) (node (node (lf 47830836387863) (lf 17047437447) (lf 936849888703545382) (lf 47830836387863)) (node (lf 62126769446959) (lf 12080300084) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 87970057289736) (lf 14698586323) (lf 14698586323)) (node (lf 3359031) (lf 7305658325498614562824) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3383707) (lf 8191264172823892541452) (lf 1597575)) (node (lf 103914386137229) (lf 864774698184474648) (lf 103914386137229) (lf 103914386137229)) (node (lf 1432179870104207390) (lf 17047224384) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 53332689952801) (lf 130851950936086) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 86321394720901) (lf 94567060602924) (lf 7453205264187376533526) (lf 86321394720901)) (node (lf 8265006124671624741008) (lf 810733702350274588) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13758931139) (lf 128657491755072) (lf 13758931139) (lf 13758931139)) (node (lf 2007251) (lf 118758665027626) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 1138808) (lf 6125057710773940551712) (lf 14161191059)) (node (lf 783720904639398026) (lf 1144013272941756460) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 17047568470) (lf 130305886871693) (lf 130305886871693)) (node (lf 3326221) (lf 7969624018563054534664) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 17046757478) (lf 1071957877793341482) (lf 1253401)) (node (lf 12148170899) (lf 864790092555223092) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109380) (lf 1103503963624030216) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162439) (lf 1071957875511640072) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 810731504870522904) (lf 8781343814799604269076) (lf 2483200005)) (node (lf 6375858207) (lf 954846691940007960) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 14227996756) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 91270202834976) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 385035) (lf 98965107114036) (lf 8191102048734865047574) (lf 385035)) (node (lf 55528357404707) (lf 17046929436) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630405) (lf 112157702930508) (lf 1630405) (lf 1630405)) (node (lf 25233924184) (lf 13154844740) (lf 25233924184) (lf 25233924184))) (node (node (lf 46732801155093) (lf 112159246712908) (lf 8191147090228696973344) (lf 46732801155093)) (node (lf 103915460059277) (lf 864785694508711980) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 123153356292192) (lf 7449731147) (lf 7449731147)) (node (lf 3522841) (lf 6493929528659879837704) (lf 3522841) (lf 3522841))) (node (node (lf 119307280507029) (lf 1053928084912439320) (lf 909834889216999492) (lf 119307280507029)) (node (lf 9002857885867424759972) (lf 1144030865664933940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603545) (lf 1103489670241091596) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293521) (lf 7453151215494289850380) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 810733703893778460) (lf 7969741118750436147220) (lf 581639)) (node (lf 35736342732825) (lf 1008889887468552216) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288670369) (lf 15033204832) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407546245291) (lf 1103473179177041956) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433759) (lf 139650191646774) (lf 7305766419586253045782) (lf 1433759)) (node (lf 56628540203047) (lf 954848889755303964) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777801) (lf 116556286312532) (lf 1777801) (lf 1777801)) (node (lf 140203773386943) (lf 1103500668712976446) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99516071190661) (lf 139652204912724) (lf 8191246169420499304480) (lf 99516071190661)) (node (lf 3154468903) (lf 139652607868972) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 16443031590) (lf 62128917192783) (lf 62128917192783)) (node (lf 3309863) (lf 828750301493461000) (lf 3309863) (lf 3309863))) (node (node (lf 7969822190145161560200) (lf 7084360455804573614104) (lf 8191327255104513048646) (lf 7969822190145161560200)) (node (lf 105015642742935) (lf 98964100481076) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 12349243412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 8781325796003048243212) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3506545) (lf 7674638245168773726220) (lf 286731)) (node (lf 1279039888305635340) (lf 14630977560) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864792845495992472) (lf 100063075139638) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140202833862815) (lf 1103486372377247766) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 614411) (lf 810742499986800684) (lf 828747003898052630) (lf 614411)) (node (lf 123705863938201) (lf 1144008873821437980) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235342531) (lf 918839885153534016) (lf 15235342531) (lf 15235342531)) (node (lf 140203773485231) (lf 1103492970520854566) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879587985) (lf 1106020) (lf 8781370839695903424538) (lf 11879587985)) (node (lf 1515685) (lf 85769960849436) (lf 1515685) (lf 1515685)) (node (lf 1679437) (lf 14630715478) (lf 1679437) (lf 1679437)) (node (lf 3482023) (lf 1103503968992739416) (lf 3482023) (lf 3482023))) (node (node (lf 84022336846697872777953286) (lf 139653010251872) (lf 7674737338654227218470) (lf 84022336846697872777953286)) (node (lf 11216124826914795126800) (lf 15704948788) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 96766150443016) (lf 14698569875) (lf 14698569875)) (node (lf 3277119) (lf 8191102041038283653128) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 1105931) (lf 5903633724897170210836) (lf 1335443)) (node (lf 846763051944411276) (lf 1144019868669444120) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691372703) (lf 123158993305676) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457250336) (lf 1103478676064174106) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 95118293049477) (lf 12080701492) (lf 8781370837496880168982) (lf 95118293049477)) (node (lf 2885984291) (lf 981884784794320924) (lf 2885984291) (lf 2885984291)) (node (lf 13758931077) (lf 1008911877701107776) (lf 13758931077) (lf 13758931077)) (node (lf 2023603) (lf 1103486374122078256) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 2080907) (lf 828753601639006240) (lf 12013756563)) (node (lf 1053937981793255562) (lf 112161729380396) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1062963875027697860) (lf 139653010899040) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3260687) (lf 6051198663690790535176) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 9060679792) (lf 909828291610361904) (lf 18143619768329)) (node (lf 20669964324) (lf 8265060178308352278580) (lf 20669964324) (lf 20669964324)) (node (lf 1098997070629994644) (lf 1103464381473275916) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293511) (lf 7453367386077380771848) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 10201686040) (lf 7305631310497920057364) (lf 10000343173)) (node (lf 14966595743) (lf 83569595301912) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 15033172054) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442819) (lf 12349341728) (lf 15772442819) (lf 15772442819))) (node (node (lf 81605370723245044590002182) (lf 12214255623) (lf 8781415873493153955862) (lf 81605370723245044590002182)) (node (lf 10773132750418740527108) (lf 1053947876390469660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1777863) (lf 128657491853388) (lf 1777863) (lf 1777863)) (node (lf 2007277) (lf 13557497930) (lf 2007277) (lf 2007277))) (node (node (lf 83417800140907063963435012) (lf 116557292945492) (lf 909828290536620064) (lf 83417800140907063963435012)) (node (lf 103915460010125) (lf 8265096202707324796972) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 17047568484) (lf 14027448523) (lf 14027448523)) (node (lf 3391773) (lf 7674521149379438624776) (lf 3391773) (lf 3391773))) (node (node (lf 119309428007063) (lf 6641602569237720039448) (lf 936857586492899398) (lf 119309428007063)) (node (lf 9002857885867424645268) (lf 98963563397172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769429) (lf 1103500665357533196) (lf 66526963769429) (lf 66526963769429)) (node (lf 3473749) (lf 5903633720499123699724) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1630343) (lf 10469212171) (lf 828759098391920660) (lf 1630343)) (node (lf 53328528744465) (lf 139648178094104) (lf 53328528744465) (lf 53328528744465)) (node (lf 7121298999747529801888) (lf 17047486560) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407411962027) (lf 1103486373316771876) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187857) (lf 13691314252) (lf 7453367393773962166294) (lf 1187857)) (node (lf 10847144912193109417990) (lf 1144030864054321180) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1486229663507824650) (lf 1008922871475208276) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 1153061708313116862) (lf 1103490773510832196) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 117108525670533) (lf 9060515926) (lf 828753601907441700) (lf 117108525670533)) (node (lf 7449600047) (lf 94566053871660) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502292496) (lf 16443228222) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3260715) (lf 7969714090555602108424) (lf 3260715) (lf 3260715))) (node (node (lf 1270031589404983306) (lf 981883685014241304) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 7010591510958326464662) (lf 116560447045686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244874) (lf 1103492969312894996) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490145) (lf 7010456379322219577356) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 891813890684928012) (lf 77978150488493595035746308)) (node (lf 88521223397517) (lf 10201464856) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058221) (lf 116561118134336) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708908190) (lf 108861718052886) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1663115) (lf 11543085067) (lf 8191048005539336503318) (lf 1663115)) (node (lf 106113677861009) (lf 7527082315773431414812) (lf 106113677861009) (lf 106113677861009)) (node (lf 1613893) (lf 1053958873922830400) (lf 1613893) (lf 1613893)) (node (lf 1144045712696787118) (lf 1103503965637296166) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1204243) (lf 1916935) (lf 828755800259641370) (lf 1204243)) (node (lf 1515657) (lf 85769960947740) (lf 1515657) (lf 1515657)) (node (lf 44535388872717) (lf 123152819290198) (lf 44535388872717) (lf 44535388872717)) (node (lf 3211529) (lf 6051162634893771505672) (lf 3211529) (lf 3211529))) (node (node (lf 100615582834835) (lf 15704293387) (lf 8191327237512327004198) (lf 100615582834835)) (node (lf 12953460911) (lf 7527136372163099492404) (lf 12953460911) (lf 12953460911)) (node (lf 186922882998340) (lf 1103489669972656136) (lf 186922882998340) (lf 186922882998340)) (node (lf 3440961) (lf 7969786148149640167432) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 9060401163) (lf 828744804740546580) (lf 1089541)) (node (lf 2214846487) (lf 918817894920978456) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833775) (lf 13691191372) (lf 140200551833775) (lf 140200551833775)) (node (lf 141302345490649) (lf 1103489671180615706) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 6346382602072256233604) (lf 918833289090400308) (lf 828752501456273430) (lf 6346382602072256233604)) (node (lf 15235063971) (lf 116558702215196) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 139650862448704) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108019663920054450) (lf 1103496269726875696) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 15944596496403) (lf 128655745875979) (lf 7674593220167616217120) (lf 15944596496403)) (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027648652) (lf 17047568602) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3227925) (lf 7231790284410349322248) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 6641530511643681980440) (lf 1071957878195994672) (lf 48929945329673)) (node (lf 103916265447603) (lf 954862082821095476) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232641372183) (lf 1103472078054785036) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244363) (lf 7674755336560062316552) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074183301) (lf 119856969080856) (lf 6125057704176870785044) (lf 11074183301)) (node (lf 12819095703) (lf 139648177979416) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 983126) (lf 106115691389105) (lf 106115691389105)) (node (lf 23891583012) (lf 108862389141536) (lf 23891583012) (lf 23891583012))) (node (node (lf 1433745) (lf 918834388602028086) (lf 855785094336987158) (lf 1433745)) (node (lf 99517413499043) (lf 8265060165114212745244) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712325) (lf 128656551641164) (lf 1712325) (lf 1712325)) (node (lf 141304358953199) (lf 14497022040) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99516071190675) (lf 1008922873824018516) (lf 1071957877122252832) (lf 99516071190675)) (node (lf 8707655931444491223180) (lf 1008900880974135340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 17047568504) (lf 14966972619) (lf 14966972619)) (node (lf 3244321) (lf 5903651732698609958920) (lf 3244321) (lf 3244321))) (node (node (lf 119307280490633) (lf 7822194189957278826520) (lf 972888582535184458) (lf 119307280490633)) (node (lf 170428463505430) (lf 119858847940660) (lf 170428463505430) (lf 170428463505430)) (node (lf 12691792317210438565912) (lf 1103464382010146836) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3408215) (lf 6493929530858903093260) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188959098322862084) (lf 954848892238331932) (lf 909828289731313684) (lf 1188959098322862084)) (node (lf 87046200935750735069642768) (lf 139648178192408) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9445602264933327044768) (lf 2080868) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1071986469458493610) (lf 1103496268921569316) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957261) (lf 14228185172) (lf 7969885235038023893014) (lf 5435957261)) (node (lf 819750800901554310) (lf 85769423863836) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 1144037464882282580) (lf 129206509478091) (lf 129206509478091)) (node (lf 17248821441) (lf 1103512763743715396) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822122132367603810436) (lf 9060679766) (lf 855785095276511268) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 100067638165556) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 16443490398) (lf 14027448525) (lf 14027448525)) (node (lf 3244337) (lf 6493992579054663139336) (lf 3244337) (lf 3244337))) (node (node (lf 120407194820755) (lf 1053941279052169240) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651826838) (lf 12214730806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999919527894007962) (lf 1103503964429336596) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424613) (lf 7305631306099873546252) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1071957875780075532) (lf 1335429)) (node (lf 103914386186381) (lf 864774697110732824) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 12885721152) (lf 1564735) (lf 1564735)) (node (lf 1144036915530023070) (lf 1103500666028621846) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 80999653353768227677749252) (lf 119858311258156) (lf 828750302432985110) (lf 80999653353768227677749252)) (node (lf 7084274890716363292816) (lf 8264952078723155656732) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 55530505150469) (lf 105559962075200) (lf 55530505150469) (lf 55530505150469)) (node (lf 202317723713584) (lf 12349423658) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1234000593027235859) (lf 1106032) (lf 936849887898239002) (lf 1234000593027235859)) (node (lf 1342097980609806346) (lf 981883686356418604) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912724082885) (lf 8053882966) (lf 114912724082885) (lf 114912724082885)) (node (lf 3326217) (lf 7231754255613330292744) (lf 3326217) (lf 3326217))) (node (node (lf 711652314142883974) (lf 9329115236) (lf 909828291207708714) (lf 711652314142883974)) (node (lf 12953460881) (lf 8265006135112823734324) (lf 12953460881) (lf 12953460881)) (node (lf 1531272257522401300) (lf 111059801817096) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3547567) (lf 909828288926007304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 17046757387) (lf 6125012668180596998164) (lf 4630585349)) (node (lf 4228112411) (lf 954846690597830680) (lf 4228112411) (lf 4228112411)) (node (lf 1144019871287656606) (lf 123159530176596) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123709622460577) (lf 1103503964831989786) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7527046286980775231620) (lf 98965375336500) (lf 828753600967917590) (lf 7527046286980775231620)) (node (lf 12013887651) (lf 10469802012) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8265096220299510841420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17047675062) (lf 1103512762401538096) (lf 17047675062) (lf 17047675062))) (node (node (lf 46732801122323) (lf 112159246434380) (lf 7305676353091263610912) (lf 46732801122323)) (node (lf 97318390292645) (lf 11543707692) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 128657893654624) (lf 6376005711) (lf 6376005711)) (node (lf 3277079) (lf 8191020976244990836744) (lf 3277079) (lf 3277079))) (node (node (lf 10330573015638421454856) (lf 981870490874511384) (lf 8781623053369664536624) (lf 10330573015638421454856)) (node (lf 99517816152213) (lf 954862083894837300) (lf 99517816152213) (lf 99517816152213)) (node (lf 12617996333166656798742) (lf 1103478675124649996) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3178833) (lf 6124985642184786214924) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 83571944325144) (lf 7305649324896429572116) (lf 1105927)) (node (lf 1318945) (lf 139652607705112) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 1917146) (lf 141300197744801) (lf 141300197744801)) (node (lf 196819964190790) (lf 1103500666699710496) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 1695883) (lf 100064618643510) (lf 936849887629803542) (lf 1695883)) (node (lf 99517413499013) (lf 954848888681562140) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613961) (lf 1008922871206690900) (lf 1613961) (lf 1613961)) (node (lf 141304358887615) (lf 1103489673596534846) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 117110136283283) (lf 128657088217099) (lf 8781505950983259668512) (lf 117110136283283)) (node (lf 3288719403) (lf 1008926174841929772) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 16442900502) (lf 16040845519) (lf 16040845519)) (node (lf 3227941) (lf 7010456377123196321800) (lf 3227941) (lf 3227941))) (node (node (lf 7969714099905612644488) (lf 774702706307989528) (lf 999917876880851032) (lf 7969714099905612644488)) (node (lf 101717107859607) (lf 1008905280631341108) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493337) (lf 1103473178103300116) (lf 123709622493337) (lf 123709622493337)) (node (lf 3342681) (lf 7305586270103599759372) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122437) (lf 1008892084880637963) (lf 1071957876316946452) (lf 1122437)) (node (lf 88521357631641) (lf 7084324429206577840156) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033730115) (lf 1917048) (lf 5033730115) (lf 5033730115)) (node (lf 15906726061) (lf 1103475378334548006) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288604689) (lf 1138774) (lf 8191327228716233981974) (lf 3288604689)) (node (lf 12416589991) (lf 139652607737884) (lf 12416589991) (lf 12416589991)) (node (lf 120410416439491) (lf 139652204626004) (lf 120410416439491) (lf 120410416439491)) (node (lf 3195139) (lf 1103503967784779846) (lf 3195139) (lf 3195139))) (node (node (lf 7822230220957885309060) (lf 14630838374) (lf 7969759143044550311974) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 819754095744565300) (lf 16040452263) (lf 16040452263)) (node (lf 14027432081) (lf 1103464381204840456) (lf 14027432081) (lf 14027432081)) (node (lf 3424565) (lf 7969732104954111623176) (lf 3424565) (lf 3424565))) (node (node (lf 981870491076804746) (lf 100065759117336) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 101717107974297) (lf 981890284097372214) (lf 101717107974297) (lf 101717107974297)) (node (lf 12913153249393488019486) (lf 1103472078725873686) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3359079) (lf 8781370831999322030092) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 828755799320117260) (lf 286725)) (node (lf 15944730714125) (lf 112160387203096) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288703129) (lf 100062403936310) (lf 106115288703129) (lf 106115288703129)) (node (lf 140202833862875) (lf 96767089967126) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 106507) (lf 85770967646236) (lf 7674755343157132083220) (lf 106507)) (node (lf 123708011454623) (lf 1053936881274028060) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 981896881838325824) (lf 15235326147) (lf 15235326147)) (node (lf 62129856897071) (lf 1103486373450989606) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 15033491552) (lf 7453205266386399789082) (lf 11879456909)) (node (lf 12416589989) (lf 1144037461124186140) (lf 12416589989) (lf 12416589989)) (node (lf 8634004080183119200394) (lf 139652204789844) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3318163) (lf 1103503968053215306) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 17047437451) (lf 972878685722574886) (lf 47832447000599)) (node (lf 62126769446957) (lf 14631206964) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 1103472077786349576) (lf 14295916739) (lf 14295916739)) (node (lf 3522871) (lf 7453232278088559411208) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 83571943604235) (lf 7969930265536739541004) (lf 1204363)) (node (lf 720662262378037388) (lf 1053947876122034200) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1432179870104141854) (lf 116561923440716) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 53332287299617) (lf 1103469879971020826) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 95118293082253) (lf 94567060668460) (lf 7674566193072293806102) (lf 95118293082253)) (node (lf 8265006124671490523280) (lf 810733702887145500) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14295802051) (lf 119859653247040) (lf 14295802051) (lf 14295802051)) (node (lf 2007219) (lf 1103503965905731626) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 2080775) (lf 828752502127362080) (lf 10403111059)) (node (lf 8633859947400709554314) (lf 100067101294636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 8053981270) (lf 114912724033677) (lf 114912724033677)) (node (lf 3162383) (lf 8190984947447971807240) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 15704580216) (lf 7969903260431649685546) (lf 18143619768341)) (node (lf 12282388643) (lf 1144019870548492340) (lf 12282388643) (lf 12282388643)) (node (lf 1098997070630109332) (lf 122054918258696) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211591) (lf 7305766411889671651336) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 810731505138958360) (lf 6125039689778361270292) (lf 4630683653)) (node (lf 10805829787) (lf 1144030863785885720) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 14228062292) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564909216) (lf 1103475377931894816) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 385055) (lf 98965107179572) (lf 6494019608349008805910) (lf 385055)) (node (lf 55528894275619) (lf 864776896133988380) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564335815) (lf 112158239801420) (lf 14564335815) (lf 14564335815)) (node (lf 2105589) (lf 134703463465030) (lf 2105589) (lf 2105589))) (node (node (lf 29139004465157) (lf 112159515148364) (lf 855785095008075808) (lf 29139004465157)) (node (lf 130303739125901) (lf 918828890037256236) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 15704309860) (lf 6375989319) (lf 6375989319)) (node (lf 3162395) (lf 828744803935240200) (lf 3162395) (lf 3162395))) (node (node (lf 88520954929289) (lf 702645112269930520) (lf 936856486981271620) (lf 88520954929289)) (node (lf 9002857885867424759956) (lf 1008905279020646452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769431) (lf 1103490769752735756) (lf 66526963769431) (lf 66526963769431)) (node (lf 3342673) (lf 7674512144379207122956) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 810733704162213916) (lf 8191102047635353419796) (lf 1122439)) (node (lf 53328528777241) (lf 1144037460855750680) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695665) (lf 15705309280) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307900334283) (lf 1103475378200330276) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1695903) (lf 12886007872) (lf 7453340372176197894166) (lf 1695903)) (node (lf 10846928735012479320070) (lf 1053958871506911260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972891882010476680) (lf 139652204511316) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1153061708850118878) (lf 1103503967247908926) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 117108257235077) (lf 14630838358) (lf 7674755349754201849888) (lf 117108257235077)) (node (lf 4228243499) (lf 1008900882584829996) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 16443064362) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162411) (lf 7010483398720960593928) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 7527082313574408159256) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 139650057306164) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 1103486372243030036) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408225) (lf 5903651734897633214476) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 7969786150348663422988) (lf 548875)) (node (lf 1279038238836817932) (lf 123155503644696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559221) (lf 100063075156022) (lf 12953559221) (lf 12953559221)) (node (lf 140202699612367) (lf 104463671476246) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1155211) (lf 819749699241558060) (lf 7010456384819777716246) (lf 1155211)) (node (lf 106113677893777) (lf 6715425576528734748700) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 954868679890862144) (lf 14161633475) (lf 14161633475)) (node (lf 139654017663182) (lf 1103496269055787046) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 14027071633) (lf 819211) (lf 828752501724708890) (lf 14027071633)) (node (lf 1351817) (lf 139648446529564) (lf 1351817) (lf 1351817)) (node (lf 44535388921925) (lf 17047437398) (lf 44535388921925) (lf 44535388921925)) (node (lf 3514795) (lf 1103512765085892696) (lf 3514795) (lf 3514795))) (node (node (lf 84023517438318590189256710) (lf 9060532324) (lf 7969885243834116915238) (lf 84023517438318590189256710)) (node (lf 11216124835161333678096) (lf 12080513076) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 981901281160872082) (lf 134702523547656) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3309887) (lf 8781397851398063046664) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 105562176487435) (lf 6051207677487115059220) (lf 1597587)) (node (lf 846764701413179532) (lf 981896879153971224) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 140200686117047) (lf 13691027532) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738332016672) (lf 134702523695130) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 112710479093893) (lf 12080021515) (lf 6125057705276382412822) (lf 112710479093893)) (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 1144037463540105280) (lf 14295801989) (lf 14295801989)) (node (lf 1859795) (lf 1103489672657010736) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 954868683179196480) (lf 7010510433512864399392) (lf 14161240211)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 15705260132) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3522835) (lf 6124985639985762959368) (lf 3522835) (lf 3522835))) (node (node (lf 48930482233367) (lf 17046757496) (lf 936849889374634032) (lf 48930482233367)) (node (lf 20669964308) (lf 918833286741590068) (lf 20669964308) (lf 20669964308)) (node (lf 52232775721031) (lf 1103466580496564236) (lf 52232775721031) (lf 52232775721031)) (node (lf 3342663) (lf 7674728314962298044424) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 954846692946640920) (lf 7969714097152671875092) (lf 10000375941)) (node (lf 10671579287) (lf 128653061701656) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 819286) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442787) (lf 1103486373048336416) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187979) (lf 12214919222) (lf 828759098526138390) (lf 1187979)) (node (lf 10773348927598900822020) (lf 864776898415689756) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564253833) (lf 1008918474770874444) (lf 14564253833) (lf 14564253833)) (node (lf 2007229) (lf 134704134553680) (lf 2007229) (lf 2007229))) (node (node (lf 83418980732527781374738436) (lf 116554004594699) (lf 936849888300892192) (lf 83418980732527781374738436)) (node (lf 130303739076749) (lf 1053958872580653100) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 8053981284) (lf 14966989007) (lf 14966989007)) (node (lf 3440925) (lf 7969669054559328321544) (lf 3440925) (lf 3440925))) (node (node (lf 88520954912905) (lf 94568200896536) (lf 972886383511928902) (lf 88520954912905)) (node (lf 1499191) (lf 98964100268084) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 118756651761676) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490133) (lf 6051207673089068548108) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 10470121500) (lf 855785094202769428) (lf 1122313)) (node (lf 53330676293657) (lf 128653061980184) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545776) (lf 1917028) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407411765419) (lf 1103489671851704356) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1140957193) (lf 13690830859) (lf 7674728322658879438870) (lf 1140957193)) (node (lf 11745419427) (lf 1008892084881113116) (lf 11745419427) (lf 11745419427)) (node (lf 1486230763019452426) (lf 1053965472334872660) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1148553160883421374) (lf 1103492972534120516) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117110136348821) (lf 9060532310) (lf 828755800930730020) (lf 117110136348821)) (node (lf 11879702699) (lf 139653681610796) (lf 11879702699) (lf 11879702699)) (node (lf 12396716465226540220432) (lf 16443293766) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3391789) (lf 8191075019440519381000) (lf 3391789) (lf 3391789))) (node (node (lf 87421711769747) (lf 8264952076524132401176) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925158) (lf 123157516910646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244826) (lf 1103496267847827476) (lf 122060489244826) (lf 122060489244826)) (node (lf 3514795) (lf 6125039685380314759180) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 909828289194442764) (lf 1106053)) (node (lf 103914654638235) (lf 10201530392) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685058205) (lf 12885606464) (lf 12685058205) (lf 12685058205)) (node (lf 1144037465621479582) (lf 1103492969447112726) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 1155085) (lf 918828891043889196) (lf 6051252714582900473878) (lf 1155085)) (node (lf 123705863905425) (lf 7822230220953321111580) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505150531) (lf 954868682172563520) (lf 55530505150531) (lf 55530505150531)) (node (lf 139654017433774) (lf 1103512761730449446) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1543675923) (lf 1917063) (lf 828759098794573850) (lf 1543675923)) (node (lf 828759099600830600) (lf 139648446693404) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495239061920104516) (lf 123153356161110) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3227913) (lf 6272523563778688778248) (lf 3227913) (lf 3227913))) (node (node (lf 100615985504407) (lf 9060614244) (lf 828759099868315690) (lf 100615985504407)) (node (lf 12953460909) (lf 7822284277342989189172) (lf 12953460909) (lf 12953460909)) (node (lf 186922882998292) (lf 1103490769484300296) (lf 186922882998292) (lf 186922882998292)) (node (lf 3473729) (lf 855785093397463048) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 14630838283) (lf 7305586274501646270484) (lf 872488965)) (node (lf 4228128799) (lf 1144026465739309080) (lf 4228128799) (lf 4228128799)) (node (lf 140200551833759) (lf 17047322700) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025179297) (lf 1103490770692259866) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7526974222789667537028) (lf 954862086109429812) (lf 7305649325995941199894) (lf 7526974222789667537028)) (node (lf 11476983971) (lf 10469687324) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 128655746269248) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007253) (lf 1103500667773452336) (lf 2007253) (lf 2007253))) (node (node (lf 46730922074131) (lf 128655746490432) (lf 8191102054232423186464) (lf 46730922074131)) (node (lf 26941055082509) (lf 11543543852) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 14630715504) (lf 1695823) (lf 1695823)) (node (lf 3162391) (lf 7305577260705321746440) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233353) (lf 85772107743256) (lf 7674737344151785357360) (lf 48930482233353)) (node (lf 101716973740181) (lf 981901279079596084) (lf 101716973740181) (lf 101716973740181)) (node (lf 1540282755513507910) (lf 90169349013516) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3391821) (lf 8191291192222633558024) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 83571944226840) (lf 6272631656766815633428) (lf 13221666949)) (node (lf 14966579351) (lf 1008926173499752472) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 2080854) (lf 106115691389089) (lf 106115691389089)) (node (lf 195719848296484) (lf 1103492970118201376) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695889) (lf 954863185621057590) (lf 882806692101259286) (lf 1695889)) (node (lf 12148121765) (lf 1053954473460334620) (lf 12148121765) (lf 12148121765)) (node (lf 14027366537) (lf 112158240014412) (lf 14027366537) (lf 14027366537)) (node (lf 141304358953183) (lf 134705074077790) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 117108257235091) (lf 1008922874092453972) (lf 7305766425083811184672) (lf 117108257235091)) (node (lf 8707709976289488486540) (lf 128654403878956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 17046634608) (lf 16040714443) (lf 16040714443)) (node (lf 3277089) (lf 6051225685288554807304) (lf 3277089) (lf 3277089))) (node (node (lf 119309428007061) (lf 774702704563159064) (lf 1071967774337515594) (lf 119309428007061)) (node (lf 170427993604118) (lf 139652607934516) (lf 170427993604118) (lf 170427993604118)) (node (lf 12691900403601495457816) (lf 1103469879568367636) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3490135) (lf 828744804203675660) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188963496369373188) (lf 85770967367708) (lf 936849887495585812) (lf 1188963496369373188)) (node (lf 87046201075363972919820312) (lf 139648178257944) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9445602263833815416992) (lf 1917030) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1062978719843958954) (lf 1103500666968145956) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214731785) (lf 14227767307) (lf 8191246163922941165590) (lf 2214731785)) (node (lf 11879637157) (lf 85769960734748) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 128657088348244) (lf 120410282221763) (lf 120410282221763)) (node (lf 141304291655872) (lf 1103492972668338246) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 7822230220957885309074) (lf 9329115222) (lf 936849888569327652) (lf 7822230220957885309074)) (node (lf 12819226795) (lf 7084369478396991160372) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 16443621486) (lf 123709085573325) (lf 123709085573325)) (node (lf 3309873) (lf 828752500516749320) (lf 3309873) (lf 3309873))) (node (node (lf 711654513434574986) (lf 810731503327019032) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9076653868811560468630) (lf 12214796342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1103512760522489876) (lf 1826911) (lf 1826911)) (node (lf 3457381) (lf 7453205258689818394636) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7969849200743446724620) (lf 1597573)) (node (lf 88521223348365) (lf 981890282084106264) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356211759) (lf 15705047104) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 118757322850326) (lf 1843297) (lf 1843297))) (node (node (lf 81000833945388945089052676) (lf 94567060504620) (lf 7010483406417541988374) (lf 81000833945388945089052676)) (node (lf 8264866511433774596240) (lf 810733701544968220) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 55531042021381) (lf 128655746056256) (lf 55531042021381) (lf 55531042021381)) (node (lf 202317723467824) (lf 1103486373719425066) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10134659219) (lf 917515) (lf 972878684917268506) (lf 10134659219)) (node (lf 129204361732267) (lf 810742497637990444) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323595) (lf 17046470742) (lf 130306155323595) (lf 130306155323595)) (node (lf 3178765) (lf 7305541231908302716936) (lf 3178765) (lf 3178765))) (node (node (lf 819738705199775878) (lf 17046757476) (lf 936849888971980842) (lf 819738705199775878)) (node (lf 864788446912544912) (lf 864790091213045812) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307530389) (lf 1103496267042521096) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178821) (lf 936849886690279432) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 702645113813434392) (lf 828747003763834900) (lf 1409392645)) (node (lf 6375596059) (lf 954846690732048408) (lf 6375596059) (lf 6375596059)) (node (lf 1144019871287591070) (lf 14227898452) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 141302345441441) (lf 1103512760925143066) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 139275) (lf 119858848129076) (lf 7305658333195195957270) (lf 139275)) (node (lf 15235113123) (lf 15704752156) (lf 15235113123) (lf 15235113123)) (node (lf 13893165251) (lf 1053958874728136780) (lf 13893165251) (lf 13893165251)) (node (lf 25233924184) (lf 134702926594110) (lf 25233924184) (lf 25233924184))) (node (node (lf 29139004497941) (lf 112159246549068) (lf 8781415878990712094752) (lf 29139004497941)) (node (lf 97318390292621) (lf 17047060524) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 123153356193888) (lf 7449747535) (lf 7449747535)) (node (lf 3293463) (lf 5903633718300100444168) (lf 3293463) (lf 3293463))) (node (node (lf 10330573015638421438472) (lf 8264843990133075312664) (lf 891817192172601406) (lf 10330573015638421438472)) (node (lf 103916265447573) (lf 1053958873117524020) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 134702523580428) (lf 1777753) (lf 1777753)) (node (lf 3211601) (lf 828743704692031500) (lf 3211601) (lf 3211601)))) (node (node (node (lf 73735) (lf 83571944390680) (lf 7969732111551181389844) (lf 73735)) (node (lf 35736342749209) (lf 1008889886126374936) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557171377) (lf 1785968) (lf 106115557171377) (lf 106115557171377)) (node (lf 196819964190758) (lf 118757993938976) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 1302663) (lf 100064618659894) (lf 972878684648833046) (lf 1302663)) (node (lf 810742502000967812) (lf 981901277468983324) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1777873) (lf 116554944135252) (lf 1777873) (lf 1777873)) (node (lf 140204310388959) (lf 1103490773108179006) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86321931657349) (lf 116557293158484) (lf 7305793446681575456800) (lf 86321931657349)) (node (lf 3288719399) (lf 128657491591212) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 16442933274) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3162407) (lf 7674539163777948139528) (lf 3162407) (lf 3162407))) (node (node (lf 7969822190145161576596) (lf 774702706844860440) (lf 1071975470918910040) (lf 7969822190145161576596)) (node (lf 105015642841255) (lf 1144037462734798900) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 1103475377126588436) (lf 14564368537) (lf 14564368537)) (node (lf 3162463) (lf 7453160222693544607756) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10268844169) (lf 85770967482396) (lf 7969849205141493235732) (lf 10268844169)) (node (lf 106113677910173) (lf 7822194192156302082076) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 2081002) (lf 5033746499) (lf 5033746499)) (node (lf 15906480301) (lf 1103478676869480486) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 1785863) (lf 6125039693076896153626) (lf 5436088337)) (node (lf 11879637129) (lf 1008892085149630492) (lf 11879637129) (lf 11879637129)) (node (lf 129206509461699) (lf 128657088512084) (lf 129206509461699) (lf 129206509461699)) (node (lf 3219847) (lf 1103512763877933126) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 15705260043) (lf 7969786164642314584102) (lf 1237015)) (node (lf 16040583343) (lf 105565196386356) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 82472499068936) (lf 123709085556881) (lf 123709085556881)) (node (lf 3473717) (lf 6494001586253917896712) (lf 3473717) (lf 3473717))) (node (node (lf 981871590588432522) (lf 7822239225953552613400) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526455) (lf 1053947878135300150) (lf 12953526455) (lf 12953526455)) (node (lf 1576312652513787934) (lf 1103473178237517846) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3457383) (lf 7969732107153134878732) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 7969759128750899150860) (lf 548869)) (node (lf 18143888187405) (lf 116558433779736) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622745) (lf 100063611895862) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195679) (lf 134702523662358) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 221195) (lf 85771236081692) (lf 5903651740395191353366) (lf 221195)) (node (lf 88521223381137) (lf 774704905331245084) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624729795) (lf 918839883811356736) (lf 13624729795) (lf 13624729795)) (node (lf 1648379043718479918) (lf 1103489671985922086) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14026940557) (lf 15033524320) (lf 7674566195271317061658) (lf 14026940557)) (node (lf 11879620745) (lf 128653330251804) (lf 11879620745) (lf 11879620745)) (node (lf 8634058123378647646346) (lf 14630551638) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3326211) (lf 1103500669920936016) (lf 3326211) (lf 3326211))) (node (node (lf 47832446984211) (lf 123154362990688) (lf 999900283486847014) (lf 47832446984211)) (node (lf 62126769446929) (lf 123157382692916) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916691) (lf 1103473177297993736) (lf 14295916691) (lf 14295916691)) (node (lf 3211583) (lf 7674593206973476683784) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335435) (lf 98965106622475) (lf 8191291194421656813580) (lf 1335435)) (node (lf 846764701413228692) (lf 864774698855563288) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1432179319744348190) (lf 13690912844) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1585320401457315920) (lf 1103472078994309146) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112710479126669) (lf 94567329103916) (lf 7969714098252183502870) (lf 112710479126669)) (node (lf 1335331) (lf 1144013271868014620) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1008911876358930496) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023651) (lf 1103512761998884906) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 2080903) (lf 7969732118148251156512) (lf 12013723795)) (node (lf 1053937981860438154) (lf 7822239236948668891180) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130306155323533) (lf 123159932862560) (lf 130306155323533) (lf 130306155323533)) (node (lf 3211535) (lf 5534689829625983565832) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 15704612984) (lf 855785096081817648) (lf 13745439023113)) (node (lf 12282388627) (lf 7822338320538517733428) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 1103512759717183496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227975) (lf 7674701293364533772296) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 819738704125280280) (lf 828750302298767380) (lf 4630814725)) (node (lf 10805829783) (lf 119856968679448) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 17047388244) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564843680) (lf 1103478676466827296) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 647199) (lf 98965375615028) (lf 828755799991205910) (lf 647199)) (node (lf 55528894341157) (lf 981890282352541724) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712327) (lf 139651667640396) (lf 1712327) (lf 1712327)) (node (lf 2105581) (lf 13289062470) (lf 2105581) (lf 2105581))) (node (node (lf 46732801187861) (lf 139651668041804) (lf 882806692772347936) (lf 46732801187861)) (node (lf 97318390243469) (lf 1144026467081486380) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 15704391780) (lf 7449731143) (lf 7449731143)) (node (lf 3195163) (lf 7010438362724686807048) (lf 3195163) (lf 3195163))) (node (node (lf 101715631349911) (lf 702645112806801432) (lf 972885284000301124) (lf 101715631349911)) (node (lf 9002839869819446395028) (lf 98962758090804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348761) (lf 1103492968776024076) (lf 53332287348761) (lf 53332287348761)) (node (lf 3391829) (lf 8781316788803793485836) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1237127) (lf 819740903148535836) (lf 6494019607249497178132) (lf 1237127)) (node (lf 53330676293661) (lf 128653061816344) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695649) (lf 15033303136) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307900137643) (lf 1103478676735262756) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695919) (lf 12885426187) (lf 7674701301061115166742) (lf 1695919)) (node (lf 10847144907794593103878) (lf 954848890426392604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 128657491918932) (lf 1663051) (lf 1663051)) (node (lf 1153061708850118846) (lf 1103512763341062206) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 117110136316053) (lf 123154362794070) (lf 8781559994178788212768) (lf 117110136316053)) (node (lf 4228243495) (lf 1144037462197927980) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395921) (lf 16443113520) (lf 53331750395921) (lf 53331750395921)) (node (lf 3195179) (lf 7305631303900850290696) (lf 3195179) (lf 3195179))) (node (node (lf 10404098780955983101962) (lf 7822230218754297856024) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505322647) (lf 105565330604086) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 1103489670777962516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440993) (lf 6125012663782550487052) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 855785093665898508) (lf 286739)) (node (lf 1279039888305586188) (lf 10201366552) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953559213) (lf 100063612108854) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612319) (lf 1103489670912180246) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1269899) (lf 11543085063) (lf 7305604289999667413014) (lf 1269899)) (node (lf 123705863938193) (lf 98966515908636) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 8265096213702441074752) (lf 15235375299) (lf 15235375299)) (node (lf 139654017663150) (lf 1103500667102363686) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14027202705) (lf 1106022) (lf 7305658335394219212826) (lf 14027202705)) (node (lf 1515697) (lf 128653330350108) (lf 1515697) (lf 1515697)) (node (lf 44535388921869) (lf 123152013983830) (lf 44535388921869) (lf 44535388921869)) (node (lf 3547567) (lf 1103512765488545886) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279848181766) (lf 15704293383) (lf 8191246172719034187814) (lf 84023517546408279848181766)) (node (lf 11879702701) (lf 12080578612) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 12349145096) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 6494019600652427411464) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 112159246352395) (lf 6124994653782087483412) (lf 1597603)) (node (lf 1302559) (lf 8265060162915189489688) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 15705145420) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401054597152) (lf 12349292570) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112711552835717) (lf 12080734260) (lf 6272631657866327261206) (lf 112711552835717)) (node (lf 11476967587) (lf 105563585773596) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 128655746170944) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859763) (lf 1103490772168654896) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 105562176782400) (lf 7305658338692754096160) (lf 7748434236364146507923)) (node (lf 26941055131685) (lf 11543429164) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697804) (lf 14630649956) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3178773) (lf 6493920521460625080328) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346057) (lf 17046790264) (lf 972878686393663536) (lf 48929945346057)) (node (lf 169328347742228) (lf 918833287546896436) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232775720983) (lf 1103469879031496716) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162443) (lf 7674737322161552801800) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 954846693215076376) (lf 8191075026037589147668) (lf 11074117765)) (node (lf 12819095707) (lf 83570400608280) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 1917014) (lf 106115691421873) (lf 106115691421873)) (node (lf 128658095751330) (lf 1103489671583268896) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 1187975) (lf 12214255627) (lf 7674638250666331865110) (lf 1187975)) (node (lf 11611185315) (lf 1144019868937879580) (lf 11611185315) (lf 11611185315)) (node (lf 1630345) (lf 1144037464345411660) (lf 1630345) (lf 1630345)) (node (lf 1941693) (lf 13960151120) (lf 1941693) (lf 1941693))) (node (node (lf 83418980840616371454885892) (lf 116557561380948) (lf 972878685319921696) (lf 83418980840616371454885892)) (node (lf 6936768500368374268044) (lf 954857687056285740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 17046569060) (lf 16040730831) (lf 16040730831)) (node (lf 3178785) (lf 8191029983444245594120) (lf 3178785) (lf 3178785))) (node (node (lf 101715631349909) (lf 7084324427007554584600) (lf 999907981276201030) (lf 101715631349909)) (node (lf 34638307581975) (lf 139650057027636) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 1103503963892465676) (lf 66526426865689) (lf 66526426865689)) (node (lf 3539285) (lf 6124994649384040972300) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9739988966106397196292) (lf 918820094950866972) (lf 882806691967041556) (lf 9739988966106397196292)) (node (lf 53330676293649) (lf 139653681446936) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595545760) (lf 917604) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1071986469458690250) (lf 1103490771363348516) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731789) (lf 13691347020) (lf 8191237156723686408214) (lf 2214731789)) (node (lf 12282290339) (lf 85768618557468) (lf 12282290339) (lf 12282290339)) (node (lf 113813212455107) (lf 1008922872280514644) (lf 113813212455107) (lf 113813212455107)) (node (lf 17249067233) (lf 1103500669115629636) (lf 17249067233) (lf 17249067233))) (node (node (lf 117110136283269) (lf 15704580182) (lf 7969759141945038684196) (lf 117110136283269)) (node (lf 12819243183) (lf 94566053969964) (lf 12819243183) (lf 12819243183)) (node (lf 12396716473473078771728) (lf 16443375696) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3178801) (lf 6125057697579801018376) (lf 3178801) (lf 3178801))) (node (node (lf 120407194837147) (lf 810731502521712664) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 12214632502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489179290) (lf 1103500665894404116) (lf 122060489179290) (lf 122060489179290)) (node (lf 3539297) (lf 828750301761896460) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 936849886958714892) (lf 1138821)) (node (lf 86322065875085) (lf 17046896664) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 14631305280) (lf 12684992669) (lf 12684992669)) (node (lf 9371954918371161129118) (lf 1103496267982045206) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 42333143965709) (lf 954857688062918700) (lf 6125039690877872898070) (lf 42333143965709)) (node (lf 123708011454617) (lf 810733700605444124) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042021443) (lf 119859653034048) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129856716849) (lf 1103478677137915946) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 1916939) (lf 891813891624452122) (lf 1812111379)) (node (lf 10994466657705893576714) (lf 98967589650476) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495239061920104460) (lf 139653009899606) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3260681) (lf 6493884492663606050824) (lf 3260681) (lf 3260681))) (node (node (lf 100615985488019) (lf 7517011979) (lf 7969786166841337839658) (lf 100615985488019)) (node (lf 11879686289) (lf 864790090273521716) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522401300) (lf 108860778528776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3506497) (lf 882806691161735176) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 15704580107) (lf 7969669061156398088212) (lf 1409359877)) (node (lf 6375612447) (lf 981901277200547864) (lf 6375612447) (lf 6375612447)) (node (lf 864796144030826654) (lf 14227783764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490641) (lf 1103492969715548186) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7527046280383705464964) (lf 954862086377865268) (lf 7969732112650693017622) (lf 7527046280383705464964)) (node (lf 12013854883) (lf 14631010332) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512300269574) (lf 105561170247744) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2007221) (lf 118759067680816) (lf 2007221) (lf 2007221))) (node (node (lf 29139004465171) (lf 105562176946240) (lf 8781397864592202580000) (lf 29139004465171)) (node (lf 1351106279510458380) (lf 15704883244) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 17047437424) (lf 5436465227) (lf 5436465227)) (node (lf 3211543) (lf 7674512142180183867400) (lf 3211543) (lf 3211543))) (node (node (lf 10330573015638421454868) (lf 7526974227183351070744) (lf 7969885249331675054128) (lf 10330573015638421454868)) (node (lf 103915996995749) (lf 8265096207105371308084) (lf 103915996995749) (lf 103915996995749)) (node (lf 1540282755513507862) (lf 1103473177566429196) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3457357) (lf 8191327221019652587528) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 83571944243224) (lf 6493992585651732906004) (lf 13221798021)) (node (lf 14966841503) (lf 128657491427352) (lf 14966841503) (lf 14966841503)) (node (lf 106115691323553) (lf 15034171488) (lf 106115691323553) (lf 106115691323553)) (node (lf 195719848296484) (lf 1103496268653133856) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1302667) (lf 100064618528822) (lf 891813891356016662) (lf 1302667)) (node (lf 11611185285) (lf 918820093944234012) (lf 11611185285) (lf 11611185285)) (node (lf 1777861) (lf 139651667918924) (lf 1777861) (lf 1777861)) (node (lf 141304358953151) (lf 14899675230) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 99516339626131) (lf 116557293060180) (lf 7453340377673756033056) (lf 99516339626131)) (node (lf 8707709974640019669132) (lf 94566053756972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 16442785800) (lf 14966972615) (lf 14966972615)) (node (lf 3326241) (lf 6125012661583527231496) (lf 3326241) (lf 3326241))) (node (node (lf 119309428072601) (lf 981879286967664664) (lf 972891881070067792) (lf 119309428072601)) (node (lf 105015777091735) (lf 1008905279289163828) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987498008) (lf 87970862596116) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3178841) (lf 7010438364923710062604) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1188963496839159814) (lf 85771235803164) (lf 972878684514615316) (lf 1188963496839159814)) (node (lf 87046201075363972919787536) (lf 6641602571436743295004) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 983142) (lf 1597507) (lf 1597507)) (node (lf 1071985919098699946) (lf 1103503965503078436) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473609) (lf 14228217940) (lf 7674755344256643710998) (lf 3288473609)) (node (lf 11208532105) (lf 139648446414876) (lf 11208532105) (lf 11208532105)) (node (lf 129206375243971) (lf 116555749556308) (lf 129206375243971) (lf 129206375243971)) (node (lf 3162371) (lf 1103496271203270726) (lf 3162371) (lf 3162371))) (node (node (lf 7822230218758660702340) (lf 17046757462) (lf 972878685588357156) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 819754093999734836) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 1103458883646619656) (lf 15101206735) (lf 15101206735)) (node (lf 3375413) (lf 7010501413119470108680) (lf 3375413) (lf 3375413))) (node (node (lf 8043492070650799079562) (lf 810731503863889944) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288719541) (lf 17047142454) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690001999) (lf 1103469879702585366) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506533) (lf 7674566187574735667212) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 8191237151226128269324) (lf 1204359)) (node (lf 103914654638229) (lf 8265006119719660945432) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356211743) (lf 12885819456) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018385) (lf 1103503964563554326) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017446539126980612) (lf 94564711235595) (lf 7231844335302459260950) (lf 81000834017446539126980612)) (node (lf 8265006124671624773784) (lf 810733701679185948) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11953868503918561476612) (lf 105561170034752) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2023669) (lf 1103490771766001706) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 1106040) (lf 1071957876719599642) (lf 10403094675)) (node (lf 129204227498147) (lf 810742498443296812) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082829) (lf 15704391766) (lf 114912724082829) (lf 114912724082829)) (node (lf 3195149) (lf 7453115184498247565320) (lf 3195149) (lf 3195149))) (node (node (lf 819742003801809030) (lf 9060614246) (lf 972878685991010346) (lf 819742003801809030)) (node (lf 12282405043) (lf 864790091347263540) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1103500665089097736) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195205) (lf 972878683709308936) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 702645114081869848) (lf 7231817312605183361044) (lf 2483134469)) (node (lf 4228112407) (lf 1053958871238475800) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588483047582) (lf 14227914836) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345375905) (lf 1103472079396962336) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 253969) (lf 98965107015732) (lf 7674593214670058078230) (lf 253969)) (node (lf 8338730055520019054755) (lf 10469900316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263053914246) (lf 954875278705459276) (lf 113263053914246) (lf 113263053914246)) (node (lf 3080313) (lf 12752191550) (lf 3080313) (lf 3080313))) (node (node (lf 46731190542357) (lf 112159514984524) (lf 7305703374689027883040) (lf 46731190542357)) (node (lf 103915460059301) (lf 8265006130714777223212) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 139653009932384) (lf 5302214727) (lf 5302214727)) (node (lf 3408153) (lf 6051207670890045292552) (lf 3408153) (lf 3408153))) (node (node (lf 88520954929301) (lf 702645111464624152) (lf 909831590682116158) (lf 88520954929301)) (node (lf 101716973625493) (lf 954862084565925940) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 12349177868) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244369) (lf 7231790286609372577804) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 83572212826136) (lf 828753600833699860) (lf 188423)) (node (lf 53328528793625) (lf 1053965468308340760) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557171361) (lf 1785976) (lf 106115557171361) (lf 106115557171361)) (node (lf 196819494158374) (lf 1103503965234642976) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 1433735) (lf 100064618741814) (lf 999900282413105174) (lf 1433735)) (node (lf 1368103) (lf 8265096193911231774748) (lf 1368103) (lf 1368103)) (node (lf 14564335753) (lf 128657088233556) (lf 14564335753) (lf 14564335753)) (node (lf 140204310388927) (lf 1103492972131467326) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99516339658901) (lf 116557293224020) (lf 7674737335355692335136) (lf 99516339658901)) (node (lf 4228259887) (lf 119858311069740) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 16442982432) (lf 1712209) (lf 1712209)) (node (lf 3227943) (lf 6051252706886319079432) (lf 3227943) (lf 3227943))) (node (node (lf 7969822186296669536392) (lf 1144008873553002520) (lf 1071978769453793374) (lf 7969822186296669536392)) (node (lf 105015642841239) (lf 139650057142324) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272217) (lf 1103478675661520916) (lf 15101272217) (lf 15101272217)) (node (lf 3244383) (lf 7674521151578461880332) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1187977) (lf 85770967498780) (lf 7453367392674450538516) (lf 1187977)) (node (lf 123705863954589) (lf 981879287236100124) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 983152) (lf 13356277955) (lf 13356277955)) (node (lf 130307833036972) (lf 96768163708966) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 5436219409) (lf 1785991) (lf 828750302701420570) (lf 5436219409)) (node (lf 1450151) (lf 1008892085283848220) (lf 1450151) (lf 1450151)) (node (lf 129207314800843) (lf 139653681938516) (lf 129207314800843) (lf 129207314800843)) (node (lf 3227907) (lf 1103496271471706186) (lf 3227907) (lf 3227907))) (node (node (lf 47830433718291) (lf 14630838392) (lf 891813892429758502) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 112162266251316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 1103466580228128776) (lf 15101206673) (lf 15101206673)) (node (lf 3506485) (lf 828753600028393480) (lf 3506485) (lf 3506485))) (node (node (lf 1286173) (lf 819738700836945944) (lf 1286173) (lf 1286173)) (node (lf 106115288719513) (lf 864791192066850870) (lf 106115288719513) (lf 106115288719513)) (node (lf 12913153249393488019486) (lf 91269531746326) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3285391) (lf 7305658327697637818380) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 828759097855049740) (lf 155659)) (node (lf 1279039888305635348) (lf 10201251864) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953526425) (lf 1008906378935009334) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862863) (lf 12349259798) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 352267) (lf 139648446849052) (lf 6125012669280108625942) (lf 352267)) (node (lf 106113677893785) (lf 774704905868115996) (lf 106113677893785) (lf 106113677893785)) (node (lf 14161600707) (lf 1053954475876253760) (lf 14161600707) (lf 14161600707)) (node (lf 140203773485263) (lf 1103490771497566246) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10805715081) (lf 819207) (lf 8191075029336124031002) (lf 10805715081)) (node (lf 1450149) (lf 85769423978524) (lf 1450149) (lf 1450149)) (node (lf 8634058124478159274122) (lf 15705260118) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3449251) (lf 1103503968455868496) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 123154631426144) (lf 8191210143922015158310) (lf 47832447049751)) (node (lf 11215908654132681342992) (lf 12080414772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 1103478674856214536) (lf 14698569923) (lf 14698569923)) (node (lf 3244351) (lf 7969741112153366380552) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597579) (lf 100064618266635) (lf 8781623033578455236620) (lf 1597579)) (node (lf 846764701413228684) (lf 864774699392434200) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691372719) (lf 14631403596) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315872) (lf 1103473178505953306) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112711552868493) (lf 819754097288069172) (lf 8191075027137100775446) (lf 112711552868493)) (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 1053965470992695360) (lf 14295867589) (lf 14295867589)) (node (lf 2023635) (lf 134702523875376) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 2080779) (lf 6494001599448057430048) (lf 14161207443)) (node (lf 1053936882281627786) (lf 105564659515436) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 128657894621280) (lf 130305886822541) (lf 130305886822541)) (node (lf 3244303) (lf 5903624711100845686792) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 17047568395) (lf 891813893100847152) (lf 48929945346069)) (node (lf 1482805) (lf 981896881033019444) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 81373255860236) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260743) (lf 8191210127429340741640) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 10201653272) (lf 7231844334202947633172) (lf 9463472261)) (node (lf 12819112095) (lf 1008889885857857560) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 1785942) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214162190496) (lf 134702523744288) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 647215) (lf 139650057429044) (lf 7969759134248457289750) (lf 647215)) (node (lf 55528894275589) (lf 864776897073512476) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027382921) (lf 1008926176989413452) (lf 14027382921) (lf 14027382921)) (node (lf 2105533) (lf 134703731900490) (lf 2105533) (lf 2105533))) (node (node (lf 46732801122309) (lf 116554004594695) (lf 891813892027105312) (lf 46732801122309)) (node (lf 130304007577741) (lf 954857684774584364) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 15704457316) (lf 7449862223) (lf 7449862223)) (node (lf 3277083) (lf 7305586267904576503816) (lf 3277083) (lf 3277083))) (node (node (lf 119307817394327) (lf 1144000077459849240) (lf 909835988728627270) (lf 119307817394327)) (node (lf 9002857884217955877012) (lf 128654940749876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882073) (lf 1103496267310956556) (lf 66526426882073) (lf 66526426882073)) (node (lf 3424597) (lf 5682272791614206427148) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1368199) (lf 10470088732) (lf 828755799856988180) (lf 1368199)) (node (lf 35736342700049) (lf 83570937593880) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197630113) (lf 15033368672) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407411962059) (lf 134702523777060) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7600842271574581133446) (lf 13690830855) (lf 8191210135125922136086) (lf 7600842271574581133446)) (node (lf 10847144912192639614982) (lf 954848890963263516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175202411205714526218) (lf 139652608196692) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1153061708849987774) (lf 130854635290686) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 99516339626117) (lf 123154631229526) (lf 8781587015776552484896) (lf 99516339626117)) (node (lf 7449468967) (lf 128654403993644) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192721) (lf 2007224) (lf 62128917192721) (lf 62128917192721)) (node (lf 3244331) (lf 7674566185375712411656) (lf 3244331) (lf 3244331))) (node (node (lf 1270031589472165898) (lf 810731501582188568) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 135801968320663) (lf 112162400469046) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 1103490770289606676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473761) (lf 828747003226963980) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 882806691430170636) (lf 548899)) (node (lf 88521223397525) (lf 15704719384) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559197) (lf 112163071557696) (lf 12953559197) (lf 12953559197)) (node (lf 1144037465621479630) (lf 1103490770423824406) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1400971) (lf 11543830572) (lf 7453178242589612261398) (lf 1400971)) (node (lf 123708011454621) (lf 7084360458003596869660) (lf 123708011454621) (lf 123708011454621)) (node (lf 8338874188302428700867) (lf 954868680964603968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407344681134) (lf 118758396592166) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 7674638256168252833928) (lf 835595) (lf 8191102050933888303130) (lf 7674638256168252833928)) (node (lf 1450121) (lf 139653681479708) (lf 1450121) (lf 1450121)) (node (lf 42336231399437) (lf 128657893621846) (lf 42336231399437) (lf 42336231399437)) (node (lf 3178761) (lf 5534653800828964536328) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 15704580196) (lf 8191291208715307974694) (lf 84023517546408279781031942)) (node (lf 106114751783085) (lf 17047126068) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 1103486371437723656) (lf 48933972254741) (lf 48933972254741)) (node (lf 3408193) (lf 7305703361494888349704) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 116557292929035) (lf 6493929535256949604372) (lf 7158066364012550996100)) (node (lf 2214846491) (lf 1053954473191899160) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117023) (lf 13691125836) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025179345) (lf 1103486372645683226) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552966797) (lf 864790093561856052) (lf 6493992586751244533782) (lf 112711552966797)) (node (lf 12013838499) (lf 112160655638556) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 105561170149440) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1728691) (lf 1103492971191943216) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 128655745875975) (lf 7453232291282698944544) (lf 1220629)) (node (lf 26941055131661) (lf 14631141420) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 14630715492) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3195157) (lf 828743704423596040) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 6346382606463792283672) (lf 999900284157935664) (lf 18143619751945)) (node (lf 169328347742228) (lf 1144026467618357300) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106488855) (lf 87970325725196) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195211) (lf 7969885227341442498568) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 83571944112152) (lf 8781370836397368541204) (lf 13221601413)) (node (lf 14966579355) (lf 83570937479192) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421857) (lf 917590) (lf 106115691421857) (lf 106115691421857)) (node (lf 23891583044) (lf 1103490771094913056) (lf 23891583044) (lf 23891583044))) (node (node (lf 1302673) (lf 12214951990) (lf 7969786155846221561878) (lf 1302673)) (node (lf 12148056227) (lf 981896879422406684) (lf 12148056227) (lf 12148056227)) (node (lf 14564335813) (lf 128656551477324) (lf 14564335813) (lf 14564335813)) (node (lf 140753864851644) (lf 134704671424600) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 86321931657363) (lf 119860995612756) (lf 999900283084193824) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 1144030865128063020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 17046634596) (lf 13893198023) (lf 13893198023)) (node (lf 3211553) (lf 8781325793804024987656) (lf 3211553) (lf 3211553))) (node (node (lf 119307817394325) (lf 7527046284777389129752) (lf 936859785516154954) (lf 119307817394325)) (node (lf 170428463505446) (lf 1008926175378800692) (lf 170428463505446) (lf 170428463505446)) (node (lf 66526963769369) (lf 1103512759985618956) (lf 66526963769369) (lf 66526963769369)) (node (lf 3359063) (lf 6272568601973985820684) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9739988966106397196292) (lf 954848891969896476) (lf 891813891221798932) (lf 9739988966106397196292)) (node (lf 87045020344130017658339344) (lf 83570937692184) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9445602264933595480224) (lf 983140) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1071986469458690218) (lf 1103492970386636836) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473613) (lf 14227767303) (lf 7674737329858134196246) (lf 3288473613)) (node (lf 12282355879) (lf 128653330137116) (lf 12282355879) (lf 12282355879)) (node (lf 120410416455883) (lf 1008922872817385556) (lf 120410416455883) (lf 120410416455883)) (node (lf 17249067201) (lf 1103503967650562116) (lf 17249067201) (lf 17249067201))) (node (node (lf 6641530511650192507012) (lf 9060614230) (lf 7969786163542802956324) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 139649520435244) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473473078755344) (lf 16443441240) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3211569) (lf 6272631650169745866760) (lf 3211569) (lf 3211569))) (node (node (lf 120407060603027) (lf 810731502655930392) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 15704965174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410617757850) (lf 118757188632596) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391845) (lf 7010483400919983849484) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 972878683977744396) (lf 1204357)) (node (lf 103914386186389) (lf 7822284261949826400280) (lf 103914386186389) (lf 103914386186389)) (node (lf 864795044384964764) (lf 123158187999296) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1144037465621381278) (lf 114359276273686) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 42334217805837) (lf 94567060389932) (lf 6493974572352735019030) (lf 42334217805837)) (node (lf 123708011454609) (lf 981883685282676764) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042086981) (lf 1008911876090413120) (lf 55531042086981) (lf 55531042086981)) (node (lf 202317723713616) (lf 134702523826218) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1812127763) (lf 1917067) (lf 909828290133966874) (lf 1812127763)) (node (lf 1342097980676988938) (lf 7822230229749414133804) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1495237412451287052) (lf 15704293462) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3293449) (lf 828739306377019400) (lf 3293449) (lf 3293449))) (node (node (lf 6715326495144419672198) (lf 9060679780) (lf 891813892698193962) (lf 6715326495144419672198)) (node (lf 106114751766673) (lf 981890283963154484) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922681532436) (lf 1103492968507588616) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522881) (lf 891813890416492552) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 9060614155) (lf 8191029990041315360788) (lf 2483101701)) (node (lf 2080595991) (lf 8265096191712208519192) (lf 2080595991) (lf 2080595991)) (node (lf 1144019871287656622) (lf 14631469140) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025113761) (lf 1103496268250480666) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7527046286980976582794) (lf 98965106901044) (lf 6494001593950499291158) (lf 7527046286980976582794)) (node (lf 15235080355) (lf 123155772080156) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 981901280690208844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17114783927) (lf 1103503966308384816) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190509587) (lf 139650862735424) (lf 828755800662294560) (lf 46731190509587)) (node (lf 1351104630041640972) (lf 11543642156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 17047437432) (lf 5436465223) (lf 5436465223)) (node (lf 3227927) (lf 7969660047360073564168) (lf 3227927) (lf 3227927))) (node (node (lf 10330573011789929414664) (lf 702645110525100056) (lf 8191291214212866113584) (lf 10330573011789929414664)) (node (lf 103915996995733) (lf 954862083760619572) (lf 103915996995733) (lf 103915996995733)) (node (lf 1540279456911376406) (lf 1103475376589717516) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3490125) (lf 8781623031379431981064) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7231862348606289805445) (lf 128653062103064) (lf 828752501322055700) (lf 7231862348606289805445)) (node (lf 8191210140627843104918) (lf 119856968892440) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744817) (lf 1785956) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 114359947362336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 119858982346806) (lf 909828289865531414) (lf 1433739)) (node (lf 12148056197) (lf 1144026466007744540) (lf 12148056197) (lf 12148056197)) (node (lf 14564237449) (lf 119860995211348) (lf 14564237449) (lf 14564237449)) (node (lf 141304358887647) (lf 134706147819630) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 117108525670547) (lf 116557293076564) (lf 7674701306558673305632) (lf 117108525670547)) (node (lf 8707709976289488437388) (lf 139649520156716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 16442884116) (lf 16040714439) (lf 16040714439)) (node (lf 3195173) (lf 828747002958528520) (lf 3195173) (lf 3195173))) (node (node (lf 6789122479188201341064) (lf 8264916047727113371672) (lf 1071971072872398928) (lf 6789122479188201341064)) (node (lf 135802505339063) (lf 1008905280094470196) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272277) (lf 1103472078591655956) (lf 15101272277) (lf 15101272277)) (node (lf 3277145) (lf 7231799293808627335180) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9731907717) (lf 1008892084880637959) (lf 999900282278887444) (lf 9731907717)) (node (lf 87046201075363972785569808) (lf 94568469331996) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4765294659) (lf 1917040) (lf 4765294659) (lf 4765294659)) (node (lf 15906726093) (lf 1103512761596231716) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957257) (lf 1106006) (lf 8191291199919214952470) (lf 5435957257)) (node (lf 1368229) (lf 128657491460124) (lf 1368229) (lf 1368229)) (node (lf 129207314784459) (lf 116556286427220) (lf 129207314784459) (lf 129207314784459)) (node (lf 3187075) (lf 1103500669249847366) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957683957892) (lf 14630838372) (lf 7969885242734605287460) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 8264961099116549947444) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 1103463281693196296) (lf 15101206733) (lf 15101206733)) (node (lf 3391797) (lf 7231862342004387381256) (lf 3391797) (lf 3391797))) (node (node (lf 981871590655615114) (lf 1144013271599579160) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12416639157) (lf 7822284278442500816950) (lf 12416639157) (lf 12416639157)) (node (lf 53332690001951) (lf 87970996813846) (lf 53332690001951) (lf 53332690001951)) (node (lf 3539301) (lf 7969714092754625363980) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 7969885229540465754124) (lf 1335431)) (node (lf 103914654638221) (lf 864774698050256920) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732417495893667069982) (lf 12885884992) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018337) (lf 1103512760656707606) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017453136196747268) (lf 128654404280364) (lf 7305631311597431685142) (lf 81000834017453136196747268)) (node (lf 8265006124671624773776) (lf 1053941279320604700) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940561512599404548) (lf 1008926176184107072) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2007267) (lf 1103500667370799146) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 983051) (lf 8191210137324945391642) (lf 12013707411)) (node (lf 129204361715875) (lf 810742498980167724) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713566560397) (lf 15704457302) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244301) (lf 7674476113383164837896) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 9060679782) (lf 999900283755282474) (lf 819742003734659206)) (node (lf 12148170915) (lf 864790092018352180) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 118756383326216) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227973) (lf 999900281473581064) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 774702707851493400) (lf 7305604288900155785236) (lf 4630618117)) (node (lf 6375596055) (lf 954846691403137048) (lf 6375596055) (lf 6375596055)) (node (lf 1144019320927797406) (lf 15705210964) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1153045214564909264) (lf 1103473178908606496) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 253963) (lf 98965107032116) (lf 7969741119849947774998) (lf 253963)) (node (lf 1351717) (lf 10469965852) (lf 1351717) (lf 1351717)) (node (lf 14564253893) (lf 1144030867275546700) (lf 14564253893) (lf 14564253893)) (node (lf 25233924184) (lf 134703329247300) (lf 25233924184) (lf 25233924184))) (node (node (lf 29138736029701) (lf 112159246647372) (lf 7969786161343779700768) (lf 29138736029701)) (node (lf 95119232770189) (lf 1053947877464211500) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 128657893818464) (lf 6375989323) (lf 6375989323)) (node (lf 3490073) (lf 6124994647185017716744) (lf 3490073) (lf 3490073))) (node (node (lf 101715094462613) (lf 702645111598841880) (lf 972881985465417790) (lf 101715094462613)) (node (lf 103915996881045) (lf 954862085102796852) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 1103486371706159116) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260753) (lf 7305577262904345001996) (lf 3260753) (lf 3260753)))) (node (node (node (lf 319495) (lf 139648178380824) (lf 7305658332095684329492) (lf 319495)) (node (lf 53330676293663) (lf 1008889886931681304) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557105825) (lf 2080986) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407546245323) (lf 1103512761327796256) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695879) (lf 100064618807350) (lf 1071957876451164182) (lf 1695879)) (node (lf 56628540137507) (lf 954848889621086236) (lf 56628540137507) (lf 56628540137507)) (node (lf 1712265) (lf 116555749441620) (lf 1712265) (lf 1712265)) (node (lf 140204310257855) (lf 1103496270666399806) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 117108525703317) (lf 116557561659476) (lf 7969885240535582031904) (lf 117108525703317)) (node (lf 7449485359) (lf 119858311135276) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412365) (lf 16443015204) (lf 53331750412365) (lf 53331750412365)) (node (lf 3260711) (lf 6125039683181291503624) (lf 3260711) (lf 3260711))) (node (node (lf 7969822190145161576584) (lf 98966247473176) (lf 8781560015069509140550) (lf 7969822190145161576584)) (node (lf 100617327796375) (lf 139653681676340) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866671256) (lf 134702523645972) (lf 123159866671256) (lf 123159866671256)) (node (lf 3293535) (lf 7969669056758351577100) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1253513) (lf 85770967580700) (lf 7674728321559367811092) (lf 1253513)) (node (lf 106113677910169) (lf 8264916049926136627228) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624713411) (lf 2080880) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 134702523793446) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 1785867) (lf 7010483408616565243930) (lf 9731940489)) (node (lf 1515687) (lf 1053965468576776220) (lf 1515687) (lf 1515687)) (node (lf 129207314768067) (lf 116556286525524) (lf 129207314768067) (lf 129207314768067)) (node (lf 3260675) (lf 1103500669518282826) (lf 3260675) (lf 3260675))) (node (node (lf 30238650343447) (lf 14630871160) (lf 909828290939273254) (lf 30238650343447)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 1103469878763061256) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3522869) (lf 7231871349203642138632) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 819738703118647320) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639129) (lf 954863182332723254) (lf 12416639129) (lf 12416639129)) (node (lf 1576312102153994270) (lf 1103475377260806166) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3309935) (lf 7969741114352389636108) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p34970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c19345a38d66168a0cbc065032d067e032819e8167022c05940b1811602c205bc08b016d066603281988b531acc2d445a58d6616922d0c6b30b41169e35985a687871ad41e143c98d6a0f221e0c6b5078107d604681f483e702340f941f9811a07e2967c1bf259d478e03391e2a6131bb4367530786f64aba965c1bf260501b6965806ca4e7091403281bd24e501d63118074a60b192401753038236066e032819aa603040404580b301620a64980867b081a0d3a0cec06503394c06080808b016602c414d82990cf60d24309476f86ba03e422183868ecb1dbc3b251ed8de210348f6529f84724b1494f826ea58b08e402f83cd2589485631b92148e8f02143a344bd80d212f23a3c1e90e8e0c6297fc2490c2d1da691086168e8f1da43a3478b8fc21e2a931c36500be08e420f847124c51d7621284718eba202c3c3446988e21b1c2345271847a49c23a1c81b0e854afe04180ef066600f404c476180224afc3b052fd8226068c0c452fb805612ba97cc08d049e4bca97bc24501cd47e60c8812c8edb023c8fc40c981921a543b642e580be0b92394c72901914bd62ee8646a5e70434978c54b01cd4a16942809ca5df0e4407352ed861a11b2944c7a10e1d1ebe0e283f289d711ec27547a586c2498a393c81d0f5d1c8e06492890315001606487230e4e206c405870f0f4a001425a52eb87c210fa283c0910a0d01d603a92a904e900160028070a5d3152c30c52e7879a49c2972c03301391ee638987668ad71ee42b552e381921c8c40d870f00e14b0e0d492c2a5c31c8c064476d8eda0e2a96bc05b25ad4b7e3898770a5bb06a496dc0f325b3016c03a52d7806e01b296ac1a901e60d6c93852d388860e2a947c6210ad949c602d928f0fc21d84171800d000649c2947c05b0e2e1cec94747898ffa1e2293cc011019249e437c52d180ca094c0cc479f90161e7a967c11b25591eae3c687aaa50b4a1406447258e4a0322966c79108954b2e954826ea593016c075809900de4b1e389871ea58b045c0c44315810e0c52961c05b01e608c41378189253f1cdc3a847698ffa1da25ddc08b02060d1494f4a9f852a191a3c8c8110f2127c696089f1177604f454f52c1a58204ec0a08ae2a58328f40a289c0a57f1f84380470b8e161f2a95ed22d0c4d204640988108f8b207c3e252bb85e60faa95cc28f08dd4ade126843ea56b0c1c23552b388e64a0e0809282a56310fc1238472a55f1534073470381fe1c0a402c0cf01aa2012956c06504a20f540cb476390361d8a955c80b0eb94aa63a8871390161c4a953c1a904dd4a96085863905414a8e071843ea5430ea492ad2550d791c7640e871ca4bf497c1c4529f809a02c294ec28f08e54a16391881b0e351d6e077833307111c0e045804701611bde3ad87610dee1c0c38787a925094a6e39380c8a50b4a14038529990161e9294bc25100ca0f540ce52958ec21f843d4529384360a62948c0e700460662947c06d00020622946c099070e1c743b7c81d0edd4a2e048854901cd4a1e94380c88e6f202c39b52898e6e202c39352878e5248740c447738e061dca942c005096d4a0e045821b10091cce40d8732a503017401b80f3035249fe036925d81924974387527d8ffa1d1a936d26d0eb549ee40d875a8e8b20743a247a190361e8293cc81d0e4949de22a843a8e9b1d34138527581f209bc064925d0e9907de04681f68df7032439286fb0e8a0792939c11b032d1ce639c87fd0ebd49c60c4806d24df1ccc936c81b0e1d1cbe40e872ea4d703e49305265811e499290dc091243549a63818760a4cf03ec137526586e60c920fdc08d03f5498e15582e283f7048c0fd5261870e497e064876d8eda497640d8722900b012c05847098e1220123c1c08d03f510e62aa863e886f10e407084368e1b1acc25385a0856f1c343c142b5856a0adc358523d881e48f2385c70b102d496e1318626a4b302942985257825e076292ac80f0eef207c3bb52538d6a494a383c8110e0e1e442225253873a0f0a928c2af005d1e563ca8446a49f09ac223478190421e02926c265088d1de63bc84470e0e1e42925c18307a11f1e3a588130f8d492608584728e7f1c2c39f5247851e191a3e7c8210f9d491692086b0a4871d2c4098778a48300a4015864ca47f0aec1ba8322a47b0a2c0528226a477171491cc1830b6948de34f91faa46b0dcc1905233870a099c22552318cee13dc294522f8d761894916c81110261f9219ec2ad067a0c82903c485240d48ae048854f090a141a914c6b50802102c1e052278aaa094c30852258dde488e20686cea443034c071829aa43f1e9c90ec7fd0e710ac606c80df005d0abe15782b10d61486e2a88506a433156407352178242162a90ac54b2427092430847db90361f6a908c11b02e10a8e06680db053d0a7615180cf0539483e070829ea41b04241cd520b8ad21e8440d87b8a4130dbc34952078122153c280463d8c7a1b3a31ac6350d9d481612482990536184e37886ce8c1f184c071860ea407173c35f52018cf61a848ffc4150d9d47f635091fb881e1b3a8fcc375064947de1598320a3eb1af48f9c65123e3203c3f7c81f0fdd47be35091ed8cf61b3a8f5c5750afa039a8f4c5c70d7d34468f48ced0b7e34428f4c5c30b92337a8f3c5830b0a00ba8f2c3830d35478e159837105e1) (ReplayFast.packedGroup 6 0x32daa10c2a70591507e0b083c88bfb18742fe541d849a07caa0dc1092833091c07354178212505612480e6a8270ab41905411848e0db422a8434a81f1954a06d1f10d79502e286850b1f79502634c94078e122052a02c6750cee1402a01c0332803143404d53ff80a205d29fec237022e07929fdc36d08694fe69638098a623010c98853f7811e0dcc07353f58cee19ba9f9c0f500dd4fc60948782a7df1be4388472380ba1c8a18ac2ab06294fb602a802ea7d71bb4371476586b20e1c3b28314a7d30d64154832d06294f9e34a838aa7cb092c091819ea7c70e7420983c2a7c309341b98434a7bf02bc11553dd8bba190a9edc36d087d4f5e9eb8472a7b3156490453bf852a4efa9ebd3210c8d4f5627f85f0a7a716f42c953d18fde19429e7c39308e54f360ae83c2a7970b4c1e053c982ca100c1e14179823a07ca0b9c179002e05ca9e3c7490fc54f162c0870ca78716042d053c1820a15fa9dfc6470c8611cc990846ca77b041405a53bb8efe0ea29dcc5810b45145e2488516a76f1fbc32753b5892e145a9d9c5810b4d4ec620183c8a75f1bc431f53ad80fe07829d5c40b0d9d4ea61ce83c4a74f102c1e153a58be617aa9d1c8110d794e862df939fa72e164a9cec28f08d94e6e27b85e8a73348b435d53978f964e5640b86baa7270dcc21d5391901e1aea9c7c26b0c594e36248864ea71705a42d353898b861aea9c3c5c90b2616440978491045614c412c855d0c594e162c085e8a7071a9c2f453818d764dfe3c88446a6fb0a3413e80e6a6f7157412c8644a6f305ac1e3537782be168a19ac38306694dd60a2820aa6e716ec35d537183a608929b7c089010614529b6c39308d514562b18514a6d70214041820984ca08229b4c5530d1d4ade1b992b6a6cf02242a087aca6cb022c08080e6a47b48f420780e70116089a9b1c6cd0a51447e02780b2a123424411b9362a1234244845823f223d424611e8239048242429b1c23b0472439a9b0c71d0f45402607b80eb01ea40229afc4b726bb4a2403852f18492042c978535b840a02629acc039096e4a24037535786de153434753558496048c0f953538cf614ba9a8c5dd0c814d3e09481f2a69b110c119806ca69708f41e681888f7303d41b082ab0f714d26257934789aa168a9a2c11d0486083c0f9529381e200fc288809c8e6307cc0fb812b0bd10d163878070859704241a29292829b1cc43ac86fd059605329a1c25103314c1601b80708ecf192c98243478a96185a18cc2ab06c20c643b392ab26850d1622f84612506086c0258347068a4c7c3599336a6870f343d2534186da0e6a3a3c1170e8d4cfe35b86e2a67b122424386b08df7021c1b186faa677104c1e052c5879a4b1439c82e2a6730c34809533788ce117c3674f99861e3e6299ac39d07814cce29c87aca663019412880e6a65f18dc150532d88b61b3a995c0330a2201bc963809aa6531f0c2b6532784a6065a992c6770ce54bde03292f6a64708e40f2532186da0954979521984aa486298fc17102f2047c1e0531d88ee12d298dc11b033d4c1e1288065260d0d2e2ac834aa633155425e521986f64862165c49505954c5e31192d925534aa4138434b8dc24c521a4c34b06921b3a3a6c7ad0e9915ae3d6856aa62b0dec349531380520b6a988c58f02954c3e3a281e4a5c34b8421a530d88fa12f23dcc32f00661ee2985c25103390abe15782daa60301c493687a4a5fb1c4c03852e58d6a1022970c37b0dc54b5633c834e86a3094408d8196869b0d44366834ca5a7013408083492593087c05852958cee1b3a21ec6e106f610f2947c37b08694a363a181e4a50b1c4c03747b9862a1ee403752818cf20d4a410c10b0535120e24184810d61207e11d87ac903703bc01e833310351d7e08d8198883f107c3af43f18096086c98043e987d21aa41f8481d85d21e2694a84b6883f1e2420f407580b601d240dc0832519204e04192848def018437b480b84624a02403c539251d1ffe1ae92d289d7022427547fd81064b223fdc23125f91fe611892d48fe7020c972407180b601c2039c05b00e501be02d806e85c7017c171409d8106027204fc083013d079604281e483d302140f444b780c212da04cc083013112d603084b48973018425c41e7810a079a173c05f05cd0ba602f82e8831f01740c7418b80ba062a0c6c05d0319062602e818889cf022427344e9811213a204dc08301351fc62b185128633021c18c4317810e0c5a3f5c8130fe11ece40f87b28ed7207c3b54749903e1d2237ec80b0df91d6640587588e63202c39847ad90364b8237ac81b0de91e6640d87ac82331e6408c47978f321e5a3bfc7990efd1d063cc87408fd31fac3f447d38fd61f4a3e5c7eb0f951ede3f587b68fc3201c3fd47b5900e1ed23ecc8070fe51f5e41087f88f1b1e343ec47c38f1a1f0a3cec7e10ffd1d5e3fe87d68ea71ff43a946f9903a1be2395c81d0f391c1640e875682331cac08c40118e0a0042380c70100211bfe37f80108dfb1bf400846f98df2004237ac6f5002101b6079805b00d91e9602f87a4a47f023c91f5235811e48d219ec08f0679140604885008173022c05c40b5811602d21e2c6b507890f1e35a83c68a070244281450581221412178c06705e10ca604783288643023c1904323811e0c8a192c08f064947de04791f6864f)) (q (ReplayFast.packedGroup 6 0x22144a18145092e37923fec0330ff91ce609594a6831b1ce40c65531854e0d94171552f8b0217aaa96c24f02f14fce23c850b09cd4cfe21d933f08694ab62a885e50c291a3609192ac87cf19dc32484f50cd90f7e01a93f2856b024403283e707be0ad4358848d005d1a2e34580e50d1954ae143840f0dde11b2677c04f01610536021814c92cb17042e285c719dd204e23b85370a2200fc94988130e3e060494c84b492a325944a885c3129125962e485bf12c954a606f80cd00d2018c0108013095e549e2bf84e2aa4b524435e54b18cae52c2a6ac0df01ba5352a8bc2052a2d548e29e94e6aa430844059551baa36205a232c46529d1547e38386c0aa3b037406684070735546e3f4862ca9f31f64a7c55198e4e139a3acc333054e0d6c40d951708821c7c3ac92ab28420b8c1d383cb0811545e1998098aa2b08fc0c455138b4e1604428551186120f1a9cac3830895087e10f86cea5cf08f497347d38fa64e52996c74327f94a1611880f326590fc60d780f3006a4a1218ac36106290aae04382ab0df10b2e165928306860fc2a78d50329e1543e031801d00261ad43598d7703a605d2a86c3cd0ff14cb60d492a9a55201ba04ec3330139118e231932c8e8306ec3a0944eaa170a9c17155098e161642a83c2650c5954162d888f6aa0700740098411082a05baa80c92b0706256aa7fc9a9070624d2a78c0cd002653c2172d2ab05c953f692a83aa9e3f3ec42878f1ea9f74aa496b54f9902a1aeaa7bd3970b29524e35a9492a9eb220c1328934a5cf0d9497354e981b60334a7454f3806649fa8a2d0d303524512a78c221016153be0d29048a9db13dc33654eb8cf602bc29854e983aa0a8295ed2bd0d81539e23d84e6a9cb228c46182c5132d538e40794e18eee0ea2a6fc2c50ca94d7e06d80cd03420a84a67400f801e000c9af54dd8e561c42a6dc595287b50f43e454cf80ca018ca6754d98e1e1e8425a535988ee4d627dbc06900c63edc32b8faea24b4b7c1c44f79a16a3de40d49124a9af019c032806329ae3cfc0d8902ca9af019c03181ad034e3caaa6ac6770d1d534e7ce81ab1e85533e82294cf1e5e019403194d183463d0aa67c065208a018c7b054cd803a004c0b8841302e9411682281a9035e40c2822d045034a4262a65c1a9229d532603280631e9a3dac0d18f38a98f01a48e654c58026007c33d82daa7bf10549ef54c38eee0eaaa49c4130d9d20eea49883aa983184437354bf80d2019403190d51f2e06a48a354bd80ce01941ce83eea977019403190d91f3606a48a554b980ce019421583e8a96f05049e946f78dee0b92a5ac6ab0d5e0af2a59c2a729630d9c17254af896e031c17247bd8ad24bf43de479f8a6a142c273849d0f3e1ec2975c37725d552b628f94ab88fe1402a54c6b70dc9529e2f18782a94b09041b48424a947123435841bd837a0662a50c127033d527e10a8178a93b09ac9c0549b852e15ec3225499882a089c115811d0f05525e2a98667091a140a4f6c9ed292e26f40a08adea92f04ec0a28a3893db27b454d813d176d52560328063052a076241dc83b109605144205493a92621840a0886ea92704f409d88b2a52301949485491a76e203a3e3c0970f8d488e3789222a91f1f343bf83aca91b0fe49f1543f8d6e10aca1f544da89a1dec1d652b98d9a1b1495c548b848e4fdaa44c6cd044e089402580b4a90f13dc29754858c9e144c3db87f4a9070c6c33754818d8a13c4296547f874205641e3547d882a19ec0578352a8f7101403f81dc8f8f08343e38596a5f7005c97d54798bb24ee2a3bc04f01711fae3f58802a77719449dd87f69d7b1ddc1d64e2d85a60f223a3c9211092233ca17831908321af4047808d101a1e0474c8e071c5a0f3c1b082ab046e1d1a18cc849285e035c047802505e23a647408e0706323af2a3ac5f30c5151ce3e785b4a8e304f4a23546f88321b92a36c40b078151ae1999002a8d304bc2c950eb812202342f64fd7a1d63f742858fd6a1d7143428790eaa8cf3f9c198910aa8cb0a5423954638aee191aa2ac091011619dca2a54618be619fc374545f892e193aa2ec4970b21516e34986749f77411481d82011f7551662e6945782825142a2ac5770a59514e0a2945187561dfca27c8190d7551363ec8650a897175c2d05449901e1af27f4c13b07553f96203840102dd2126424892090c7103c045808d10c521262038401109222b47f2886b02760eac3be87cb1fd223d4a20c84312013fa6a2388f89fcb22b4424808b011a103ca21828f120a480c4078777075604bc1144fc7858a47d245acfc71fca0f347f448718122023430185ec90c70a3c113484d8d5a0f1a421c091011a510241ec83d10c6210c0a2884c90c704f409d88b4907b20f4431814110e1511e2e08592a88b0eac3bf87cca887022c0468226a88316042f7543f8dde1b9aa1cc411287150ee206808b011e50eaa1ec7d90c9d50ee1c98352a8730b4c1aa543787a21aec15b8818a7571ad49d554358046005435a86b302ed50ce019806f258e1fcaa18c08b011a0a24113542f804603540cf542d8e16164a9e7c40d279d47ce8f986baa85741d488d8203202d49be9378188a853013c05a42b985720aec3585427a77a10540595425821a15fa37ac05f054e1bd229fc0890a7e1eb2a11c36504824a6a65bc58f0a16) (q (ReplayFast.packedGroup 6 0x2d542e089da97f72fec511818319355af624895d2ad774f9411256b9894e15dc38685a90b065ae436285310a52086c90d8640ad73191c31f821b2d6f486c29556b587360c4ab59c52901695ac615f8312ad5f18fc323860726f95ab628587bcad57060c86d56a9ad160f02b53c4912a495a962928644ad4700540ba962ead431354294569f8be65512b4ec0d30c315a6e2bb92f48af715ec2b980e6ad33296c2e38d0cad2f170c2e78a48ad2b060c70356938b8e298ab48c4a50b4d5a3e2e185c9168d51cea39880cad1b1244b11568b859e0b5c0175689857e48a2b43c5c319c5291e2e685bf148d5a1615f8650ad07106492556818f8a511ab3fc0ab045559f60a083aaa6270144989567b8052598ab3cc5bd28b959de0cc82f707dd59d61c19646ace74f44400565f87064794b2f8444ace30e0c75a566f8eee1cf2b36c4a72c4559ae2a88610ab4f15c4ad3458b805a162ab34c67d0d9d59960149664accf4cf425e5665805a162c15c5663844a089cb30c04b02e91f9e3f3870923c958e6b1c85ee8b331664360565f8e121e4ab2ec1270335596e1358626acb305d4b2256578fd220229b8c1d526e159563628472aca7034c30b56518aa2140ab27c8150fc2196ab26c55d0be61892191c2ad0645592e2f986e6ac93101c0f0564784d6112ab22c2250452040405a564387061c1ab20c54b2c7f13bc2945271a1b6460c7ce91ad20ea46fc1b283cd034a03d4938563d89b6077ab1dc19907d158e62a88616ac6f58dc4f585c717850c0e236830308dd58de2e785c313cd58d605a822aac67276c2e28b54ac63032c06a82a1288558be046808b045158b6a7f88a2ac57170c2e78a4aac5308941148101054156deadb852eac4f0e0c222432386d60c8ab12c48f005d588e0af85db0b515886145846eabf3057cafc561f88321ba2b0ec1450755586e1c186989b67025c6d956198dc634c2b0bc2bf254158562d385a1025e16eca285613858a503ab08c04b0161467e1328626a26f466c89b8621233d583e02581030161583605584ad0a61582e10a85a6ac130994ac25607812e0822b02c491025e169ab01c5db0b4558062dd85a2abff160402a95fd80a2169aafdc5c319b91c1e38386bcabdb0dfcaf655f9850e08aa2ccc80f0f8a1662afbc497276d57d62df8d14abe704f44fb47d78fae2032ad2d5a519d157c62e18bb0abdf038414c55ed84b2112aaf5c26504c227aaaf4c5bf1785579e16293baabcb013405c55e3852a190aaf0c2c50751528e24594a2abbf154c07355dd825e4e7aaedc6a70bd557662e18ad8abaf1724aeac4972ba7524435d55d18b924e7aae7c5490c7d573608280b2a09f12343265041857e0ea27e2d041209e08047e25509aa121aeaae5c4972b1d57260a294fcab8f1524281558f828a0eacac7877cab8b125ca9254db892e536aad1d5a31a75570e2df8aeaab8314642a485a10b06160428355bf89b653aaadec26504c2296aabec40d2af956ee69385c31a0d56e6ac486baab6f141c2a48530aaaf0244017816f2aad287e50f8ac6938309944e055b5895a4e2aad9c3fb07d156c69a28642ab5f00ac00d8174ab5b02bc20a95a0ab5716fc2e48d0cab5304bc1d555a78af2039aacec0212b3956962e18cdaab4716f468c52cda59a1aeaad0c5c9270e1b02acfc27901cd567606f8506a70f203c40b87c50fd24e1aacdc6ef0dc556662cb95978f961fd2acac5bf1a1d07d6125812303e9538ea7186c08ef31de41d5559388324e02ac8c2650419563e3e58596a91f523c2c9558da0f21a54839558b828a05044e355899d7a203aac3c0fd0ad5561622587918f221af2ac1c69d0d9d16662e48598ab0354e40ef557f8282283aabec39306ad55ee2548530a88b51149e955798b7e514aabbc5c928a555d6588814519fd55ce12180e6943f098c50f557184ca081a4d8c26b13614f1e132862d278e081aab7c07f03b155b61598371065155ae06880cf065200a40f95569823a05daab3c13b140955962de8c50aac7090c14f5561872a0d5aaadd55b0c3a188c72e555f86ea1a42aaec5c90b7a2f2aaadce590c423c223dec0f70f7952762e7949ca69301549a4551784a6067a37dc2390df54c5e07b931680eb03dc03a542381f2545a3cfc4790f3d4f9e07e93e68bfb017ca1144258a7217f21b1c36308494b161b292c4813b00f404e42ab80be0aaaaaac0372841506e1b6941aa6b700ec9ad532b81e24caa403c0fb100d1ffe07c87fea7e714d49f952ad849e4ab29e6c4132799119631d8464837b09140de52eb84a24baa9e4c40b2791554e1bc82f0887b095421e5427820a509a3fdc05d0ff51fce07587f2aa7f1bbca9f4739849e1ce219ec373067952360ae948ca47f19a491f51f786e247da1a1c6650a420d0caa995550169556602682daaaaf11fc2d355558032006c19180e50a051bde32b86f6aaa703440698323005a140aaa8c5592a9f0dd40735243a4860eaaaa6c5630c49552e1628650866f0b1419b5543aa861c2c8f45549858a47caaa3c5d70c7d55161478644aa870504a2355418bae4f0aa9fc42b29514b2608092c8a80b501433754078d36501c360553d8d5e0fbaa9dc1af006a4d32a9cc19d26360782a9bc105016d54d6196876eaa67154c1ba866b0d1d1bde00786f6a94f1bb437349438b7e16da442c8c51332) (ReplayFast.packedGroup 6 0x23723e9c91d0ace16dc3e948db8d3a103c37787d30d9d22d648e85670b6e1bbc34e86a711fa17acbb487d3922619e4447954912111966033806503fe081445a45b79206170c32c42e585ca249447b85b10fa616da3efc15f2c051f4e03487d28cb31a9c06f80cd00d2018c2dd89510e1a549c248952512d117fe2e185cf109d16de35b88f7108e060c46544718b9e5ce2172c2e5124910862ed93b885cb240c48e86a705ca10842dd85cf12a21874386884f01be033403284070afe4362210c6b711aa25ac37785f308821aeca1b8815101a10643f087810dd20f4c33f865905c209042a185ff08461e2c3ef42e58d6e159c481891d0b8617dc21088db0d7650dc407880d0eee1e041e9844106ca0ea421182a705ca1e1a210c9030bee24742e185670882019403186bb101a205c3c087e908420f4ca1b82e11af6514421180350f0e1c4c0398071035e03dc31644218b861aec40687cf0b6e203c3bb84411bfa019432b8e2100ca382c1d4842108e254c276ac0df01ba197c3474567916e240c2b388c7123a170c35d880f102a203438487811daa3b9c35b83d3114d3b9e3e785c30b6e1e043f785f50d6e229c45f88250cae22f4460864f0ca21a6434b804501fa5d5a76ac6b7114e01a42d8818310821f4e2038ec48acf247448188b70b86231c35b88a70d76205c3f4880d0f9e203c3e2806500c648ec420856711664f4c313812f04b25dba2b3c8b7123a240c2e188c70d6e229c35d880d0f9e48ec420856701be036c03385db232218449e185b989225d9a2b3c6b7114e22fc45b85c3104a019403185b909661aec40687d31daa3d3487c84db09aa230487b90ed0ace00e4bac4ed5830621042038ed48fa71f3c45f86570d6e229c36d86df0b6a0f3477345b98d6e229ca6386df2ee21f4c2dc577180d2060c1e68841080e46eaa63c06900ca43cca638183080e2102a39d4730d7537f603380651bf9388636e8e20aedf101c0eb576d89221574271576b90b6240c06d80cd00ca0074009888302de0a6c131813b205126a62b189a8aed3036c00e86cf081e07cabb3d52511795d962e492bcaec70a1cbb0c40703bd5d7e034806722fa16c48c2575d8d5a1a941f7575b9efa195c7cb4345806e1bd41a257598f025d5e1e887cf00ca018c2da85fd25fa35eabaac12f29f95d4e01b880d00e21f3c38787db0b6a150c2fd575189aa169a9f7d3ef00e15b7635986b10b360f1a7d1c5b11f4526164a8895d0b7a26123b0c2a70ec254c2a11c03b28450b2e36482caa7cf0d7c9f3436384720d8aaa2c0af26a553ee20996dca90f1bc4aa2409d81de02729adc677290d03b6076935a837b046c0de475981d61d62409c05d10254a1e02e9286a77f1bc49df54b181e653ea3c4c6570f1252c2ba7c03900dd0e3e1cb838f01cd5cce3769732ae9b175c32153cb88224f2aba5c6ed0c854e8e9ab86e890074e8c401574988221b3aba3c19f2e8b0e841e157438c121912ba0c74527f95cfe14b9734ae7b17642d1573ba6fe1af2224c38308915ce609d9450ae6f0dbca0b5735885e10b407355e38bb2578ab99c6030c895cc683a8f9d034a436a348c0e101c61a42b97c08b012214bab96c08d012217bab95c19107dd5ca635386a902595b461ff96d081ff03fc05a5727835e068c7a042f985f20fcab92c6ad0d4a0fb2b91c2ed05795c86207828f04555c7e12a843aae3b16042c28782ae3758bc0af9630ae33090c3c157178456089c08e93feae2b014c0ba5707874a1e0ab19c08d0f06036c01754d182be0a242ec864304461ce42d1546bac662d8a822d0451ec25344797519582b6015a8b7d19328d645aa8b6d19d235a0cbc80b500581225c1a7fdcffb232a402c198916e9ff73fec196833320093fee7fd832f22d95c4e0ae82a0ad9307bcb6457118c2e17b21b5c36b06de19bab87c36b06415c368ba9017066646b28d2c24b033140368d2900d066645c2b85c24b0246065ab84c24d0f055c1e23f802e9e6f3da48258f37035240d2b82c11303155c0e2e48a049ed33da47a581af21493da60d181a51ed15c061b98328adff122c280534387de4d0c1f5569d819e5a720e4c3eb03920fca0f5c1eb044a091409656fd89e614a2b28d6510bdd5bee0f685eaadf3436c7ce91ad23061fe48a650c7a16a431c19690ceadef0fbcb7ac1270d615bce8d69175065a4672b78c155005d5bbe1cf83a1005d5bae1d196eaada3019c06e96d0addb094c0ef56eb874a00ba7c7cf8f0b623d028d7d1851f3e46bc86e87f9229d5b9e1f796e707d55ba60f785eeadcf0dcc128843aadcb51fc1e3839f005d5b8e0b583c899af07b413c82249433286466b56e1a3ce00bc0ab85a2adbf02bc29656dd82ba0f22b6dc6af07d55b661448640adaf46fc8d6844322995b560f685ee823f047c09086b0ada7034c07182a0ab3f0e941f54285850a567ab68c06501b610ec1f456cf8146089ab66d37d01ce028ca4c56c98b1217aab62c6792445335eb628c9294335b242df96c90b9a2862522ccd70b7e173452256c1802600840318069095e138a976d2ed08dd28f6b608a3cad97171c51f56c99916171c50b4cd7946a171c66b56c799fe29bc2e08d22ad8b32742e08a26ad47008cb5156c3ad8616fc2e689d2ad872d1c2e389d0947b33742e38a3cad8316fc2e68a4aad734f14b5c56bf969a)))) (q (q (ReplayFast.packedGroup 6 0x10ac21390972661439e23d853d096d437612994a0a18f13942f450b5812e276a852c24f03e53cb6129819c8e6b1cd4b938f2ca12f0364421861887b30f841ec846881930d7c064504d845e422281bc08706b20cb4930502fa2fa0f348dd4fa789a6135c3234fa397760cec15e4f8fac5209141124cab82464692566c04902e928a62a784850979271e4e38cab1452098c56649c7938e2c0c1308a62938f09ac13289c68c4b151c29d862487a7017402f83d29ed713dc2f74f4d8c0617aa773c1412985388630095cf0bd1382e07a912500e137f60a094f69af7015416d4add823e05d24d4d6ef005e05441e149a382d64f8a49bc5510a0124b649689d70b92274249acb4d16c6172c4ed492d8b9e17345a4492bad865afa3f5c6970fd6193a47ed1e70b41237613f88db885211a241cc40b107122fe27f85e8916b570c56e48af8bba5b62436c3f524a520e61fa9334906b015480248338a3a4f02416c24303e520ae12392769053016c9714827847e16b4b8248258a864c723fdc53d08f612d215dc32506420aec33647f988b2113c36747d388ee163c24e47878cd6557a39ac1af035240ba396d141227a16c484b45b786fe5ac22b3c25908aa592c313425d91ee240c2b385b704ba060c42345c5a3060f348df45b78b86171442d425d84ba159c1e580dd00ce0194031801f1e9642fc86d840908820c2418690b5219e00dc1ad80f500e21c5c3b9838706560c84863425d8b76177c12e884110b61354a28812f2a25097612e88a8884703d4038425d924a159c2ef825d0dde060c35984232ed6103c36785b729ca19e44d145b7a776265a211c567124a177c12e86ef030616ec151890323d250dc40684190f9e1b9c2f9923a84bb060c2dd83cb1206036c066806700ca018c1508409299e42647a190b90b3e09ac12e826921a624d401c943706ca108c97e87868acf159c2f989030b6e211c48e85c523d2205c3f4965b11c516de49288cb07f652e22b3c9250e6a211c481872d11c6159c06680db05421f4c4818925108e16dc2e285f700d2018c00e80130ff216c40be8f65034a41240b781750b3e456c01c87fb01ea4b3448e47fb83fa01a40318f6501ba007c038870f0e221d0c93d871d03ca1e948809139042a0c847f8832b01311fe606680db054201946fb47d380d2019c03290950b6244b22dbc5b70e6b50fc46545b79206171406d80cd054216dc396c26b11c516de0348065214a16c48af4567908e249448e88a91206171435d88cb101e1ddc06d80cd287e0a84ad482e580ca5324172904d035240da172c1a5035e429a16fc4e30aba1af4916862885470b7c2db82df05ca1a9c48182a30ace53d2151c8c305ca240c16f85bb0d4e01a403280630e5a0a8c4b889850b8a1c3442d894103b204bc1d589a90efa1fa431485ad0b56427a396c2df0d4e159e4b885bb120626142e2937710b50b7e16f891c87af16c470342df85ca0b7c47143cf8bbe3cda16fc8f707ae240c135884712060b7c45482e507ae09ac2b389030bea1aec407877707520f2c41488190f2e20343c080dd01b601a403184350e5a0f3c222943706b6202c7d1472d84b2240ca28812f00ca018c0eb85f50d76203c3bb83a9008209b411a806900b2110c20d87ad0e1e01c41868f8e8acf232c35b96d110bd0f5e16f88a905ca240c35d88190f2e111c225835d048220a440b87e900c60164316853901fa1eb438794e328a201040388d811b1a53a46cf42df8ace0b9406f80db05be1adc30b893707961aec40c879700ce0194031872d088e111412c837f235e0f5c8c38fa70ff2439a396c06700ca10641ff83e885c303f422542df92061aec40b87e91056467c47b880d0f9e20543f0880f0f8a159c35382df117e218417087df11650b864538825233e068402c93d30c4e16442da85b304be09b402181850966052439688c10f5a1a0c170865a85bf23dc48186bb102e1fa440687cf101e1f143bb856705ca1a9c02c883928a20b7c48789570752164409c81470c4a16cc23b8537096e1e8c4c582c30df10b7e48188f70d4e0b942b386bb102e1fa441c9451101a1f3c40787c50fde016416f882711a6189c2c88139028e16d42d984770ff61cd437c87d311b10b7e48188f71056159c35d88170fd25144097880d0f9e1e0440787c50eee019c03280630752010443686270b2204e431285b304b2097c136849108ee157425981d7061a0b7c1e784431cf90b7e3d9805905c20b7c93c8083011220cc41b88350a2a48c4416486d8d4e0b942b388f1107301940318838905723dc2b3890305ca1a9c0328063115e20ac49588398bb64ddc151925728a120ae41588af0d76205c3f4880d0f9e203c3e287ef034201649e997650b2204e43128145028e16d42d9823108ee03ec1378751125a1bf43e9c2c30ca1196686e94cb1f3d159e17285670cb210243e9935f109d1f4e2b3812f28a222da32cc6b712e9159e17280cd01b60a8448180df00d2019c03280630ace1adc4d089370c2e231c41c885f04d6429c89991611ed64b340be84b1034a03d41a295b88acf240c42386bb101a1f3c91d88ca85cb24941728567123a1a7448180df01b61bbc2db88b50c221b7c46d87d32ed21adc35386590bde13dc48946598d76205c3f480cd002602cc312862711ba514432c886d0ac621fa46ec8d10ac6) (ReplayFast.packedGroup 6 0x7fe0fe81ff101214249aa89468fa71c3c38887a10e561f4c77487fb1dd51f4e2c787d3093a11e477949479c6235f4719804310eb1f4ca6e80729013041436586c92a6e02cc195834f00624f947188e271c4a0a9c40480731af9202638787170f421dcc40487fb1c6a54cc3c48e3a8bab01fc0a1812f0b7607841ff80ed061a07d40ec81a10d66138c2ea82530ffa4bec0cf48099d5a38cc3b793e11db51ff63db85090a3e1ff46c38d9b1b2e364c7b386230a6e482c3fd47fd806a01cc38787a10ffa1fec77a86230a6a1ef23fecef31dfa188c29b87bc8f6f013c3598e4f1afe00d4039870f0f421fec23a814b1ca51756361864703fa2b0c5ca82652ab639520fac5bb025e076436186c909821314323851303ea28a429445138d42489c9f28a290bdd07d60fe86a10a2617a40fa85d503fe080c6be8e351c6e38e471880350a725ab22eac6a10bd21acc7268e53196e3952289c1fd0d4221d490342038c3e188c783414b8a3e12ba076c1a100fe050c09785bb03c20ffc289803500e61c543ab87110e3a1c3c3d080ed0d9608ac0ec8309061a052c9f2820282971b2c3648357006a1acc35a814b0b1e174c5498adf1f8e29ea0a5c14b0f6e03ac2ea47b79b82371426087fb1b85175604d92bf0ba9052e7378e6b0ff613040a545d59d563abc26884c10ff6143477a45138d9604bc11586b30d9235fc6ba8309061a08146c183571b0e0ccc5408a870baa29ea0a5cdc31cda4afc75640ed89ca050c097807f0b7607841ff81d927ca068401a80730e221cbc38e86cb028604bc115807f0b760784361820301da04540a4814b2622191c2ae894701d61ff404d85130f6e1fd440494df160e4794563494789a237020a5c1430406068401a80730e221cbc03f812f0b76078438e80ed022a0524365822b0296163c4a38af31b8236b4268822f262e371a579c7fd058a252e1848d5e928f5c1458440ed9c4636ac184830d01da38941998e28829700d403987110e5e052c08a8d5a88eb1fec23a847f096a14dc77e487385e20c4a3eac4c11b21050e0a187d510e6251c12c869d0d861acc6458ce10d7a20643cb844708321b9c671494782861f54ad486cb0d661b2435a8249128e322c6708cdb17623f1c950968f057e252c14f810115b304241ab494b8d6633844a482590d3a1b2c36186c90d7a20643cb844b088e338c1bf8419069e1b941ba85590509251e0a187d510e7172462847d58d6633646898d0d0bab163ca92414380fe06842dd86b30d6a186c144887301ca1f5431b8af509c617542e88757097a2bcc66d8bb115b2252c4a38475028604d437f82c323e922e607b974e8bab01fc57a82890c3606842c78d91006a01cc38a87571172175257ac49105121acc57988b92a4a336a579c6b515e522e6a9286b52da22f123eac5bb0d8618fc26885bb0d8618fc2bb887301ca0a2403f81a10d421f542c78d911dde131401a8ee900e6150c38787a10e661fec25a88271dd611d4706850110eb4d542f547d58b761b0c31f82890c3601fc0d086b30d6a17443ea87570f421c542628ce119b62ec456c814300e654946c988251b4121ce2dd828910e60a0445c88750502580c03f863709c615540738027097922e62dd828910e60a04b01869f0d661b2443a96db26ca447c28f85590c0e19b466e8af50d6a05145e3487590e61b0c35986b50c7e47ac45c8875028a2532b6dd60305020a24439869f0d9218dcb6d80e70aa21564303866d1a415b6e01396da95e72f2c3598ce1028a2bcab9bc95112e12b9e35a84091d7d2a8e5738141154520f609786cb0d661ad4b17883c94bf17242e68a5eae4f0a1cb2457058d662b7c2e48afaadb71acc3648015012214b425756d1828a2bb2b5fd04703c207641ff93e4acb71734524564b828229bab01c6c32b9f15f4ae1c2930c8d56a635989730b922532aafc0430fa52f0e35080d92e5a18425cac6b30d6a2bac5e1814519b121ce35986b5129221cc0a288b695871acc35a8c8b172a0514561552d8b5e16b477c40c981fa0322a93c6b323fd544e2198198a9f3122c2f08506a9d3047c01754d38d66532e1f583ef04a25bdc0cc54c98dde1034215936ca98f17bca9685e8a8df0e0c34c84450cfe51baa5cd4f90ca94f0602580b8a66b0afc8fa52fd8ab25cda971c5d7095d49de0198828a4af08dc117823b214d017602d805c9ecf03d407c80fd1ecd017602e80611e8d206e221835d1035461e3668226a1ef43dc96b40ff8d661b3a023c04701fd458602985a0a07f40fc8b09186a477012c9de522d823a04842f551af87ee4cd2823c6cb044940fe1029186a07b1a9cb6d46f78a8a1bda81cc0eb00e13f16345868f0ab21b9a7dfc37506513ef637797350dcd3ee631f810b0c85080e1018e23040a36aa101c20303fe36b2456c8f5028a22b2100cfc51f723ef41538fbf0f1240f410090469f7f4124100903e8f1315143c44fbda07208048214fb99f7a3ee47df91a58a8a0a9c3c4c4770f11461e7f681ff1fcd458610190fc918b200c34d48a59332229416288c4a2bf534c0d981a921b53d067a081b30352433a7a0cf4103563e428adc02902dd062e08b818aa2831344323513d823e05ba89cc40f044d0ae615c8320a24b09343985101846206a403650f9857248d287bd2df070d422e119908aa1db0d943d6509784a6)) (q (ReplayFast.packedGroup 6 0x57be1cc8472a1d305a42cf9624835706a40d58f20a1872a843269241003205ba853c58109ee531c2d34fab8dde11b423592fd0dc915062a090a69f533eac2868fa8a15b3f5c8744f7781263c448568333218500fe019803d007e3dda5dcc019005205c251dc0d12bdd27be1de93fe937f26fc51d813d028a27ba51dca3b02762ee2bbdc101016d4b8697086e6a40f481c27197798a921402bbbc36523fd53667e5853729b15dd6113804b04495dce9ae87faaee3091c14f80d108695dbe06580d5053d388e20281650b461abc2c185851c45573602595ccaed70404bb4c04b016559be09d81b52cde0eaaa56c67306aa154ca5657678cf20e6abacc6052df553b633b94eca3db1a748f65757805a0c84193837507cd5d3e3259586ae931014a7d57318ac61a5ab88c4112dde0f1ab82c4ad0b4d4ec620593b0ae070e741fc816107894aee36081b50e7e205a66cc41105a646ba1fac40b073a20e41fa92bb08d52b6e1499350954300ac00d816e952f2a5c09e814115412a5e572813b177925964b28adb02762eca4b2c13d02822a5a2e5c9650b9617342e78cd8abbf024403383792bbd5056048855128295bd636286cd08d5172e4b285cb1a255b7e2bb85308b9725942e58ce0adb7436483981a51f3528de51b8a61148216f4527566b849e59aa523d731148e40c40d88f42948f06b40d38f2e946f5c0c5238a36ada31a9c35783eca73b1bc4207939c9ecf457c7b356bf8d6a5d22b5dc4a70b514de62099378ac9719e433655f38b7e5172ad4d6bb03ad562e12a8616ab0f13dc992555b8d8a54b6294852f29f3041405854dd8cf65b7aa58c6ad0d4a0faaa0cc53904821eb240dc37b28310816102881aa8b7103c237543986de0e6a999c0fb266521b6205886ca8671a2c34985530ce5502e28e80b6a7db147ca144c8b8b86172464553e980723f2a171c1c70331000e02d87ad253620a4002870f2556000c96c818305c540fe01b80710e1e1d8c9f442df85be00dc81f536d87fe11a298bc67906ad49b6086926ca62319ac7df52af879a0b8a953c5eb0a0d487e36d86b0831f063c90f87faa51300e43de52878a760da494d44b78a8a195c25b526d86de4aba913c0f3036601ba905c3cd2a6147fe07b8828a28b1784a0294f8a23f155c25e50af84a2067a853c47909cd420e34a9586a0ff0494b7a503fa4da01c27e8c48327d9003600682e2897312e432b87a924d252ca7e5c0f700e13f0e2a894f89f83064c1f64fbb81fa3e561b386f68973195c23b854509713e3620a80a304553dc61e0925300a205c23ebc5cd0b9e33a232ec6bd0fae19727b7d03f1f751876851861d214d3d9e8a68f61035a426278ace711cd614446d84f1381e64a9a788cf1106620cb47e84f119f960cbc8574f079b0e110c6c74efd99262b2c0a28ba0926b24b449a4ef59c62290a4e4c9c91dea29ec0a08a749deb04ec09e8b16939327444d7814513913bbe8a28f949dd7502c83f4eb19d62420c2878fc29d6314442858fc09c7739cc6fc8e6d1c76375a757c113250d38ee2d780ec80ab01542574e3781d650ca71ac04b02ed052e02786b308fe052a719c2a725892b867078ef71bce54b40764a9d8502190a4dfc9bf15c2050454e4e31ab1657cc55246158c2a2f1c0734e29a756103c0b94e23ad160f124b3c16b082658ba4a9c15d2c5d25364a685bf0b92259a4a6c94d0b86254a706c5630c5937162df85929b57022c04794389b37022c04691389afb175c2d14d5b81ae035421f8318996f022c047928097971aac3394bc781b20354048808d2e212e56045808f0d8a1b1c1aa46fb822e1bea57ac331065e4152579c67b23fd2b7e045808d081e0a1c1134ac38d2619c2540c41528851ff63fe8a811e220cb478a4a81865e0cc47b849e781ae03543a38434928f036406b8091011e516a404c40d26d91ff67898f6f06663e323eac2d329f51f4e01585870f6f17bc85285e88f3713bc30085e88f1b0d5408180b28f131044169834e8eaf04d41d547558c0219122eac5532629174e35986b517c2592c67f45d189e219b2260c6b30d6a234c4228141114d11d607b80f51d610b9e15383a885bf0a9c17342038aa2156433641f589be191a076c0ed03ea080c0a08a0684071ad45e586b503ff17344f341f58d6630d20a1c28f0c8503b607684071acd03b62dd812f00fe050c0f0830901da00d40208d8281db01fc2dd81a1028604bc0ec81e107fe50bc07682ff06120c340fa81ff05be080c27186b3009e1ff425787b70982188c77a8d9b08ea144e9448072898301fc2dd81a1028604bc0ec81e107fe50bc07682ff06120c340fa81ff0d86191c09796bf1729080e2dd86c30c8e130428987d51c9a39ac7778203046a52c216fc5bb0d86191c09781d90d6612442c784e30a263364101c5bb2ab6080c72a41ff820a131426882df008607fa16fcd911c9a3a147558ee901e60d6c37b953b1de24c1c76c41ff9ad6163c082847703fe142428e849d0fa61e6c03987a10ff6365a0ffc1ff00e635fc6c28d831b0e0a9c3c480f91b4a4c1c2a68d8f0afe08cc221861b04de17443c6875483ff1c3c38a87a10eae4c742e885330c3615fa0fac07f025e16ec0a181e101da0c3418482ff07fe07640d081f50baa13440ff8e4f1c9a35fc2c7804300e61c3c38a87a10eae20942e882df0ba5) (q (ReplayFast.packedGroup 6 0x1cf24fdd3e3025e096487089fb304e1aec40b873f036a060c47b49fb83424f8c097825921c2238c033806513f60fa420c9381304f17342e3894893f7234c4fd939ea7c7036c06681a10532104c150806500c6291c9f183c30c6618ec35492e1124943860d080db019a019403190e105420a642eb816b148d438647180df01b6019c03280631ece533ca5f85d702d6240c135909921c225c40c185b111be19641f494bd0dbe185a870c065120609ac84c80631ece16eca5f80672f16609487086bb102e1fa446a88650b62496ac12c3cd2701608e0b584130b4e608635783c2b03f019c03290e1ab260fa2868c28922f13bbe03280631ddd40be868806900ce40bc1e685af2305434603290e121a216bc8df50e180d2019c032902f21c116de0338063101e20543f787090ca216dc34c581d8cae43c2c0dd4ed0d564e6ac0cc5bf0b215b3e14596ceb02f101c2ed9810b02b15442a9959ab0275cd47d55781880e5e02c08c06300ca07729e4c1652792603e35785a2b01b19b4339837505715e0e9f29782b0174ee462a580984ce4b3407a81baad1f04f46e24b49ad1e2d442df8b48aae70234ab958078d8618fa064c53b019146ae8d5901501fa401a8d5c0ef01e246aac02c6c30d9611cac01c4352b3610fac00c5e10aa25bfabffc0d50875063e2d8818e946f175c2d44785a3ce169a1b1c5cb146d079e11c83630f0a1d140f357fdaffa184287ac6b1215b16242c3802e9fb7476c34a91ac9faf3f5c8568fdb0a2243d292bc67b2dbd441e0bd823124ae08fc88357fd8c321bb437257fb880611a28d1c0870112468a8efc5370a7614d48ef57f98a761a542b651b78c8e092431f51b38b3a485a87fc6ed294e190cb7b863e9a2334446a08d230b7a33fa84dd1b70b6246ca845c6790c960c743375085a10a08dc118823d21fd4216842822f0472426a842d08b21095fde8f1866ead9701c481c80351b4d38b62088e2cac0716fcb655361ac064d84949418d847a0f340c692aeaaa3023caa8481f810a207a1a1c343043d5fd601b87bcafe709349a757f181d61bdabf7c6490c965daab26d2312c9a4e6aa74c063009253a2bf5c3e12f0d30165e685bf1781300632484ff0ce92ffe27e97ea93fb2a5c4e1814513e5198e35586630bdd27ee4fd8bff13fe16fc4fe4bff8b82173460249fb93f62ffc2e38c00afdb16042c48170a10714ec8414af595ea369abf5c6010bd95fa6122819ea5fb1b9497e86e6adfb1284b7e57e7810e0d6494d4513a63a00e428957e587ee4f8abf1c6af0b061614b459378afc314b4677ccef0a515f7e18e864b2e455f7635b8603294d5f6e2c2816eafb30e948fc57d78bb65aeabeac31d0c960af2be9c5db27892c0e2b1869a95d32c0c2e48ae8afa3154c2804ef5848e4b82718ce311dea2ba409d8bc0a2f3004c00e806322f15f3e5c78ac1028a31128bcc17703b928d616682d5005d27a615482a722f125964b28a35028a27a2ab3d7cf2ace277abe7c13b027a2dfa551cfb90532190a4fac9f5154604f409d8bbe93eb29044e2814513e95f36a928c60af97308c2e48c28af9313dc29657c789b614a2be2cccd15ae55dc65f4bd597aa2a6c1328b9aaf8709ac1308ab6aacf559c55881411365559e0a29566af832e2455d8145187d5efe17e956d06995ef618991e306992bfe4e08ca715fe098452e57bba92e17a29d2c1e327495e7e09290aeaed7054c0b1802eadef042cbcf52af86ca4aba3e9c4f30fa5588620796209e2708c4789532f84924cbab5cc5d72d71578e37895e282871bc40a14adb8afa2b6ab01c53726390b8e12282e28fab10143ea54c987f653225e1c0d5178540e6019903890571774b01436d86da20aa419c54910651e1e2a98786904f069c41348258b56209246ec3fd11b9092e10d976a83f7092c0fd48858d6a2212b35c3a52ded4efe2ec93be80eb06cc03a549b8de2526aaa7c66d0ce6155caa75521820254829a5c5e52cd5494602892508e6f05bc0b980532785062e11b818a801b1cdc955800d26955ee622684570d9d486e2f2921a903b0d9c40e553d8d4e54f2564c4df09b253aa4e0c9c104c609ac56449c19382288abdbc3810d061a62bdac37f0aba1a6ab3cd6792f67565ca2f47e78fce18b26eac13d1ba95ec61fd8faaaf5f060c95d57ad881e5eae1cc828b08e53eae3778faaa87b50f42c8476984921da2bd4c5810fbd5286a50931b0b454f5e378840f27ae4e72bd3c4a30b414dde2ec9376af4b0bbc3475409a8121af2bd1c13d273d5e8607a927eaf3f153440d56ab8b8e5aaabced5df07d15e6e21894a88f8f125c09e87c6a363468480c832f236153ce041805b01d653cabccc129105920762a2865710390fe61fc89a902c2494abcbc4f70d8a19cc33886ab0dae17a2bcac60d0bda17a412686a70dd51cc639885ecaf275e44073860d1f795e4630586872b35544e35b83eb2a260fbabc7c4f7298e16240b8805300964d6a671cce30b9a2942bc6c6730cda4eae1ba86929eef1bc49d54f119eee3c447e7566f830659babc5d129217206a47be578986265e1e1bb82f0af0b0a748225783808e075a1fac42b07e93eae7d586e6af030a44af74b55af0217242de8b54a8eb19fc34a9474af035a3c5a65475a8ea1baa401c8030d2d5dfe16294e0aefb561c3558f6aac4b45a48b883cd2161) (ReplayFast.packedGroup 6 0x4f0c45d45978b2e002c06d80cd03aa073414f8659277228dc248897d2a4a2422391c64f131519660c688f08b2f1c8c2cb818d11c6019403188f10bb6057c0ec82592b09165e0c688e30cb21fb40af97a92c5a165c1c188988fdb540444a46598016101432c8723831a2574bd4897c8cb30dfc383818d11c6019435e880f102a205c3bb87090fd21fb41d58723025e16ec2cb956f0cb20964144893b2e76240c1518925083251d4b9847ed917a22cc3c7d68d2a491c8e35e88170fd2203c3bb870700ca0eac09785970cb2255449d85db2ade09641448e0d12051966a9284912c4623c22cbc95b1326176cb5385a8831b238c391818d06fe165c3c786590d7a203c3bb87ed104620dc4c995492bee2284383893e906f238c1bf838312121af440795f7111e1c1c474482386fe230445e83832bee22244588707882a1c1a3f6c06500c616ec2e485bf12060a240ec812f075622da3c7c3090015165e0c6837f0e461634005859703aa0a24a7f88a306121cb620a87072a51165e0c6865906fe1c8c005806500c653fc46188a3061210544cb859703b204bc1d5877b0fb2517c4a08707815e19ec1ab45978bba074c4b8890327be59e44a0418d801610140c687230016165c481878f03a60754383872d128259e44cb472da7be230c4cb94e527751c1e00588cb031a1c8c2cb878f03aa240c2c68985271220343e784db061a1cb42da88e300ce1c1c1e68e7c8f1f16344c2800b061a3ad22cbc2890bba018c03281d9025e01a42cb85772d36138c3768491135616fca7b45978b2e4e84461459787561df43e593a10b2e250424b8996831b25c439181a10016238c03380650e9a16ec2ee81d303aa1afc481896f101e20643f78797118a158c49c93df12d2547444b86510582111473e818d1c051d364b789690e5f01a403195252eda2312396c06900ca17cc396862121364332391c00b080a247439186bd101e1ddc3e283ab1b8a22da391c867028a22a232cc405001517062df950880df203c3e2806900c6138c248981911a601bc47045b78bb60594c08414985a60c4a0a3d3c310a1002e00585c1108d002e005814711e2036c066806500c6176cc0881df02be0a7a0a3c5dd3022051c0a481651151052600588f0828f24742ee9755302101be37695470c06235a005c91d0b82211c00589030bba604409793a111ed002e00585c100ca018c2e4806f028e09640a485b3abba075a0a4c841297a1adc42f414780ca019c03783e90832172432c406f91ee172430d858d0b82037406d806500c61aec40787c50b2604bc037825903ae21142ef90db086a40ba037c5c90d76203c3e285930b22010c248812f102e1fa430d800b0b1a170406d80cd00d2019403197650c5a1d342ae88b909c61c442ef872f03ae0a7c0fe932b0292044c08a8fd304224222005c5c111c601940318059074e1e3c0978147027216cc48182a3104607740eb85bb04b224943f685f3123a607c35d92cd101e205c40c87b30f8a1fa43cb862d088e14e407e841904820d74375867f0e461d342c8806f0e1e1c443d6872b001620dc9b785b7093d1c8e032806300b220c446a87231e86111c225841b2f411fb603380630c4e1f8c3f687770f2e112c1bf96b10751208e1d3825c8b67051c0a2812f00ce019430d89fb0b76177442d884f0d7620643cb85b30be61d3493888232ebe42e2411c06f0e2a1d4c411806900ca4384062854304e243548688446a4e303cc07a92cca1c301bc38a87130ea617f4223823504e11d36034806500c63d0c2d88f968b6716ec35d88190f2e20343e7861b00c616cc2da874d088e111411880f904e21d44389806f1b191d36411861b00ce01940318059083208f486883e91efa5d7c42286330c5e106c894918101e614dc3a649fb8c36604442d89fb109d4346033806508320f341f4884493f7019403185bf0d76436c7ce88190f2e27ec11880f3255127ee033806500c64b34223837f083249c23c7c3a70b1a170400e80130f1e4344ae8890313f6213c0ba85bf20e927ee032806313f543462e0878f074e1634032806312e2216c0ef91790512261476849fba1a2077a3c7c5bb273e25c442d85dd288a240a2e0c8e300d20194031801d002606842e0878f0b1a05d4523904526be18cc4fd88c312e20504818906f0b6241da4fdc06500c6004c0d0801d0b1a05d452385bb21c2515c03180650026068400e858d02ea411412c806713f5438603280630026068400e858d02ea291c2dd86bf101e1ddcb3e9695116d1e3e2e081a111c6036c034806700ca018c00e8013123a1e3c4598175105e291c8228259254a5b6c4a491e9101e20643bb8797088e10641f488d30756060c20e813f21aa3d0c85c85372eed1e3e48e85c10342238c0328063129e291c097878f29fa5aac45b478f80ca018c523812f22be019c032878f13f7229c45b83e923d210649bf478f8756019c032877f0eee20643c791e9088e235420c83e8929f175c12e47958b8a436a32cd38111c5170687085c113f6258432c85f3034201940318f670f2a177a32cc06500c63d9c0d086590bbe180c4a749fb923a170403280631ece16ec35d880f0f8a51a4a6747958dda1cf626d86448b8327ec4b890e113f625749f1812f04b2238c03380650b82060c46f83e908321e543e594468b83170412c81b52d02))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c164417d923a08042dd88e3001e1aec40c8797102e1cfc40a870900ce019403181311e7e01a485d800303fa063406d80cd00b2004c84a81b505424a9431980350c3642f48608fcb01ee14dc38787110e321ef438e87c30a1215b49ca80992f6e3f3440f9521210d003e033806500c604c479f8069217608042dd818d01b6033402c890f037205f484a880f102e0a8495287c50e7e175c85e81b512ae03dc29b80350266003c9f784770b2106e6033806500c604c479f80692176238c48e82010b760634005801d04d6099c12d81af120640b42eb89ef12d642acba986ba826304c4486417d923a4dcc100413191c6247410085bb0016037c06e806900ca018c35d88170e7e04c412c826b120605f47a381b70cae04bc7a784db061a1cd434984430dda3d141a5864482fb0804471813104d6240c2eb825b04ce0964005891d0b761aec40787ef031a01a4032801d035e05f40dc803700720c5481989ef21650c56259865312d106e610089030bae24742dd88e30d762054384800303fa01c438887190e3a1c143e1834303720c5423284b312ea258c26d973288cb0634005806900ca0074009903313de05d485983a728410c561008903123a16ec47186bb102a1c24066806900ca004c19580b50a1215dc18a90ef0a76586c2b74343813201a40328e11062b195c259961b12dd06e603480651fb214dc26d8fdc82fb240c10085d7123a16ec35d880f0f8a1fbc0be80370072194c10085bb0b2a25520bec201123a16ec35d880d0f9e01c438787db02fa20a441885fb0b6905f6100891d0b76238c35d88190f2e0d941ad84448263247410085bb11c61aec40c8797102e1cfc40a8709000607f40c680db019a01a40328059002606d40dc80350262427c15092a50c66186c87790f301ee14e47e587bd0e1e1c4438c85090e3a1f0c2b6939501325edc7ec881f2a424232098c20101b6063448e85bb0d76205c39f81b9036a00d432b813102fa4a9403284d51c2e036c0c680cd0016247410085bb11c61aec40b873f037206d401a8657026205f4150861b0c66119495288190f2e2054384800303fa019400980f70a6e3f2c3de870f0e221c6428487630e3a1f0c2b6939501325edc18a8fd72a420e141a191fe870b0224042908e8687247410085bb11c60194ac99090862b0c5403283851c3e3f841a190c8870b019476a95331f9e37fc10f417d8402063406f80dd00ca008485484db09aa428c84e85370bbe186c3de85090a16428434997330a0104c6100818d01b6033403285d7054237da001c867031a211c001820101b603340c68299003a004c0b888e30b76002c034806700ca018c130838512ae20bc4ae894902fa425479d909f205249c42588131068a0c24849417d91c647a440b873f12ae20bc0c6801d002605c406d80cd053208042dd800b00d2019c031818302fa234c1fb88b3107656e4c048f27208641242588344870b238c130800301b603340c68299003a004c0b88dd4800708042eb8903031a253c06d80cd0532002c03283f70006237c42d897129ea060c6fb4003840206344a7800b07ee232c0c680db019a0a6443382010b76238c2eb89030d76205c3f4880f0e924dac132919f27024b34316841d083603f429c806900ce01940318e411ca237dc0018d8085bf1abc2d3420191c6002c100899d031a0c2442a899f0e4615744b591e90b8e231440a881707020e1438487e90d2e0b7c447888913410b7e034806500c60b7c7d785b11e950b7e034806700ca22c48c590f122ee060c16f48b180ce019437b85b1217d223e034806700c63ed48c886f723c122262ae818d10aa238c2f988371206180c4bc483784d618aa391c06900c6138c24886bd101e1fbc391820184022472396d38d09c50806100818d10a608044c9800b0d7a20643cb830d106e266c396889a906f238c032806307063d049ca472d80160c2435e88150e12203c3e2818d01b6033444789550b9a1cb445882990e0e5b042ae86970cfe20dc4b48889034a3712458c6ed12ee180c321472d831a036c066806500c6007400982a10e5a05c479b488f91c6063400580db019a019403189690b8e223c48182a104ba09ac7b483f72f5e2362447c18d111e1bb4aa3860312ed223e35984d1146e266ca81898f0cf24c2221dc5c712d1080648c88e300161af440787ef031a01a403186510c9e0114248820108120e9c39783850706138c2ae8803124a223c21d8846911f19fc033888900e21c4438295551d1d222603380631f6e3e1a41bc06900ce0194c0e90be8877173c48185c70dda225c4b686792d7d0806471800b0d7a203c3f7864f0922194403480630e5e138c1c1855d07ee200c33f8201031a0972100c06900c6138c3f7818d01be037406d80cd00ce0194010801d002615dc10086b32786168451b85010d4e1aac357816f07e610ec37686e3265e20dca7880b50c6a19e4489483781b600743c19499230e19b444f420184022584a2f89448403004c0c6801d02ea036c066806900ce1adc37686e3265e180c3c18823107602cc100886690470894a138222831b002c1ff818c8fdb19fcb0d46598b864af22cbd40f1315063600583090b2e0634478800b080a019403185db03b204bc32c88c3132e0eac3bd87d90c9e25f424893c28cb31af440787ef0eee0eac45e864f0922) (ReplayFast.packedGroup 6 0x19444aa41498c7a11ca004c43b00122474001806700c610040a4831303020d0c15f8465027e1aec40787ef0f8a165c32885988b7319dc7bb459990a62554b47896888cb000c20586f108e609641a1806900ca018c2eb84e30922129ca07889b10a624ec43d8a47012e04bc106874b102247a44b4443b80122474001806900ce018c481843b09c612442008313057e119425393c90bfe019403186bb101e205c3f787e90caa264c429893b22be3832232c90308ca166442589550b9e52e22ccc5c92a11119600184011206019403181dd025e11942e4859888cb25544a891f288771354004891d0006019c031843b08060c4c2dd84648b2f194443d44658d76203c3f782bf0ca2242221dc5bb0bbe018c48180030012102c48e80db019a019c009840102920c4cc1182bf053602c423986c50dde14c442f86bb08ca52ec40785630fde194449d4009923a000c004843b07f6229c35e880f101a1f143e785b9080e17e442085970bbd16e603480630b72138a2cbc0030de216ec2fc88b3116e5a3c0c188612d3e16d221dc06700c60c4c15f91f5117906e68fa88d88013247400481b900c601a427186bd101e1ddc2cb843b094e18bc38382bf29c118be001806700c6004c00f82db0626101c2fd95e1112a173441f443b8b2e018c03484e309221af440787ef0006019c009801f2d8218c416d95250626101c21d88528b2f018c03484e309221af440787ef0b2e5b0431786318c9e1acc001899b244a19e44c7462f81ba0334009801f05b602d4a92889b06423fea2cbc06300d2138c24886bd101e1ddc3f7800300ce004c00f84a70b2e0b6c18984070c9e17ee2fd89548b2f01a4033870729ba51f415f83092a66165c8e591830cae476a004c91d0b7617e426a88f10d7a203c0dc87770006019c0318013003e002447494eb05b60c4c20381d90bf759f442941d9abc22264918889e801357dc0ec82bf00110766001806700c60c4c203945710a506e635e880f0eee219c1d48fe92c3a0eac15f812f0bf617e49dc88510bf2019403181b903ba249415181d88bf7000c03380631096101c18945f98bb6253a2cac003003a004c7f2456fb01e0f0a258c003003a004c378834302ee05c4205946488cb0afc8f9899286871bc4207929c828f01940318f67028d0c5616f83c683b3000c37780df01b6019403181d92772114ca6042e780ca018c00e801302ee075c12e42e5930a5cda0bfc17f048250da164c56524f109de33c866e84e706a40d18d76840304f4a6d41b980061774a4a40bd84ee02f4139418d8d664c220c0c00300ca018c14a85dd2ec10526001806700c60e4c0a4417d80060194031829503bd04fec13884f0b7e212a007c06729ae4182005c16b0b4d00268fa89088007063442388f70402000c2eb88f1123a08042dd86bb101e1f14004800b0346511a005c00b040216ec48e80030d76205c39f880f0eee175c004817d030606e446983f71166003c09f81bb006e0eba007c00f11c6002c10085bb123a000c35d88190f2e175c0dc800902fa060c46983f71166111c407877705ce4abc93d870f0896108c0c041b9801205f448e82010b76000c35d880f0f8a511c0d2818180d2018c6c08d950c6616c46d1417d840216ec48e80030d76203c3bb85d7129205f4b3e88b6826349ec38784228007238c481826b01b6063406682a10012000c1008131030201a403194ef1ec9060648188e304d6063412e8201000604c40be80090826036c2ef9629019a0a8406f85b105ca18442f1975082fb003c004891d040216ec00588e307ee609446a400f8012000c100818d11c6036c066806700c6003c48182a104d63d7c0d290430263177c0b5825c801f080426d82010012003c2eb861b123a16ec471806900ce018c09881a304b606a47c0817d0b6225249cb81b882fb018c0338009026206a40c6800b0402175c0d18f2b299a3e14a8788e304ce096400780030c36037c06680211f1218c4367817d1f06060428485030a0219e42f294888303019c03182011f1218c43678f831daa3e2c30d85690f821e74033806300160c347bd835f0d2a1a120bec06700d2018c7c0817d0ad21eec393952282fb019c03180210026142428584af1efd04c61008009001e000c2eb861b123a063400588e300ce00740be82c9062a06940989131208644cc71f80f7299a27bc31886cf224200dc3de8fcb0a121c3c38c87a10f8615b4232912f0ff606041a1446581be0374066806700423b5428191352ece1a5489343438112439c41483810d065022098c1fd00ce18cc831820f0436443c800823702610c5603380631ebe18cc7c442c9aa0a00220dcc5f90fba4a6498e859482fb07f4034806700c63e0489681a50c66417c8c6820f043608fc8868ffd0263045c81c928d0e1d003e034806700c6003c09885370a723e048c681a90c6644b2098c06900ce018c7c291890352150c8988633231d003e0c680db00d2019c952862f001e06a489685432265003e034806700c63e242a18f8080130804471806900ce019409890bb02fa09ac48180090a8614dc860862f21790026033806500c604c479f800b11c605f4133818d003a080413589030bae06bc81689ef215600dc03887190f861c44382801302ea0e9c12d891d0b76003c35d88150e12136c85e856d2f6e0c3441490b70012)) (q (ReplayFast.packedGroup 6 0x392c1e684c0803f004c35a800900060e4c00f82db007e07f4220806700c601a206dc009061a036a034ce3f1b0a398401b910080b301a4033806500c601647098df51ba2383c6bc8e09011214f40798035035e08cc93f83651bf5036e004814701b606041838003007e103c004839308820374033806500c6007c1e490b122d23dcc19081a922d6448c22a820f22e25894931910a81b701bc0ec800f0bbe018c15f81d909b6051c0018181003e03740048393064248a43568839007e037c06d80cd00d2008430d828f273a3ddca438eef29764f6c1a58603008a4fc4a0294892b3a14248ef87bd05460d9c8d28fa0854701a40318f9683b3000c0a382bf24521abc354818100c600fc20783c90d6a01bc004806900ca138c7b3845508ce0a3c10791fb2a52535428d86e50bde26020dcc06f007e000c03280630b763d9c14782e48303003c42341478012000c1c9800f030216ec0a3883f10a621041628464828f060426d8009060e16ec009800f00de00740ba803f00060e4c0328063299e5b6c1478903054606e4a7286bb101e205c3bb87e903b2051c46341d980de00240018393001e17ec16288a10ac6076444941b980ca019c00180090026003c037801d02ea533c22a83e92c4a06e446f4465801e216ca7188408303004c007806f003a05d4004800307260dfc034806500c6138c523855d10b220fc42988410d360b14b39406f800600fc20780090726003c066806900c61acc03784b1304617e412e85a109c60a3c0a185770c6a1ce4a44406f80120c3401f8003001e01bc2fc84d104ba04fe378924680df0024001803f081e05ac21d403f8012000c1c9800f003a004c037825d02de12742b3813f007e060444b413f893a0024009801d001e01bc0b7856704ba06044b7403f8962004c00e800f00de05bc2b3806500c6291c2fc849d00ca12c4001800900260074007806f02de159ca678063148e04fcb6d825d0b76186c066839301620dfc41d8da70b2a119426a86bd007e205438486990a761ef47974595812e14444308dfd10dd159e24e800f00de00240018393097320fc4208fc710a512c618680088303171c0c084b110c2550c2eb886e896347a440787c50b8e5ce4b4785f911651276009801d001e01bc0b78009110625c4461830d001e216c004800300ce01940318a47299e16ec12c845507d259bc46f44658012000c1c98013003e0b6a037c0090006102c200806f08770c1c1e4406f8006002403783d7860e20e21b3c06700ca018cbc541b586ce5fc2037c00f003a004c0b8858d000610040668009072602c4034806500c601bc42d88a3110625c446f818321aa3d0c7e980332072025c38889410e56129c8698477093901be007800906fe01bc2dd81b510b21cbc42941b58b7600241bf85c70e9901be007801d002605c40018401019a00241c980b10d76205440b87090e7e1fa40da884510ca222c46a83d70bae01bc80b8577012e23421ebc0db019a0194481829b24b60f5ca5f41b5801e0074009817100061004004837f00d2019c0da88591da2167c4298ec51d023b0434c91a523e506d6007801d002605c409780030802002421d84650006019c12c8455036a175c2e2446580ca018c2eb8f668877003c00e801302e204bc0018401019a00241c980b101b6019c032806312060a6c7b3978b297e167c77784770876098c84c8fed037618b40c1803329b110ee004837f10fe1a6432b887c85cf171cbd74181800601940318a4708c23cda007c18112062474004800300ca018c1868307001e10ec35d88170fd20b9c0eb93b10546051c49242e7825e0b9a21dc00900060e4c0c08903123a16ec17285c3279222dc44b8fc712d10b9e35d880f0eee23c40b283ab1151003e004830700060c340c08903123a019403185c9001e0a1c2d9400f9206172435d88170fd2163400195d1025e4ec4007892482fb100c20581498de20a5423641478dde159a007c0030dde0a8c481856705cd002600484db001d04fe06d80cd0c720a6a007c00300ca018c0079763001e051c09f891d04ba1af440687cf0006050c2f9884711ee232c2e39238827f000c03380652b6610ac492400f923a051c004855d00d20074009813f029205dc0be883b0d7a203c3f787c529fa218445e88b310822304b4785cd001e193c40184b9210105f60018065080e45e20a4c13f057e051c004817d0292019c0318595062505f600e8013087504fe0a38009003a004c09f817d087705bc26885a882fb04fc0a380090006037c066806700c6004c00f81490b2a0c4c0be82db124a1034377857f298a03fa0a4d817000504fe0a38013003a05dc004855d000601a4033806500c604fc203830910763ca482a905120b2416c81580f506b606b437b880310b104fe009801d02ee000c033806500c6007c8bc8a47062620ec16d840d10ae19e4001825d027e1bc46f68148828f0024001806700ca018c205840106260afc0a386f108e60a5431c843b0962291c42d8853027e47ca21dc009028e000c20584010de211cc31c806300ce0c4c15f891d09a24f0c35e880f27a225da0a3c0030802002406d80cd0876136c26885b730460a6c0a3443b801224744818063000610040338313057e102c2ae806509b610ec4a8862d04b2457cbb084730dde217a21dc7e30fca1fbc40886bb0b92) (q (ReplayFast.packedGroup 6 0x1c9404b96070e8a083408a81e89473296c2e48a389ddf177c7684ed58946211a747c017016939f620795f89ca354bc2a88e129c8306f41f44e35a18644f2714c27b081e07b4711d775016a44e270bc27b08d9133e2d184cf0b4d0aee15d8670953f176454f4e138b02531a708c0cf2ca506560ca92909c1f1acc2c086b09c0710c40734a3582da28d2256c4ad0b461684252888e895b160c393888f095a16a26fec0a501cd0a16142815b03ad2ec68b085a283ff07fc4f285c7176107fe2df81fe99c7338c2df85c71485345699881de94a337f468a85cf14a137f62e19692931f16044c747858e5e1e140734df7823a07e26ead43f0ab254fa037c3fd00dd36be255938a9b470d7492f4d95a8b229c26c0c293103528d60ac802e93f70a5c4d5c3fb073211a2487c5dd0dda24ec397890e9353191c32186050e5d26862e385bf1471267e251888e933b0e94b95489f8dda227a342c6ed0d0a190c304872e93371bb42ee868512761cba4cbc6010bd21e6ca4384f909fa571a4c9c07f02be176cb934919885624624c7c6b32bfe0aba4c5c157000526160a2948e93030b5cb81497d905e20e24bcc2972bdd25de08e817092eb1c9c01049719fb647524b7c2631c1925b6203895492d71734bd1496987562e2206ec29501b9258e27f866c912f259c44b495b82d6259c4ad4961882a02bc113495d82ca51e24adc8970b45255e378828f28b52556378946491070a3c43188830285254681c92c7013d253e12b80e6929300dc942494584ca250604b8dae927f1acc8fd493b8c122a72437c5d910dd24e678881ad0ff92496215953f07fa216c234491d880e202248cc6b707fa21f2489cfc50dc9243eae180e6913f227c371490d8dda16049dc8f4d0c0656c2484d3b90c06240e9168736862b09849ca42d9801e0fa2168c4110b4e0c542c2858305b20b4401748fd85ca19f21cac38d072a039a47bc0d1241d23c63748247267d23a606980e30531238e9dc85a30b0a0162470cfd321620cc486248958dde115444a48df85ca19d2287c50f11be1434285900e91bf470428890128013002478f850b0a223c72287d015239e143c8e148d98856279c429451b8c065ccc28d938491af5c243c18609294d235643180a50a4a521c303860901ce214c1c892b880b3016411448d38e72521a468c40f0b6d232e3c19138918f181c304842d1075230e15f88ba91835ed4a7548bf87520eac15f812f117522f67a0913e91774f7caf6870684f307840ee8279033d165e20a8596917332ac7c748b7861656a2459d70b1f1d063e11f8113031d208ea68937702be176414485a90c8e190c02785230e72208a42cc39910b11c2ea5b870b27111e1614b86468007000c3c248b180065542454c0032ae5229e00198129147000c87a48a1800642b244fc00321fd226e00197ee9133000c928489780065f8a44ac00325f9224e0018a34911f000cbb5488b8006553a444c0032ded0fe600183f89107000c9eb487f80065e4a43ec0031f5521ee00190e890df000c711486780065c42432c00328292186001928a90bf000c7e84835800620d242dc00324d9206e001881a8c2b000c30a485980064bba42bc0031f79215600188fc871f000c1c7485380065cd2428c0032e7d213e00189a8850b000c142484b80064012423c0032dc1211600196ee8af7000c2bd484180065b9241fc0032dd520ee00196cc9063000cad3482f80065a2a40fc0032aad2046001948a8ff7000ca0b47e780064fda3f2c00328351f7600193be8f83000c9b247bb80064df23cec00324791e4e00192f08ecf000c90c474d80064c823a5c00325f11cd600192f281cf000c073472f800647aa017c003005d1c9e00191e680cb17cc032472384ca4e52382c2bf281d1bde301939a8d0b000c37696ae8d0715748f246358cf648922dbc6b70b6d18c60ae93de8c5f0afcabe45ff857e17ee09793a88bf31734aea45c586523efc1b986e48b6f000c21597b08b67181ca4343f58d6e0fd22ccc2bf2e91165e33d80af06a9162e014858a8b2b5eccaf9456786d6040c1cd44c18cee13dc1a58670897309943f344b18ca2565c2c9449d89ee44942f64465800642b445f802e88c7180c35586a50bd2199c12e43678d620b9600187668547000c301887121fe0972139d7552771097630193ea83b3000cb5441b980060b3cb45864921e9019e03393948303060c70d41478d9a38a206fc6e50d4a53b206ec40708d1036eb2b9730819b13dc33b939b0bda47f42c481f280df10aca9540698c065d2a033c7930e12586a032c7e3233d018e33c86ce80b35c64115403f8006022c71a802f23ce008625285a0803f092c10d816f02e60484386401d8b624d82009c00302ce5bc2007d07f033100267d48f188007036c009806f0006003c00e800902ea10040c084d503723b42004c0db00de008400984af00c6016400f80db000600fc20780090456149c231406380c6016406d8491000600241c9800f299e0372031c003007e103c004840108750166001803f081e0024230843b001e000c02c803e803f00fc001800f0d6a007c02cc28f04b9007e35a800900060e4c007801f08a2533c25c885a803f033400480030726036c01f840f04564fb435a8491001e019c03280632b66016400f806904e6037642d883f10a6584c42040699ba6) (ReplayFast.packedGroup 6 0x60c4d88abb05a626342cb8707122e0c3486d49b188221ad42ef89b1160a2b4c33d9309161d26c64c6867b015e264626a96de931b31acafb8c2c929f07ac4a78b890d76203c3bb8a9919e659f4532494f8d8220643cb880f0eee2e240f58ac729c60eac15f812f258222ec61f87c50eee59f45258a652be628ba499d1e30625245e0cd819d00520384194489794761f020f5c1eb17dd1e7eb53800a888f15dca2586c726c63f0caa341eb888e245c0f58cad0f3e2cfc578800b1f951e7e4998bfb082a253c45984091c0d111e0f5844715e2002c282cb89153231aa005c8970015111e48b81eb0d7620643cb880f0eee163420a88b32e36253c2048b8907520eac15f8041025e22ec22384d509b64ecc2d385830a0a34acae98ecd0f3e3b224a7c41505a1245e0f585d720c641fc20486bb101e1ddc223cb89075604bc2d4849109b254945238a6484cf57ac4d841eb83d61aec40c879704ce245c5828cad14ca2d9c4c8898d04c2287c9ca84471a71245e0f58267129e288c5fd952509222c3457f891705cd2c362eb90631c35253e0f58267161a2bfc68e812f2a4a12444a74b0d83d6099c2eb8a1f2a4a2bbe24893c314a9287e2eb90630d7620643cb818321220c3450f8b0d219e0e0c54142678d7620643cb8aef16a6326a0dbc18305ce06dc12d8267105107ae0f5840919420a7457f8e489943175c7684917825e4ecc65041eb85a6313420881eb15fe245c0978d1c922f0f1c48b8fcf129d34761738a0e83d7175c84941258336067409281ea96a72d4c52583151a39329633f86032c3d287e1308b35272a31da4dec9bd2b7a287c65250b38d5e42ca69ec9671a7924ee376893aa27b1034b67513381fa5fe2245c55109153e2e3548f8a9fa3259c7e8456b908615aa54fc6f1153d120624091b293431bb44d043dd87ba5e7a897c5832d2121ee2cd887a800b0184002512da95a19ba3b0c05f0ec1449e02d93ee8eb300cc3ac4f71873a3dc2841c35f2105204e0788812910b50d444250f780725dca773c2352665122e2459144828f1b1c0a34afb81ea43da563cc911dce288a54ccfc7166922ce98188b2937b2b1c4de826b15f526c64d88a98a24b1ddc1d48b88a24751445c448b5916a1724aec512182ba42325a3c30706852c965a38b252d562742887d30303360e849d34ae395c616fc2e68a0695c728142e38c34954718645514ad395a65754571510d861a1c1a885c67b014e558287fc67b05a6104471693cb073e43fc98f80ad21eb0d5c87a8354a1ff165c38390f5871a0ca285fc6af076642fa879ce130a06038c0bc8e509f171abc7c58f4ca1e3014c257494fa766316236cc6d70db2253a877c6af0b0a160c41783c4a1d34264a2550c9a192112a870c0ab00ad43268648a14a1a3104cb7150cd81ae5ffa864c2611581431e2ec9092a1830b5c02983c8a17f5a4485950bda71a4eca85dc8190f2e2054384946ea16f28d441783c8a1670e7c51a9705108942b667e85bf1a4142ae35696890ca1427637686032e663bd677a94a6909f1014422884e95e31244578509b8802102c35785850b06076284cc4ab094628d43938d7ca12731ec4868c5895e31b0440787ef0c9e31aa572c28f2e42047489c49c395ca2bc4a2389c2a123175c83196aaa11f5a5cb4c508d881e101c14395a8a10f10149d64e29819e38a2427c84f00520762840c29502fa100c03f905aa0ff175c4ad422984525b4c454506383364c0c2c285a2a0bf175c9e193c50b0238847d584a30a05416e0ef8841215d416614881d6a0ab0b5c0b093b099bf1bc414a969a949b580c66f85cd1499414609793b2a08741448218bb4a0a31724af85049828a3712821c5c92bd140ce14a964897934e8c23749f39792171c4f9502f881a0e4c4b6502d8a961534c01502b84ca3832420c1e10236077a168c16b05a212ac25182d31081382e1ad8e0aa053129c29850158e4e40540b7802f0946000a80ac5db0b46176cbd3888e9a173714685500fa3c60d3a802c5c92bf5325e64b90018b9257d20f8c5890c1a07c42f84ffdab56569269ec4011fa128e667c85c91a791f5e3eb8a389fcb5fcc126817907853f6e4e5924b1659238e2d4942911c53f460b5841330460f0c7e7c4ab094621127e0cfc105ae0b3c7de4fcbaa922e227e0c41326760f240b388449f7b104c00988450785181614186049f6f05942104fb59892171c5054faf8bb64f0a7c1c0971f053da63528f689f13101c7c44fab9c264ee27d4c67b01fd3e2e3018f8a9f1f5a743224f8bafe6529a7c4c40f02be0a1c115978304493e1e12786169f0704f46d348d791ae07b430192e09f0305cc6d34f7f914207c42f74f7b839e074c2364f7399565c1c1f94f698d56180cbdd825c9ecb10cc7e04f4f823e05c2026c04d00a208aa7a5c25307e53d1e35b83f305de244a7a2c6f123f533b61c9834294bf297c67685cf147d3d062f990c69e7f0344072857e9e775094924857e8c0b18143224f2b948e2962794cc350b8630e264bd68719e1322e6458c970b7e3232793c1ef0259076e0ed81dd00f6558a78fd6410c2d0a7e06980e3053d296e920811e93431adc21986090dcd267e4d0965b19b51d1613092cc8ad7176c9dc899f2785111e2e786bb10321e5c40b87e9101e1d24135925b0c5a4b34223853901fa09041ae925f0ad6)))) (q (q (ReplayFast.packedGroup 6 0x34f40708cdd0436177c1b18ffb16de2c969cf8b249d633ac4848cd3d080241f61b18eee9d631004a3683910d5220e43a386af08160f247589221268a22543fd8fcb8bd6317a758c3930802102c1e4946d073e0e44190839910721d1c3548eb1003605b486085df1f9621f421788a720b641f4acd93190e6a138a83ed11f26ae138a82dc6ad0d521a1cacd85510ce93f2e63d86ad0d5e2fec362846d2fe626344fe85eb24125012758c399080251b435686a90d5e20e43a3840b07924c7c4228fcf1d62229c25d9815091d3ac6200946d1072102c1e4931f07220e4c1cf83210d5a3ac423697f3131a3baea978c5e9d630e443628bfb18f53a6633b8bfa9c37098c55a4d2b940a098c5584b6788162d9a693c3eb05e611a268ed22108e611a437789fc99e75e1c64a82f099bb49ccba28196999f52acbc64cc99d623bac83e4cbb907210fa0d5cfdf03563fda659cf6714e5100e143815d0805329e0c18f109793214c5e44c9ba82619cc36292b12de92eee5dd92b2992b0ce42344ac7908a2b1a648d8210b49323604884f5109d321e91a86730cea1b1440d8472835b321c64681ad21aa3f4c0da90de991b405c8e581b523b5321e8c181ad217131ce33c957c989b13ec0734bfba86619ba5f5c37506412cf6337867101220b92410c63d1041100e201840b167a11b25b3d46d073e2c325abd74703b92d4e82d846c969700ac00d817086730344070829a86470ce41914b3d87860f740eb4b0f806a00cc6d34b0daf1211aa582c6b502e20e84090924495ff152c32149798de225e2577d2832bde02c20ecd0b303b12b4e356848e958f28d41e14a83a6163cb4a534a3d8a5619f24fec0e52545263612a958b01ca10fa4bdc3c107860144908496986de1a3a4aed0df21b21a54865492f8d6e0a8a488d69d0c8122d64ee85c716ad111e68d85c714d10b2e50d85c71929072e37684a7088e1c3416596bb23de072a411c6b704b9111e25384468e53129c9d9471b931a173c2e68c8c8b83287ca48413382662fba2ccc3790dc914161e083c50d9a1b1c0b096df25925a6a192cbe917d62fb4aeb8be68447180c9bd41b780d209649ca4137950605145a5413398d604cc09b81b7064a141435e880f0fde4f44a488c5918f60afc248895d1f16088c20283c50bba072a192c1b7183604dc099850518d61af440c8797101e4f4459a8abb18c609942258405065a392474c88f7064914166358133036e1af4407859927a1088e4118c2c836f141409bc1b7125e04dc33d84110d6a22d209bc92f04460cac0998c1b13fa2aec63186bd10321e5c40b87e9101e1f143a4826526d6112cb9d841d083630fc48885c90c5a5d9407e94190a721c6c394927d189a1724132862d0b823714949813714792566be094fc925f088c0db81330bea2e24a7e812f2fad22d69848c7a836f30b435e880f036e04cc4fe87ef104730fca2f8c6a836f088c0db85f58d7a0b26407877717125f041d541b7836e431c09941b78446306c09986bd101e1ddc5c483ab25420104406878107a620643cb88170fd21fbc41181b70eae58744ac8ceb19e63374132924d0c9e0b0c2e18a230c4e18b420d85f5059232ea0dbc8b5036d208e35e880f0eee2e241d5812f0fde208c667864f09224ecc66448238d7a203c3bb8b89075604bc3f7882308421af440787770eae0eac9508041101a1e041e988190f2e205c3f487ef1a0e349c695897b0b86288c132924d233e193c161862d083617d4164c4930591208e58290bd15ed18c60978a1e844704cc31886bd101e20643bb8797125e088c45f8b89147e4f7c1448822926317243164823882a02bc33d8c3f270e318a111c8230d7a203c0998777044624be097815d12d1208e61686bd101e1f14411892f1a1e57cc69c492fabae31aa411cc3f02661af440787ef18d65a3432746258ac65cc4706954d0d3618941af823524e918c60998c9b125e329c14488230c6227ac9ef4823990e326c4978ca7026632b44118595192124be6598931125e10540fe81330342170c35d8815102e1c243f48ac7190e19ec0579387192259b40994ac79c1a158caa69731046a1a6c2fa835f24e92876047808b06a9285e2488a16839715dc376969b0c7e4a0c0e58603143a14aa318c2890c612a5e67c85bf1a352996794945f2f95292e9f086e8947f0594beb4a3d83d20822517d19f274a55c2511c41d030e0f4250fc4912765287691584e293fb05942028e2c904727f4363882284470a242ee956f27ca089411186c72d36190c3238253284e005c0cf4a17857e07aa4fec28902be176411293e52add26de2c096512a5d04ce4db86bd101e1fbc09985bb147a27f453242cb8dda5aec9e2870d094e111c2bb80ff0b0618fc8db864705965ada4fecaef0c9d27aebaa8b88936f04cc2e38c4c93631724505498d942e172450e494f9376170c4db494393ca17244f5491789e617ba460c26316791f3e61185631871126e35394a684b753ac42594dc83d7230438341b795a62c120a6c9fd152e28fa099cbef189a283c0f5894f122e30fc60d83a718d61aec40687cf0306250c2da854300c2203c3e2968f10321e5c40b873f102a1c243f78b3518e631dc48a864f23ea5edc9ca838323ca586c919849b058206dc12d8445250e04cc0a64917989a283c0f5894f0d7630fc40787c52d1e) (ReplayFast.packedGroup 6 0x73c0e083d7005e023c06b843b05e611cc4a386c5164910ee1f786a5128d0f5e023840b080207e492981cf235e0b3c66c864907ae11ccbfd86c5246a109c5fd43d787ae07e6023807f2242011c3a3840108164154427802b005a10ec0fc96f5131a119462f41f9887607e402387470802102c1e48e2d20aa213c64d84f989fe317a21dc1f90802102c21d41f9808e41542058747109e1924016807f080207e416984f92f020c1c2358473246a27f40e78d271e76321c242847f09c513e60fc83b905a6011c82a840b0e8e213c20086b50d8a0c1c64d86b9294507e6023807f081610040fc83930cf209fe807831283f348a4357804720aa102c3a3884f00fe10040fc978112fa0e4427c8b5304fe039c27d94c718bd13e6200840b008e41543a3884f245207e43578f7b131a3f949ea8c5e83f348a435486af008e4154205884f0c9200ac016807f0d6a1b14c068c8d090a11fc27f84fb03f2183c3ca84f909c63cfc436c32117f513e60e781c109f11e563628649005a48d4337837b286513e6bfd825710b1011e0238c7a88731f4c62c4047880210e4205804707920b5c35a886d078613e43a3884507421abc62f85b989fe1eda181c9790de211ac18183910506039a21cc401008e1e545a38c7b008e16e44c187950772102c20089790de229ac5828f7112f6008c97d89ff0852109c073872f08722622582c0470f2a0b3c4bf884318bd29ae3ca804713060ee4205840112f21bc42eb8f7112f6008c08e89ff0852109c0738bff18bd1f1e6698cff16221f1c6a549ff88d60bcc1f449838f2a10040238b47130520862bb867d1041260e3ca82d7008e0b3c3a3897f02e2048408e83b90d6a317c35c8f77160a198c358497fa132426ca254795808e1bc420584010d6a48a48d786af0d521ab41cf8d5b21d213e47a780790f2a25f620591af08022d9a3cad229008e1abc200840b235e356c37883910f2a25f422a89a918bd25f61c88d5b12f21bc4236828301ce245e7108c5e8f2b102c8d780470de21e549ed84db0c0a317a3cac4010816011c91486af0de211b49a286331f9513e64bc834307261bc49ce8343051e3d149ed824d04aa089cb529488808f1004205804707860e8466e82d310da1d1c16b88450d5a0b3c88784f9246a27f498a879512fe3f441b185df057e0c2c52390ab14d51e562058401008e0f0c27c97f310da33743a382d7059e263488786af0bd633442ef84d5000513e6200804710da443c20583c30d520e8466e82d30e8e0b5c42286ad0d5e0b3c35a89831fa2177c27c848509761e54193868b122e11a413d828b01ce185c1be85e905ea3caa48bc39107320c140738a47122e29623cacc95301913e618384692dea096413d828b21220c9c34584f905ee0df227cc3630bbe0bc40738dfd0f2a02d402c84f9091e17a424885f3057e0c2c4be8a4713fd424664d84ff09ea02d402c49838802011c436910f08160f0c1d08cdd0d5e260c1838469105a1da42f58cd194b20c2c5234c95860e5bd24c1c401008e102c1e1886d0e8e1abc2ef8fcf0b4d25fe6938c012e1259124bec6bb101e1fbc32a90b8835b0e4464a4047808e337484881ad01b2562c8758982835b33740978047035a05540b585df06c64244214897f084e25f46fe8cd119ba0b4c0d68401008e05ac2ef8429084e05544be8dfd0cfa06641b182bf0d6a42ac3fc90b29bfb12844188989145212ec6fe852aa1571aec40787ef0ca229a24bfc2d3059e48d421382d7057e25fc16982cf246a0b5c15f894712fa42f48558d36a17b30041a58464a1571aec40787c50fde342c3288cf8a12310043a04e419c8211a24c4c30b09c525fe32482e5178e2c94b19808b0cee461c4c4825912fe1aec40788170fde1fa485590910c5a158c49e4b258c922cf41588692835b337402381ad081610041dc897b1ee204740908b25085233ca592c401164a33720d6c04702b233740d686a70802102c3a084291fca33ca758c2f72c7506b620081ac9a4f13d499241ad835a3372679cd4718bd1d063a08b2585ee0fa23a0c1bd091b0c1c23441ad877206b42149676835b349c0de83ec808f33741698747059e12340098eb107720b5c20086b5008e245c4508d47268a11a44c686b9294617a2023c401221e12340b58cdd0e8e0b3c0098eb1077204bc35a8cf306c61ae402384a1164a5e1c4fe8a59262a4cf48598259043606b43a08d36964b528c85e40478d6a100466e82cf0772123475882d30e8e004c8878cf30d72055420594a3164a48d44fe970914b24c54863867d0ff23d9c0238226a18f192433a4b2582d6443c3a38013025e102cb7a84690436326c19383631a6e45b45924c9b8c92326a85ed6f508d2086c2974cf3891a05ac2ef4cd199e6334264dc66d0ce60dd464d50b9a57a31826a3d6390bd52eeeaad8831177614aa246c48d1a8d42ce1858f669a8f33741b18d46891b1ae40ac840b0e8e33741678401216e0ee462f8e0f091a384a849ccd31a96536c67f50918ca235326a3cd4718e13ac61838cdc922f161c0f689171c51119e23391389a8f0afc9e8880f0d76320269ec4a109da123a66ed091080251b420583c910721d1c66e80790d5e4c7c7e784e10b4133ce67d94db1a8d3376200946d0d5220e43a3839f08160f240978eb106265e1c8f18cf305e211a4b7a887d069e)) (q (ReplayFast.packedGroup 6 0x1c9cb33894701aa208427145b38b660fd416785f1078624a451a84a30b4917c61dc89291f9e32422d9c5b30786166c0ac83f512520b4c02386f305ae0b3c35a86b90be20bcc62f45f18d9e23f435845b38b6624a47e745b387ea0ee4276d3b318bd0fd602383c10d5e0e7c27685b307ea43a406a80d910862e5455145b387820e7c357804707ea512c87480cb01ae13640e043f5878213b41e483f509b216969e18c5e87eb011c14e89291f9e4f0c1fa8a5889db175c27680470de65afc33c840289db13842eb83c10b4a033c70884ec8b4b0f042eb8047073e070407080e50c2e13b69a78eea896330340c18d2288ff4a5420144399902102e9cf8c4483b312940ec440382663202200d42f208a28521fad3031ecd0f5e422975708750c0e01585b883f33d9c50a41c1873621ca023c0470dde0fd4023840b08021d1c0e0897906060f5c0fc4303a73a10b421788530e5e16ca0fcc4010816011c3a381c103f2100c16b882f108a0f0c090811d1e9a316402386b50802102c3a381c112f2100c16b81f9105e0b3c4bf8845078610e4090811d1e9a04bc15f8303085a10bc36f872f275e16ec0be8d2f0962310a181c6ef0606181c34386e8887321f44538f4f085a10bc303847f2481100e0fc80470802102c3a381c112f21bbc35a83c924521aa4356839f1f16229ca748b0d07265c3c82d8c5883f3011c200840b0e8e07044bc802d0056006c4bf817107861aa47c585f118b1070602386ef087201fc2018439008e41542058747109e1bbcbc0807f038210042d282d301621d0425084ed0d520f0c4be80e503f125f6377885308d60e444ff44ed90fa229c216842f205a13b4295474180fe011c377840b2f02415442785a505a61d022d2c0470dde102c20086b5245225f435786a90d5a0e4c45384bb1a7a59a221cc1c10e8e011c205840119ba0b3c16b85a50d520f0c21c802f1f7a047435386ef060e260c23586df254e531c62c44398816100402386ef19ba1d1c21c8fd10bbe4ad44c6842d085e37f221cc0470816337416981c10d6a1bbc36784390cf907e607184ed03f127fe377885301ce25a423682490dd116962008cdd03820b3c16b874708161ad42d2802f158e3ef442283c324823d3a2d2c0470802102c3a3887d085e10b43778cdd0b4a3f44bd585df114e12ec81689890942263620580470dde337416981c10e831ad4b3445a5808e1004205874710fa10bc21686ef19ba1d042d285df131a128441884e3090a12ec183852b0f8211ca4c6c40b0802337416b85a5221e011c3a381c10e8221f421683070dde11cc12c8d1d0bbe00ac0b88a4706c61a3c37185f30c224af452e4611949e29845208a672cf228c22d2c4010816011c3a38cdd0dde070443e842f085a128c2d293b3060e3474308868f0dc51696023840108161d1c43e842f085a0b5c16986ef0d6a0ee4a5181f92cd107063a380470dde102c20081c120aa5e0442785f10d524f2c914898d005a16922f8c649005a229c2f8868709f6592a2f8c87d114e48d42f847418dde01f41828d1d10a611aa0e0ccdd05a60b3c3a38047081610040e087411f821bbcbd592b50b4b1b7491a85a510a51d06205840103821aa41e180470d4a337416b82d3059e1bbc3a085df02e200ac08e92b50dba1b7c91a93f50cea576c97d8a292ef226223a0c74119ba102c20082d703821aa41e182cf0e8e2b1c3ca8c5c8e83337420580470dde100416b81c10d520f0c15f874106c605c408e92b50dbe576c0be474199ba102c20082d703821aa41e182cf0e8e2b1c25187950d4e0afc3a085a0931b1bbc95a479589fe384a0e0ccdd05a60b3c3a380470dde102c200887d246a07047e097ab114e17c634385a589f6431a0e0c0470802102c3a3887d19ba0b4c16792351fca16940e0977d18b9070602387950bbe1694200840b0e8e33740e0887d085e0b4c167923505ae1bbc4c188531e760e642f886e10c2230042578987897a138a2f8c0470802102c3a38cdd05a6177c43e8fe5059e48d416b8987114217c24c3c0b90bbe0d8c8b68b5e8f8f2db43e38a6e8f2b100466e85a508161d1c16782d70d6a2b1c84d84a30c921ac41dc93b318b91696200840b008e1d1c66e887d1fca10bc16982cf246a0b5c15f86ef0b4a0d8c2ef89872efa10ec1e18aef130618443ca4987808e16942ef83630802102c3a38cdd038221f421782d3059e48d416b82bf0d6a1bbc05c87950dc2260c79d861118022114257966709c5260e1838d1c8f2b10bc21698030d0e214c35d8399101e372c7508eb527a20cbc59945f18be228a427f84af13111696200840b0e8e337416782d7057e1ad4563909b0946192435883b90b4a4ecc3a0c5bb02f911fe343980288771ab46938844838301f41828d1d114d05f68f98c56808f102c200804700fe07042ee829502fa25540ef839104a20c1c65d43d78bba4202179c7d3178e00ba0e0c1c118f507e62508bba8383011c205840103f2494c0a891af059e0e7482a81c1005e023c06b830705ee251c21d8b25037a59520e7c94d12be261c2de89728383102c0fc91af059e10049298cd9038248d43a041c1808e07e420591af03820c1c013840124a60544167905500fe073cb7a90bd18bd073e3248d270ce62fec242847f1e7e138a0e0c047081610040fc925302a246bc167839d20aa) (q (ReplayFast.packedGroup 6 0x1e5c59d8c2118e254941c18491001643220f5cc8112b60b4c0e0840518fe1af440a8709142a311463885cd2a4a57542488c3303d65e8c560495b9902011c35e8929901e20543f7870918be2cec63f8c45184231c4a9291e528be12442ae9231186522f633f981a916f125cacc945e906b28cc52195d714c5014e029804b10b9208605784a124ad1e261308a86827b04f45a64667aeb2039a027c413078e0e841cf847f2c5e013c017807921c119266408a150b8e314a2f8c4a314691676b8582248a0b19e43c4450188224c5a26bcc53142a492c5fa404f87420e7c35684132c5e263427b804e89632af4620813d1421121e2588a6e880319dc49441ab83563de419988bc809f104c243804f00b10fd633c80fe856750bcbb781d683f35cbc53541f58d5a0f120e0c047080607d420983f509ae177403f81c103ba4d540f0828109a607e420886c70d9a140416782d725a6100497d81270aee14b47b5863f09e218620e0c1f507ea135c263807f09a6011c0fc84110d9a0edc1df805302a2100c0e08b05005a0accbc6839b095e0bac18991e327e9135e0fa83f500fe07e420884130d9a31ec26b83bf059e0b5c200850503c207749aa8245024e33ca282c4d503f1135e02381f508220fd403f84d318f607e4366850100a605440e08b05005a0accbc688b7095d134e0b285db03c2077412294a0898f177436395ce87eb011c20184c707e9100641a8b0512b50fd61fa804703ea1b1c20981f9080210e4208850100a62d2c5dc84af09aa21cca3143f5808e100c0fc84ab080207d41fa83bf059e1d046be43f583f212ac0fa86cd0d6a0fd4280443980fa135c26984388a0307e426c8ad2880307d42098821008e100c02381f5082607e414e850109b2135420090ef0b4514060fa81f909561b3435a83f5876e05642ce8b2483f3299c26383f503ea104c363804703f2140456941f987ea011c0fa84130d8e07e4280c07f00fa138426f8439a36e0a6432341f983ea0edc1fa86cd0822104c36380470d6a1ae421c81f90bba05440b0850503820094016864b05665e3435896670cce14042f084e30cde2a7418f872e83f34c0c5dc887303f204bc2f8443983ea0edc1fa841108261b3402385d702da05642d093c303821aac2c182b32f1a199c324850087eb011c20181f508260fd421c8b4700fe20825a3c3f5098e2b4e0fa84110d9a011c569443985be169c16782d70e810fd609783f5188a3204800843887eb16940fa812f0b762d1c21c41c187ea0702410c82114292d1e1db86cd0d6a05b40ac859b164b1ae43588b058c960fd21cdc36b07352bbe0b6885495a70f14356839f038321b41b581c0958f5bb4ac041c183825fdc18946498cde47dc32483128ccf199c0e082eb8f0e50cc17582bc85bf0b7c1e24a6ba1de169a520d35b18bd254e3a085a69253603445bc4f718bd19261b584cbac1e0e6c086853087eb290417242b381ca034c5fd839b05660c4a0facc7b07ea07d41e184cb1f82251c355972d18bd132e0aa86b926760b5c35a80270372317a0fac1f5098f0afc49442798996131c32341f587ea1ab44a38fc100360e841cf827903ea19e462f846509fe1804bc641f587920fd435689471f820e7c35486af04f2011c35a8c5f09fe17bcc06820f0d8a192427081f48c93070460091f709f35c3c18941c1891e0702266cbfd144e2d046538c9c838350e40e0837906250ee61dc82d3090f0e8402c83d72c8a02d4067878288fb128433b84f50aee14a20aec15d29f60a2445b427987ea09e47e08047091109e623e827907ce31ea242c6af15a511f663d801b0056009c016827907ea011c32484f90cda431c33c832101a2038407280b508fa185c232447d8f060164b89822684f3011c1fa8279090a121c2448fc108fa2b1c345448787ea011c2438fc10913254cb18448787ea09e42438485008e12240998a6b1a6d122613c802d2aa6121c244801b00560fd424285570d6a123c904978d099a19e435c8a6b062602d499e83b900b1121604884851f812b1e33b972f2a8a2a8e7e0864908ff5d5c6934279808e09e435a86f308fd29ae2f485ef0ab23e1a4add78d01ca21b2247c0d101a61a4a13cc3f512b6123c9e694fb074205741858278891f0fd44ad93cd0d5a1abc55184d50d16123c4a38fc092b72a8c1fa868b12b601e426c830b07821abc356839f091e251c7de495b958e29ac24883f512b60d8c63895d3190129ae271854d14d52b1e1fa8fd10bbd2a8e1fa80911f8213e43454a6b9e7e1a4a533c0470805260e27f848e91fb121425d978c8f1b1e341a743f598e231ec1fa82bf11f915be2ec856e92ff1abc1d0897e8adf05942b743f587ea293c1e483c102a21abc4c14a4f85ae507a520c08f01ae2c924ffc02b004e13fc45087b6931b19dc9928beb0cd9260e62f897f8f6e024427f884e92fb210c18190b692f347cc638492998e223f68fa8c8087eb28541fa882090e728ec906887290bb15dc33b8530908b098c1308ca89043320462285cd15823204bd18c448be316ec21c45b381c2033c0e043f58b66175c2b783f505ae0b4c16780470616175c1dc90630d7217c47b3884521d2210c41048458e4e1d04099885c9043175c2d090e909a2035406c86190c811d0635589470e4d17c635a88e90be2426406580d5053117c62eb85a10d56) (ReplayFast.packedGroup 6 0x3634760932b0a2230a46178b290e46303a0aed1f5133d002e0f5800b008e04cc02786b5036e104c160815d088a3f444ad8222888b180c43896c91f8200b400d84648447088c222415d882605722b7c1eb0dda011c301806905463ee44d88a3b11d21a9c4548f4c859717744d841b7808e07ac099800b009e0b2c2dd81b7121a256c2b7886f02ca1b34047809117965cf20dbc04703d6002c165804f036d26c60f586ed0c060a8c54e86a71e9a4f940bc947a836f16ec09986bd10321e5c0db89b1093a30dc2df8c46836f315c60c8b33036e31b24d8c6bd101e1fbc8fa864f057e25ac61b8497184d25ae7c5806905460f14340c6a7268a3d32165c047001607ac0278ca11da2177422286810445002e00587cf0016013c16584130231259e209804709122a8a08cc04702663b4426d84e109aa3b346c68ec127d21c3c3cc93f30bbe3b2408c8a4f19190b2e023800b009e259c16541f58d7613dc8f99491057e1244918935b29f2006402581f5131912e63c884b892cf04cc4a7c6bd10321e5c25c84dd1da21f3e79485138b7e172462444dd89b6135491844b998b62cbc60a8ab50e463152165c0470016013c16543b998ae30dc61395d718a90b2e4a7811983421af4192880f0fde01fc6c683b9059604621dcca651ff90b2e35e880d0f0220543848ed124e2132426d84d51d8a3b34760853700724d642898a23059630ac630856318d90b2e43c87cf2f6e57544758828823330446098c0f183259e460b400b808e04cc02781190596104c0b590d10016259c1e190c107710b2e25c8a3f008e0464165896a8973011c08c8c5b165e309c55a8c47182a31542e185630971134e03f84d283f339245048e1b18a904660238133009e046433b84f709ba129c0fc465398c22ae48cf8c1889bb16040b594c68233013c7e88118862b43e437241199f6e13740238118809f013c1fb81eb080a0c5432985bb121a256e50485c7188d194e0238405009e0c54165840509bb16ec9e184912a4a423a18ac04f062a05ac209800b09ba011c202896709221aec7e7880f10320f1c3f78797057e194c531471b92ce002c0b5841309463f3c41783c6862b0fdc02384dd0e36013c2028315023304cc35d88190f2e082c08c8a6284171aec40b87e9182e2ab46078a0112de307208cc6bb101e210ca4893d109224ecc097815902da0b9408c8a4314222fc41738c4e823312449d9812f008a1aec40c8797102e1fa42c089bb092604640f1952f0be6553450589b51661046635d88190f2e205c3f488150e12203c3a4820b2f862d1c10392331c1a046218ac29d062a2b1450d44dd809e0fdc0f58047080a41fc26e884d8bae243238dc04f008e101438d85bb12b64f14165c6bd10321e5c42682ca92b70fdc023804f0e3616ec09981eb0d6a0b041dd96ba8e37013c4ad871b009e011c1fb8133080a25ac85384f70e52167c7d5496b8d7620643cb8c15109b316c5048b2f2cea315238dc04707ee04cc33b81eb080a1bb4a49849d09bb305418ac6bb10321e5c62d8ab514120c5459744b18b2630da1f8d7c31411013e1fb804703d6101402783f1133e11163768a0d183231b45998c3b0d7e0e0ca27880f259a1e5c3e2825918ae11142c980692e66180c20c81af09ba15f437494391b110fc64268ae30447513c35d8797101e1f141f88a530446303caea8c108447104c35d88150e121bb42588223165512c68f982bf0d764e7caea812f16520f1c35490ba87e312c438d83f08963310425885928e371c6c459d5d5155e25ac5014223a3ca4e541118c36909b1bb40998677292612745228680893b180c37b849d09351a0634086bb188212c4a1646818266513c3608797292212441f886810e372814558831516551a062bb92310d010fc65568a0112d63042027c047080a013c3eb8181a89e1e5c531404f880a0d8c02383f7080a0fc4209804f14222fc445985df0302313a027c047289e1e5c38d83f7080a0fc48f982bf009e28145958c392cea3042027c413008e04cc9cf812f109a013a38dc047080a26e438d8a5f125a0e0c46287cf0b9a26c24dcc047080a513c3cb89b914c7283460c8c6d18c259d459949b9808e0fdc20283f10d76203c3e289b914a730bca2e8c4093731aec40b87e9289e1e5c0239491137210144dd8a63092e38341358a0493772ca4614967514050fc61f8894f86c6513c3cb894f183226f463693951665253e43c894f1373305c60895d7181d253e4a795d5140a2cac4dad7c32729253e5948aaf1852280c131939490f330bc63295d718810fc643b81330a125e3c27b83630bbe1aec40787ef053a396c6f78f01137a193c23c831109d2367c1f887b090ef30dc340cab512d62822160c6772611046653f8aab10ee21e45758afd0582586c20d841d03061a0408c92788417082cab8894f1369082e4eb89bb14a6586c105867f012e53b451649b5aae226bc4dc91e52c9a158c4da420784c2081a1f3c6d107cd2d1ea4e973b2c862c961308a7e9603158ca8d4ac59906328c64f8ac50ac6173c1318e5b09b6395a569c26b04c22c02533c491214d298e2488497001630e24adc4a7001521161728e0e8807289c4228aca83d7011c2018c8103d6011c4ad84110cf231c4a92849118be160407f944b0de5290e50882611579256e63f8047038210140f586bd1032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28d43ca895b0415083636886d30daa19b412b8c4c8417002c66c81eb008e04cc1f886791b561ad4208930905a605b43c6831d146a1e540978405061a0d5c04986bb101e1d24105820d15690fc600582d308220f1c1d08cd9080a066c1f88047062222f41b1829d0bbe3cdc50288b3141922f60058cd908220b4c1e3840507e207ac7c5887687e3002c1698411078e1abc45e85a684170fc410548bd808e002c1698cd908220f1c09986791b563f3a3a0cff720163c847ff8fdf2a1a406a391d1b91f2246d48bd90091f2917c6813900b1e42408c80f8fbb1ffd16e657a905288ff1b6c49b866c85d705b44ba8a348373154c39841b78bf605620aec8a113050566172847f005d013e59e808f05ca258c017400b8b7206e4005804f008e0bac0ac802301aa4334758415982b216e4698815d05d60b3c16b87270e4606da0acc2eb05ae0b3c2dc81b7008e06e4005804f02ba16ec3a085a302b217ec2f8815d0b720bac16b82cf0e8206dc2dd85a08e4716ec2d185f1278517ee06a90cd128e0664b9242eb8b720bac63d44cb86261a9c21cc4d90b410bae00591af0d9a057402793a902b205b42dc81b9036e16ec1ce8047160a251c26582eb08720bb4a6982bd0d4e168466780e3272658ea21cc16d02b22c144a385f115dd0bae027800b02ba4ea40b681590b7246bc3668b05128e132c36381b7008e06e44d185bb073a16043db8795117a0bac1768b3d063e10e452845b9809e002c1ce86b7037205742dc85fb0e460bdca6947238d6e490449445fb8b7206dc0dc800b009e05744d1839d275205642fd895a8b7306dc0dc800b009e057435b85bb073a16e416782d70e46008c494c2f726851c8e1ce86b50e461c9c0ac85a2917b210c9dc87458f2a28d22dcc1b90016013c0ae86b7073a1ad49d4816d02b21c8c0fa89008373013c0ae81b70b7605949dc85a3120243ba0aec15d037242b40db41b983722b8c0db41b982ba06e462c44b98e5e26221fcc39d02a212e41e242f58d6e10c417783ea8373002ca46815d036e21bc3e7415d836e057467181b902ba317a0dcc00b130205740db85bb009e06e416782f5077e05441fc808d011e035c06c89470cc61a4c59e43f9930252344ff83f885eb0b3c4c0948d24a61b3417a8b05128e0e6e16788a10b7220ba17ac1910972077435282f510da0fa41bd83730cdd06e6005815d008e52344c081b7073a013c35a93a9235e05443668b05128e06e435387b709fe00bc17682bd063e325c03f84c72d6906e645182ed2dce0af20aec1b703720e6c15f815c873706e40db800b073a013c02393a90d6e0d8c50c892b149a26843af83ed0832590a0edc6b70b760a8c1b141b9809e002c0db898103720e6c167874502a20e7435a89010d6e16ec0ed802f05ca19dca5182f707d648d433a86e1113e0ee23a2c6b70b760e7435a92530d9a12e448081da897306444ce82f503b90e6e4c0839d0d6a4ea48d781510d9a1adc48082e503b61ac4016921683b70b9401794a30cda19cc344832083732604a4686b70b760e7402386b50446073c1cd82cf037222840a8819103b647e21cdc07f13020e7402386b5275246bc0a886cd05ca228c01682ed0626159c1cd80d3021a12f427197c9095d06de3a282bf02fa12e463d81b70b02210c3a282d7059e12e4005804f13460e740238303146a22f427b8f6b273626349aa86a507de0fb4177971e917b254c2c0830326911d1600581b7009e4ea40b284b91346011c3a244cba35e1b349d4816513460e74023847f146a0bb4a6982bd0d4e0c7c253870d0996217e270831288731604a2592e3087226a49068312908b09ac592474596762b046108a1518fe0e0c3a244b980161adc02781b713460e7435a84b9108a0afc167817d0b02383c42f904f298d217e4218e0f2766490442f48458972013c005839d036e268c9d4815902ca31642fdc6b71c1e384ca8982ed209d12e642284b90bf521162fd82d700161adc02781b713460e74421858103ea0c0c0ac8a6b0e524d222fdc00b009e06dc1ce8047275246bc0b681590d8e17ea391c6b705ca1ac4a6982ed0e4d17ee35b872303eb210c42241b7836e07d225cc2bf02f912c620986b50582259a0dbc00b073a013c0db933b2fca0554a4682f72a2506de0db81f5808e12e20dbc00b009e06dc2589390836f17ec023800b0d6e06dc1ce804f0d6a07d4411822308c619fc16b94cb27520b7409786bb102a4e7c3f0865b1879194e2ac978c8bff157491844b18fde1f1462b86510bfe12c2111c22310dd17ee005804f27221fbc6358651187e0afc2fd939e83eb1aec40a88170e121fa449481f50ca630646368b330be622f4b0d4929929e24a460b8c0f1832575c608494f90f231b2494c80f102e1fa41ce8929273e04bc1e282bf27a230ac630902b157124a661c8ab12056308a0dbc047036e12e663d89290d8106de00580470d6e06dc25c86ed0e471b0462d8c1521762cba25cc1b7008e12e20dbc00b036e1c8c437d7dd1342180c411843126d21cc2391c6c110321e5c0238c77166a306c55d872318c506de00586c1008e26040d0804f044606da260c4f7059e26344c0839d0d6a06e445081912e4a4e6c87c84c084471adc1ce86b51342180c411887108c61cc44519533059e5c8a0dbc94f10321e5c05c8ed11b7a136c27084d51d9a) (ReplayFast.packedGroup 6 0xc1489f41ab808e002c00993cb078206ac0ed8200835706ac1b1820083572ee4301922d02e201244398066827b011c005801327960f14af280b903560b5c08c813d0446076c14e85df0c222b4c8a6413d8016004c9e583c52bca02e408c81f50016011c2b7829d06c604f430841f58b7608020cbc2d725f612bc013839a8173046400993cb0016011c15093c1109a0a7405c8b39032e2afc0fa8c30854304642c0830300260f149a493b283b307645374201942630c46218c6f04022afa0d5c1ab144d09863058394841b0bc4bc3859883eb2b4c4a0413d835630c455f8ad31fee412c04b813c83b32c4413087c683572d045658c891f06324a0cbc9db146227144a28a6081730a7405c40138016004c63c416d8eda4994372416b848e1b9a033c6c703b21912009c311061a0c241fb81eb080a1ad40338411196e19e42828501063a0c6c0b69309014602a40cb83b3049608540b5815500265afc17284fb0afe4b2c2ef820d267a120c2714197861a0c24033800b07ee07ac20883c70d5e05b4282831b196e140405186790d5a02a443384fb01ce1b5462e416d87ee05b4202830d0612019c2808411196e141418e95cd049619e40f581192e661d145a590f106121b420b6c30900ce10441e383f703d604647c583a1061a32dc18884050016011c1f34067832e0ecc097811900ce0bfc186830907ee07ac202800b008e1ad40b6937902ce05540d581f505a20a8a0d5c1ab03eb177c1b183b9076259c41e741ab8d4e5cb435293090c0617a42328665057905b618480670232065c1d982a102da4f04188830d07ee1014005804705d60a7409792cb035505b6a3f816d03e90bae0f5804705d50a861fb819725961a9c9e0812f0232019c188830d0612101400580470542100c14e81ab86c6177c30881ab079d100e0f586ed1e9a15bc30193450e790a8600583f703d64b2c35286a72782011c1d9812f05fe0c2420286b50f2a21344218e13146a0a7427e82bd0cca1b3c36985eb03c605e4067857f054202e605c8b4085430a7463e8a1317e630c455f8c6718a25f0c0c185630c3a4f1a0cbc11900ce0c44186830907ee07ac202800b008e0f1c35786a9073e0e8420186d50e36065c21d962906c6177c3088f3704220a8406883211ff62ce221dc6ed11ae3d32201c30907ee07ac03383c707421abc08c8311080a002c02387b71f1602441f3c19b04ae3f3c9d943cf96862d34a6d8b6887770c8491a923f01c20394bfe86ea862b198418a43b9ad8e424a1d8ccaf14323224a6d8c9283b3136c32140b995963224201894080cf002c49080670172005c1fb8405008e07ac209800b06220eec62e819b03b2097412b820b89564eca0ecc0670172005c1fb8405008e07ac20986b500160c2418886cd0d8e0eec62e819b00320ec4344832103b21aac2c086730bc24b8406780b700ae134484e825683b31ac4a4b87b680cf02e418483bb0622104c00c86cd0d4a011c00583f7080a07ac186801718ba019c337832101a202dc02b86a703b2180c0cd84ab04ad019e35386db00ce17ac05b80cf03e502e605c83bb0232082c1c6d3b30b024d1a105c3f7080a07ac36380470826082c1dd83110016095c175c56f05a3136c84e4257853a0d8c1e7861084174a5c79686e683f307dc126824f0dcd04660058c5c8173104c05c83bb07621b34188830d06120fdc0f584050016011c35386a518ba019c337866d03b23cb408c41d98d8e292c2f5411989fa13fc30686030bca0a74096802f063e039c08784cf09b618441b18f3680cf1a9c36d85eb0bd24f9433f9533099a019c08c87fd1e2206a4509406796723c44033848682331e244ed400b8016011c66c81330cf236ac20882d30232082c1e08e2d03b205844278c8d087607e419d84a1090a131429541f983b2082c03f81f883b3002c208820b0d6a011c66c81330cf207ac984907d0232002c20882d304160f041d0839f1c5a011c66c81330cf236ac85b82eb03b213d4be34229871a0c74114801309ea1284aa24229845208aa105c4050016011c66c81330cf207ac208811905a636ac186870706ae1414056831d0416095c43387d310ed095e099978f10ed082e2088fa928fe42fc25387270b420b9401783e72db907e6023800b19b204cc16989330a0904660058cd903d61ad402381330cf2104408c930904160b4c86894fb20f90466005804719b204cc33c82d30822082c71683c10d5e36ac12b811902c2059442783b909fe531a08cc2570016082c66c841103f20d8c08c41f9808e095c005820b19b204cc169841107820e841cf86af12fa0a740fc420b8016336410582d107664b2c186800b008e336409986791b56059c0aa82e503d6104416986b506ae141412580a3042a0c7418d96bf00260834a5184fb0db219b2168c30d001633641698411078e1ab435781eb008e04cc33c820b1b560d5c28280a301520c6c43384fb01ce0b4436ac60d2df50b46005820b0822011c66c81330cf207ac35a930905a20ee227dc4fb0d0e19b2168c00b19b2011c0998679082236ac16843f1af2a1cc2105c25704160fc42028b4b21e2002c0238cd9026619e420882d30da3177c186831106ae5da4ae680d3130d095e023800b19b21ad4099867908224c240f5420b87e21014005804719b204cc33c8dab08220b4c0b6878d063a)) (q (ReplayFast.packedGroup 6 0x11a40e195b287af094ca9743cf84f6236a1e4c6f10d9e11741e243c788561adc43e43c589aa45021e1c6ef127d0f0661b814114110efe0058b8e8777134426a863e8773172466643b78d7a203c3bb97cf07550ed69e1861887672a8487943b194aa5ce457b41eb83d61b021cec407052a17741ce43a182e605346d3439f958e190a1cec07f127656021cdcaf917a634a42388a5886d715342ac93ae85535bcc8ce9175235a0aa43b24329974e5ce4515430389ee53b4bc6855901c61cc2094c4f729da561c18e802f114217bc9cd8129243d07860f097e903b90bc658e8a851fd22762175c78d2ed2034419442df94da173467e42d78d9e08ac14486f285a7050c26d948685a31aec40787c52baa2b5c662947114650b3e2c5832085970c7489642c1906214c215ec4d50a610ace0ae946a85435deca9b864684f315342a586e884af13c407342298a5613bc073422398ce559462142018d121a1c07341f5ae625184aa641eb84c62c020dbc1b71f69072e2eb81ca83b31cbc32341c9ab4633da0e0cc23188230e46958e0c836f173c2e18a06835728246138ab512de316a0b3d59519d5059668f8d3f0b7a33ea0b0c0690d020a8a0aec15d0b9e170c4e9415d93ae171c5a841559a762c241328cae82071af44078c570fde30dca2f8c2681b710bc0f940499a1e171c52e404781b63832009c57b0a59002e00980490826002c023810303d633641fb948d2fca46bc0b38155059e06dc6a84151914213cc2f785e92daa08541a3852c8207002c63c80490826004c35a82c10206011c209848905a61f5488580af0e0e08a42cb4103808e004c02484130d6a0b0424492950cee002c258810302ce05540ac82e518ba13dcbcb94ed063e1a1c36b85ed03da085407381198af214b2081c4132a2219dc20986b50d5e1aa435683a107ae603405584f700b1012602481d880cb1adc7b2404980920194009867b1b5610440058119149e040c42741199c5a4f2c1cf80130016046487f978f18b9046600580130cf636ac51a81038fa63172032c15d00ca2604024839d0d6e011c009800b02321f4c1118103025e05440b28921157e307c59c8c7d18ce072401782650f9a0bb43cb83eb08321122081c15d00ca046400987d30d6e0124005892127520b3c1ce898100261ad4451882f09824902032c10305ae0b3c15f80130232002c0238161038231e44908abf183e31bc6218c5118ce13dc45093d10b7a01942f441618232002c009849d18f1040e0ae810302a205840978013147e04640058047035631e44908c1f167231f40e4867709ee0b943e4866d0e121fb20d5c04902ba17744b5410382320574024810300fe06aa0e4cc4318a24f4c633410380260f241e286cd073e0e842bb8103098e5f84254884a8383057451f801282bb002c023815d0382307c1b185df053a396cbe18a1282bb002c023815d0025040e3768013008e0f241e286cd0d520e7cb6f820d0e060c4c081943926821b92024c0490822004c20282d30016072462e8c7909ee5e3c1e386af07421eda0e4c00b002619ec6d5841105a642fc1e38c5d0b02531c27b8c788093070402384050026002c0ae83630bbe01220aec6ed18ba180c24e85772e6623a40ae41c18026002c2538c5d214e31e20aeca3b0d1e23c2024cc7d061a307cb388b388027002c63c801303ea0722009c0490826004c005804704020704a4697e5235e059c0aa82cf0bf63f041728c5f11425d6423284ff0ebe18042f7978d041e1b1412b815d04f2132465942579f4e135465942018092004c222811883eb01240098fd083b72d545b14049809207660058c80827b0bb4177886c8093012409e81610232076411181650393002c0e441d98232012409e816500160b2c0e4cc51186231bc6339679188505c68f184f8827b05c409e41ab808e0acc71683c507921aa41cf83a10d8e08342d98313033e4b840eb860b11ee1fea0cdc5530dc505c60b8804913020464111801327521adc023819b210e0fe4bb7839a8337494c36693a905ee0b3c4c086b7073a26740e4839b009e10cc1a580910e61065e0ae802e82e3066c0b880130092011c03f82b3023206ac16b81db03b2421ca3d8197073623dc14f802b25ee12f4085898883b70b5c1da897e83b316ec023800b02e2066c009804903b601fc159811903560b5c16788a11c5a0afc1e186cd0d8e07640eb817b27ca17ac2f98c6f27a21f442da8c5083b323dcbb8832103b219fc37286a50cdd076e6578c89193a32a4b3c8c9283b331bc9e8880118fa586c59c41ab9c5a011c35a83c507921abc35486ad073e0e8436686c7041a60342d9831309fa067c970836b0ff6075a0cdc0490596004c02481711c5a066c03f908728f60a4c140942f16ae067c366802900560e8497d83c5240e06ac35283bb113e19c43038689121d06ae445866d0d1212e20cdc5dd009105c600984d30093012409ec00b18f102e635b83ed25a21b9a024c1ab01720e8409e817100920e740cd80130016011c08c8f8b053a177c7b38610835704f405c83a1073a066c1cf86af0016011c08c8f8b0f6e024427f802f00f2095a09ec0b907420e7c3578013023225f442183b5076e3f3c16f40b98172046409e812f00264f2c0058047076207640d582d7077e5fb44bb897b1e9a0a741b185df0c222b4c1e78f670706) (q (ReplayFast.packedGroup 6 0x53604b883919c6053218cc295080e1bc403f85dd073d0bc635e85c11a610b7e54488b52e722772168c6bd29221244aa08bd285473f1c150d4fd169e0514544417d93ee2f042fc8bae82073f1c2b74097812e40bc00586f10206184482f8b890d7a203c3bb8a551fd22bda081c097205e002c08184c11711040e0be8097205e002c33c85bb081a0a8408186130d3a0a8a150c40d02e6184c7188d5682fb025c005817d054218443548b888543025c0be8611205e002c35d949117121244a7e9051076105f604b902f001605f44f69451273e2eda0bec00b012e40bc0be94510f1a22cc558417d91662dfa0a6ce310815048e9c693c2812f002c04b85bb024605f41ce8326812f048c0be809700161bc41ce85d712120a8480b814d0c12181c230970d165d05f6091800b02fa0e7422d417d812e048c76884db05a218cc0be42d18246025c26d84e102fa040c14b828310e21cc416882010aa6577c4b4831285a321c4378959b0dd21a7442887f909fa19f20bed7330205048e04b812302fa16ec168817d0246002c35e880f0fde0b7c2dd93c30922193c22342d1852a578c03f8ac682fb025c6508122829b175c005954723b20eec3b28575098a137c83191c52896472c7ce90db2dfe16c407590f723a1048e04b817d052a048c2dd807f158e0a543788642824705f404b85dd1da1025e00586f1080e048c33f82d1012e053417885bb1212191c321855d0c120d2c18c857d0402200c00589f30b7613442d4812f07561dec3ec8d452a962d72178c12305a2025c0a6867f080e002c37886c1101e20543bb87092e9a175c30486070c8e0a84230855d0afa1a5c4588ffb05e1053622e8283052e21240c682010cf9025e203800b08b60b44091840700161b0440788150eee1f1438481030c0619fc1be855d2a6e1a5c0a683a105e217ec04b89c286fb21c437897330c0a117414b84530402529c33e958285a3048c203800b0d160b441be85bb06d61a4c070847f0c3216ec35993c309f60f2223fc5bb0eca0b7e22382df11690df61688123091e02dc33f840700161bc435d880f102a1ddc38485d706d61a4c90480e106ea3fec17886970aba551c323845d0b4a1862168c40702fb002c1684123880e002c091837d0a021824303846102fa175c193c90912b505f6091837d0a02181c00584070bae242437882a10d660c9c22e829708a618dc90286e50cfa1a9c3528d7d28962a849869405165e478c0be84d90e460ccc2f843278c0e175c48486f10542191c2be88d908de1b9436686a708fe2cbc2678bb11ff605bc01483268a031bc437484532e990df6203837d0c0621da230c39907221d1c073445bad86267c7e381fe86fb1bc4374842d085e114c3a3872f2e6621da091c40700161bc4091837f08b6118416885d70b4a191c2ae88c51a69048e203800b0de20bfc188812305a2175c1da837d0a02117414185a50c6e175c30c855509c61244a9284468b4b03fc27d867c8a03175c37883c50b490ed62eb86f108a6095432383c50aea0ed21bec2d10bae104c35986f106fa117414186cf0cfa13ec28086370d76203c16885d70c3215543a285f089f71acc9dc86b90e6e0474331811e86fb1aec40785d708261bc41e293c320c61404597873d0e810b4667182d08247101c00581230bae1d9462f412386220bfc203800b0de20b442dd86430c7e117414184531092048a16fcfc717a50b4635d880f0eee13ec16887ec82475dec005817309a2131439784db00ae0df409182df063e317c0b988a10e6217ac332970b0c7a38ecb61899f058a07fa091d77b024619f431e8f0b1b923a343fd8ef682475dec0058173063e040c450873108ca17ac33281230c7a3c2c6e48e8d15c21fee0da8d9c88ff1a94353847f0cda00b4015801b103d1fb671883ab17811f5637697428f8f005c3e3400d879a00323e8c6b325291816378860489171aac24540218b0600823e6c15710f50a1600a8284855f002c157403f809600fa3e3c0d51efd007e025801e88cb43ac232479585ee5efa3c6c1fd2acd1e260fe8964801b0d94006476d81ea40fa3b2c9032771140635d880f0eee140227dc4fb19f11d165b0873daefe1412280c50114d1107e95783cd083d14062808b0b02762f7238dc2432a5d1c0e08293bd088a005cb8446d990865a8a369d5db2b351b465be95d71752125ca4845e18bc22eb2354c6810c2231aa347d77f101d1a0655c8c3b2af2312a333c863132e199a30ecb072aee33d2308c6b32d890126b1580488bf732f46e28cc08bc32f5caeb8bbc8b333f1c2cc45b5892e2dfa209d4772a6e5dec9e080b72766104a2d9cb0b17ba33e454b94528b332d945a295d7169d15be4ee8b450bf22d3a282caa5012e2eba280c3ab17b913ee585945317b9120e241844489f302a48ca44d38c0213f49c244cd95fe191a263d451171d0bae02582ea89834b04a7e44bd8696600433644b9850e11ca258c5d703b112262c093b3268a351a243c0e7088a1cbca438601090510161fe8404890b005c0b4805889075c24224ce8f07f11116147840f1c4510ee17e94b088271bc47c743b387664eca208c5d92bc62a7c7d592e8880b070c1894403ab3e4b441f441ad885654fc0d68fc487f30a3c57288ca87ef0fec35286ad08560bd448943d987f60c4c1ec81d687cf0a549b641c387fa) (ReplayFast.packedGroup 6 0x349413285c3054634b20f4c0970022078c60c8b8703d607a4abc81ff29fa04bc1c641ff9ffa33a435f8265102e1fa4706861c83d700440f18bc500222bb46868471149255dc66d94fd025e108468241e38022315c0f594fd025e078c2c08d7c83c700440f141eb80222e1a0f4c0111571078e3408b86826b1bb409a41ab85d643d209ac9a10d6e080437194a90c0e380a008c00b002204d45be8c272a4a18c4a7e4135801600445578b7d29fa051461140118016004205cc56311890256a92849129fa04bc9d98fc716c1004604a80b90022549424b84930356549424894fd025e28dc9d992a105860b1c0f1813b026a282462a88fb11fe58241ff807f0df2363438880f525ad078ea7e812f03d106ae00892a105860b1ca7e88ef11e62ac409d81350f1a1be41ff807f0e2201cc6c640b9812a02e4546952509221af45c1880f102e16049e193b30e921fa4a2585bb025e28bc5c240b98b6a549204ac09716f65714608952529fa124409781e2802300440d5800b16fa53f4097952509220254557957718464ecc6134095825e2b446638145276632e2008c0970356002ca9291f50922126424b849300221af4406878107a602e4a7e82c3025e07ac1dc8095156207a69d98ab4812b1af440c8797102e1fa440a8709101e1ddc3a487572c1209949b5924d0e021bfc37e841d08361dcc93e81e9041202543ad851125365cc42a3862883d730440f1d3b3182902e604b86bd03c602e414e840904ce39220f1cb9f172e2e645c98a8f27863ebc2dd81eb13c1004604b81ab2a4a47d424984970932124400581ff03c653f40978011040e301c1328c0b0546170c6014011825e0b0c35e880f102a20643a487e10f2e0ee41038265026a4dac92687610cba196c03085450e0200443c587ab294a196425a4207954e4ecc55441e380162de45bb8a8b04ca078c15141ff96e62fdca7e812f27662fe20f1c5c316e906ae0d5800b012e07fc35e880f0e92549424881e329fa04bc2d493b30b76176415a41e397222a445d78ba70c0654bc9d993c303c604bc2ec820713c507fe0d581ff29fa308c0a28aae83ff002c5be41c1ad4e28da0d5c00b012e1af4a928491092e06ac0e094fd025e28dc0998679186e0edc55888f51ed2180c376878d0bba2b6c54e80690402520c47841c18922002c0e085d727862e0a0e0c00b16fd06ae04b81ab1f8e53f40978a37165506ae40a87090356070416885d728961bb49e186a717a242ec58c41c197822ef458b8bb30dda590c652961a83572e5caa08b92812f06ac04b81c118c2170c62541c1838206ac04b840718c231b41948c2a8383025c0d5908f00162e1c5069739157105760ae8fc72c6d06ae04b81ff0356070437794c9073e06da0e0c1c104c606ac2e18fc71659098e0d581c10016170c5c041c1812e0e8404b8fc7166106ae1d8826303fe5324377839b073e1b0440781ab155e11c450141ab8762575c0ff86ef04c653241cf840d0016025c3f7864f0d76124440b87e9038206ac07f867907650e6e1d88263081a07fca6486ef0016025c1cf839b07ea2e221d8c26303fe5324377809707620e7c1fb8a2d2e722b421cfc393081a101c03f8b0d00320e7a1fbd5d52ba6514424883c9825e0ee662a93b318710ec604b83a084c70ec413180970772101c8f982c5165247cc1628329166d0ee600586bb2ba6124405cc0b91f5e2e0a1d8c0970762025c131800b1752002caea8bb52ba62f3c2488fae8743002c5c2426384c60e841e483b923e6516416289ce8793575c1dcd1f3058a0ee4b9c89d129fa54940978491276627521dcca7b29fa54940978491276629f21d0c263012e0e821d8d54916610e868f982c514fe5ce44eb42638016025c5c286bb102e1fa45be8a8d13be098c7068b8a873717841cd83a1174a5e8c4f143a1abae0a8c13189e487372a4caeb8a9083ff07fc63843298ac60ca20ffc1ff0736170c629439f8726101c189840d2f7a478c059834f0d8a5e021cec2c51b650e6e04b8c6886fb0d7c93541ff812e0efc0ff837d0d7652442488faf18bd0df600586c128a25244097849127660e6a194cecd064f136c76842b586522b3a151d3991c1907fe0ff809714720a8c0ff8b0b28a633e2151c1ff00162f720ffc097054607fc57482b505bf0ee465f42b5ab963112151c1ff012e5f14aea8c4483ff002c04b81f997b62f04aeb8bae81731b445bf40b785be07fc35d8bdd29222f0424b8bae812f025c05b8295017210aca1f89a10c0637541f389ab0722240407340b9812e02dc41c82950de20fec05c85b3153e578c2ec854b00fe077c0c98619078a4f0a05cc097016e40bc14a83fb107201fc2ee903303be2104097819301721acc54f95e302c610442be854b3002218415a90970722101205cc2a3180a131a05bc097016e02e4a1f860318ad02e605b809710722f745858a69088e5ce205bc09707f620e437880b70d6607e421589a11baa175c16c8785002a008c0b780b90d5e35f216cc42b0d6e54fc1fd868905de0fdc16c41f9816e07e416fc61118f507e605b8097107207e47e382de83f30fec2eb8413164227dc5e685050b8e405a0a6cfc7167502de04b83fb10721bc40b9814d08561adca1f89a12992180c0fc953f1baa116c33f86c1102a3b443848633135611a405b837f07223dbc34c888101cd)))) (q (q (ReplayFast.packedGroup 6 0x4da205c0fb253d10165c4977f166d0fdeac186e70dca093c1b787350f06179429643f5881e1bbc97643a1826e01240a683a1076e0a1c33d80af2afa0afc35e880f17123af4abf8c3e876f103c14396a3051609ec1c9947d0636039c278857129b90e8609b8049029a02bc89c83a1256e0ed61c9947c874304dc024814d015e19ec1d043b3ae2e05d400c90f487631354adf43a1881e0e4cabe8469080e5c5a1cfc0e7106258fa1cdca9917110df601b806c8653056cb3f4319aab25c5a178c0a5073215e408742df926a3f1c4a185cd0b9e2ed20fac4f703da17b20bfd139023a5c549ad8782812b012404a813702fe0acc30181f48567218c14786f1081e521ca4d8573179105fe378840f0cee4a548fe869d0dee05fc0fac6070c1211844ab88d9014a0fe20bfc863290e526c2b9885682075dfc59a409598f604dc37880490cee48dc04a82f104aa10fc1b9837b27e9025609b80490aee521a02cc67900b20cfc339866f0aa65bfa024c095020607d409b86ef0726081c2dd817f05660f0c33c8048856704dc3778393040e16ec0bf836283eb07d409b8095020616ec0bf8fc705be3e2415942df8b762d240bfc17f02870e4c0a141f5820616ec04a86ef026e07d41c982072c6e050e14788630286255c03488c683eb04dc08180950b7605fc18c81370b76410c0bfc28f028604fc03486070c1211844ab870307f1040e04a813703ea05fc08183c30cf230b2081c137012a1bbc0fa8393040e040c0bf8c2328b2280a103c40f080e12e20bfc1f50206025416f8137078619e4360880f102a1c2440687812bee081cbbf88170fd21ecc22081fd17de0f4c63b8c632a9a2c0cb988e0d26de05fa16fc095020607d4360880f102a1c2440687812bee081cbbf88170fd2110409b81fd064a0f4c43c8c3911e60ca2103c393026e40bc4ab841906fa2fa4502924b186907d6360880f020607d4bbf8b2883eb0254360880f02065dfc09b82df1f12081c59186c1101e5dfc40b87e9101a1e0440a87090dde2cdc0fa84191fb507d60fa8b30840f04dc04a8103040e0b7e360880f2bee5dfc5954103812a04dc08183c305be19e45c4437d851e218c4ab85d7085a1a1216fcb7d012a1b0416f8b71026e103c40a8709101a1e0440b87e902063e245c586ef170a277c5818e0d06fe0964237968317010b7e09b80950206081e14786ef0bae5d3409f890d0c1215f40be410396fa1b0440795f716fd0256081809506fa0e6c10382de873704dc4c98a50840f04dc35e880f040e20d42e785f919e10df6619809518fe1b0440b87e9102a1c2440787b3065611041be954d1c1a2c0c9b797310a8e08d41af80f9124649821bec10318d10ca6aa68e0d16065cc40bfc6250a8e05fc1be4319826e264cb1b42078726103c203828708e61b1417982068547205c3f488150e12203c3d9936f0c4902561518095171d0a8e1518103826e1bc414781030726255c1a18319076a5d3218cc103205e04dc1c989570832338c35d880d0f02135a179c2bf27a10bae967868d0449040e09b86f105d619f449f831902050bc69ce830d12ad0bae09b828f0de20bac1cc8391088a0bc40be824f27ba5d3408142f1888a218c71486670e5e234a175c13710c60a3c378840f12ae27f417585d72e9a04fc12a857d09061f9c22288e30ece07bc2f2816911bd0bae09b840f12da040a0bec44508921e0a081c10302f90b4615685c4856b3f1c59542a38b3207e2150c67704021742104c2cd059504de0058209056a0a8409b813303c60a8ca7e813b028a04bc50497d7186d0a8e35e88170fd253f40a2812f093a0a8ca928491214e48c41dc87cf0aba541a151d5250922429c6084209854204dc09981e3157a2ad424e86bd102a1c24104855d156e2acc34b85c30cfe0a8c91742b5826e0a8409981e3151a2e0c35e88170fd21274a928491170a2dec853923104ca2dfc2ae8930854304dc09981e3171e53f415097ce829b05345c742a38be6606a09bc00b026d07c62bb84a72a8e175ca258a370c8e3f0c941852a826f078c09b867b03e21acc91282a3171253f409782f0854704dc0f886b303c619ec91282a1aa4a299c62f41f1826e0a8c4ac82d1056a078c35e81f1156a30dcabb8c5483e3203c3f786ef081a13dc150929509221a8434f86550f6e4e6ca769587057e07c488588b085a3078c15a849d0cf6488ca7e8d67156a101c3c442b5881a078c33d82b518be2f1c27b92a1057e0e4c639834f221602b418d831d05e622843e3939b01ce5a9cb2042b583c6317c33d92230d3e0c0a151c13717122e3c0f1952509222e0c150c6ef081a19ec27b929526b650ec34e869f014e19cc18d887e826f04dc15182a11f8e53f40979525143e2d6a150cfc703c62cbca0682a0854704dc5c481e30d7a203c3f7826705434e348534137826e3f1ca7e8a77028a2caa09bc1371712078ca9284910d7a205c5c18b7f0fd22e1427b923126b61724b2694f90d5600644c6413783c60a8c7e382a1056a2cbc24e813728a10ad666f845a8547078c5c48b8f093a2e0a13fcfc7165d099e9e88b8304c70b145974209a92212449188aba840f101c03f8393081a09fa0ffc0ad09524d6a0f5c4f70cee160425393851ed6093c78f41e9ac2e00420f1d3350023078c0088c2a83c7002c008809703c630640f58ab903d2) (ReplayFast.packedGroup 6 0x5c635c800b081219dc055856702e24fd474c837910be0b6c2c582ae82e359940058409063213840b8414d807a15dc09b81d1026611f4204861b0cee14240fe86450d9e3cb498c814c82b304b401e81d1001604cca2a82df0aee04dc23e84090c3619dc28481fd0dda1f54322819d26320534984815904020f1404a41598aee1bb432286070faa11f433b940506c2029405582190442039c3f3831f0dca5ca40ac42718cee14b43369325014a22c20a6cecb1c8e3b0c70280fb0a6e08c42b487bf0ea609c40d484e11b1504b601e81d10266515400582df026e0534352869f0cee1bb49848a83025a0d861e296de825b192c35686ab01560864110812d02b10d4615682da85e319dc27b86012f1a1aac17281ef1ed50b7e01e81370d82203c3f781d1026615dc457807f0bba11f498c872c84cf194c336403d801600f20aec4f5005d00f609b81d102ba02bc099803d09ee4d6c26894dc83d70c74027403d85e204dc0e8815d082a58c4099803d0b7607ac01084a70e1a5aec13381690b2e0c7439341eb8742057201ec2f1026e07440ae84152c62102409981eb094e551427a803d04cf0b3416a898b112507ae0e882f106c100f6057832b0a1207f41d88ac922ea405c7ce803d12a105760ae82df03a204dc099826710860d440f5415d85e2057216fc1d105e20b7c1b0c4091ddd0bc609b82f106c259b409b81d107361af21d0c13703a204cc33b80af082a30dcad08c54873720643cb880f0eee322c45f904286c304dcb3682f10d7a203c3bb90432bc22d22178c1372cda0bc21a8c6b30cee160427b95b51ed64e6c0f782e529da1b6cc0642f1826e0bc41a8830922190d4603f81a104ce47cc0e886c1102a1c2409983512a4a1244918855d162a2dec8f28b8a86a3074409984f70a123f1c16382c32a4a53f44468b2b1122125409c86fd0df21ec438884e900e63662178c07f0342142409b82f1065602bc1d882f39f3a38dc80b42678d82099c40742f18d82203c17981d1026601fc360880f03420bc48ba84dd04cd0bc60e886c1101e1fbc284813304ce13dc26e8f9d23a200dc039870f0f3213a423c864e83a3002c0244167a00a059a081d6c908c902562bc9258809307441788491026e012404a86b3020619ec99b87050e0d0bc609b81d1051609ec02481030d7a203c33d954529d65cbc2a48861071e51f4383831b057e44920e8c049026e025435981030c6a1af4407840f1b364f7c159812f02ae0744252802f05e20b9418e908b28fa4c942a9920885e319ec0578b890c5e3af20e8c137012a012408193df02ae103c1598d9b2a8a074427a802f063a0ed20e8d4eb2a8a0ec4ae04103812a01242538049020602540e8872918bd0746024813703a2040c10d8a4107350ace0b4967e83a31af440787ef271a074408184ed012907460818049012a1acc09b81d102ae05a46cd82e50566160462f42b38d7210020e8cc7b020702540248137081e1bbc1e187d102060a3c46a82b30a3618241fc4103812a04dc024840f0dde1f440e88287036e040a0cdc8650335074609b81d107e90b4603e82f08543149cb0541d1826e012404a83c3085e07440db813700920254377840f0fa2040a0e8c40f02be39f411285272e3a169a04ac13700920e8404a81d1076e19eca1d840f0dde48dc90080af27be44e408e82a107ee11ba150d70929da1b849cd41d1881e1bbc33d958328760a8444a81d0854351f4168870683a3103c377867b015e4f7c89c811d076603261c98206812b04dc207804901920a1cb51828b04f60e8437781d1246e560c04a8201054223643724095874204dc20780c9050e5a8c37781d12b062254367809505be09ec0b684410bbe06747678e191d663a7c229830905fe0d647708e731d1a08f44f4841e83a304dc0648049050e19dc22d81038d82203c0818b8882ff0474b8a40c98742104421786ef012a04dc0248509081e1104064845108c20d8433b835102fe14842098225263607441878b5283a306841bf813703fa16ec0e886c1101e20542028709280e1a643f782fd09921944327804508364fa43878799083a4404826806c883b15048a4441b9efa46947cb4413842a01fc846417f885e10b4207822b2272053c3c1817f215e01fc26a81de86a30d84217846108a2103c22081fd06a2104c293841b2cc600a418c85df08b6471488d914d22ea0c3c117915f008a01b47ce441b83fa08542ef845b20ea47148a690db00860c3c8808f9c882710bc216840f045644e408e971502fe1e0a1b0c42f08c214cc1cc845113ce1bbc207844103fa1b3c91b95831c8e0a840b682fd061e0c1c74b8e7f1b16399c0438361006e202c7028351034201b411793e51c550d461a8859c81930e8420886ef012a04dc024840f08e6081c06486770826149c292852118b2029446c860b0bbe17a435385872b36447c18884e28827103c3778207085e10b41159139023a2b34b8a878302fe0bc446c417f8c1613bc29585e90d4e40b2064c09506c604dc02483a10822279c377923702fe103cac1842f085a025423982eb0d9e104c05288d9205a05b48fe80c90dc2154c2f48c5881931bbc22086e30aa215542ef8ef72346386472c8f051d663c2c03082310191104e207822b22720474b8a82c082ff10bc0bf80a5054223620bfc40f02fe08aa208c3a107ea)) (q (ReplayFast.packedGroup 6 0x1012093c05d07c60f6c1768429084e11642278245024e3ea4125813c824f4d141cd86b325060bc4093893f02d20a2c0ab872702e2039c158836709b6167ca518a3c824f1acc910829b2cce042c160812721861ac2160c59b0902138a093c7d1024d09161c68c5e827b0bdc6398794824f004469b405d87f611a402e903d07d20c4c65581bd048a0afc6a3848506c6177c83a8d3714b22f4c0a091f3187501761fd846905de049c02e83630bbe46fc8d68f9d21b603d41ae823d023e05cc145820f22360f3c073801f010a14cc93b9016823f436c7ce83cb148e41d41ef811324dd017602e83fb08d20f3c08f8c5e80bb01741fd81272da20bbcb7a846905ee1214abe821b24421f0202ec3fb024e5c94b6882ed2dea11a422384852506017407183cf0486092408f8aa1027a4a9c69b8097094e14ba02ec3fb08d2049cb6882ed088e1214941972505de0964b7a839d02ae083c0fe81690516351c017817101ce04f48fb84a3097616ec26d8533058201748d58489201a45bc47086fb28cd12265a28d510d82205c3f48b371c1a2d621cec2ef24421f0414d810b20520bdc91082ef0f8200441ce8d4e824f0fec2348cab037a09140cc81271a8e12241b185df20ea29645e9814119cd12261fd8469048a066409381bd090b5d442d1448394d21a3c4fb447f8626066423ec029002e0b6a23cd183235a0d6c7ce831301ea0e1c19594132ab245b2239c5bb11060d8a0cbc8fd032d11c6378846d050658ea000d2c300024402232c893069911862a6978c88bb1544322445b8aee175caa381f1236e0f1430c41d98bba0a5437883e7084e0762228c4f70f6d112620783c6888f0b6c6bd95fc83f707ec3af8224888b2d340a28a86887f10341e3441f8d5e0e8c1d28bb10b4605c40b7441d938e18b220dcda715ea0ccc8324411ae4a0fa4208867288271d7c45c400f801e49040cc441185fa5bd2202d04514b11006550912e855b0d4c1ab82ad2e0101e625184d5112601e401743f78d8a1b34239411f8ed21c6a023c047078e0e6c0bc838c808f103436686b300160fdc35b953f0cfe08044d58259071a1d7cb92811f0e6e16ec6338c7d008e30c21fbc2a107ae0fa21d0c3a307410fd620786b307260e6422a83f52e3a5c2408e8daf2c690fd61c9839908aa5224bdc43d7ae4a04f2194c8d119010b5610588d108520e6c0f782e5084e0ca427e84ff01ce00bc17682d486532344214839b081e4e1413386c508e6083c1c642d580165eb403e86c505a90b4637884550eaa2162114c6f106510546253858102a20bb41f48427085220c46a38489042a0b4411443c58cee034c27885732fc109c633b86f106860edc91b839110b215ec2788271290d0ca61a183b707220ca442c40ab895202ac9ad43b7881e10a470b42d597f60b54189420b82d2082a1a3c6ab0d5e532a150ccab07ae0e6a0a8d3b30b0256d40ab802f09e605449c285ef2daa0a841a3852a8027034433b849d014a13dc00943b597b255745df43b399aa125c68143b19ec63fbc8959153036a45621d0c2cd2fbd0e765898be316de0e7466a439b8b02351a1b0c60b01cd0d4633b939b09ee099a16cc3c70d960b62194c6010e5e521a16cc6f1085637544d089fb05b2039a06ec42b1baa268442c80dc863313dc918935b131a0064a7c42f180a20b6a16fc29113550b56aff8350859f034c2bc898685970c7408142b38d16156a0afc6071075016633c815f082a588cbd487df09561aac2c2872700b20b2a157c0a9090909f614188da845702b42549256843f5cb43cd80e680f30bb4265821880af02a416a8079095605a402b421980520e8c176934282e33b5442a41598e1a5f6cb5d412d85124bd2070c30f1f2500f607085bb007a07440998677026e056420a8171026e056401e81d1026604b42bb814da8aa002ca7594dd09e205fc13e814c82ff02bc20a93df02fe089a0acc13703a204cc33b8159025a03842dd803d094e5aecb6f8221031a1922104c0ab2af50566070812d0016116a096c03d0aee04dc01e828901c216ec32386c70652074409994310dda5b641788c5e81c300f40e881330cee04dc0708415025a05640b8c6b3004205c431e94eb29ba583404884f7108e0b3432582ca82e3008420a8a8127be0acc0ab884711260c742cb4159825a04dc07080af082a002c01e861b03a204cc33b945502b210247678af302e209f431e9481029905c6057841503fa4f7c1139717229a0474566970b22ea3e744a490da82b304dc07080af082a00f40e8813305120ca49ef8227023a0b942bb84150cee53aca6e825b09ee0822096c03d0bae04dc0e88133007a0384a2a815900161774096415984fa18e4a6e84f1029b1eec1ca831b28f904b6057841527be089c08e971524ad03860e8813301c200f42bb96bd2461038601e857703a2002c16f8409026619dc09b80e10bae129c38696bb2dbe14a4355821b0ace08842788641031a186412a96d716763f1c5d140e183a2002c16f84091da20744005803d0aee0b7c204861b026619dc09b850901c218ec319812d043e2642096cecb1da614e426a84e115ce4a246c540e1807a15dc0e881330cee04b40ac86b9029a1b1c365864504ce13c430c80e117f60b3c15c414d807a056435c812d03a204cc09b82df001619dc0a686c302e25b7c11584a915b9) (q (ReplayFast.packedGroup 6 0x38cc7af41d99f0a3e947a48e331eb5064e14384070122154442c825308820954127939d081e11b4233883305fa06847cd81fd060e3dd47b68f3d1ea6102c7ae407980f21d3a0a4c08d01b21e742bf40dd8016052406e8046828f1bc4227864481bb052406e800b002a008c431816f03b2051c2068cb6828f03744318015001602440478025011a109c21582db032619dc00882710cea198c4528147133109c606c869283270364048819283b3022c046842b07f60db47b7888682930374213842b07f6002c81782950292009400a809110c60b6c0ec8271057619dc00889ac84e3036490441d981b202441fb81938d260aea0a4c295205e0374214842708561bc41fd814903260fdc15d81d90c8a156434941d98576153424780e68327037421484270e5e0374214842b05a2317a0a4c0dd0852076406e84290856216427e8c5e81bb1bc41fd89fb101209f40a4829507ce1b341c882a101ba09c40c9885905520aec430845c8553216c2ac86448543023c048843b0ce509f61fd800b008e023c011809101aa0664208427187f60f5cad9421d888a2c7a086c10d0a59014e2eb86b30dda129c38685770c8e072cb5d929510ba1abc31f91b700a64d8c10e841702020d241a087270916577cbea4245812213fc44793b28227044ca8a42378d4a1ab417c9724845303dc079915684330184044853d253506b61ad950a832f1b14298416983a204ca0a8c08b012214b20a3d1f51a6d04f62eb96ba824f03440678434823f0d6440941178c6620b42f540b781ce4bdc12396d0812f56348344079822e4c3a033c085250d01762a68692808f0fec00086f105b2011c02e812f02e633b41148473076e5eb40be82711aa21aec40787c51a1633f202ec3fb008e000416c805d061e0fec1a18c811c62138403c405d87f60174023800105b2019c21480b7072611542268097045211cc0fd904514e61aec24189dc812f0004023805d00ce10a405b88590a66109c39783fb05b2186c6408e311e5e41cc1839057012e1424bfa40b7808e0fec00082d9068638c46f0406787f60b64220939d07d232ac05b80671c620f2c82e906b2076498c83340678de20fec40483e92e1e00a423892d108be019a05bc6f107f620241f4827d08fd017602380010de2186c1fd82ed05de01740b995af028e07f4676822906860a3c9ce83b72f5a0bc490b82fb03f60f6c1f183f9090e598413892410d62399c6c58e471292381202ec30107f60b6402e8883190238c403ccae320e90176177805d08521cbc1fd82d905fa186c22083431c623cbc834907305ee1354264905720da41bc01b93e90a6e1ef438b850b0ee641c49f385d520f1017602e807907f64e7417789f505fa0fec83a86f104fa41a4397878520e60dacb63869520f1017602e807985fa0fec9ce89fb05de09f4073807905ee004203cc6f107f620249ce82d9078a31ea02ec3fb273a27d479782fd00b60fec83586f1101227ec177844104fa11a483480e70c6603d429991f720ee419c120903705ee415a023c3fb00020b6437886b30bae220c023807905821c345d8816f0052046c1f48427085212c422a805d025e0c4c15f82f10c22354405b9255075d01e618083fb00020bbc17685d71106011c16c86f1088201e421492eb09621cbc3c2817908aa007c8d58e51027a0bdc22d9235012e0aa4539893916bd01e617e89fb07f6175c44180470de20bbc16c827d0ebe039cb688916808f35f451b86a70b0a12ac10c9014800300041b183fb1ddd00061fd80010d66011c160805d89c210e2023c30100030fec00086b7078e54fc215943f089219fc20182dd008e0d8c2ef814720ea26fc4fa964f0d75011e1fd86b7085650fc20182fd07f61adc215943f08060bbca6483c70d9a11246ea86ef08d2484c1248793131e1f0481481ad0022011a000c3fb20fa000402e83fb0d660b04122807908ae0e4c21482b1127e055c3af8859023e0e6c0a882150cfa13f42f4854b06522944768859f0a1e30ca08fc457127e216422a844d0722183c3c183f522721c3441887d10a4213241594079825e0fec1c8839907260dfc1f494b102f632ac0de875f0542046c0718253241201e42078169044e02d438685bb0992047c69b8a591a6a4aeca03862118d1047e7cf914f230a47748e680f31f2901e60718aa12c2231740b78019095601441908097280a1c3428384db0a55017617e800187f60f2c02e842708520004189807906c6177c8d68f9d023e1d7c0b993ff2df2436c0148236823f0fec7ce91ad084e110408f907507ca00d410c842325be11e203cc3fb00020c4c15f805d08520914097875f00a25d74093840f02ae0d1c1fb839d0736527c16a82cd00f2224c0cb82ac85ab0fec16a8c7a873b34dc35e958917a50d1e9a2839b1a6e47d46384127857e05e41cd8d370d7a47c409342c18d4e0d1a093c9790ca2423a000c05d0852109c1fd844107960bb4975812706c6177c8d68f9d21b6047c0b981fd046e00048a6423781ea3b3c9a2801f0516446c80b80e70ff2021411b80330a6620a41af835923b646743308fbe823f3e748d680f521b6047c52380c3047e4b648ec87172b16152c2ac877312e20e2a093c05d07c60f6c17686b3024e0b040b481570e4e0d9c63d42c1824e017421482b182f20e6c62f412780ba049c97583fb071a) (ReplayFast.packedGroup 6 0x181206dc6a70b12036c3734329881a180c3768f4d0bda1b4c350858723de154c1838502861f1bb44ab8279071d0c1e2068062860b0c142ed8a12860b16ec2ed83010016277ca28812f071a295a180c5db0602175c50543018bb616ec180800b0d82203c3bb83a913bd0c062dd86c10602176c5064301857e13542ed83010016277c407977f13960c1417c8a08860b205c3f488150e120c042ed85bb14060044b98954d00ae19fc2f98a092116040a180c5db141d0beeabe86f285f34d6c2c093b302de3daa178c8ad10d50ba651890b513890b86981965d0b4d0496981965d02490b764fa8f8085b3175c9e2845a82fb600c0be86a70ccd09b613682e10c590b562ff950681bb03745c4416f8096047410a816e803700b400d82da85a302a41a9416582ce0592165d75b1f410b06b858f2d2cba17aa159c2ad0f750ac697084310dcd0ab6301825d06f6529a152c08905490aa602d80f324ba0a82152d5190e490a8601c9226850b03c42b4427da0860ed2138c55901cd09be38787992a4506760058047033904860b9816f02421682118c00b02e508be02d82350a725f9c38992da84531a7ca7641d991425ba4017419383de16247b541498cf210541ab92d501520b2a07bc7e711625ff2070d57517c103160998c7881871b1420a80a315b23e3205ec3fb279d02d64f6803d13e901e624e86030cf61bb435086cb0d3a17ac12e86e7049a0dec10f857b014e55acb99810906a501beb2786bc80d7106c2dc40678032456a006c287080e0e641c8800d0e96152c033939d0afe01fc3ce82532c79019e12a874d10c60522006c00d00ce0a1c203830f1ec10036033840700d60c3c7cb8adf001901ae0358067080e06840fe844100de02d487380790f4e1ea43a99269017a499c11980e0816b0c3c7d0865705fa3df203cc255080e01ac037847b00ce06840fe844121ce1e9c3d4875324d201e405e926704620c3c05a8f42817b3e6c8eb82fb060a4604a59917280f306841e5807924ce3e6c8eb82fb103a460203cc3cb018608c4174830f1e860f847be406fa7b20d2ca95400d801a0a1c203840f07260e641c8855510b20954127825308da077c14286c508ce12fcb59406b80ce00342038f9880cf00341438407034207f41cc8391088201ac114806703b24b6438a875300f209bc119822f00de445c8de808d26621d9c2aa91d3238e3e5405a83e122fd01be0d08407050e08a40ec92d90e2a1d4c22081fd00f202f413780c5045e08cc387879924f6019c1c984eb0c3601ac20380b5079601bc30b85552376445476183e107ca1ce487c917d0f4a465a03cc407050e00348a481a1080e0a1c11481d925b21c4438e81fd00f2500c07b81930ab221640458fec83270a1c203915081ef07f40d08407050e08a40ec92d90e221c7403c940301ee451c7f685550116216207bc287080e3e5417e9128816b4c6c8464079880e0a1c8a54067845201ac0068287080e07f40eb806701e603ac07b819322c63fd4045821510b244142aa855922ba459c23d80792e821e8a03cc4b705fa44c2033c287080e01ac0eb8229001a06840fe839925b21c4438e806700f202d4046821510b21d9c1388555229209f4a01914a84fb3fc47ca82fd1fd502d603c81a125b21c4438e870f001a0a1c0fe80b505420a94996827c854b4414a018fe285430a1c2039148816b01e40d092d90e1e1d0c1438229001a07f404588590a66155405a910327fa428205ac393080e01ac14381d702b60e6405a81a125b21c3c3cc91470a12539a03cc1a125b21c543a9840703fa11041378f13045e42240d092d90e2a1d4c0fe84411e26019c388871d050e101c03581d7045200341cc808d042a21643b3855521ae01e47f08fd91f2a0bf47e640798066026c28690d880cf068496c87150ea61c4438e840700d60a1c0eb8229001a07f41cc839108824e74a9586150aaa15640339085042a01e478982331faa438ca0190e480f301e411e90a104fb428ca018fc880f301ac17e83b080cf101ca95839104520e649ce82870c2a15642aa853303424b6438a87530e221c74387879900d6075c00681fd088209bc033821504e201e48aa915322ae3fbc23d850d09cd09c68b28ff9006650048b3407980b60da4a7993671fe5019e0d081fd0882101ca95839104520e649ce82870c2a15642aa800d00f20bf40334229801a0a1c20381a103fa1104071822d04aa093c129952b03b24b6438a875304de450c22092d90e2a1d4c137871300b60e44114838521464a1c34990a88453110496c87150ea609bc387874327fa43f203cc07903b303cc07b914a80f34b6438a87130ea609bc8a1836525ce428410c909e801b0a1c20381a1081e07f41c98399088202442a88859045a09541278253273a54ac2368467044a5dd405a93ed1066053c006806b03be0c1c17e84c90c1e4f64279802f054a01e403381d925ce45c41be914283b303cc11480f7258a4412033c06701e603dc898406780b64b6438a87130ea609bc895913121f6019c89a407983264b6438a875300f209bc84a419381e603dc8514079a1be42c486a91a521a50036187800c809330340248c08801b11040fe8407050e02442a88859045a09541278253273a103c236846710660bf40d0819303b23d0c03c8f511eb23d54933800d0ea101e603c92671ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x47942b18b7c8373002c9188b7b0d062e2a0cdc02b0016066c2e18a95001600ac2e789df0f1e410a0dac6bd00160744a9f867f00563f1c5c588150e122e2434b855d2e6254942488b8324622df20cdc1fd1f8e47d415f80112a4a1244005802b036a066c5c141b5801600ac0fe832b0d7a2e2440b87e91706410cb2686ab063106b65e9819b8b024f0c2dd86c1102e2e243f4964c832f37ac6ee86951be5063e047809101ae0364561417d95aa32241328cca82d700b433c864b02d5059e047816682d70c740b3415d812205720b3c66f2fa219ca0b0d7b9046d051e6ef86ce82630924138405f80be43b2094c365047a0f343ae92ae824704dc638411f8016048408f800918b1047e08f85bb1a6209cc5ef411f824604846908009023d048e09085bf19fa0024672412182ce002c4f585bb277256ea08fcd070b7e339208bc6ed0c1205ac3ea4113822626bc4e6826513ad044e42288c114f1042620a8062820f002c20440f1942a038e5068a130016277c07880e300560c145039389101e1fbc0788123141103c65038a0515c61aec40787c5209257cc4d98a031f8e272c20a80af0cf656845048009005503a609085a881c7002450440e181a210c409a8f4681b7105416840c581e2500a05ac415055d02c6082940a813f19e418140798d5612f2035c037026206b2034c58127664d6c85382151ed5010e3e981288077129c2bb944b0bae0b640cb85812c224a0c488402b98c200ac00e8c66805716346308c672d4e00ac0058b8507925142015c013005631840b48c6680573184633802b00162e140098905026e00f47e38b3100b206da015c7cf18cd00760098c39007a5714614401398ce007460b8013025e00ac01d8c39008630a4ae28c60808731843c8800b170a3f1c95088c3166100ee097858d07721244be6402b825e002c5c28ab7028a04ec01d8c38803b002c5c2801d00562adc009812f027600ee182980a80570fec482802a803b002c5c2890518720fec00e8145156e00ae2248c68803b30e43e7939e8027002ca7e8b84801301a443886030dda0024009828d041e3d342f686a7055a066c15940138c060024916802b0dda004c77a81610d4e045a009c6030012268405a81792a5e08c2004c6030dda01e44d088710d6e002415987311f165f74411881b055a1f043f280b5001624bc31c95470776132400e93550bce20b40148017262221bc23180130d621b2c94082db00220b744fa82e91bba37ac6f28dd11bb6379c035811e803b002c7a685870b121a8430186ed13421cc4411802b10e221bca99865f0d9e119420b400980f202d4411892f0c72180c37683cb0056186c29985530d0e155c47485ed0bd232ac0fe821304221a841dd84e10d9e14ac004832b0cf9002601d801d0012010c05881a500e61c5490e8113013e4082058cfd70f7a3f7204fd0252d5a4072021cf1d1e363c3c0c78f228013007401d80b10012027c39087c3050a3ec47a48fad031e3eca00ec03b1b4e02c400e403b961e00ec6d3801d9e623ce47928f35003a3cca01dc03b00863c6205ad7dd1046180c4d08871051206e46c040b181d64fe4b654079816201e437686030dd2529c353802b1e9a090c4388201018901e60588603294e1a9c7a693e50dda1ba42f495331452002c03c802b01d20a4c146810b020e040420495470166369c839906720d23cbc818907720de020c29c8359047e16c400240b393ea04dc4f640b18056049c123802b251e091c20c807904b200ac301825d00161a9c35285e91e9a28a49f080b101ca0ddc0598409053202d474081fd01b646ac071832b04ee04cc63a80e105962c3cb6587110e3a026480886572031038e37686030c7e16ec015800b081246ac12e8e810d4e17a4514861b01c20c4c24282bf01c60b2cb6587190f86042459c91b10cae472489991a682135cec35d880f0fde1ddc32883a91735038e63a973b1932323c510954317390386376860309c218fa06dc25d0d4e3d34005802b08124f94352863901b6137c5238a0114262844b2189ca81b709dc06240b384ba1a9c7a693e50c0601e40159479051220b403f80170512002c06d855d0c7207741848577002202cc1a680e100d62ce2070cefd01c2597c10e40db8dda177431f40b18c0600ac43886ed0162039a03cd4110212180c37694a70dd21a9c1b785e90aa601e205ac211112d02c607288f080f321c430188a91036126c7a6402b90e2180c376943f00f2036c0348295051e0a0c42882970e62039ca5386e90d120dbc1ba800b0d4e3d349a2882d0052005c01580b10a0607c416d80b500d62cd2034d73309b601a206dc0790c0650fc37680e501a6038c06d97330a9215cc13c854d02fa1cc206dc6ed01c6034c07280790c0650fc14787310a92154c0cd863f0dd2002c3538117028e114c22a84e1005211f458640798c0650fc43886ed06520c3c06d80790bd20d0c071854909fa154c2a781f302f25ccc374800b0052005c14a84532a421154b80978720be0d34185834703a227b40da8da6868f27d416e81b59d023cbc83c81b520dd0d0e30186ed06520c3c06d85e910e201e4206834300c61a7437382ad04ba21fc428866b072e5ccc0829280861f0ca43018871290e07b4187842d0e5d01e603c86348687180c376832901b617a42068503005607cc41680cf1792) (ReplayFast.packedGroup 6 0x105437680bb001e1acc2eb80630266268405f9443096207ec20f80e0817f1bb420a86b300c604cc2eb800b04b2070409781bd01ba240420c841f1e8d003e62f800b18ae07a405d84150dda5a8c52280bf0d6e26840608135001e03942ba86071226191420c8259078203763bc8c14801f317c00581e9082a5a8c4d080c1026a1adc52286ed01ce0ac4218979b01ee25a41bc834d069e3dcc05486c9001e038441f83a52b5e598c31983c1289a40d4830907b058604a2060c0d101a620ea05fc4150dda04cc083867902d60424ac1820d1d9e136c270811725c20c4c30383948177105435e88150e121bb4a18812d13361574462869706fe19fcbcd813306364b5205ccc57013e02240158c59182a4a843c894fd2a4a0afc0978491017230dcaeb9577184e22ec55a40b9825e305495082bf120202e445d801d02762ad205cc1e9016a169a04fcc572992074204bc08918ae09fc62e408980162e0a043c08706620ccc74a40879cc60cbc73240858d861b2c23792e4810727bc1de93128103002c023406986e6023c4088d14807f538c5c340198d920c8418a801900521ce4b2c401d860a5aea00bc3390f25000e48f94490172242c00180170fde4e3448a806911fd005e48f92a1000623ac00b8891123e1ecc48a80810112020c15f8011016a145cb0a891e802f1dac0418087066e242a003d0410021000e47980170006007447588ff122a022404184f7001622ac00380af26721c1a001c03f0ed6000c041808711220cdc19a800b171500fe3b580030106021c44e83351329005e00b890a803b0afc3bb800b075222aa00bc7b3002e23ca001c91f0d7a000c48d40178112020c9da40078e9202140418016800723940018006802f4dd44344007923e07444854003923e2394485800303363f1c00580dc800723944488003101e242c48a8679000e0f0c4934007923e1ecc044808311fe038c00e851511d64edc05784f709224d4a001c8e507f62394407890b1122020421f803f0fde06dc48f8085000e03c404f8097002e02ec19d833f017e000c00840bf810a022488b935521ad02ee042808722224d54862400381e2027c28e851f014e02b404b808102f21e1c001895d13e20c6c278819502b9025e48f8089010e419c838833b067e1e1c008851d012d005e0bd81a50346069c05d80171eae138488d40bba08a13848a6401784860404bcc882d03ee0a6c00b812b2a4247b410f83ef06ee0fb204fc0850106369c7f393551fa606940d38f1709c2405a003c8e51122020421f83cb102a1c2405d8007017e030404181a1023a4d5404f8fd303121cec3b98393070e401a04fc393010210fc08e840d0112021c46e895503ee07cc2c4809f020a078c34a91a923264ab40d541058112021c4198105233224542f4831b0a96185204fc1f3005207dc48f8089010e07ac8cc91d3067e3efc0088669013d07ae0fb9355010e4ab40d591a1091e1754bce41ab923e0cfc3c381aa83c7247c04480870d2e466c8e7867f067e4ab40d5c0113036245208ec40d010a02240418087222e44447f387870676447488989550d2a20cc88c403f901e242c48f803f00a2012c008867b2af900fe3f781b7007e078c1fd811d0102011a08ec081087e07ac3c3840d123e021404181ab023a3f9c19d833f11ba00444d3910b0636095a0d5c40d01020214041802f109605dc3ee81ab1fce447419d883322261a5488c41ab881a50746fb882d08da09143e984690d8a0c8c0d541eb810a020c04390032222527c0b7839311b9078e2068081010a020c043802900ce05dc1fe87dd02f2400c888802b10664d2c416913682f30c7448a403f836e00fc04280890106021c03383fd222e404c8cc833b11ba05e201fc1b7123e021404480830ca20afc00883fb222e404c08e956902de00fc0d08300836f5a1441c41258bae05c2071c8ff0012249a05cc00b115502d62c285810b0605ac05a802e8083010407180b9007a074460781d10b2a3042071c137017201040e8819b182a30845f28b272f52038c20a8107024902e60e88c13008301040b4803d026e066c05c81e300562cb447c805901e206dc901826b102e1fa47068c4e83c702e4020803d02d204dc0cd802b2712170c40b88190fd21e5c0f188cd1192233c591805913f209ac9c78e0d0cb2157c2b2924f089617dc6d141e3805602e40f18040824b0494b4a41e3a712205c3f485c3026e5494248962301e209ac70682e7025e4ecc62d40b9826e010401e816903a2066c6128be711da2ca402c8415020e0494b4a8a028083066c0209525092e30e48fa82bf2a4a125c0b48137188a2cac61b88f5082a19e405c834f06ae06b60a4831b014618341b040b986fe02e46204041801600f45be8169007a5f2c360880f102e1fa440c879703c619e409b8415035a1f143bb83ab075204bc02082bf05862874611801d11d6516409c826d01e2164403f8491092a13e48938c271b1a367c6aa8cd70d9e4dc418680c303de0d3c10081ea83c700f40cd8b28835b00f4619404da11610540a4804d0205066e0dc819b1f8e07e4005802b2a4a12440d641b983c607e43cf8fc70371083e248806883f3002c0cd8c972a9206e60cd8b8e836b47d401e82c5001607e40cdcfc700162e0c00581b516f606d4015819b0d82205438495250922002c5c481b91716)) (q (ReplayFast.packedGroup 6 0x205438480a1185e303c5be88e718561a64136951f089653f416182c72a4a125434d853b06d208cc09c810481431af440a87091606575c636408980561af440a87090112027e615807b98da01ec58140898d7a203c3f781b928be2ca203dcb3318da0e0c60c40798036013435e88150e12203c3bb800b187230dc47a8c4116fe308c1d48b03057e0dfc09a8077882a4b540d69316809b01340058c6b00be1af440a8709171204ec63b405f98d6549461f84971859013600d8b35033631aa023d4312d4500fe01f8b8304c6315a01fd2a11705009e2bb8150800f006c0034025801a04ca003c03f000e1adc0208c3a800f1adc01f8041001a04cc012800b004e011c35d8815102e1c243f4800700562e6c5d5973116065534706867f06fe0e0c2f9825917aa018c0268b1a800f00ac01f86b70082312c01f800d0d6e0104abb8047004a1aec0138c2b02661c2c0318325101a1e041e988170fd255342f98563102a1c24407877705462c0c1d4800723ca0dfc15f81491665011e01f86b7008231b2013c6b7007e0034099802700c500fe031803f004e31e201fc02b007e310c618967918dd00fe031802519c200fc691859119861a9c3e487c50f6a1f8c3f88f412a9900fe66184971a31009e35286a729da1b6c9cd402584461adc011c0411ff9006e0048062803331bc1628b8c801b003403140158d7a203c3e294911ffa164461d400d801a002c00a801910860bc200cc015025e0034066860b00121bbc00580192992008c0e880b3211e1acc9d9830715e1006600a812f001a03340058019004a006c3e980270e5202ca013c0250c16183442c86ef080e5e0403d8291013e1b2c234808903ad0096005804708560b7a00dc00b001a004423e8015025e0334306819f0036101c02f401b801200340e88011057e002c01f401980160034066860b0c1a216400a812f0012214c00c80470536074405984690e52004415f81a680330334306860b01ce214c42c8015025e006404f817b019a047c20384690dde11ac005800d0c1a1af435b82ef05ea203c0b683e903860c4c9a78777038e0afc96983a922da50ac53a40198016003400a812f0012004415f8421003254fc34485f4803307440d14015801a0334306860b00121bbc005807700220afc00a88590032101c01195e5003611f4012802710a6039c10096f52a7e1b940e886a70d4a19bc18f84470345009e20386ef2f0201ec14886cd0d96043c23489250dbe42bc03c889903ad009600680cd001601dc008860b002a0064011847d214a006c08f89b702f1008e20386ef081a2474bc086df114d005600680770022033430580090016009400a8023004e022c04880cb10860b6c0bb857f095e532466481d1127901de0068009001601dc046808f10862534bbe817880ef0334306860b10b20064203809f023e01dc0e886b7085654fc48c97a508d21b2ca588e412cd60fa41719074813f101c305860d10b21bbc27b8677013e0a44429820101bd027e37793cf08d210b437082ba81131b7c86e819f07ba00a432686b080ef002ca7e8b868033003406685f30012002c02381d1211e1aec40788170eee1fa401580f10756496c54d400d8032002c207800d0db216dc0bd400d819a1bbc006820680330334004860b0032103c30685f30dde002c46c807704b20a1c36c85b703a2423c35d88170fd2189c0154077881e516c236884910b100660668089081e17cc00486ef0016032c068828b0732516c21586e103a2027c36f86c90cf25e0484786bb101e1ddc3d980cf0032178c0f782b90cea0b940508077021e1574917802a803319e400585ef0cc6160400c8674819f13949a58227044a024c09783ab00562eac28a8b8a813f0334377828b00160e64a2d86e1081e002449f91fb0d3e19b4337934b227a48d4bc0967a8113103c306860b00121bbc04484f70cee4a54344809f1786039cb1080a50219033637780cd0312069414590eb032a033c42c945b0832103cbc0943f03a20024847944f056e2fb4078924b189506960ca90eb0dde214c42b86e90d4e1b54100419589fa4e0cbc840cda87e074437781890012002c0ca86e7085e033400882bf034a263c0d141a58dde06240ca86e7085e033400882bf001250fc0e8800b081a19e40d241958dde50fc0e8818900160024353939b00220afc0ca81ab034e20220d5c189032a1a9c9cd8011057e0024a1f81d10016069c0d5952f034506ae005847d105a12320d3c407007f423c01f419583121a9c9cd80110d4a002c21786dd034e576c13b8194834f1bbc0c486dd07e2002c353939b00220afc004943f03a20cf433281a581fe068e7fe803e832b11f40f94189a87e05ee0e88c6a82f330fcbe0939e82bb1adc2198f4b0dcd053618d80e682774a8450b9524826b30ec15a8b7e80bf01ec82c40038006017a095c0031d5d04a600182a8823b000c77340058006001208bc0032831044e0019082820b000c93c40f7800620a2072c0030689038e00186f481c3000c2fe40dd80061eb2060c003253502fe00186fc8177000c40540b98006498204fc5590dc2562a04bc113033626f2044c2292529018e0078c5a80a700cc705400f98be025c62e809f011202e462f92a1057e003c005867b25420afc2bb815100a6311c61b9579156a02ec0a68c58801f317c0058c5703d2) (q (ReplayFast.packedGroup 6 0x14f4152403f8146011426284db0006026c03d806d007e02c46c88d7f1b1e364c6c18f0700c211dc6c582ff1b0a0a9c0668771255602fca98920b02220f2c6bc81bf264d03361ae876f002a0cac91d8d748163357c07a80710e1e49ec03d86cb0d8611bc0588e4b1c8e0bfc71f806b24160f2c6fa81bf25c902c607a80710e2a1d4c3878733098a06cc0588ed91db611dc75d82ff1d0601ac1ad80e50796044497281bf1c1202ec0c2818b0a7a38bc76e85e5049e1e0a058c1b301ea1acc1198443269a09d460881fd0c3617240aa88b702f9026e7398d9d1dc23bdc72c80f506ba08cc03880f70e2e151429e87731e163bfca9a95331d3d01b60368e731b3a3b8472c835d08860814a9d81af15f602c46e4406d80f61b2c361846f008a1acc04d806d1b2235fc2c78f071821026e03d86cb0d8611bc3598e6b1cd238f42c78443182101b607a80ed00f61b2c361846f0136393472785af08ee391c6fa82ff04a601b471f409b81ea01c438b87730e221c740d886b3284603342c7809b1822110c76d40cd9db237049a6876f016307f41959536813703b42d780f50d6611dc2c78c110886382475d825305fe3a0c036c06b01ca0f2c088819e807f01146eb8de51bce378c6e98d771bda0d741198443036604a457d806d0a7a0cac19981fd1bd202c46d3400380f61b2c361846f09b613140518eab1d5a361c7598e451d52399423b80f3054208cc38787a124f63a9c17f8e7b054e54c490594af00060f2c70084b325ca03b40df8ddc802f136c26280a309a2011403d86c30f2618dc79f8509007e3aac7568d871d6603346ee809b1b7203ac81c92c7002d03360d88874807f131405184d1008a033401f8e6c819b028c268804501a203d403887110e3a1e4c31b8f3f0a12136c26286c3013a033c77b80cd1b85033e05184d1008a00fa066c0cf0199034626280a309a2011401f8d92808b025c6c880451b0500fe3c986371e7e142426d84d101461b0c01f8d831cd639cc07a80710e221c74395955f1bae005c6d8809b819e4a0a00bc6370f2601ec3f9809b010e07f41b88017039a0c4a01fc7930c6e3cfc28484db09a21b0c061803f1066033c0668d9d1dfe03d41378070819f18dc3c980af002e247447b40cd8c6e1acc2a59283019a001c97f40cd8d66033467b8d3b0b7a03b46ab40cd8d661ad4066403f8a12136c051807b0d961acc36486b506ae37046ba8dc908ee03d403887110e56127c01f80cd83b60b1413e403f807e01041ff8dba8187027438f871320723552054c69f0d92118433640a38612028c2688ebe8147362c05182f71d02131403d8ea701ea3b5c7ca8ec2814b047c6a840a380f60bdc262869d0d463a9c6c58e811d8603d401c835b08ee108c26d870f0e223b3c3d088251da60d2c1f58ebb014654cc74b930105560f3408895171c09028e7678d8b007201ec75380f50d423b1c29e90f701ee08b42d78e052a724f942f79214812f00e401b8e6a811b3ff40e440898d3a1a8c3d783ea80f70c346b34079823a1c3a026c69f0d92080a021c6b30f9d00fe35987d7033624b2017cd851b26195c6d240238cf602bc27984a10a5d00560778333070d001e00a86bd0016001c1644015800e002c00a8023026e1a02011c137170d0056003800b002a004415f802e802b002c00d8015057e47d40d140158d7a205c3f4800d000e006c0118c391822018c00a849115621f3c16a4023800e002c01186af074a11445c195c91569008e01186ab007e006c35e88170fd2542424880632c9a00aa011c03f0046010c02684f100f20ffc6b340798d96001c00d800d00f201ec1ca910b029a4b5203dc29d00f5013636580230cee001c00d800d0cda1a24026829d00f20804885807b812e357203cc6c3003605742ef806585fe3b3a026c3ff00ca3b3c41896a080871af440787c5007e1644248859300860ffc03282f5106248c403140438036001c00589ed0336272403181ff008500fe00d8512805f47d40504023811e02449924007804610540034023807e006c0208079001a008c35d8815005630ac384807a800f008c01f80250cf2013404496c921d6006c020800d0016001c35d880f0eee023427f80a50186033415f835500ee028c0548201005e1b5417e94b4819b01040d140c38cf25b24375866f167a1aac06d86d527f5029633c96c90cd60c6c18e86eb009e10d412682472ee90236012867921d6003400585ed0bd207b435592e10cda08045c394e307560afc09780c28113006c015801b007e01047fe86bb102e1fa42f98079185655346364079807e013401280070cee13dc0c9808900f2023433686710d561ab434f808f01560d9a046c60b0c1a1a2407388b1011a5df203cc4f70cee01e2044c4f70cee43acc0d81f5040201e605281188047006c01f8022809b00fc00d804118ad00fe03c86bd102a1c24005803f026a31045bf813b187500fe03c801b001600fc0268b8703362c52026c01b0056013433b95ac807f013403c801b001619dc01585c928b2542407884912b5a00fc1ff8327246101e600d800b00f2022415f802b0b920334a718b7c819b01e4005801b01120afc01595d701434a845c3408980f2006c026800d001600ac2e48089082a19e450e80cf00ee0dfc05080cd23e630aa067cc272bae315a066c5c90d7a20643cb88170fd2) (ReplayFast.packedGroup 6 0x1acc018835b00a611041fd840708de0e2c02484190ee21c4c9828071006a00e41d687750f020f4496e8e3d1ba63934ad78173010605fc02a40538086000c01f8d55008e00c435a8b8b0d66014c97283cb00d60194030806d996a304451286bd02825622032c3091c79018635a8b8b0d6601840038d951a010186078826b1a8234cc0048d5280a701ec0018d5508ea010c01f804700620d6c0d092d90e2e1dcc1c480530d6a2e2c03d80031aaa11d4021803f008e00c41ad81a125b21c5c3b98061071100ce35a8b8b06b64b6438b877307121acc01c803707521dec3ec94df1a96001c6a6403180f611d47458e3f00ca01b401a8039006600c46ec8e851b6a06840e9814b25b23a3474487190c4614d4994406d80e21c5c38c87730f861ffc4038e831d2201b41ff843d1d260d7c29d913327ce097c07b406da5ca0f546fd81a901e1019671f807b0d961b0c22083fb080e11bc3a3803100e21c5c38c87730f860e2c9f38807018e3a4c748856d0ece1b8430d8e1080631acc35a8031006a00e401980371bb23a146da8e6102ea05cc0b7808312c24bea02fc6b30d6a05cc939821b1b524abc6df40458d661ad46da80451bb1011e0238d55008600fc02f8065000a382c6b040058d6a025c01a8033006e13546eb80051b61019602986b51716018635980071f8e353202fc309008d017601993f92071014e6a586b52bce2e2a023c6b5171601ec0018d5508ea010c01f8313057e3a041ad804703424b6438b87730712014695095e71a95011e35a8b8b0d961b0c35986c900a2051c2e98007008d014635986b500a205d40b9847d04360cac0298dba808f29c40a08d00808b086c0b9404380f6359201fc2ff1acd00be35a80b1195d007e73b8e69069639d200bc07b010e36e46d8832d1b6d000e26d80030a961a74350869f0a9217a4364854d0cda1b0cb0c4003802e000c051801f1ce613442628eed005e0194746402f806e01ec75984230e1e1e8477b84770e2603d402d835b00d6469407183cb1e1604441a58f090a8642bc060931d030e3862013c76d1cf1007e26280170006028c03d869f0d961acc36486b509a2011400f802706c6073c046827d005e0c4c1ff80412bce076c1ab88330cda0592017c37705fe00bc0ef810b048e039a017c2512fd60f84014931b03c1009e0518003002e1344022801f0afa009c12a87e70d921a7c337811f18f1009e2be80030d3e1a7436186c90dc6190c408866f0149007e34e86cb0d661ad498a834b000e007c2bb889f008e22144af401f869619fc2ae86b30b963444039870f0f4235ac359808d0fd620946b8401780061a743598d9d098a364c0138017262a0d2c0038da10b5625cc444889f1afe187c6894017898a009c00f8017005d009e6c98d9d0d3e1b2435085490a9a152c2ba866d1b4217a409085ab1a11007e26284d10146000c3598c75000e4c546d280cb002f0bfc6c54005839a007a001c0a30d3a1b0c00186e7002e00fc36180a300f6131426d85770776190c0228043004e001473a8eb71df20d7402e822d047a08e43978e1d1c724f9465582ef0111017603d8eb701ea01c438980f7043215147818f0d2a661db4751400580f6090402e8eab1dd23bb407a835d0a8616ac002402780f63aa401380f526b9017603d824100ba3acc77b80f506ba150c07b405d8482016c03d805d00e21c3c3d088251d5a39b41ae806d0a7e3bec77995330eda3a7202ec07b01ea026c756824b0b5603b46ee404380f6361c6c88d8f1b3a364c6d0835d0b5601842a18825048203b494c80c11aee03bc1258d74807f1b0c34e80030dce1acc01f84d109b6010c6c88d9d011a325c1d940438146134402284c509b61b0c34e86e71e7e01740218833013601c438787a1004e023c1b480bf00da0bfc76940438d3a1b0c37386b30152017c6a8403f8d861a7400186e7014601ec36586c900860d5c1a78523106602a4361869d00061b9c34580a300f6131426d803f2ada024407a809d1d7101b6120854701ed010e34f86c30d3a000c37385710d9201b4bc688330a321a841a88509014601ec26284db019a033c74c866f06f2030c75980431a6d030e35980c31b0639cc7318db10b961ee473040c3818635d43b68db6819f01ec9d58eb91cee030c6e740cd808a1a7c364867f0cde47dc04e80cb06be02fa065cd911b26360c8d28d84817f026c038870f0e261e8401380bf1df23a1c2a380e0817f016c2a28f9501ba0904748409d80f63aac7568e65234a39ea04dc07b01ea03ac6dc40918d16028c26884c509b60114038870f0f42023c6a8811f1dee3e54746408f9df63c2c77888251e1901b6361869d00061b9c63d403f814a3672013ced91db63b844128ee2802f1b2406580d9031e005c2bf84d12e5d005e36586b30d921ad400b400381461a7c34e86cb0d861acc36486b50a96000c04780910196035406b86731226185400bc027008e00444d240038146134402284c509b6005c001809b007e15dc03680f500e21c3c38887150e2e1e6438e87530ee6357c284807b0d961b0c237809d019a02fc7278dad0a3a548c72940cd8a123b6c6df851d2a463b7205fc1b301ea1acc35a823308861dbc9a68275182207f42e4815501630b145d0406d8a1213140518d911afe363c6c98d8301f20d7411980c300c211dc6ba851d1b2e)))) (q (q (ReplayFast.packedGroup 6 0x226c0b184ad0b42008401882ed074240f4a9e96112a5a40a4278930700d219ba01fc07f07fe176cb118faf2fae058c0a984ad0b42008401895b7107e0bb435596111f46224c1894039a78a00cc01c803b8006129c9d986b70016012c71a403989b640a201bd0290a5e136cae0402f8d6e00cc25380952e5e4f149d9858104161b54017839f05de10c41f986ad074620fcb7e84f309861f32019c67b0cee1b140f88033006e003401c819b1a9100e60068b6a806f00cc33d86770d8a07c40058b35006b066c656819b0d7a20643cb88150e12047c1e58b891a86351468b8d3907065edc8f293952c4e591c07d86210ac208cca28812b28e500ce33b8c788063129c03e82ce805f1d7c0cc85850b4d009e0978221138e06ea00fc00718890016aa68e0d000a08d405c401d80061bc45794015802a175c1158158802f001c62f4015807604f2007c3cb002a005c00384a7001e53f409796bb003a5f5c09e84e1020e0b84bc2400f802e0054003800b1716007cbe9800e803f129c1e5813305f2003a00bc3cb00220afc0058137014100561e58122800b03f4134862c8007359c188807b0006010c6aa805b08ea00c46b3800503424b6438787330fb600540e681d5038a005c1c0801f004e35646b888271bd608fc2d68424804f3c1470c8f090a7208fc06e401f800600fc6aa80051ace101c00a81d5038a007c1ff807b08ea06840178027049200cc01a80371d1a386478592e7087a3b8201bc6b3044500d6026869f0d3a1b0c364867f0dca19bc09387e6806700146b383ff002a075400f802f18f1009e0138d50805f1acc0208ffd1add009e124804d0c2d007e00180051ace010c0188d55034200540ea80171ada1a54c03828110560e041c1807b08ea4b643878763062e35cc4588d62802f000c6b3800507fe101c00a81cd1aaa01ec23a81a125b21c5c3b98043007e1b0c4a58017025a00ba00bc6b30d6a005c77e8d56802f1acc0038137196100566aa807b000611d400281a125b21c5c3b98d67080e0ffc021803f004e005400f8017005f00bc1c3835b1ac100be359802f036a001c658401f800635b402180310d2a000c0028d5500f611d40d092d900b61c3c1c08d5d088604746b98d69069635c200bc6b30d6a304400b8ba119520eb43be87cb27a6327200bc6b3000e010465840159ace0c2400180051aaa359c20383ff0062010c01f80151aba009c01986b30d6a007c00b8efd088635a2019c6b30082001c638401f8d66007c0038436803f01ec23a81a125b21c3c02d86b30d6a005c77e83830702087408e801e804f1b0c97a401f80f61b2c364834f06e610d412a8d70802f1a54097807b08ea068496c870f03fa411ca9d801727c23a0c7348ee506b654cc76e853501764f9470440178d2a005c7498e831cf20d2c1178e90802f1a5402d835b023a005c3b6801e802f3a6c752834b1d4500560018d6c800b355400280151aba06bc07840159ace0c240028d670062000c6aa8043007e358400a807b08ea016c35986b506b6005c0b981971ba6375c982806b0e1e0f2c08e8085069637c200bc35b002a1a5403d84750d3a1a8c36586c30d661b2435a80171c7a39dc6eb802708de021473483f30466110c08d80752cc205d4b8a82091e2a32148f98c88804f38f402d86cb05d60d2c6fc8e7500f24b7200bc1fd06b6016c03d86cb0d6a4c1403587590e1e1c5438b83cb0ea61dcc083808508820bac1c3832d002e3c4c72f8dad1c8654cc1a58e531cba14fc6e9816f220d005e6fa8e1f023a0d2c70e401580f61b2c35986b51d1639546f58e7102e600dc03581fd0796041c042844105d6440470a40059ace3554021803f00061acc35a80051d16005c6f58173002a07f410d8e710eb2371a00bc043000600fc0028e8b1ace01ec6aa84750d661ad401a883d00e21c3c184927b1ce201ac1e581070166114c13d8edf2416067470a401580f611d435986b502e6020c0fe821b065601746e34005808600c434a8d6700f6000c6aa847500b600fc184800500e21c3c93d80151d2639dc1ad806b0796041c3a384531dca045c9058f0d1c3e09240ce401580f611d403887110e3a1c3c3a186b30d6a00547308017008a376495f81fd02e5005e730883d002e07f495f8db5020208447138115004e0dd40988e910476079200bc6b30d6a27d403789be802b01ec23a80710e2e1dcc387805b0d661ad41ad8033002a005c6d88dd700720404045927b0e8607f41088e25022a011c73183752a6604c47378e75047614fa023c7a526460f2c7348453020d005e1ad927b00f611d402d806b0796041c3a3844108a60e1c195832d002e0a2c13d80471d36045c9058ea31e5a37fa023c3751162039c29980dd1ad2045c11c8dcd042238e200bc6b30d921ad40598da71bb60404bbd953319dd00561ad80710e2e1dcc388871d002e01ac00a83cb0882041a00bc6b30d6a375c00b81fd007327b48fa89f4802f024c04c80c50072005a019c0710e221c74387927b00f61acc35a817303fa00cc3ac8099010e031401cd5331cdd00ce35986b502e6086c6d882a700d60f2c083845300bd00c603d80031aaa11d4021803f0d6a2e2c023803106260afc7408039034200cc0288e0a807301ecc028e4700c21ad45c586b300d900c602386b5171601ec0018d5508ea010c01f86cb0d86) (ReplayFast.packedGroup 5 0x1af440780072bee30ca00bc4f700c5000e0018027002a001c00e867b00c600cc0c781ff09ee00d445094c68007009c0118015000e00f400e867b005a022c05680a7006647d415f801709ee00d445085ef0f6e4e6c9aa826700720ff4001972500fe00941ec4017802a005a01cc07f07fe06440eb81dd0bba558c14f88f7016e5f62019c015000e31ea016c023034200f400e867b0a120cac01683ff00fe047c17984db057900b600a8007003a19ec62f935b09ee1344296402780460054003801d004e4f7c1438415015e19ec0194027803a0054003802d0d7a203c057802310321e5c3e2867b025e053c0ad8ebd057e165c383837f0072009c17d80af082a089c33d857726a22084296825b243619ac845403984b20a1c2258c131b8a3042011c02d003a00e400a8007082a0e9cb51806318f602ac01184f7006a076201cc0390d7a203ca61802c80730054003802d074e38c201ac31d2e9d00b60058b8900162e3c35e880f0fde001c327820f00c500a62f48062803b00a400e819b00360efa014cfc7003b002c35e880f0fde1ddc59d8007162a018c2c0864f2c0a0eaa004c03510c60a3c378801d0726255c004974d0bae015c12a8143027e13340b8857d25d21f9c014802d277226dc10a846480130e4c4ab886305a6095401c8009085a057a01cc28f0de202f400580390076074467c8a6917ba550c68d403b806a354201cc6f101910016aa697311606151c1af80048007000c0b040378006042201ac0032d8900ce00182d68063000c31a402f80064c22013c00315e5009600187f88043000c912401580c600540128021278a175c6a880411a9100960108015004a31e2010d7d3094e002c17c4015894e00ccb978021007e0084005802f004e072c00a402780c6002c01784a7006200dc02580e9060a05bc01a804300665cbc010811f01020a7435e88190f2e205c3f4873f0796142401d952f0de60e6c2f980ff045a1a4401383410056016c92d8039155a09ac9c0844b022644240f3913a807327043154037801600bc20084a700665cbc021802101021af440b87e9205256dc2ae8039023e10740154035804200cc2538037000600bc25380332e5e0084005803100ce10040b7804b2c222014a96901501a6296c28386b7073500c625393b300c500be01096b9094e00ccb97808100560084b5c8043023e1af440b87e9094e00cc0058063278a4ecc01783050de603fca938221042e40a4a9780350aba17cc41b8b3e804300c42539623004100c600584a70061010e0058c79094e010cb1182f918b9010e63c800b094e0084018c2f900c5008625380332e5e01fc1ff85db2fae)) (q (ReplayFast.packedGroup 4 0x460008c30801f000459c400d800231f2003c001188500160008abe800731e4000c007002a00040098003003e00aa001c0010656008c0088003003a423c0028a0c8007000c006800f00022fb2008c0030046004400082cd000e15ac62b4023802a001a00fc6bd102a1c240068001013d000e0008c6b000e007c2eb802300ae105400a867900060634a258d7d031e128c0ab8171112600b200fc00118d600340038023082a5c6c00a8059004a007c011800d006e1bcc003802300ae0e840818015001a1054b8d8059006e000c33c86d50dae104c0278157074a3c9a012c00118ad008e0008c57003a001cbd4800d0002423c0c0401f801a041c00082c11c0e03c4625818317d90076000801380162e1c00385d700c609cc003400d801a0072002c6bd102e1fa440a87090002004c6158907000a31b2003c007003b000463840058ac64e3c0024001803e0004004c58100c5000e2c085830d5619e40b380b48003007c001801d00164cd400880250046009c00489930001008e012801d00064cd40088415003e05a40208daf0cf2008c016c16b063a134cbac8395069d009e00193350022007400f8027006e0e840128daf02e2175c03181030de61b541308076804f007c08f800b2d4e169c0979122804b510400f4023824a010200fc01f0006) (q (ReplayFast.packedGroup 3 0x944c2400b874e0062001c01f002600040028003005e001c0a2958f248612440a280090cee006c00b852f012656440154001805e004c000800d001d00060048007082a009c0008003002e0094aa2849128790026004800f00160074006d5e700010026001867900420004008801f0016006c015800d003a002401180068013158c00480330c9e52143fa87f709ca1fa43bf8029075617cc09796012a9900ce2b184910b4e168409785bb060a4e3ca6187e2804759e4011402f80160072016c01b0025009e33d802e80030004637401980020062012c0010445008e0008c50803f000460f401d80022e32009c0011901) (ReplayFast.packedGroup 0 0x4c0048015005e000c000800f002600c40044001805a000400280070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34970 : (runProg 6 (evenMask 217) (s34970,get4 s34970 0) p34970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h93 h100 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s34970 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,Z6968,(R u1 Z5 1)⟩,⟨Z654,(R (R Z4813 u29 29) u93 93),Z654,Z654⟩,⟨(R u84 Z1431 84),(R Z5471 u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2429,Z6190,Z2429,Z2429⟩⟩,⟨⟨Z194,(R Z4112 u120 120),Z7154,Z194⟩,⟨Z791,(R Z4931 u114 114),Z791,Z791⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5586 u29 29) u63 63) u93 93) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2831,(R u61 (R Z6411 u28 28) 61),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4392 u29 29) u45 45) u93 93),Z7300,(R u71 Z362 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5040 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1919,(R (R Z5787 u63 63) u120 120),Z1919,Z1919⟩,⟨Z3325,(R u61 Z6659 61),Z3325,Z3325⟩⟩,⟨⟨Z500,(R (R Z4646 u45 45) u63 63),(R Z7592 u28 28),Z500⟩,⟨Z1191,(R (R (R Z5331 u29 29) u93 93) u107 107),Z1191,Z1191⟩,⟨(R u121 Z2115 121),(R u61 Z5971 61),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3572,Z6811,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,Z7024,(R u65 Z27 65)⟩,⟨Z695,(R Z4833 u115 115),Z695,Z695⟩,⟨(R (R Z1576 u29 29) u63 63),(R (R (R Z5520 u29 29) u63 63) u93 93),(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨Z2463,(R u61 Z6231 61),Z2463,Z2463⟩⟩,⟨⟨Z284,(R Z4242 u120 120),Z7196,Z284⟩,⟨Z809,(R Z4949 u120 120),Z809,Z809⟩,⟨(R u100 Z1739 100),(R (R Z5628 u45 45) u53 53),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2952 121),(R u61 Z6479 61),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4416 u29 29) u93 93) u124 124),Z7398,(R u65 Z422 65)⟩,⟨(R Z1070 u93 93),(R Z5207 u63 63),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1960,(R (R (R Z5813 u53 53) u63 63) u107 107),Z1960,Z1960⟩,⟨Z3380,Z6727,Z3380,Z3380⟩⟩,⟨⟨Z546,(R (R Z4706 u63 63) u115 115),(R Z7651 u28 28),Z546⟩,⟨(R u121 Z1271 121),(R Z5350 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2183 u110 110),Z6018,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3642,(R Z6847 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3986,Z7067,(R u1 Z43 1)⟩,⟨(R u7 Z725 7),(R Z4866 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,(R (R (R Z5548 u29 29) u93 93) u120 120),Z1606,Z1606⟩,⟨(R Z2502 u110 110),(R u61 Z6299 61),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4302 u120 120),Z7224,(R u7 Z309 7)⟩,⟨Z871,(R (R (R Z4978 u29 29) u63 63) u93 93),Z871,Z871⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5722 u107 107) u120 120),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R u61 (R Z6539 u28 28) 61),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z456,(R Z4546 u124 124),Z7441,Z456⟩,⟨Z1110,(R Z5245 u124 124),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R (R Z5850 u120 120) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3439,Z6753,Z3439,Z3439⟩⟩,⟨⟨Z576,(R Z4747 u53 53),(R Z7742 u28 28),Z576⟩,⟨Z1336,(R Z5381 u63 63),Z1336,Z1336⟩,⟨Z2246,Z6070,Z2246,Z2246⟩,⟨Z3694,Z6895,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4058,Z7103,(R u7 (R u1 Z101 1) 7)⟩,⟨Z770,(R Z4887 u124 124),Z770,Z770⟩,⟨Z1649,(R (R (R Z5566 u29 29) u93 93) u114 114),Z1649,Z1649⟩,⟨Z2749,Z6350,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z330 71),(R Z4366 u63 63),Z7258,(R u71 Z330 71)⟩,⟨Z935,(R Z5016 u115 115),Z935,Z935⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5759 u107 107) u124 124),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z3257,Z6586,Z3257,Z3257⟩⟩,⟨⟨Z480,(R Z4586 u63 63),Z7471,Z480⟩,⟨(R u7 Z1141 7),(R (R Z5291 u45 45) u63 63),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,(R u61 Z5903 61),Z2038,Z2038⟩,⟨Z3505,(R Z6783 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z598,Z4786,Z7827,Z598⟩,⟨Z1384,(R (R Z5415 u120 120) u124 124),Z1384,Z1384⟩,⟨Z2332,(R u61 (R Z6131 u28 28) 61),Z2332,Z2332⟩,⟨Z3756,Z6916,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,Z6987,(R u1 Z13 1)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4818 u29 29) u45 45) u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1443 u124 124),(R (R Z5496 u114 114) u120 120),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2437,Z6198,Z2437,Z2437⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4190,(R Z7178 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z797,(R Z4936 u63 63),Z797,Z797⟩,⟨(R u65 Z1701 65),(R Z5606 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2866,Z6426,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4398 u29 29) u93 93) u114 114),Z7306,(R u71 Z368 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5045 u114 114) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1924,(R (R (R Z5794 u45 45) u107 107) u124 124),Z1924,Z1924⟩,⟨Z3335,Z6690,Z3335,Z3335⟩⟩,⟨⟨Z514,(R Z4672 u63 63),Z7613,Z514⟩,⟨(R Z1205 u20 20),(R (R (R Z5336 u29 29) u53 53) u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),(R u61 Z5987 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3610,Z6815,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3919 u29 29) u93 93),Z7038,(R u65 Z31 65)⟩,⟨(R Z703 u110 110),(R Z4837 u63 63),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1585,(R (R Z5535 u29 29) u93 93),Z1585,Z1585⟩,⟨(R (R Z2478 u46 46) u64 64),Z6250,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4258 u29 29) u93 93),Z7201,Z290⟩,⟨(R u1 Z817 1),(R Z4958 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1751 100),(R Z5636 u124 124),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2957 121),Z6498,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4420 u29 29) u63 63) u93 93),(R Z7413 u28 28),(R u65 Z430 65)⟩,⟨(R Z1075 u93 93),(R (R Z5224 u29 29) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z1971 u110 110),(R (R Z5822 u45 45) u63 63),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3386,Z6734,Z3386,Z3386⟩⟩,⟨⟨Z551,(R (R Z4722 u120 120) u124 124),(R Z7691 u28 28),Z551⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5366,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2188 u110 110),Z6034,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3649,Z6857,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3996 u29 29) u93 93),Z7075,(R u65 Z63 65)⟩,⟨(R u71 Z740 71),(R (R Z4870 u107 107) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5552 u29 29) u93 93) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R u61 (R Z6311 u28 28) 61),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4313 u29 29) u93 93),Z7237,(R u7 Z317 7)⟩,⟨(R Z885 u20 20),(R Z4987 u53 53),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5728 u45 45) u53 53),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u126 Z3204 126),(R u61 (R Z6547 u28 28) 61),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z461,(R Z4554 u107 107),(R Z7447 u28 28),Z461⟩,⟨Z1119,Z5270,Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R (R (R Z5859 u53 53) u63 63) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3452,Z6759,Z3452,Z3452⟩⟩,⟨⟨Z582,Z4768,(R Z7749 u28 28),Z582⟩,⟨Z1340,(R (R Z5387 u107 107) u120 120),Z1340,Z1340⟩,⟨Z2254,Z6086,Z2254,Z2254⟩,⟨Z3712,Z6902,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4067 u29 29) u93 93),(R Z7118 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z776,(R (R Z4893 u63 63) u114 114),Z776,Z776⟩,⟨Z1653,(R (R (R Z5571 u29 29) u63 63) u93 93),Z1653,Z1653⟩,⟨Z2758,Z6366,Z2758,Z2758⟩⟩,⟨⟨Z334,(R (R Z4378 u29 29) u93 93),Z7266,Z334⟩,⟨(R Z942 u20 20),(R Z5020 u63 63),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1896 u45 45) u53 53),(R Z5768 u114 114),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R Z3261 u125 125),Z6602,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z484,(R (R Z4598 u107 107) u114 114),(R Z7491 u28 28),Z484⟩,⟨(R u7 Z1149 7),(R (R Z5301 u114 114) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2052 u36 36),(R u61 Z5919 61),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3522,Z6789,Z3522,Z3522⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4791 u45 45),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1388,(R (R Z5421 u29 29) u93 93),Z1388,Z1388⟩,⟨(R (R Z2342 u110 110) u125 125),Z6146,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3762,Z6923,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z6994 u28 28),(R u1 Z18 1)⟩,⟨Z680,(R (R (R Z4823 u29 29) u93 93) u120 120),Z680,Z680⟩,⟨(R u126 Z1544 126),(R (R Z5511 u29 29) u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2449 u107 107),(R u61 Z6207 61),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4199 u29 29) u93 93),Z7185,(R u71 (R u65 Z233 65) 71)⟩,⟨Z801,Z4941,Z801,Z801⟩,⟨Z1712,(R Z5613 u53 53),Z1712,Z1712⟩,⟨(R Z2875 u120 120),Z6438,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z387,(R (R (R Z4405 u29 29) u53 53) u93 93),(R Z7333 u28 28),Z387⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5054 u120 120) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1937,(R (R Z5799 u107 107) u120 120),Z1937,Z1937⟩,⟨Z3352,Z6717,Z3352,Z3352⟩⟩,⟨⟨Z522,(R (R Z4679 u53 53) u114 114),Z7627,Z522⟩,⟨(R u84 Z1213 84),Z5341,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z5998,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3616,Z6835,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,(R Z3939 u107 107),(R Z7043 u28 28),Z35⟩,⟨(R u7 Z710 7),(R Z4857 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1597,(R (R (R Z5540 u29 29) u93 93) u124 124),Z1597,Z1597⟩,⟨Z2486,Z6262,Z2486,Z2486⟩⟩,⟨⟨Z294,Z4270,(R Z7205 u28 28),Z294⟩,⟨(R u65 Z847 65),(R (R Z4969 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R (R Z5642 u63 63) u114 114),Z1779,Z1779⟩,⟨(R (R u121 Z2964 121) u125 125),Z6514,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z441,(R Z4455 u53 53),Z7418,Z441⟩,⟨Z1082,(R (R Z5228 u29 29) u93 93),Z1082,Z1082⟩,⟨(R Z1976 u110 110),(R (R (R Z5834 u45 45) u53 53) u63 63),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3415,Z6740,Z3415,Z3415⟩⟩,⟨⟨Z561,Z4735,(R Z7696 u28 28),Z561⟩,⟨Z1315,(R Z5373 u107 107),Z1315,Z1315⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨Z3665,Z6869,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4018 u45 45),Z7082,(R u65 Z69 65)⟩,⟨(R u71 Z748 71),(R (R Z4875 u63 63) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R (R (R (R Z5557 u29 29) u93 93) u107 107) u124 124),Z1637,Z1637⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R u61 Z6323 61),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z4326,(R Z7248 u28 28),(R u71 Z321 71)⟩,⟨Z895,Z5005,Z895,Z895⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5748 u53 53) u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z3242,(R u61 (R Z6555 u28 28) 61),Z3242,Z3242⟩⟩,⟨⟨Z469,Z4562,(R Z7452 u28 28),Z469⟩,⟨Z1125,(R Z5278 u107 107),Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R (R (R Z5871 u53 53) u63 63) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3471,Z6764,Z3471,Z3471⟩⟩,⟨⟨Z587,Z4774,(R Z7755 u28 28),Z587⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5394 u45 45) u120 120),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R Z2264 u36 36),Z6102,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3718,Z6906,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4084,(R Z7131 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨Z780,(R (R Z4902 u63 63) u120 120),Z780,Z780⟩,⟨Z1657,(R (R (R (R Z5576 u29 29) u63 63) u93 93) u114 114),Z1657,Z1657⟩,⟨(R Z2769 u125 125),Z6382,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4382 u29 29) u93 93),Z7274,(R u7 Z338 7)⟩,⟨(R Z969 u115 115),(R (R Z5026 u107 107) u120 120),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1900,(R Z5773 u63 63),Z1900,Z1900⟩,⟨(R u126 Z3306 126),Z6626,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z488,(R (R Z4614 u107 107) u124 124),(R Z7522 u28 28),Z488⟩,⟨(R u71 Z1167 71),(R (R Z5313 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2057 100),(R u61 Z5943 61),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3547,Z6795,Z3547,Z3547⟩⟩,⟨⟨Z638,(R Z4795 u53 53),Z638,Z638⟩,⟨Z1392,(R (R (R Z5428 u29 29) u93 93) u120 120),Z1392,Z1392⟩,⟨(R Z2347 u125 125),Z6158,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3778,Z6939,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7000 u28 28),(R u65 Z22 65)⟩,⟨Z686,(R Z4829 u107 107),Z686,Z686⟩,⟨Z1553,(R (R (R Z5515 u29 29) u93 93) u114 114),Z1553,Z1553⟩,⟨(R Z2453 u107 107),Z6218,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z268,(R Z4222 u45 45),(R Z7192 u28 28),Z268⟩,⟨Z805,Z4945,Z805,Z805⟩,⟨Z1731,(R (R Z5620 u107 107) u115 115),Z1731,Z1731⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R u61 (R Z6455 u28 28) 61),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R (R (R Z4410 u29 29) u93 93) u120 120),(R Z7357 u28 28),(R (R Z410 u25 25) u41 41)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5200 u45 45),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1951,(R (R (R Z5805 u107 107) u114 114) u124 124),Z1951,Z1951⟩,⟨Z3359,Z6723,Z3359,Z3359⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4688 u114 114) u124 124),(R Z7646 u28 28),(R Z541 u107 107)⟩,⟨(R u84 Z1225 84),Z5345,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R u61 Z6007 61),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3620,(R Z6842 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3971 u63 63),Z7055,(R u1 Z39 1)⟩,⟨(R u7 Z719 7),(R Z4862 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1602 u93 93),(R (R Z5544 u29 29) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2498,Z6282,Z2498,Z2498⟩⟩,⟨⟨Z298,(R Z4280 u107 107),(R Z7217 u28 28),Z298⟩,⟨(R u65 Z854 65),(R (R (R Z4973 u29 29) u93 93) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5710,Z1791,Z1791⟩,⟨(R (R (R Z3069 u107 107) u115 115) u124 124),Z6530,(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R (R Z3069 u107 107) u115 115) u124 124)⟩⟩,⟨⟨Z450,(R Z4518 u107 107),Z7427,Z450⟩,⟨Z1103,(R (R (R Z5233 u29 29) u93 93) u124 124),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R (R Z5839 u53 53) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3427,Z6745,Z3427,Z3427⟩⟩,⟨⟨(R Z571 u28 28),(R Z4743 u45 45),Z7729,(R Z571 u28 28)⟩,⟨Z1322,(R Z5377 u115 115),Z1322,Z1322⟩,⟨(R Z2214 u59 59),Z6058,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3689,Z6888,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,(R Z4038 u120 120),Z7088,Z88⟩,⟨Z758,(R (R Z4882 u45 45) u63 63),Z758,Z758⟩,⟨Z1642,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u93 93),Z1642,Z1642⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6334,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4346 u114 114),(R Z7252 u28 28),(R u71 Z326 71)⟩,⟨Z907,(R Z5012 u107 107),Z907,Z907⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5754 u107 107),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z3246,Z6570,Z3246,Z3246⟩⟩,⟨⟨Z476,(R Z4575 u53 53),Z7460,Z476⟩,⟨(R u7 Z1132 7),(R Z5285 u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R u61 Z5887 61),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3491,Z6770,Z3491,Z3491⟩⟩,⟨⟨Z594,(R Z4781 u120 120),(R Z7763 u28 28),Z594⟩,⟨Z1375,(R Z5401 u124 124),Z1375,Z1375⟩,⟨Z2281,Z6118,Z2281,Z2281⟩,⟨Z3732,Z6910,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4095,(R Z7136 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨Z785,Z4924,Z785,Z785⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5582 u29 29) u53 53) u93 93) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2807 126),Z6402,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4388 u29 29) u93 93) u107 107),Z7287,(R u7 Z342 7)⟩,⟨(R u84 Z1001 84),(R (R Z5035 u45 45) u63 63),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1908,(R (R Z5778 u63 63) u114 114),Z1908,Z1908⟩,⟨Z3319,Z6642,Z3319,Z3319⟩⟩,⟨⟨Z492,(R (R Z4630 u45 45) u115 115),Z7574,Z492⟩,⟨(R u71 Z1174 71),(R Z5324 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2069 100),Z5962,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3566,Z6802,Z3566,Z3566⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4799 u29 29) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1423,(R Z5435 u45 45),Z1423,Z1423⟩,⟨(R Z2423 u45 45),Z6178,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3784,Z6945,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R Z6972 u28 28),(R u1 Z6 1)⟩,⟨Z657,(R (R Z4815 u29 29) u93 93),Z657,Z657⟩,⟨Z1432,(R (R Z5476 u107 107) u115 115),Z1432,Z1432⟩,⟨Z2430,(R u61 Z6191 61),Z2430,Z2430⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4114 u124 124),Z7158,(R u7 (R u1 Z195 1) 7)⟩,⟨Z794,(R Z4933 u53 53),Z794,Z794⟩,⟨(R u65 Z1695 65),(R Z5600 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2832,Z6414,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4394 u29 29) u93 93),Z7301,(R u71 Z363 71)⟩,⟨(R u84 Z1007 84),(R Z5041 u63 63),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1920,(R (R Z5788 u63 63) u124 124),Z1920,Z1920⟩,⟨Z3326,Z6662,Z3326,Z3326⟩⟩,⟨⟨Z503,(R (R Z4648 u45 45) u63 63),(R Z7593 u28 28),Z503⟩,⟨Z1197,(R (R (R Z5332 u29 29) u45 45) u93 93),Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z5974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3579,Z6812,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3895,Z7027,(R u65 Z28 65)⟩,⟨(R Z700 u110 110),(R Z4834 u53 53),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5532 u29 29) u93 93),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2472,Z6234,Z2472,Z2472⟩⟩,⟨⟨Z287,(R Z4246 u124 124),Z7197,Z287⟩,⟨Z810,(R Z4950 u124 124),Z810,Z810⟩,⟨(R u100 Z1740 100),(R (R Z5629 u45 45) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2953 121),Z6482,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4417 u29 29) u63 63) u93 93),(R Z7401 u28 28),(R u65 Z424 65)⟩,⟨Z1072,(R (R Z5208 u29 29) u93 93),Z1072,Z1072⟩,⟨Z1963,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1963,Z1963⟩,⟨Z3382,Z6728,Z3382,Z3382⟩⟩,⟨⟨Z547,(R (R Z4714 u53 53) u124 124),Z7674,Z547⟩,⟨(R u121 Z1276 121),(R Z5351 u63 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2185 u110 110),(R u61 Z6019 61),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3644,Z6849,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3988,Z7069,(R u1 Z44 1)⟩,⟨(R u71 Z733 71),(R Z4867 u63 63),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R (R (R Z5549 u29 29) u93 93) u124 124),Z1614,Z1614⟩,⟨(R Z2503 u110 110),Z6302,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4306 u124 124),Z7227,(R u7 Z314 7)⟩,⟨Z873,(R Z4982 u107 107),Z873,Z873⟩,⟨(R u100 Z1849 100),(R (R Z5723 u107 107) u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u126 Z3200 126),(R Z6542 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z457,(R Z4548 u124 124),(R Z7444 u28 28),Z457⟩,⟨Z1112,(R Z5266 u124 124),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R (R (R Z5853 u53 53) u114 114) u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3441,(R Z6754 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z577,(R Z4748 u120 120),(R Z7743 u28 28),Z577⟩,⟨Z1337,(R Z5383 u107 107),Z1337,Z1337⟩,⟨Z2248,Z6074,Z2248,Z2248⟩,⟨Z3696,Z6896,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4060,Z7104,(R u71 (R u65 Z115 65) 71)⟩,⟨Z771,(R Z4888 u63 63),Z771,Z771⟩,⟨Z1650,(R (R (R Z5568 u29 29) u53 53) u93 93),Z1650,Z1650⟩,⟨Z2751,Z6354,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4370 u29 29) u93 93),Z7259,(R u71 Z331 71)⟩,⟨(R Z938 u20 20),(R Z5017 u53 53),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1866 100),(R (R Z5760 u63 63) u107 107),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z3258 u125 125),Z6590,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z481,(R (R Z4590 u45 45) u107 107),Z7474,Z481⟩,⟨(R u7 Z1143 7),(R Z5296 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R u61 Z5907 61),Z2044,Z2044⟩,⟨Z3517,Z6784,Z3517,Z3517⟩⟩,⟨⟨Z599,Z4788,Z599,Z599⟩,⟨Z1385,(R (R Z5417 u63 63) u124 124),Z1385,Z1385⟩,⟨Z2334,Z6134,Z2334,Z2334⟩,⟨Z3759,Z6917,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z6988,(R u1 Z14 1)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z4819 u29 29) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),(R (R Z5500 u115 115) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2441,(R u61 Z6199 61),Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4194,Z7179,(R u71 (R u65 Z221 65) 71)⟩,⟨Z798,Z4937,Z798,Z798⟩,⟨(R u65 Z1703 65),(R Z5608 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2872 u115 115) u120 120),Z6430,(R (R Z2872 u115 115) u120 120),(R (R Z2872 u115 115) u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4399 u29 29) u93 93) u114 114),(R Z7310 u28 28),(R u71 Z369 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5046 u63 63) u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1925,(R (R (R Z5795 u45 45) u63 63) u107 107),Z1925,Z1925⟩,⟨Z3337,Z6698,Z3337,Z3337⟩⟩,⟨⟨Z515,(R (R Z4674 u114 114) u115 115),Z7614,Z515⟩,⟨(R Z1207 u20 20),(R (R (R Z5337 u29 29) u93 93) u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2131 u107 107),(R Z5990 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3611,Z6817,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3923,Z7039,(R u65 Z32 65)⟩,⟨(R Z704 u110 110),(R Z4851 u45 45),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1586,(R (R (R Z5536 u29 29) u93 93) u114 114),Z1586,Z1586⟩,⟨(R Z2479 u64 64),(R Z6254 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z291,(R (R Z4259 u29 29) u93 93),Z7202,Z291⟩,⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1753 100),(R Z5637 u63 63),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2961 121),Z6502,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4430,Z7414,(R u65 Z431 65)⟩,⟨Z1076,(R (R Z5225 u29 29) u93 93),Z1076,Z1076⟩,⟨(R Z1972 u110 110),(R (R (R Z5824 u45 45) u53 53) u114 114),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3410,Z6735,Z3410,Z3410⟩⟩,⟨⟨Z553,(R (R Z4730 u63 63) u124 124),(R Z7692 u28 28),Z553⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5367 u114 114),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2194,Z6038,Z2194,Z2194⟩,⟨Z3651,Z6858,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4010,Z7078,(R u65 Z66 65)⟩,⟨(R u71 Z742 71),(R (R Z4872 u53 53) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5553 u29 29) u93 93) u107 107) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6314,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4314 u29 29) u93 93),(R Z7238 u28 28),(R u71 Z318 71)⟩,⟨(R Z888 u20 20),(R Z4989 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1853 100),(R Z5736 u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z3206 126),(R Z6550 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z462,(R Z4555 u107 107),(R Z7448 u28 28),Z462⟩,⟨Z1121,(R Z5273 u53 53),Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3454,Z6760,Z3454,Z3454⟩⟩,⟨⟨Z583,(R (R Z4770 u29 29) u93 93),(R Z7750 u28 28),Z583⟩,⟨Z1341,(R (R Z5388 u107 107) u124 124),Z1341,Z1341⟩,⟨Z2255,(R u61 Z6087 61),Z2255,Z2255⟩,⟨Z3713,Z6903,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4068 u29 29) u93 93),(R Z7128 u28 28),Z141⟩,⟨Z777,(R (R Z4899 u53 53) u124 124),Z777,Z777⟩,⟨Z1654,(R (R (R (R Z5573 u29 29) u53 53) u93 93) u114 114),Z1654,Z1654⟩,⟨Z2761,Z6370,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4379 u29 29) u93 93),Z7267,(R u7 Z335 7)⟩,⟨(R u84 Z944 84),(R Z5022 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z5770 u53 53),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R Z3263 u125 125),Z6606,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z485,(R (R Z4602 u107 107) u115 115),(R Z7502 u28 28),Z485⟩,⟨(R u71 Z1158 71),(R (R Z5309 u53 53) u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u36 36),(R u61 Z5927 61),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3528,Z6790,Z3528,Z3528⟩⟩,⟨⟨Z626,Z4792,Z626,Z626⟩,⟨Z1389,(R (R Z5424 u29 29) u93 93),Z1389,Z1389⟩,⟨(R (R Z2344 u110 110) u125 125),Z6150,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3763,Z6933,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z6995 u28 28),(R u65 Z19 65)⟩,⟨Z681,(R (R (R Z4824 u29 29) u93 93) u124 124),Z681,Z681⟩,⟨(R u126 Z1545 126),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2450 u107 107),Z6210,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z247,Z4210,Z7188,Z247⟩,⟨Z802,Z4942,Z802,Z802⟩,⟨Z1718,(R Z5615 u124 124),Z1718,Z1718⟩,⟨(R (R Z2876 u115 115) u120 120),Z6446,(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4406 u29 29) u53 53) u93 93),(R Z7343 u28 28),(R u1 Z389 1)⟩,⟨(R u84 Z1017 84),(R (R Z5056 u63 63) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5800 u107 107) u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3353,Z6719,Z3353,Z3353⟩⟩,⟨⟨Z525,(R (R Z4682 u114 114) u120 120),(R Z7633 u28 28),Z525⟩,⟨(R u84 Z1219 84),Z5342,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6002,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3617,(R Z6839 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3943 u45 45),Z7046,(R u1 Z36 1)⟩,⟨(R u7 Z713 7),(R Z4858 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1598,(R (R (R Z5541 u29 29) u63 63) u93 93),Z1598,Z1598⟩,⟨Z2487,Z6266,Z2487,Z2487⟩⟩,⟨⟨Z295,Z4274,Z7208,Z295⟩,⟨(R u65 Z849 65),(R (R (R Z4970 u29 29) u93 93) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R (R Z5647 u53 53) u120 120),Z1782,Z1782⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6518,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z444,(R Z4456 u53 53),Z7420,Z444⟩,⟨Z1088,(R (R (R Z5229 u29 29) u93 93) u114 114),Z1088,Z1088⟩,⟨Z1977,(R (R (R Z5835 u45 45) u120 120) u124 124),Z1977,Z1977⟩,⟨Z3422,Z6741,Z3422,Z3422⟩⟩,⟨⟨Z564,(R (R Z4737 u29 29) u93 93),Z7713,Z564⟩,⟨Z1317,(R Z5374 u45 45),Z1317,Z1317⟩,⟨(R (R Z2210 u41 41) u59 59),(R u61 Z6047 61),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3672,Z6875,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4026 u114 114),Z7083,(R u65 Z70 65)⟩,⟨(R u71 Z749 71),(R Z4876 u45 45),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),Z1638,Z1638⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6326,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z4330,(R Z7249 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z901 84),(R Z5008 u53 53),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1857 100),(R (R Z5750 u120 120) u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z3243,(R Z6558 u28 28),Z3243,Z3243⟩⟩,⟨⟨Z470,Z4564,Z7454,Z470⟩,⟨Z1126,(R (R Z5281 u53 53) u107 107),Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R (R (R Z5872 u63 63) u120 120) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3472,Z6765,Z3472,Z3472⟩⟩,⟨⟨Z588,(R Z4775 u107 107),(R Z7758 u28 28),Z588⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5396 u45 45) u63 63),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R Z2266 u36 36),Z6110,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3722,(R Z6907 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4086 u107 107),(R Z7132 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨Z781,(R (R Z4903 u63 63) u124 124),Z781,Z781⟩,⟨Z1658,(R (R (R (R Z5577 u29 29) u53 53) u93 93) u115 115),Z1658,Z1658⟩,⟨(R Z2770 u125 125),Z6386,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4383 u29 29) u93 93),Z7275,(R u7 Z339 7)⟩,⟨(R u84 Z997 84),(R (R Z5027 u107 107) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,(R (R Z5775 u53 53) u114 114),Z1902,Z1902⟩,⟨(R (R Z3315 u120 120) u124 124),Z6630,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z489,(R (R Z4616 u107 107) u124 124),(R Z7526 u28 28),Z489⟩,⟨(R u71 Z1169 71),Z5314,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R u61 Z5951 61),Z2058,Z2058⟩,⟨Z3550,(R Z6796 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z646 u93 93),(R Z4796 u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1393,(R (R (R Z5429 u29 29) u93 93) u124 124),Z1393,Z1393⟩,⟨Z2401,Z6166,Z2401,Z2401⟩,⟨Z3780,Z6940,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7005,(R u65 Z23 65)⟩,⟨Z689,(R Z4830 u45 45),Z689,Z689⟩,⟨Z1558,(R (R (R Z5517 u29 29) u53 53) u93 93),Z1558,Z1558⟩,⟨Z2454,(R u61 Z6219 61),Z2454,Z2454⟩⟩,⟨⟨Z269,(R Z4230 u114 114),Z7193,Z269⟩,⟨Z806,(R Z4946 u114 114),Z806,Z806⟩,⟨Z1732,(R (R Z5621 u53 53) u107 107),Z1732,Z1732⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6458,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4411 u29 29) u93 93) u120 120),(R Z7358 u28 28),(R u65 Z415 65)⟩,⟨Z1053,(R Z5202 u114 114),Z1053,Z1053⟩,⟨Z1953,(R (R (R Z5806 u63 63) u107 107) u114 114),Z1953,Z1953⟩,⟨Z3372,Z6724,Z3372,Z3372⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4690 u63 63) u114 114),(R Z7647 u28 28),(R Z543 u107 107)⟩,⟨(R Z1232 u120 120),(R Z5346 u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2166,Z6010,Z2166,Z2166⟩,⟨Z3632,(R Z6843 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3974,(R Z7058 u28 28),(R u1 Z40 1)⟩,⟨(R u7 Z720 7),(R Z4863 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1603 u93 93),(R (R (R Z5545 u29 29) u93 93) u114 114),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2499,Z6290,Z2499,Z2499⟩⟩,⟨⟨(R u7 Z302 7),(R Z4282 u45 45),Z7220,(R u7 Z302 7)⟩,⟨(R u65 Z856 65),(R (R (R Z4975 u29 29) u53 53) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1792 100),(R Z5713 u53 53),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z6534 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z452,(R Z4530 u114 114),Z7433,Z452⟩,⟨Z1105,(R (R (R Z5234 u29 29) u63 63) u93 93),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R (R Z5841 u114 114) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3428,Z6749,Z3428,Z3428⟩⟩,⟨⟨(R Z572 u28 28),Z4744,(R Z7734 u28 28),(R Z572 u28 28)⟩,⟨Z1326,(R Z5378 u53 53),Z1326,Z1326⟩,⟨Z2242,(R Z6062 u28 28),Z2242,Z2242⟩,⟨Z3690,(R Z6891 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4042 u124 124),Z7091,(R u7 (R u1 Z89 1) 7)⟩,⟨Z764,(R Z4883 u114 114),Z764,Z764⟩,⟨Z1643,(R (R (R (R Z5563 u29 29) u45 45) u93 93) u120 120),Z1643,Z1643⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R u61 Z6335 61),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4350 u115 115),(R Z7253 u28 28),(R u71 Z327 71)⟩,⟨(R Z915 u114 114),(R Z5013 u45 45),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5755 u107 107) u114 114),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z3254,Z6574,Z3254,Z3254⟩⟩,⟨⟨Z477,(R Z4578 u120 120),Z7461,Z477⟩,⟨(R u7 Z1135 7),(R (R Z5288 u45 45) u53 53),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,(R u61 Z5891 61),Z2024,Z2024⟩,⟨Z3498,Z6774,Z3498,Z3498⟩⟩,⟨⟨Z595,(R Z4782 u124 124),(R Z7765 u28 28),Z595⟩,⟨Z1378,(R Z5402 u63 63),Z1378,Z1378⟩,⟨(R u100 Z2283 100),Z6122,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3750,Z6911,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4098 u114 114),Z7141,(R u84 Z184 84)⟩,⟨Z787,Z4927,Z787,Z787⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2818 126),Z6406,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4389 u29 29) u45 45) u93 93),Z7294,(R u7 Z343 7)⟩,⟨(R u84 Z1002 84),(R Z5036 u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1909,(R (R Z5784 u53 53) u124 124),Z1909,Z1909⟩,⟨Z3320,Z6650,Z3320,Z3320⟩⟩,⟨⟨Z493,(R (R Z4635 u45 45) u53 53),Z7584,Z493⟩,⟨(R u71 Z1175 71),(R (R Z5327 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,(R u61 Z5963 61),Z2071,Z2071⟩,⟨Z3568,Z6807,Z3568,Z3568⟩⟩,⟨⟨(R Z651 u93 93),Z4803,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1425 84),(R Z5439 u53 53),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2425 u45 45) u63 63),Z6182,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3789,Z6955,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,Z6978,(R u1 Z7 1)⟩,⟨Z663,(R (R Z4816 u29 29) u93 93),Z663,Z663⟩,⟨(R u84 Z1434 84),(R (R Z5479 u107 107) u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2431,(R Z6194 u28 28),Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4116 u124 124),Z7173,(R u7 (R u1 Z205 1) 7)⟩,⟨Z795,(R Z4934 u120 120),Z795,Z795⟩,⟨(R u65 Z1698 65),(R Z5602 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2849 u53 53) u63 63),Z6418,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4396 u29 29) u93 93),Z7302,(R u71 Z364 71)⟩,⟨(R u84 Z1008 84),(R (R Z5043 u53 53) u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1922,(R (R (R Z5790 u45 45) u107 107) u114 114),Z1922,Z1922⟩,⟨Z3327,Z6674,Z3327,Z3327⟩⟩,⟨⟨Z509,(R Z4666 u124 124),(R Z7594 u28 28),Z509⟩,⟨Z1202,(R (R Z5333 u29 29) u93 93),Z1202,Z1202⟩,⟨(R u121 Z2119 121),Z5978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3608,Z6813,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3911,Z7028,(R u65 Z29 65)⟩,⟨(R Z701 u110 110),(R Z4835 u120 120),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R (R Z5533 u29 29) u93 93) u107 107),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6238,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z288,(R Z4248 u124 124),Z7198,Z288⟩,⟨Z811,(R Z4951 u63 63),Z811,Z811⟩,⟨Z1743,(R Z5632 u114 114),Z1743,Z1743⟩,⟨(R u121 Z2955 121),Z6490,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4418 u29 29) u63 63) u93 93),Z7407,(R u65 Z427 65)⟩,⟨(R Z1073 u93 93),Z5212,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1966,(R (R Z5817 u45 45) u114 114),Z1966,Z1966⟩,⟨Z3384,Z6731,Z3384,Z3384⟩⟩,⟨⟨Z548,(R (R Z4716 u53 53) u124 124),(R Z7688 u28 28),Z548⟩,⟨(R u121 Z1277 121),Z5363,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,Z6026,Z2186,Z2186⟩,⟨Z3645,Z6851,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R Z7072 u28 28),(R u1 Z45 1)⟩,⟨(R u71 Z736 71),(R (R Z4868 u45 45) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5550 u29 29) u63 63) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),Z6306,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4308 u124 124),(R Z7228 u28 28),(R u7 Z315 7)⟩,⟨Z882,(R Z4983 u45 45),Z882,Z882⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5724 u63 63) u107 107),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u126 Z3201 126),(R u61 (R Z6543 u28 28) 61),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z459,(R Z4550 u63 63),(R Z7445 u28 28),Z459⟩,⟨Z1114,(R Z5267 u63 63),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R (R (R Z5857 u53 53) u114 114) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3443,Z6755,Z3443,Z3443⟩⟩,⟨⟨Z578,(R Z4749 u124 124),(R Z7744 u28 28),Z578⟩,⟨Z1338,(R (R Z5384 u107 107) u114 114),Z1338,Z1338⟩,⟨Z2249,Z6078,Z2249,Z2249⟩,⟨Z3708,Z6900,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4062,Z7107,(R u71 (R u65 Z125 65) 71)⟩,⟨Z774,(R (R Z4890 u53 53) u114 114),Z774,Z774⟩,⟨Z1651,(R (R (R Z5569 u29 29) u93 93) u120 120),Z1651,Z1651⟩,⟨Z2755,Z6358,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4371 u29 29) u93 93),Z7260,(R u71 Z332 71)⟩,⟨(R Z940 u20 20),(R Z5018 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R (R Z5764 u45 45) u53 53),Z1871,Z1871⟩,⟨(R Z3259 u125 125),Z6598,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z482,(R Z4594 u107 107),Z7478,Z482⟩,⟨(R u7 Z1146 7),(R Z5297 u63 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2045,(R u61 Z5911 61),Z2045,Z2045⟩,⟨Z3519,Z6786,Z3519,Z3519⟩⟩,⟨⟨(R Z621 u45 45),Z4789,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1386,(R (R Z5418 u29 29) u93 93),Z1386,Z1386⟩,⟨Z2336,Z6138,Z2336,Z2336⟩,⟨Z3760,Z6919,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z6992 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4820 u29 29) u93 93) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R (R Z5506 u120 120) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2443,Z6202,Z2443,Z2443⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4197 u29 29) u93 93),Z7181,(R u71 (R u65 Z231 65) 71)⟩,⟨Z799,(R (R Z4938 u29 29) u93 93),Z799,Z799⟩,⟨(R u65 Z1704 65),Z5610,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2873 u115 115) u120 120),Z6434,(R (R Z2873 u115 115) u120 120),(R (R Z2873 u115 115) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4402 u29 29) u93 93) u115 115),Z7325,(R u71 Z370 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5051 u53 53) u120 120),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1928,(R (R Z5796 u107 107) u114 114),Z1928,Z1928⟩,⟨Z3339,Z6706,Z3339,Z3339⟩⟩,⟨⟨Z518,(R (R Z4677 u53 53) u114 114),Z7615,Z518⟩,⟨(R u84 Z1209 84),(R (R (R Z5338 u29 29) u93 93) u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2136,(R u61 (R Z5991 u28 28) 61),Z2136,Z2136⟩,⟨Z3613,Z6818,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3931,Z7040,(R u65 Z33 65)⟩,⟨Z705,Z4852,Z705,Z705⟩,⟨Z1588,(R (R (R Z5538 u29 29) u53 53) u93 93),Z1588,Z1588⟩,⟨(R (R Z2480 u46 46) u64 64),(R u61 (R Z6255 u28 28) 61),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z292,(R (R Z4260 u29 29) u93 93),Z7203,Z292⟩,⟨(R u65 Z843 65),(R (R Z4966 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R (R Z5639 u53 53) u114 114),Z1756,Z1756⟩,⟨(R u121 Z2962 121),Z6506,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,(R Z4446 u114 114),Z7416,Z436⟩,⟨Z1077,(R (R (R Z5226 u29 29) u93 93) u107 107),Z1077,Z1077⟩,⟨(R Z1974 u110 110),(R (R (R Z5825 u45 45) u114 114) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3412,Z6737,Z3412,Z3412⟩⟩,⟨⟨Z555,(R (R Z4732 u63 63) u124 124),(R Z7693 u28 28),Z555⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5370 u120 120),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2196,Z6042,Z2196,Z2196⟩,⟨Z3661,Z6864,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4012,Z7079,(R u65 Z67 65)⟩,⟨(R u71 Z745 71),(R (R Z4873 u107 107) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,(R (R (R (R Z5555 u29 29) u53 53) u93 93) u107 107),Z1634,Z1634⟩,⟨(R (R Z2556 u114 114) u115 115),Z6318,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4315 u29 29) u93 93),Z7243,(R u71 Z319 71)⟩,⟨(R u84 Z891 84),(R Z4990 u63 63),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5737 u63 63),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u126 Z3208 126),(R u61 (R Z6551 u28 28) 61),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z465,(R Z4556 u107 107),(R Z7449 u28 28),Z465⟩,⟨Z1123,(R Z5275 u124 124),Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R (R (R Z5861 u63 63) u114 114) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3469,Z6761,Z3469,Z3469⟩⟩,⟨⟨Z584,Z4771,(R Z7751 u28 28),Z584⟩,⟨Z1358,(R (R Z5389 u63 63) u107 107),Z1358,Z1358⟩,⟨Z2258,Z6090,Z2258,Z2258⟩,⟨Z3715,Z6904,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4078,(R Z7129 u28 28),(R Z162 u20 20)⟩,⟨Z778,(R (R Z4900 u53 53) u63 63),Z778,Z778⟩,⟨Z1655,(R (R (R (R Z5574 u29 29) u93 93) u114 114) u120 120),Z1655,Z1655⟩,⟨(R Z2766 u125 125),Z6374,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4380 u29 29) u93 93),Z7269,(R u7 Z336 7)⟩,⟨(R u84 Z945 84),(R (R Z5023 u107 107) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1898,(R Z5771 u120 120),Z1898,Z1898⟩,⟨(R u126 Z3293 126),Z6614,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z486,(R (R Z4606 u53 53) u107 107),Z7508,Z486⟩,⟨(R u71 Z1163 71),(R (R Z5310 u120 120) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2055 u36 36),(R u61 Z5935 61),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3545,Z6793,Z3545,Z3545⟩⟩,⟨⟨Z629,(R Z4793 u114 114),Z629,Z629⟩,⟨Z1390,(R (R (R Z5425 u29 29) u93 93) u114 114),Z1390,Z1390⟩,⟨(R (R Z2345 u110 110) u125 125),Z6154,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3764,(R Z6936 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z6996 u28 28),(R u65 Z20 65)⟩,⟨Z683,(R (R (R Z4825 u29 29) u63 63) u93 93),Z683,Z683⟩,⟨(R u126 Z1546 126),(R (R (R Z5513 u29 29) u45 45) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2451,Z6214,Z2451,Z2451⟩⟩,⟨⟨Z262,Z4214,Z7189,Z262⟩,⟨Z803,(R Z4943 u107 107),Z803,Z803⟩,⟨Z1720,(R (R Z5617 u45 45) u107 107),Z1720,Z1720⟩,⟨Z2888,Z6450,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4407 u29 29) u53 53) u93 93),(R Z7355 u28 28),(R u1 Z392 1)⟩,⟨(R Z1044 u29 29),(R (R Z5194 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5801 u63 63) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3355,Z6720,Z3355,Z3355⟩⟩,⟨⟨Z531,(R (R Z4683 u114 114) u120 120),Z7639,Z531⟩,⟨(R u84 Z1220 84),(R Z5343 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2160 u41 41) u58 58),(R u61 Z6003 61),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3618,(R Z6840 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3959 u53 53),Z7049,(R u1 Z37 1)⟩,⟨(R u7 Z714 7),(R Z4860 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1600 u93 93),(R (R (R Z5542 u29 29) u93 93) u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2488,Z6270,Z2488,Z2488⟩⟩,⟨⟨Z296,Z4276,Z7211,Z296⟩,⟨(R u65 Z851 65),(R (R (R Z4971 u29 29) u45 45) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u36 36),(R (R Z5650 u120 120) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R u61 Z6519 61),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z446,(R Z4462 u124 124),Z7422,Z446⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5231 u29 29) u53 53) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R (R Z5836 u45 45) u63 63) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3424,Z6743,Z3424,Z3424⟩⟩,⟨⟨(R Z569 u28 28),Z4740,Z7714,(R Z569 u28 28)⟩,⟨Z1319,Z5375,Z1319,Z1319⟩,⟨(R (R Z2212 u41 41) u59 59),Z6050,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3675,Z6878,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4030 u115 115),Z7084,(R u65 Z71 65)⟩,⟨(R u71 Z751 71),(R (R Z4879 u45 45) u53 53),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1640,(R (R (R Z5559 u29 29) u45 45) u93 93),Z1640,Z1640⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6330,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4334 u107 107),(R Z7250 u28 28),(R u71 Z324 71)⟩,⟨(R u84 Z902 84),(R Z5010 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5752 u63 63) u124 124),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z3244,(R u61 (R Z6559 u28 28) 61),Z3244,Z3244⟩⟩,⟨⟨Z472,(R Z4566 u114 114),Z7455,Z472⟩,⟨Z1127,(R (R Z5283 u107 107) u124 124),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R u61 Z5875 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3475,Z6766,Z3475,Z3475⟩⟩,⟨⟨Z591,(R Z4776 u45 45),(R Z7759 u28 28),Z591⟩,⟨Z1373,(R Z5397 u114 114),Z1373,Z1373⟩,⟨(R Z2267 u36 36),(R u61 Z6111 61),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3725,Z6908,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4088 u107 107),(R Z7133 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨Z783,Z4921,Z783,Z783⟩,⟨Z1659,(R (R (R (R Z5579 u29 29) u93 93) u115 115) u124 124),Z1659,Z1659⟩,⟨(R Z2771 u125 125),Z6390,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4384 u29 29) u93 93),Z7278,(R u7 Z340 7)⟩,⟨(R u84 Z999 84),(R (R Z5028 u63 63) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1903,(R (R Z5776 u114 114) u120 120),Z1903,Z1903⟩,⟨Z3317,Z6634,Z3317,Z3317⟩⟩,⟨⟨Z490,(R (R Z4618 u63 63) u107 107),(R Z7527 u28 28),Z490⟩,⟨(R u71 Z1171 71),(R Z5318 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2061 100),Z5954,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3563,Z6797,Z3563,Z3563⟩⟩,⟨⟨Z647,(R Z4797 u124 124),Z647,Z647⟩,⟨Z1421,(R (R (R Z5430 u29 29) u63 63) u93 93),Z1421,Z1421⟩,⟨Z2406,Z6174,Z2406,Z2406⟩,⟨Z3782,Z6941,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,Z7013,(R u65 Z25 65)⟩,⟨Z690,Z4831,Z690,Z690⟩,⟨Z1559,(R (R (R Z5518 u29 29) u93 93) u120 120),Z1559,Z1559⟩,⟨Z2459,Z6222,Z2459,Z2459⟩⟩,⟨⟨Z270,(R Z4231 u114 114),Z7194,Z270⟩,⟨Z807,(R Z4947 u115 115),Z807,Z807⟩,⟨(R Z1734 u36 36),(R (R Z5623 u107 107) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2949 121),Z6466,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4414 u29 29) u93 93) u124 124),(R Z7361 u28 28),(R u65 Z418 65)⟩,⟨Z1056,(R Z5205 u120 120),Z1056,Z1056⟩,⟨Z1954,(R (R (R Z5811 u53 53) u107 107) u120 120),Z1954,Z1954⟩,⟨Z3373,Z6725,Z3373,Z3373⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4698 u115 115) u120 120),(R Z7648 u28 28),(R Z544 u107 107)⟩,⟨(R u121 Z1265 121),(R Z5347 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2171,Z6014,Z2171,Z2171⟩,⟨Z3633,(R Z6844 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3976,Z7060,(R u1 Z41 1)⟩,⟨(R u7 Z722 7),(R Z4864 u53 53),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1604,(R (R (R Z5546 u29 29) u93 93) u115 115),Z1604,Z1604⟩,⟨Z2500,Z6294,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z304 7),(R Z4290 u114 114),Z7222,(R u7 Z304 7)⟩,⟨Z859,(R (R (R Z4976 u29 29) u93 93) u120 120),Z859,Z859⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5714 u120 120),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R u61 (R Z6535 u28 28) 61),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z453,(R Z4532 u114 114),Z7437,Z453⟩,⟨Z1107,Z5240,Z1107,Z1107⟩,⟨(R u7 Z1990 7),(R (R Z5842 u63 63) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3433,Z6750,Z3433,Z3433⟩⟩,⟨⟨Z573,(R Z4745 u114 114),(R Z7735 u28 28),Z573⟩,⟨Z1328,(R Z5379 u120 120),Z1328,Z1328⟩,⟨Z2243,(R u61 (R Z6063 u28 28) 61),Z2243,Z2243⟩,⟨Z3691,Z6893,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4044 u124 124),(R Z7097 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z765,(R Z4885 u53 53),Z765,Z765⟩,⟨Z1644,(R (R (R (R Z5564 u29 29) u45 45) u93 93) u124 124),Z1644,Z1644⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6338,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4358 u120 120),(R Z7254 u28 28),(R u71 Z328 71)⟩,⟨Z917,Z5014,Z917,Z917⟩,⟨(R u100 Z1862 100),(R (R Z5757 u53 53) u107 107),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z3255,Z6578,Z3255,Z3255⟩⟩,⟨⟨Z478,(R Z4582 u124 124),Z7469,Z478⟩,⟨(R u7 Z1137 7),(R (R Z5289 u45 45) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R u61 Z5895 61),Z2030,Z2030⟩,⟨Z3501,Z6779,Z3501,Z3501⟩⟩,⟨⟨Z596,(R Z4783 u63 63),(R Z7767 u28 28),Z596⟩,⟨Z1379,(R (R Z5407 u63 63) u114 114),Z1379,Z1379⟩,⟨(R u100 Z2286 100),Z6126,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3753,Z6912,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4102 u115 115),Z7146,(R u100 (R u84 Z186 84) 100)⟩,⟨Z788,(R Z4929 u45 45),Z788,Z788⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5584 u29 29) u93 93) u120 120) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2821 u114 114) u120 120),(R u61 Z6407 61),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4390 u29 29) u45 45) u93 93),(R Z7297 u28 28),(R u7 Z344 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5037 u115 115),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1911,(R (R Z5785 u53 53) u63 63),Z1911,Z1911⟩,⟨Z3321,Z6654,Z3321,Z3321⟩⟩,⟨⟨Z497,(R (R Z4642 u45 45) u124 124),(R Z7590 u28 28),Z497⟩,⟨Z1177,(R (R Z5329 u29 29) u93 93),Z1177,Z1177⟩,⟨(R u100 Z2074 100),Z5966,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3569,(R Z6808 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z652,(R Z4804 u107 107),Z652,Z652⟩,⟨Z1426,(R Z5441 u124 124),Z1426,Z1426⟩,⟨(R Z2426 u63 63),(R u61 Z6183 61),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3823,Z6964,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R Z6982 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4817 u29 29) u93 93) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1437 84),(R Z5489 u115 115),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2435,(R u61 (R Z6195 u28 28) 61),Z2435,Z2435⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4120 u63 63),Z7175,(R u7 (R u1 Z206 1) 7)⟩,⟨Z796,(R Z4935 u124 124),Z796,Z796⟩,⟨(R u65 Z1700 65),(R Z5604 u53 53),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2865,Z6422,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4397 u29 29) u93 93) u114 114),Z7304,(R u71 Z365 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5044 u114 114) u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1923,(R (R (R Z5792 u45 45) u53 53) u107 107),Z1923,Z1923⟩,⟨Z3333,Z6678,Z3333,Z3333⟩⟩,⟨⟨Z512,(R Z4668 u124 124),Z7602,Z512⟩,⟨(R Z1203 u20 20),(R (R (R Z5334 u29 29) u93 93) u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3609,Z6814,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3915,Z7033,(R u65 Z30 65)⟩,⟨(R Z702 u110 110),(R Z4836 u124 124),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1584,(R (R (R Z5534 u29 29) u45 45) u93 93),Z1584,Z1584⟩,⟨(R (R Z2477 u46 46) u64 64),Z6242,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z289,Z4254,Z7199,Z289⟩,⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),(R Z5634 u53 53),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2956 121),(R Z6494 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4419 u29 29) u63 63) u93 93),Z7412,(R u65 Z428 65)⟩,⟨(R Z1074 u93 93),(R (R Z5222 u29 29) u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1969,(R (R Z5819 u45 45) u53 53),Z1969,Z1969⟩,⟨Z3385,Z6733,Z3385,Z3385⟩⟩,⟨⟨Z550,(R (R Z4719 u53 53) u63 63),(R Z7690 u28 28),Z550⟩,⟨Z1288,(R Z5365 u45 45),Z1288,Z1288⟩,⟨(R Z2187 u110 110),(R u61 Z6031 61),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3647,Z6853,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3994 u29 29) u93 93),Z7074,(R u65 Z62 65)⟩,⟨(R u71 Z739 71),(R Z4869 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5551 u29 29) u45 45) u93 93) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u110 110),(R Z6310 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4310 u63 63),Z7234,(R u7 Z316 7)⟩,⟨Z884,(R Z4985 u114 114),Z884,Z884⟩,⟨(R u100 Z1851 100),(R Z5725 u45 45),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 Z3203 126),(R Z6546 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z460,(R Z4553 u107 107),(R Z7446 u28 28),Z460⟩,⟨Z1118,(R Z5268 u107 107),Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R (R (R Z5858 u53 53) u114 114) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3446,Z6757,Z3446,Z3446⟩⟩,⟨⟨Z579,(R Z4750 u63 63),(R Z7748 u28 28),Z579⟩,⟨Z1339,(R (R Z5386 u53 53) u107 107),Z1339,Z1339⟩,⟨Z2252,Z6082,Z2252,Z2252⟩,⟨Z3710,Z6901,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4066 u29 29) u93 93),(R Z7108 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z775,(R (R Z4892 u114 114) u124 124),Z775,Z775⟩,⟨Z1652,(R (R (R Z5570 u29 29) u93 93) u124 124),Z1652,Z1652⟩,⟨Z2757,(R Z6362 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4377 u29 29) u93 93),Z7262,(R u71 Z333 71)⟩,⟨(R Z941 u20 20),(R Z5019 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1893 u45 45),(R (R Z5767 u45 45) u63 63),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z3260 u125 125),(R u61 Z6599 61),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z483,(R Z4596 u107 107),Z7482,Z483⟩,⟨(R u7 Z1148 7),(R (R Z5299 u53 53) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2050,(R u61 (R Z5915 u28 28) 61),Z2050,Z2050⟩,⟨Z3521,Z6788,Z3521,Z3521⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R Z4790 u107 107),(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1387,(R (R Z5420 u29 29) u93 93),Z1387,Z1387⟩,⟨Z2339,Z6142,Z2339,Z2339⟩,⟨Z3761,(R Z6922 u28 28),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z6993 u28 28),(R u1 Z17 1)⟩,⟨Z679,(R (R (R Z4822 u29 29) u53 53) u93 93),Z679,Z679⟩,⟨(R u126 Z1542 126),(R (R Z5510 u29 29) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2448 u107 107),Z6206,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4198 u29 29) u93 93),Z7182,(R u71 (R u65 Z232 65) 71)⟩,⟨Z800,Z4939,Z800,Z800⟩,⟨Z1706,(R Z5612 u115 115),Z1706,Z1706⟩,⟨(R (R Z2874 u115 115) u120 120),(R u61 Z6435 61),(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨Z386,(R (R (R Z4403 u29 29) u93 93) u115 115),Z7329,Z386⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5053 u53 53) u63 63),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1931,(R (R Z5798 u53 53) u107 107),Z1931,Z1931⟩,⟨Z3351,Z6714,Z3351,Z3351⟩⟩,⟨⟨Z519,(R (R Z4678 u53 53) u114 114),Z7624,Z519⟩,⟨Z1210,(R (R (R Z5339 u29 29) u63 63) u93 93),Z1210,Z1210⟩,⟨Z2151,Z5994,Z2151,Z2151⟩,⟨Z3615,Z6832,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3935,Z7042,(R u65 Z34 65)⟩,⟨(R u7 Z707 7),(R Z4855 u53 53),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1589,(R (R (R Z5539 u29 29) u93 93) u120 120),Z1589,Z1589⟩,⟨Z2485,Z6258,Z2485,Z2485⟩⟩,⟨⟨Z293,Z4262,Z7204,Z293⟩,⟨(R u65 Z845 65),(R (R Z4968 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u114 114),(R (R Z5641 u114 114) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2963 121),Z6510,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4453 u53 53),Z7417,Z440⟩,⟨Z1079,(R (R (R Z5227 u29 29) u45 45) u93 93),Z1079,Z1079⟩,⟨(R Z1975 u110 110),(R (R (R Z5826 u45 45) u114 114) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3413,(R Z6738 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z557,Z4734,(R Z7694 u28 28),Z557⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5372 u63 63),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2198,(R u61 Z6043 61),Z2198,Z2198⟩,⟨Z3663,Z6865,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4014 u107 107),Z7081,(R u65 Z68 65)⟩,⟨(R u71 Z746 71),(R (R Z4874 u107 107) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1635,(R (R (R (R Z5556 u29 29) u93 93) u107 107) u120 120),Z1635,Z1635⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6322,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4316 u29 29) u93 93),Z7244,(R u71 Z320 71)⟩,⟨(R u84 Z892 84),(R Z5004 u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1855 100),(R (R Z5739 u53 53) u114 114),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6554 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z467,(R Z4558 u45 45),(R Z7450 u28 28),Z467⟩,⟨Z1124,(R Z5276 u63 63),Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R (R (R Z5862 u63 63) u114 114) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3470,Z6763,Z3470,Z3470⟩⟩,⟨⟨Z585,Z4773,(R Z7754 u28 28),Z585⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5390 u45 45),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2261,Z6098,Z2261,Z2261⟩,⟨Z3716,Z6905,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4082,(R Z7130 u28 28),(R Z163 u36 36)⟩,⟨Z779,(R (R Z4901 u120 120) u124 124),Z779,Z779⟩,⟨Z1656,(R (R (R (R Z5575 u29 29) u93 93) u114 114) u124 124),Z1656,Z1656⟩,⟨(R Z2767 u125 125),Z6378,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4381 u29 29) u93 93),Z7273,(R u7 Z337 7)⟩,⟨(R u84 Z948 84),(R (R Z5025 u53 53) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1899,(R Z5772 u124 124),Z1899,Z1899⟩,⟨(R u126 Z3294 126),Z6618,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z487,(R (R Z4610 u107 107) u120 120),Z7518,Z487⟩,⟨(R u71 Z1165 71),(R (R Z5312 u63 63) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2056 u36 36),(R u61 Z5939 61),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3546,Z6794,Z3546,Z3546⟩⟩,⟨⟨Z632,(R Z4794 u115 115),Z632,Z632⟩,⟨Z1391,(R (R (R Z5427 u29 29) u53 53) u93 93),Z1391,Z1391⟩,⟨(R (R Z2346 u110 110) u125 125),(R u61 Z6155 61),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3776,Z6937,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z6997 u28 28),(R u65 Z21 65)⟩,⟨Z684,Z4828,Z684,Z684⟩,⟨(R Z1547 u93 93),(R (R Z5514 u29 29) u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2452 u107 107),(R u61 Z6215 61),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z267,(R Z4218 u107 107),Z7191,Z267⟩,⟨Z804,(R Z4944 u45 45),Z804,Z804⟩,⟨Z1729,(R Z5618 u107 107),Z1729,Z1729⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6454 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4408 u29 29) u53 53) u93 93),(R Z7356 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1047 u29 29) u53 53),Z5198,(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5803 u53 53) u107 107) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3357,(R Z6721 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z540,(R (R Z4686 u114 114) u124 124),(R Z7645 u28 28),Z540⟩,⟨Z1222,(R Z5344 u45 45),Z1222,Z1222⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6006,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3619,(R Z6841 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3963 u120 120),Z7050,(R u1 Z38 1)⟩,⟨(R u7 Z716 7),Z4861,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1601 u93 93),(R (R (R Z5543 u29 29) u45 45) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2489,Z6274,Z2489,Z2489⟩⟩,⟨⟨Z297,(R Z4278 u107 107),Z7216,Z297⟩,⟨(R u65 Z853 65),(R (R Z4972 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u36 36),(R Z5709 u45 45),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z3057 121),Z6522,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z447,(R Z4466 u63 63),(R Z7424 u28 28),Z447⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5232 u29 29) u93 93) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R (R (R Z5837 u45 45) u63 63) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3425,Z6744,Z3425,Z3425⟩⟩,⟨⟨(R Z570 u28 28),(R Z4742 u107 107),Z7724,(R Z570 u28 28)⟩,⟨Z1320,(R Z5376 u114 114),Z1320,Z1320⟩,⟨(R (R Z2213 u41 41) u59 59),Z6054,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3677,Z6880,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z87,(R Z4034 u53 53),(R Z7085 u28 28),Z87⟩,⟨Z754,(R (R Z4880 u45 45) u120 120),Z754,Z754⟩,⟨Z1641,(R (R (R (R Z5560 u29 29) u45 45) u93 93) u114 114),Z1641,Z1641⟩,⟨Z2632,(R u61 Z6331 61),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),(R Z4338 u45 45),(R Z7251 u28 28),(R u71 Z325 71)⟩,⟨(R u84 Z904 84),(R Z5011 u63 63),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1859 100),(R (R Z5753 u45 45) u107 107),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z3245,(R Z6566 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z473,(R Z4570 u115 115),Z7456,Z473⟩,⟨Z1128,(R (R Z5284 u63 63) u107 107),Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R u61 Z5883 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3489,(R Z6769 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z593,Z4777,(R Z7762 u28 28),Z593⟩,⟨Z1374,(R Z5400 u120 120),Z1374,Z1374⟩,⟨(R u100 Z2279 100),Z6114,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3729,Z6909,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4093,(R Z7134 u28 28),(R u84 Z179 84)⟩,⟨Z784,(R (R Z4923 u29 29) u93 93),Z784,Z784⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5581 u29 29) u53 53) u93 93) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2806 126),Z6398,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4386 u29 29) u93 93) u107 107),Z7284,(R u7 Z341 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5032 u45 45) u53 53),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1905,(R (R Z5777 u114 114) u124 124),Z1905,Z1905⟩,⟨Z3318,Z6638,Z3318,Z3318⟩⟩,⟨⟨Z491,(R (R Z4626 u45 45) u114 114),Z7548,Z491⟩,⟨(R u71 Z1172 71),Z5320,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2067 100),Z5958,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3564,Z6798,Z3564,Z3564⟩⟩,⟨⟨(R Z649 u93 93),(R Z4798 u63 63),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1422 84),Z5433,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2408,(R u61 Z6175 61),Z2408,Z2408⟩,⟨Z3783,Z6942,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,Z7018,(R u65 Z26 65)⟩,⟨Z692,(R Z4832 u114 114),Z692,Z692⟩,⟨(R Z1574 u29 29),(R (R (R Z5519 u29 29) u93 93) u124 124),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2461,Z6230,Z2461,Z2461⟩⟩,⟨⟨Z272,(R Z4238 u53 53),Z7195,Z272⟩,⟨Z808,(R Z4948 u53 53),Z808,Z808⟩,⟨(R Z1735 u36 36),(R Z5625 u45 45),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2951 121),Z6478,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4415 u29 29) u93 93) u124 124),Z7367,(R u65 Z421 65)⟩,⟨Z1062,(R Z5206 u124 124),Z1062,Z1062⟩,⟨Z1957,(R (R (R Z5812 u53 53) u107 107) u124 124),Z1957,Z1957⟩,⟨Z3375,Z6726,Z3375,Z3375⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4702 u115 115) u124 124),(R Z7649 u28 28),(R Z545 u107 107)⟩,⟨(R u121 Z1270 121),(R Z5349 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R u61 Z6015 61),Z2177,Z2177⟩,⟨Z3635,(R Z6845 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3982,Z7061,(R u1 Z42 1)⟩,⟨(R u7 Z723 7),(R Z4865 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u93 93),(R (R (R Z5547 u29 29) u53 53) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2501 u110 110),Z6298,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4294 u115 115),Z7223,(R u7 Z308 7)⟩,⟨Z864,(R (R (R Z4977 u29 29) u93 93) u124 124),Z864,Z864⟩,⟨(R u100 Z1846 100),(R Z5716 u63 63),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6538 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z454,(R Z4542 u120 120),Z7440,Z454⟩,⟨Z1108,(R Z5243 u53 53),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R (R Z5848 u53 53) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3437,Z6751,Z3437,Z3437⟩⟩,⟨⟨Z575,(R Z4746 u115 115),(R Z7737 u28 28),Z575⟩,⟨Z1331,(R Z5380 u124 124),Z1331,Z1331⟩,⟨Z2245,Z6066,Z2245,Z2245⟩,⟨Z3692,Z6894,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4046 u63 63),Z7100,(R u7 (R u1 Z100 1) 7)⟩,⟨Z768,(R Z4886 u120 120),Z768,Z768⟩,⟨Z1646,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),Z1646,Z1646⟩,⟨Z2748,Z6346,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z329 71),(R Z4362 u124 124),(R Z7256 u28 28),(R u71 Z329 71)⟩,⟨Z932,(R Z5015 u114 114),Z932,Z932⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5758 u107 107) u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z3256,Z6582,Z3256,Z3256⟩⟩,⟨⟨Z479,(R Z4584 u124 124),Z7470,Z479⟩,⟨(R u7 Z1139 7),(R (R Z5290 u45 45) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2032,(R u61 Z5899 61),Z2032,Z2032⟩,⟨Z3503,Z6780,Z3503,Z3503⟩⟩,⟨⟨Z597,(R (R Z4785 u29 29) u93 93),Z7822,Z597⟩,⟨Z1381,(R (R Z5414 u53 53) u63 63),Z1381,Z1381⟩,⟨(R (R Z2291 u107 107) u124 124),(R Z6130 u28 28),(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3755,Z6913,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4110 u120 120),Z7147,(R u100 (R u84 Z187 84) 100)⟩,⟨Z790,Z4930,Z790,Z790⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5585 u29 29) u63 63) u93 93) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z6410 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4391 u29 29) u45 45) u93 93),Z7298,(R u71 Z361 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5038 u53 53),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1914,(R (R Z5786 u120 120) u124 124),Z1914,Z1914⟩,⟨Z3323,Z6658,Z3323,Z3323⟩⟩,⟨⟨Z499,(R (R Z4644 u45 45) u124 124),(R Z7591 u28 28),Z499⟩,⟨Z1182,(R (R Z5330 u29 29) u93 93),Z1182,Z1182⟩,⟨(R Z2080 u120 120),Z5970,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3570,Z6810,Z3570,Z3570⟩⟩,⟨⟨Z653,(R Z4811 u124 124),Z653,Z653⟩,⟨(R u84 Z1428 84),(R Z5464 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6186,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3824,Z6967,Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34970 ok34970)
