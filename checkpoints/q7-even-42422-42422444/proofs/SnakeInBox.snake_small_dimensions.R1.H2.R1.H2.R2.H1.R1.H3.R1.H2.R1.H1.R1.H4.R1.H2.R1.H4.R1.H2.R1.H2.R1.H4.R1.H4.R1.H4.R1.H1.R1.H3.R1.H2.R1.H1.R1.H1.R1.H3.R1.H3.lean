import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s32073 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 112162266251316) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 918836583665827898) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 6789167508031340363788) (lf 15369789603) (lf 15369789603))) (node (node (lf 79174032212100) (lf 13690830859) (lf 79174032212100) (lf 79174032212100)) (node (lf 58826892337187) (lf 123159530176596) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217821735768159698950) (lf 126451354222664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 7305649325995941199894) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 864790093561856052) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 1008908577555300392) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159128408208) (lf 1103489673193881656) (lf 123159128408208) (lf 123159128408208)) (node (lf 3162371) (lf 7969741127546529169444) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 125351842578443) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322663) (lf 94565517049900) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 6789167505832317108232) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178801) (lf 891820484667686980) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 1008911876090298432) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 7969687075554907602964) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 15301959780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 14630600794) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 9150566961834990714964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 7969885235038023893014) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 1116992771199516683) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 125351037042728) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 630578720930889736) (lf 14430134419) (lf 14430134419)) (node (lf 3244301) (lf 6789194543922755797030) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 94568469331996) (lf 88521223397517) (lf 88521223397517)) (node (lf 66524816023605) (lf 98963563282484) (lf 66524816023605) (lf 66524816023605)) (node (lf 1117015867454570708) (lf 7969876220142187741192) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3440955))) (node (node (node (lf 2483134469) (lf 3539315) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 136351925076026) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336097181763) (lf 981890279399964736) (lf 42336097181763) (lf 42336097181763)) (node (lf 16577781927) (lf 6789149498030877360148) (lf 16577781927) (lf 16577781927))) (node (node (lf 385041) (lf 85769423388683) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 16643981424) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 182524098150412) (lf 119854284488794) (lf 182524098150412) (lf 182524098150412)) (node (lf 7986798647) (lf 7231871359099246788634) (lf 7986798647) (lf 7986798647))) (node (node (lf 810733704834072708) (lf 9060565064) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387137825643986964) (lf 125351842578472) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510599237781) (lf 6789077433839769534472) (lf 121510599237781) (lf 121510599237781)) (node (lf 3277079) (lf 8781541983078813581350) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 12080021544) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814563866) (lf 864791188845625398) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305051) (lf 7010429357724455305228) (lf 15101305051) (lf 15101305051)) (lf 3260743))) (node (node (node (lf 188423) (lf 1105960) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 15033172040) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840311429) (lf 1117009263874179144) (lf 125907840311429) (lf 125907840311429)) (node (lf 2031844) (lf 7969885233938512265236) (lf 2031844) (lf 2031844))) (node (node (lf 1695879) (lf 9329049640) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 981879282806915112) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 1103490769484300296) (lf 6375989323) (lf 6375989323)) (node (lf 16711884985) (lf 6789194540624220913696) (lf 16711884985) (lf 16711884985))) (node (node (lf 819742003734659206) (lf 1117009263874179083) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65425170161703) (lf 981879282807144492) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 720650713478463496) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195173) (lf 8781623053369664536624) (lf 3195173) (lf 3195173))) (node (node (lf 10625756950164884652048) (lf 102266124582956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11732417495893667069982) (lf 954863184077553718) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913148743045081579550) (lf 7231817308207136849932) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 123157382692916) (lf 3422871587) (lf 3422871587)) (node (lf 35737953509409) (lf 1008908577555415098) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 7305739392490930634764) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 14228217940) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 14227996756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1035941177349128326) (lf 136347495825480) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317723713584) (lf 7305658333195195957270) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1319057) (lf 98965107114036) (lf 1319057) (lf 1319057)) (node (lf 91882494649641645491159056) (lf 105557948629032) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5839167571) (lf 1103500669249847366) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 6789194542823244169252) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539944263818) (lf 126453166243942) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361651925142) (lf 819754095744565300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 7231916385199915925512) (lf 53332287332425) (lf 53332287332425)) (lf 3375413))) (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 12214681654) (lf 55528894308389) (lf 55528894308389)) (node (lf 6644359235) (lf 1116998268757803072) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 6789122476433113088020) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 868363) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 126458870415456) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410416455883) (lf 1117009263874359380) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 6789122479731647971354) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1116994970222805003) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 954875276826345512) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 6124985639985762959368) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 7010591501604692099110) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682637) (lf 10469572636) (lf 121506840682637) (lf 121506840682637)) (node (lf 136901614297269) (lf 963869283820683316) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 7969903241739952013320) (lf 1794139) (lf 1794139)) (lf 3162431))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 117660629778496) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 9150593972437638709312) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 7969741118750436147220) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 94560953106443) (lf 647215) (lf 647215)) (node (lf 1062946280693858444) (lf 819740901605031964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758980237) (lf 9150612004428334268512) (lf 13758980237) (lf 13758980237)) (node (lf 16712130775) (lf 7231916395095520575514) (lf 16712130775) (lf 16712130775))) (node (node (lf 7822230220957683957892) (lf 9329049672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 6715425585324827770924) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 675614717204676616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195163) (lf 7453313361573549899818) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 589864) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 9150449851752004452406) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 7969660049559096819724) (lf 15101305045) (lf 15101305045)) (lf 3457353))) (node (node (node (lf 1237127) (lf 11543863340) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 917576) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878448541828) (lf 117655261069384) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630363545428901930) (lf 5903651740395191353366) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7600842271574581133446) (lf 94567060275244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 94565516541992) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 1103490769752735756) (lf 7449862223) (lf 7449862223)) (node (lf 16376496348) (lf 7969822190140798730272) (lf 16376496348) (lf 16376496348))) (node (node (lf 7896026205551422750854) (lf 1035947767908483083) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407757334) (lf 918828889097732140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 6789140484234552836104) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260711) (lf 882806688343162936) (lf 3260711) (lf 3260711))) (node (node (lf 106113677910173) (lf 117659287601196) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575611) (lf 963870383332311094) (lf 12953575611) (lf 12953575611)) (node (lf 15101305049) (lf 6051252709085342334988) (lf 15101305049) (lf 15101305049)) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3391845) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 12080513076) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 1116994970222919738) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 7305586274501646270484) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 14630838362) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 125358687682646) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166964805) (lf 9150566957436944203852) (lf 48933166964805) (lf 48933166964805)) (node (lf 811091) (lf 7969786155846221561878) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 1116991672695062580) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 105560230330408) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586627) (lf 5903588682303826657288) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 7969786163542802956324) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 7517061131) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515577) (lf 7822284277342989189172) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 7010591485112017682440) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3506485))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 12482838586) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235326147) (lf 8043735284817523802176) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012120989734) (lf 720657310548230164) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 112711552835717) (lf 16643981319) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577771) (lf 15301689444) (lf 130304007577771) (lf 130304007577771)) (node (lf 981897982156300426) (lf 981902374027870294) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007269) (lf 7969714100451206758426) (lf 2007269) (lf 2007269))) (node (node (lf 10182981059645083369476) (lf 963875882433953856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388627) (lf 116555749425192) (lf 12282388627) (lf 12282388627)) (node (lf 12544182333624451366932) (lf 7231790284410349322248) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293455) (lf 7969822193439333613606) (lf 3293455) (lf 3293455))) (node (node (lf 990879889489084556) (lf 119857237147676) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1116998273120780468) (lf 9150566944242804670516) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558297154224209946) (lf 5534689831825006821388) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 126456722931776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042021381) (lf 1116998268758081600) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805189808295) (lf 7453277320681902964756) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 9328721960) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 954848888547246108) (lf 4228259887) (lf 4228259887)) (node (lf 13758931085) (lf 1117015860944175200) (lf 13758931085) (lf 13758931085)) (node (lf 2023607) (lf 6493992592248802672672) (lf 2023607) (lf 2023607))) (node (node (lf 47832447049751) (lf 1026932871938015243) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 819749697698054188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 7010456377123196321800) (lf 1761367) (lf 1761367)) (node (lf 3375389) (lf 7969822198936891752496) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 14630469672) (lf 12819112095) (lf 12819112095)) (node (lf 102816283967642) (lf 1008906378532159542) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832803997) (lf 6051207673089068548108) (lf 14832803997) (lf 14832803997)) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 12214919222) (lf 40134925950981) (lf 40134925950981)) (node (lf 31338833174537) (lf 123158993305676) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 119854284357704) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 7010456384819777716246) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 1026915282100977708) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 981883680853491752) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 1103490770289606676) (lf 13893198023) (lf 13893198023)) (node (lf 2015422) (lf 882793494203629600) (lf 2015422) (lf 2015422))) (node (node (lf 85232590831888008332066826) (lf 119856096477274) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091751) (lf 8043744281021662281772) (lf 105015777091751) (lf 105015777091751)) (node (lf 972895731106496662) (lf 7969732104954111623176) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162411) (lf 8781541992974418231352) (lf 3162411) (lf 3162411))) (node (node (lf 123705863938193) (lf 126455380754476) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575583) (lf 9150593966940080570422) (lf 12953575583) (lf 12953575583)) (node (lf 123709823844512) (lf 7305631306099873546252) (lf 123709823844512) (lf 123709823844512)) (lf 3178841)))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 12214403126) (lf 15235080355) (lf 15235080355)) (node (lf 106115624206496) (lf 1008908578629353530) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369789605) (lf 6125012668180596998164) (lf 15369789605) (lf 15369789605))) (node (node (lf 42333143965709) (lf 15033171979) (lf 42333143965709) (lf 42333143965709)) (node (lf 837765199679471754) (lf 136353804124246) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1477229061188665412) (lf 8265105231896812109908) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2023669) (lf 7305793441184017317910) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 100064618414134) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944592) (lf 116553870278696) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916739) (lf 6789032397843495747592) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 891802892481642532) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305635348) (lf 136348502524016) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35737953558569) (lf 864790092018352180) (lf 35737953558569) (lf 35737953558569)) (node (lf 136904298930391) (lf 828737104535552008) (lf 136904298930391) (lf 136904298930391)) (lf 3473719))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 123157785346106) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 8043744292016778559552) (lf 14161633475) (lf 14161633475)) (node (lf 16577847527) (lf 7453223277486374420500) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 85771235426332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 15435956326) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1117010363386036310) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7231862351899992031258) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 105562445316160) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 1117012562409111592) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 5682272789415183171592) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277077) (lf 7969876236634862157862) (lf 3277077) (lf 3277077))) (node (node (lf 2214846491) (lf 10469851164) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 1116991671688314932) (lf 1531963) (lf 1531963)) (node (lf 120960977617050) (lf 6124985642184786214924) (lf 120960977617050) (lf 120960977617050)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 112159246352395) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298467) (lf 13690830920) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311491) (lf 1117004865827602504) (lf 125907840311491) (lf 125907840311491)) (node (lf 16644882660) (lf 7969822183543728963604) (lf 16644882660) (lf 16644882660))) (node (node (lf 1433739) (lf 119856096297000) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 819749693805658152) (lf 7449468971) (lf 7449468971)) (node (lf 130305886822541) (lf 1103464381204840456) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 6789149504627947126816) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965446) (lf 1035944469373550603) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638441930791) (lf 8043645201829859950636) (lf 34638441930791) (lf 34638441930791)) (node (lf 47834326425623) (lf 6493974564656153624584) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178785) (lf 882802290296651824) (lf 3178785) (lf 3178785))) (node (node (lf 1318945) (lf 868392) (lf 1318945) (lf 1318945)) (node (lf 34638576148511) (lf 8412634131997808754742) (lf 34638576148511) (lf 34638576148511)) (node (lf 105784551419033653416149022) (lf 6051225687487578062860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375437))) (node (node (node (lf 79791760605864921497911300) (lf 12483387450) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 13691125836) (lf 31339370061833) (lf 31339370061833)) (node (lf 98530627489893313900199942) (lf 123152819290184) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856897071) (lf 720658410059857942) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731940489) (lf 94565516541963) (lf 9731940489) (lf 9731940489)) (node (lf 26941189365801) (lf 837769590141796392) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101173905) (lf 1103490771363348516) (lf 15101173905) (lf 15101173905)) (node (lf 991297) (lf 6494001601647080685604) (lf 991297) (lf 991297))) (node (node (lf 120407194837147) (lf 123152416636939) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 981879284283686956) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108003719927611542) (lf 7305658325498614562824) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375405) (lf 7969876249829001691198) (lf 3375405) (lf 3375405))) (node (node (lf 1008894837821505680) (lf 100067638165556) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12819325087) (lf 1116992771199991862) (lf 12819325087) (lf 12819325087)) (node (lf 6778806339) (lf 7969732107153134878732) (lf 6778806339) (lf 6778806339)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 116560312827956) (lf 2617548835) (lf 2617548835)) (node (lf 35738356228145) (lf 954865381221662778) (lf 35738356228145) (lf 35738356228145)) (node (lf 15504007363) (lf 7453250294686092181516) (lf 15504007363) (lf 15504007363))) (node (node (lf 9664798854) (lf 13691347020) (lf 9664798854) (lf 9664798854)) (node (lf 58827831877675) (lf 125358553464916) (lf 58827831877675) (lf 58827831877675)) (node (lf 127008023044291) (lf 1117019159478976584) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911023) (lf 7969732112650693017622) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456905) (lf 98965106786356) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446953) (lf 102261695397928) (lf 62126769446953) (lf 62126769446953)) (node (lf 15034073232) (lf 1103490773510832196) (lf 15034073232) (lf 15034073232)) (node (lf 3187075) (lf 7010528450110397169700) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 1117018059967332363) (lf 120409073868947) (lf 120409073868947)) (node (lf 135801968320663) (lf 1116987273641803820) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 7969759126551875895304) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244337) (lf 972885277960503364) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3539303) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 123157516910646) (lf 29139809902627) (lf 29139809902627)) (node (lf 5033730115) (lf 1026926274868215872) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 693635712783958036) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017446539126980612) (lf 15436144742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 14630649946) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385855918090) (lf 1008922872280514644) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 891795195900248086) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 1116992772475125814) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 7114129448) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 5682263782215928414216) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 7231916401692590342182) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 98966515908636) (lf 86322065875085) (lf 86322065875085)) (node (lf 66524279119913) (lf 9150503893848021368884) (lf 66524279119913) (lf 66524279119913)) (node (lf 136354006221012) (lf 882780300064096264) (lf 136354006221012) (lf 136354006221012)) (lf 3473723))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682161262724) (lf 12885491776) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734143692867) (lf 9150566950839874437184) (lf 46734143692867) (lf 46734143692867)) (node (lf 15503777959) (lf 7010510426915794632724) (lf 15503777959) (lf 15503777959))) (node (node (lf 647185) (lf 85771236016156) (lf 647185) (lf 647185)) (node (lf 1062946280693907620) (lf 85769423487004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13758980293) (lf 1117012562409242714) (lf 13758980293) (lf 13758980293)) (node (lf 7986667575) (lf 7969741122048971030554) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848892909928580) (lf 7114129419) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387139475112755220) (lf 7517061160) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307415701) (lf 7231799291609604079624) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293463) (lf 7969786166841337839658) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 12214255656) (lf 4228112411) (lf 4228112411)) (node (lf 1414162721943142426) (lf 7822284278442500816950) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853205) (lf 7231790286609372577804) (lf 14832853205) (lf 14832853205)) (lf 3293511))) (node (node (node (lf 319495) (lf 327691) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 15301640264) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377182341) (lf 1008923970718318664) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 891794096388620308) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 136347495235595) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1008900880973791272) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 1103500665089097736) (lf 7449731147) (lf 7449731147)) (node (lf 1121531563521802424) (lf 7305703374689027883040) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 963857191810515078) (lf 1035945568885194763) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93694038668630720082395158) (lf 1008900880974020652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 6125057697579801018376) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162407) (lf 7305793459875714990136) (lf 3162407) (lf 3162407))) (node (node (lf 87046201075363972919820304) (lf 105564659515436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691405495) (lf 9150539923744552026166) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 7305604284502109274124) (lf 1843297) (lf 1843297)) (lf 3391829)))) (node (node (node (node (lf 286731) (lf 3342687) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 125356405981236) (lf 6644097059) (lf 6644097059)) (node (lf 4362477601) (lf 1026922976333332538) (lf 4362477601) (lf 4362477601)) (node (lf 195719848542276) (lf 7305793435686459179020) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 352267) (lf 14362402902) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 136353669906516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035945575395639430) (lf 954875278705459276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 974947) (lf 6494019608349008805910) (lf 974947) (lf 974947))) (node (node (lf 1450129) (lf 98963563118603) (lf 1450129) (lf 1450129)) (node (lf 106114751783085) (lf 954868679756480552) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 134703462727750) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 7010555471708161441828) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 1117019159478976523) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076626847213796245654) (lf 9150404814656219037748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 7305703361494888349704) (lf 66526963769429) (lf 66526963769429)) (lf 3391797))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 12214730806) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 918839884616663104) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 7231844334202947633172) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552868493) (lf 1106032) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 15033253984) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416439491) (lf 1117009263874408532) (lf 120410416439491) (lf 120410416439491)) (node (lf 1728691) (lf 7010483408616565243930) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 105562176553024) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 1026932871938015272) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 6493920521460625080328) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 7231952430489609371686) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 112160655638556) (lf 121506572181645) (lf 121506572181645)) (node (lf 136902151184567) (lf 9150548929844295155764) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 909801897828368392) (lf 52232909840411) (lf 52232909840411)) (lf 3244351))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (node (lf 56628540153895) (lf 119859653066816) (lf 56628540153895) (lf 56628540153895)) (node (lf 55530505183301) (lf 1026926275673751616) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 747678908312502292) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 98965375057960) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 837755300114546716) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 9150621011627589025888) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130743) (lf 7231952423892539605018) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087519248516) (lf 136348502523976) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973625493) (lf 8043591158634331406380) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 5903651732698609958920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244315) (lf 7969885246033140170794) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 13690830888) (lf 6375858207) (lf 6375858207)) (node (lf 104466155454634) (lf 954863182198407222) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101305037) (lf 666609716973174796) (lf 15101305037) (lf 15101305037)) (lf 3490121))) (node (node (node (lf 1368199) (lf 12080701492) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 16643981384) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276495052932) (lf 1117010363385823304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630361895557480490) (lf 6051225692985136201750) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187857) (lf 918828887084204043) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 1116987273641295912) (lf 12819226795) (lf 12819226795)) (node (lf 1695947) (lf 1103472078591655956) (lf 1695947) (lf 1695947)) (node (lf 16577847487) (lf 7305766425083811184672) (lf 16577847487) (lf 16577847487))) (node (node (lf 1269787) (lf 119853881704459) (lf 1269787) (lf 1269787)) (node (lf 105015777091763) (lf 9150503889449974857772) (lf 105015777091763) (lf 105015777091763)) (node (lf 118211661586583) (lf 7010501413119470108680) (lf 118211661586583) (lf 118211661586583)) (node (lf 3309863) (lf 7453376419664914595896) (lf 3309863) (lf 3309863))) (node (node (lf 123705863954589) (lf 119858310889516) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691372703) (lf 981884781841825846) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709890961569) (lf 6125039685380314759180) (lf 123709890961569) (lf 123709890961569)) (lf 3539285)))) (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 136351522422836) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 918836586081779770) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848296484) (lf 7969669061156398088212) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1400971) (lf 14630469643) (lf 1400971) (lf 1400971)) (node (lf 783720904639398026) (lf 126458199326806) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 40136939708425) (lf 1008918474234003532) (lf 40136939708425) (lf 40136939708425)) (node (lf 811059) (lf 7231952421693516349462) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1116991671687872523) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 105560632983592) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586579) (lf 6051162634893771505672) (lf 6107586579) (lf 6107586579)) (node (lf 3211529) (lf 7231952429390097743908) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 9329049706) (lf 18143888236557) (lf 18143888236557)) (node (lf 35737953558581) (lf 8043645206227906461748) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900407449987498056) (lf 7231952413996934955016) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3522869))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 112162668904506) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 954868681233039424) (lf 13624729795) (lf 13624729795)) (node (lf 16040911075) (lf 6125057704176870785044) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552966797) (lf 16644104312) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 15301738596) (lf 95119232770189) (lf 95119232770189)) (node (lf 981896882577490058) (lf 9150566962934502342742) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007253) (lf 720660609083113498) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626131) (lf 981890280943468608) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 981902372551442472) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 7305577260705321746440) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326223) (lf 828753597209968678) (lf 3326223) (lf 3326223))) (node (node (lf 990878240020267148) (lf 123155772080156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 136351858475188) (lf 1008905280094470196) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558295504352788506) (lf 5682263784414951669772) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 12885770304) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926090784102505085681668) (lf 1116998268758130752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 7969786154746709934100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 112155286634507) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 85769423749148) (lf 7449485359) (lf 7449485359)) (node (lf 14832738445) (lf 1117018059967430756) (lf 14832738445) (lf 14832738445)) (node (lf 16577781975) (lf 7305649331493499338784) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256632915856606773254) (lf 112157300195339) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098977826827436180) (lf 9150404810258172526636) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232775721031) (lf 7231817306008113594376) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440925) (lf 7231979457584931782704) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 15033172008) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 100063074910262) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832738461) (lf 6272568601973985820684) (lf 14832738461) (lf 14832738461)) (lf 3260747))) (node (node (node (lf 40134926016521) (lf 12214255627) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061861) (lf 125358016593996) (lf 31339370061861) (lf 31339370061861)) (node (lf 47834058006599) (lf 1117012562409111624) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307430383788) (lf 7010483406417541988374) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2214731785) (lf 1026915279751708683) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 1026919677798285352) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 1103490770423824406) (lf 16040714443) (lf 16040714443)) (node (lf 1949886) (lf 7453376406470775062560) (lf 1949886) (lf 1949886))) (node (node (lf 85232590957989897410068490) (lf 1117012562409111563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015777091735) (lf 8265105209906579554348) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108004270019068054) (lf 6494001586253917896712) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195179) (lf 7969903268128231079992) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454621) (lf 11543593004) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911309471) (lf 1035927977370370102) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 7969714092754625363980) (lf 1859683) (lf 1859683)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 112162400469046) (lf 12013887651) (lf 12013887651)) (node (lf 869299194036617376) (lf 918839882200711232) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 125909316706469) (lf 6789095454835348815892) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42333143932933) (lf 15033524320) (lf 42333143932933) (lf 42333143932933)) (node (lf 1417261) (lf 123159932829786) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 963886876006727764) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 7969876227838769135638) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 100064618741814) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 117653516124200) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 7231754255613330292744) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 7969903257133114802212) (lf 3326217) (lf 3326217))) (node (node (lf 1279038238836817932) (lf 136347495825419) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524816023607) (lf 9150449850652492824628) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930389) (lf 7231979435594699227144) (lf 136904298930389) (lf 136904298930389)) (lf 3522871))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 125356808634426) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 963875880890449984) (lf 15235375299) (lf 15235375299)) (node (lf 16040911047) (lf 7969732111551181389844) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980976582794) (lf 918820095219302428) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 136354877866086) (lf 130304007577765) (lf 130304007577765)) (node (lf 182524098199620) (lf 1008926170815397978) (lf 182524098199620) (lf 182524098199620)) (node (lf 8121147479) (lf 7969732114849716273178) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 1116998269764829248) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869924) (lf 123152819290152) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510330785941) (lf 6051207670890045292552) (lf 121510330785941) (lf 121510330785941)) (node (lf 3162391) (lf 882796792738512934) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 10469900316) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 1116991671688364084) (lf 34638576050203) (lf 34638576050203)) (node (lf 120960977551514) (lf 6272559594774731063308) (lf 120960977551514) (lf 120960977551514)) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 10470088732) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 14227767368) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377182403) (lf 963886874261880904) (lf 125908377182403) (lf 125908377182403)) (node (lf 1884388) (lf 7305793440084505690132) (lf 1884388) (lf 1884388))) (node (node (lf 1695883) (lf 125351036780555) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 837764092583575592) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 1103473177297993736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693419988264353848) (lf 7305658338692754096160) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 84023517546408279781031942) (lf 116555346771979) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772698647) (lf 864785693569187884) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 6789122469836043321352) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 8781532981377116962864) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777233) (lf 917544) (lf 53328528777233) (lf 53328528777233)) (node (lf 96111964126363120197550110) (lf 918834387058524214) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756520478) (lf 6125012663782550487052) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3440973))) (node (node (node (lf 9740205152082650513412) (lf 12886007872) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10920724719606218145828) (lf 136353133035596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217785703672605851654) (lf 1117015860944044104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833839) (lf 6125057705276382412822) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715085) (lf 94567329038380) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622121) (lf 100062672109608) (lf 35737416622121) (lf 35737416622121)) (node (lf 15034073292) (lf 1103483074916057126) (lf 15034073292) (lf 15034073292)) (node (lf 925793) (lf 6789149506826970382372) (lf 925793) (lf 925793))) (node (node (lf 102814874558611) (lf 123152819290123) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841239) (lf 9150566939844758159404) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (node (lf 3440941) (lf 882809986878046270) (lf 3440941) (lf 3440941))) (node (node (lf 1008911880453079196) (lf 102266661453876) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819292335) (lf 864793387868880954) (lf 12819292335) (lf 12819292335)) (node (lf 7181492323) (lf 6789149493632830849036) (lf 7181492323) (lf 7181492323)) (lf 3440987))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 117659824472116) (lf 2885984291) (lf 2885984291)) (node (lf 35738356228129) (lf 963872580610621498) (lf 35738356228129) (lf 35738356228129)) (node (lf 15504007331) (lf 7969759128750899150860) (lf 15504007331) (lf 15504007331))) (node (node (lf 9664798852) (lf 14228185172) (lf 9664798852) (lf 9664798852)) (node (lf 58827831894059) (lf 126458065109076) (lf 58827831894059) (lf 58827831894059)) (node (lf 127008023109831) (lf 7517061192) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407076245678) (lf 6494001593950499291158) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187977) (lf 1026919680415924276) (lf 1187977) (lf 1187977)) (node (lf 91880723694654925561987088) (lf 102262098051112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15034056848) (lf 1103500669115629636) (lf 15034056848) (lf 15034056848)) (node (lf 3195139) (lf 7305676355290286866468) (lf 3195139) (lf 3195139))) (node (node (lf 6862900449933387776138) (lf 126450951569419) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7010591510958326464662) (lf 1116987273641852972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 765686709752250376) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260721) (lf 8781623064364780814404) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 125356540198966) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033746499) (lf 105560230395968) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 6051252713483388846100) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136196747268) (lf 15436177510) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351106279510458404) (lf 136354072559706) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385788735498) (lf 9150593983432754987092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 6051252716781923729434) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 102263910105146) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 7516782632) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 5903624711100845686792) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 7305703377987562766374) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 100066027552796) (lf 121506572230797) (lf 121506572230797)) (node (lf 66524816023593) (lf 954862084565925940) (lf 66524816023593) (lf 66524816023593)) (node (lf 136354476007638) (lf 7969885227341442498568) (lf 136354476007638) (lf 136354476007638)) (lf 3506491))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 112163071557696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530236715075) (lf 8412724209487914467392) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143526599) (lf 7231871355800711905300) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 1116978477548142603) (lf 253963) (lf 253963)) (node (lf 1062946280693907596) (lf 774704904928591900) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832738507) (lf 1117012562409291866) (lf 14832738507) (lf 14832738507)) (node (lf 2040055) (lf 747682206847385626) (lf 2040055) (lf 2040055))) (node (node (lf 954862087519248530) (lf 9329000520) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973740197) (lf 136347495776296) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 7305586267904576503816) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326231) (lf 7231952432688632627242) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 12482723880) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 8043645207327418089526) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853197) (lf 7305577262904345001996) (lf 14832853197) (lf 14832853197)) (lf 3342663))) (node (node (node (lf 581639) (lf 1138728) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 15435874376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276964839618) (lf 1035945568885194824) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1630363545429098570) (lf 909808494898135060) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695903) (lf 136348770959400) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 1026915279751708712) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 134699301978120) (lf 6375989319) (lf 6375989319)) (node (lf 2007277) (lf 7231952427191074488352) (lf 2007277) (lf 2007277))) (node (node (lf 963870385950048390) (lf 117656804786262) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407855654) (lf 94565516771372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 6272631650169745866760) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211559) (lf 7453367412465659838520) (lf 3211559) (lf 3211559))) (node (node (lf 10625756967207516225552) (lf 11543314476) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691405487) (lf 8265105215404137693238) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018337) (lf 7453178237092054122508) (lf 53332690018337) (lf 53332690018337)) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 126455917625396) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 102261695512634) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848542244) (lf 7969885229540465754124) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 614411) (lf 14362001419) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 119861129461846) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1035945575865442438) (lf 9150548943038434689100) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 974931) (lf 7231916392896497319958) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 98965375549492) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 981890277923356712) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 5460866824533992112136) (lf 5704933395) (lf 5704933395)) (node (lf 3318163) (lf 7231916400593078714404) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 1117019160754192486) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651826838) (lf 837768494254080052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 7969786148149640167432) (lf 66526426865737) (lf 66526426865737)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3506539) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 136351656640566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 9150503900445091135552) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 7305631310497920057364) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 95118293049477) (lf 917515) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 15033303136) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 8265123247394833252438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108019663920054450) (lf 7231844337501482516506) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10182836931262867980292) (lf 918839882200645643) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 112157702848552) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 6789068426640514777096) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244303) (lf 7305739406784581795878) (lf 3244303) (lf 3244303))) (node (node (lf 720662262378037388) (lf 116558702215196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 136902151184565) (lf 8412697181293080428596) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224275530) (lf 972852292611670024) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277119))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199971) (lf 123158187999296) (lf 30239724199971) (lf 30239724199971)) (node (lf 55531042054213) (lf 1035933474928508992) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 7453250299084138692628) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 100059182333963) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 8043645193033766928412) (lf 3288719403) (lf 3288719403)) (node (lf 14832738501) (lf 123152819372128) (lf 14832738501) (lf 14832738501)) (node (lf 2023655) (lf 7969876230037792391194) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 136348770959432) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319140) (lf 8043600165833586163756) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 6125012661583527231496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277083) (lf 7231952435987167510576) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 14227767336) (lf 10805829787) (lf 10805829787)) (node (lf 104466155454618) (lf 963870381587365942) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101304989) (lf 8781316788803793485836) (lf 15101304989) (lf 15101304989)) (lf 3162443))) (node (node (node (lf 1630343) (lf 12080021515) (lf 1630343) (lf 1630343)) (node (lf 31339370061863) (lf 116561923440716) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172895966150788) (lf 1035947767908483144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 6125012669280108625942) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140957193) (lf 954857688062918700) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 819754091852234792) (lf 16040452267) (lf 16040452267)) (node (lf 1695943) (lf 1103483073708097556) (lf 1695943) (lf 1695943)) (node (lf 2015470) (lf 7305793446681575456800) (lf 2015470) (lf 2015470))) (node (node (lf 50031738724379) (lf 119855828041818) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957927) (lf 954857686519414828) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 7231862342004387381256) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326247) (lf 7969885253729721565240) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454623) (lf 123156845821996) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575607) (lf 9150566945342316298294) (lf 12953575607) (lf 12953575607)) (node (lf 15101304993) (lf 6789122472035066576908) (lf 15101304993) (lf 15101304993)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 102266795671606) (lf 11476983971) (lf 11476983971)) (node (lf 106115624272048) (lf 954865383100809274) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676963) (lf 675621314274443284) (lf 15906676963) (lf 15906676963))) (node (node (lf 1663115) (lf 14630871130) (lf 1663115) (lf 1663115)) (node (lf 837765199746654346) (lf 14362165334) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933166964745) (lf 9150593979034708475980) (lf 48933166964745) (lf 48933166964745)) (node (lf 679987) (lf 7305739397988488773654) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1116991672963498036) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 1116998268757737512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 6272523563778688778248) (lf 14430150867) (lf 14430150867)) (node (lf 3227913) (lf 7305793448880598712356) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 136347495776267) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339772813353) (lf 8265006135112823734324) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509781) (lf 7305739390291907379208) (lf 123709622509781) (lf 123709622509781)) (lf 3359031))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 116560715481146) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161600707) (lf 954868681635692608) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 6493992585651732906004) (lf 15504007367) (lf 15504007367))) (node (node (lf 6346382602072256233604) (lf 16643981323) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 136354743648356) (lf 130303739125925) (lf 130303739125925)) (node (lf 981897982089117834) (lf 1008923971389489238) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007221) (lf 6272631660065350516762) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670547) (lf 105562176831552) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 117655261069352) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 7969660047360073564168) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195157) (lf 8781478932684030279718) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489035404) (lf 125354795368476) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 136352328261814) (lf 9150593965840568942644) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 5903624713299868942348) (lf 120410684874907) (lf 120410684874907)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 12885819456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 112157300195400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711999717) (lf 7231952420594004721684) (lf 16711999717) (lf 16711999717))) (node (node (lf 1695889) (lf 112159514787880) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1008892085954936860) (lf 3154468903) (lf 3154468903)) (node (lf 15906480269) (lf 136347495825514) (lf 15906480269) (lf 15906480269)) (node (lf 16577781943) (lf 7969732118148251156512) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777031044682629126) (lf 112157702848523) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098979476296204436) (lf 864785691287486508) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232775720983) (lf 6051252706886319079432) (lf 52232775720983) (lf 52232775720983)) (node (lf 3473693) (lf 7305793455477668479024) (lf 3473693) (lf 3473693))) (node (node (lf 12819095707) (lf 15301640232) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 1116992771199664182) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 6493929530858903093260) (lf 53332690034775) (lf 53332690034775)) (lf 3293515))) (node (node (node (lf 9740061023700435124228) (lf 12214951990) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 126457528238156) (lf 26940786647049) (lf 26940786647049)) (node (lf 56630151028807) (lf 1026943867054456904) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 7305631311597431685142) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 94565113888779) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 98963563118632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 1103490770692259866) (lf 16040714439) (lf 16040714439)) (node (lf 991345) (lf 7969885240535582031904) (lf 991345) (lf 991345))) (node (node (lf 87421711769747) (lf 1117012563684425818) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107859607) (lf 963864885774172204) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 6789149491433807593480) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244331) (lf 972878680890736696) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454609) (lf 11543642156) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325111) (lf 100063075188790) (lf 12819325111) (lf 12819325111)) (node (lf 6913040483) (lf 6493992581253686394892) (lf 6913040483) (lf 6913040483)) (lf 3342681)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 116560447045686) (lf 15235113123) (lf 15235113123)) (node (lf 106115221553312) (lf 954868679756546112) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906676933) (lf 7231817312605183361044) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 15301927012) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 125358956118106) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979623499) (lf 9150548947436481200212) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 882787996645490710) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 100064887177270) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 119852807815208) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 7305541231908302716936) (lf 14698602707) (lf 14698602707)) (node (lf 3178765) (lf 8781623046772594769956) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305586188) (lf 136348770959472) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 66524279136297) (lf 963869282075738164) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117015867454570708) (lf 7305766411889671651336) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 126456320278586) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8338874188302428700867) (lf 9150548936441364922432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911015) (lf 738671709057744916) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980775231620) (lf 963856091493089308) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 917610) (lf 130304007577741) (lf 130304007577741)) (node (lf 182524098199564) (lf 9150593986731289870426) (lf 182524098199564) (lf 182524098199564)) (node (lf 8121147447) (lf 6272640667264605274138) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136348821) (lf 116557561364552) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112869908) (lf 1117015860944044072) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 117112149942421) (lf 6124994647185017716744) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211543) (lf 7969885243834116915238) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 136349911810076) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629418) (lf 8264979114614571089974) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 990912328639266970) (lf 6493920523659648335884) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211591))) (node (node (node (lf 1105927) (lf 10469212171) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 14362001480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377247941) (lf 1008922871206674504) (lf 125908377247941) (lf 125908377247941)) (node (lf 16644882660) (lf 7969876226739257507860) (lf 16644882660) (lf 16644882660))) (node (node (lf 1302663) (lf 125353654517800) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 864785690750451752) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 1103483072902791176) (lf 1695823) (lf 1695823)) (node (lf 16712130777) (lf 7969741125347505913888) (lf 16712130777) (lf 16712130777))) (node (node (lf 100615985488019) (lf 116557293158484) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307680295) (lf 864785693971841068) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151174) (lf 7305631303900850290696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244321) (lf 7969885249331675054128) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 16643981352) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732417495893935570974) (lf 9150503894947532996662) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 12913153249393756454942) (lf 6272586616372495335436) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457357))) (node (node (node (lf 9740205152083120300038) (lf 12885426187) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 10920724719606218129416) (lf 117661971955796) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 98531217821732469624815622) (lf 125351842578504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503521126143398363182) (lf 6272631657866327261206) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456909) (lf 1116987273641295883) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 100063074762792) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159128408208) (lf 1103490771497566246) (lf 123159128408208) (lf 123159128408208)) (node (lf 925761) (lf 7010510435711887654948) (lf 925761) (lf 925761))) (node (node (lf 120407060603027) (lf 123154631360608) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 1008900882047959084) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 747672311242735624) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457325) (lf 7969885257028256448574) (lf 3457325) (lf 3457325))) (node (node (lf 1008911880453079184) (lf 105565196386356) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12819292319) (lf 8043645209526441345082) (lf 12819292319) (lf 12819292319)) (node (lf 15504023779) (lf 7305658327697637818380) (lf 15504023779) (lf 15504023779)) (lf 3473755))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 981886979388538938) (lf 35738356162593) (lf 35738356162593)) (node (lf 1035953273856082082) (lf 7969786150348663422988) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 106507) (lf 14227767307) (lf 106507) (lf 106507)) (node (lf 58827831861283) (lf 14227947604) (lf 58827831861283) (lf 58827831861283)) (node (lf 963883583311200390) (lf 136347495776328) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210993) (lf 6789149499130388987926) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879587985) (lf 98965375500340) (lf 11879587985) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 1116994970222805032) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 134703328510020) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 7969759141945038684196) (lf 3227907) (lf 3227907))) (node (node (lf 8043492070650799079562) (lf 126451354222603) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925158) (lf 8412535051706494795828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 6789194527430081380360) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309873) (lf 972886377472131142) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 126456051843126) (lf 55528357437477) (lf 55528357437477)) (node (lf 5570617411) (lf 105560633049152) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 6125039689778361270292) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 1106026) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 125359358771296) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 113813212455107) (lf 116555749605460) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 6125039693076896153626) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 918836583665713163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 136347495497768) (lf 12550840499) (lf 12550840499)) (node (lf 8043744303020015894674) (lf 6051198663690790535176) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326221) (lf 7969786164642314584102) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 105563585773596) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288719541) (lf 8265105214304626065460) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354476007636) (lf 891787499318853640) (lf 136354476007636) (lf 136354476007636)) (lf 3522875))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049348) (lf 116561118134336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 55531042021443) (lf 1008911877164236864) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 7305658332095684329492) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 1116978478823964700) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 774704905331245084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480331) (lf 1026943867859796064) (lf 15906480331) (lf 15906480331)) (node (lf 16712130791) (lf 6789167515727921758234) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087049461892) (lf 9060614216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 136347495825448) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 7969669054559328321544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162395) (lf 7305739408983605051434) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 12885426216) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 864791191529979958) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853149) (lf 7453151215494289850380) (lf 14832853149) (lf 14832853149)) (lf 3408201))) (node (node (node (lf 1122439) (lf 11543830572) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 868424) (lf 26940786663461) (lf 26940786663461)) (node (lf 954875284410613892) (lf 117654858416200) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545429098538) (lf 972858889681436692) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695919) (lf 864785695515344940) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 94565113888808) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 1103463281961631756) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 7305739403486046912544) (lf 1941725) (lf 1941725))) (node (node (lf 963870386419851398) (lf 1117010363385823243) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 93696104730989123407855638) (lf 1116987273641525292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 6493992579054663139336) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227943) (lf 7969876246530466807864) (lf 3227943) (lf 3227943))) (node (node (lf 10625756967207516209168) (lf 116559775957036) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691405471) (lf 8486466144289054965814) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338081) (lf 7969687071156861091852) (lf 6510338081) (lf 6510338081)) (lf 3473749)))) (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 12080463924) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389089) (lf 102262098165818) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603336999258325028) (lf 5682272796012252938260) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 14362435670) (lf 1155211) (lf 1155211)) (node (lf 102816082649251) (lf 123159664394326) (lf 102816082649251) (lf 102816082649251)) (node (lf 8486466157489704943750) (lf 981896876469731404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 974899) (lf 7305703369191469744150) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 1116991671687872519) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 1026926274868150312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 5682227753418909384712) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 9060614250) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 864790089333997620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 792708307516522504) (lf 66526963769417) (lf 66526963769417)) (lf 3473717))) (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 105565599039546) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 7896161332227578953792) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 7969714097152671875092) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112710479093893) (lf 1138800) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 136354475212896) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 981902373625217110) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040053) (lf 7305631313796454940698) (lf 2040053) (lf 2040053))) (node (node (lf 10182981046450943836164) (lf 954868683179196480) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 1026937269984591912) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 7010429355525432049672) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260687) (lf 7453313359374526644262) (lf 3260687) (lf 3260687))) (node (node (lf 990879889489084564) (lf 117658213859356) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105565532897460) (lf 981883682330198068) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558297154224275482) (lf 8781623031379431981064) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309887))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 125357211287616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 105560633327680) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 7969759133148945661972) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 9060286504) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 864776897878818844) (lf 3288719399) (lf 3288719399)) (node (lf 15906480325) (lf 1117015860944126048) (lf 15906480325) (lf 15906480325)) (node (lf 2023639) (lf 6125057710773940551712) (lf 2023639) (lf 2023639))) (node (node (lf 47832446984211) (lf 981896878281670732) (lf 47832446984211) (lf 47832446984211)) (node (lf 1098979476296319124) (lf 8412535047308448284716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834291348) (lf 6789095448238279049224) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326235) (lf 7305739412282139934768) (lf 3326235) (lf 3326235))) (node (node (lf 10805829783) (lf 14362001448) (lf 10805829783) (lf 10805829783)) (node (lf 104466155389082) (lf 981884780365283382) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832804045) (lf 5682272791614206427148) (lf 14832804045) (lf 14832804045)) (lf 3195211))) (node (node (node (lf 1122313) (lf 12080734260) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 117661435084876) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276964839556) (lf 119853881704520) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676909) (lf 6272586621870053474326) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 963864887317676076) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 837768490630152232) (lf 12819226791) (lf 12819226791)) (node (lf 1958095) (lf 1103489670777962516) (lf 1958095) (lf 1958095)) (node (lf 16510730430) (lf 7969876233336327274528) (lf 16510730430) (lf 16510730430))) (node (node (lf 50031738740763) (lf 119854284357643) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957911) (lf 9150539918246993887276) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270019068102) (lf 7305649318299359805448) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3457321) (lf 891813887597920312) (lf 3457321) (lf 3457321))) (node (node (lf 106113677893777) (lf 125355869110316) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575599) (lf 1008906379606097974) (lf 12953575599) (lf 12953575599)) (node (lf 15101272225) (lf 7231844329804901122060) (lf 15101272225) (lf 15101272225)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 105565330604086) (lf 12013854883) (lf 12013854883)) (node (lf 106115624272032) (lf 963872582355566650) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789637) (lf 6051225691885624573972) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 14362214486) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933166948361) (lf 1117004865827848268) (lf 48933166948361) (lf 48933166948361)) (node (lf 1666396739890462770) (lf 7969822184643240591382) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403094675) (lf 864791193073483830) (lf 10403094675) (lf 10403094675)) (node (lf 105564995960976) (lf 112155286896680) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698586323) (lf 6493884492663606050824) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 7969885242734605287460) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 136348770959466) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279136309) (lf 864790091615698996) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043093) (lf 7969822176946659196936) (lf 136903762043093) (lf 136903762043093)) (lf 3408183))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 117660227125306) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235342531) (lf 9150539929242110165056) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 7010501419716539875348) (lf 15504007335) (lf 15504007335))) (node (node (lf 7526974222789667537028) (lf 16644137080) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 15435907174) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 9150593984532266614870) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 6493992588950267789338) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 105562176880704) (lf 117110136283283) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 119854284357672) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530437) (lf 666607517949919240) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227925) (lf 7305793449980110340134) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 126454307012636) (lf 1302559) (lf 1302559)) (node (lf 136352328261812) (lf 98963563561012) (lf 136352328261812) (lf 136352328261812)) (node (lf 120960977617098) (lf 6051198665889813790732) (lf 120960977617098) (lf 120960977617098)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 1105931) (lf 13221666949) (lf 13221666949)) (node (lf 127005338427555) (lf 136352327729216) (lf 127005338427555) (lf 127005338427555)) (node (lf 117111747289283) (lf 112157702848584) (lf 117111747289283) (lf 117111747289283)) (node (lf 16644882660) (lf 7305739396888977145876) (lf 16644882660) (lf 16644882660))) (node (node (lf 1302667) (lf 117656804573224) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 810742494416699432) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 1103463281693196296) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577650871) (lf 6494001599448057430048) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044238822162438) (lf 1117004867103031372) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 7822284272944942678060) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 6125039683181291503624) (lf 48934106488855) (lf 48934106488855)) (node (lf 3490077) (lf 7969876242132420296752) (lf 3490077) (lf 3490077))) (node (node (lf 12819095703) (lf 15435874344) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148527) (lf 7822338321638029361206) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001999) (lf 7969669056758351577100) (lf 53332690001999) (lf 53332690001999)) (lf 3342667))) (node (node (node (lf 9740205138888510980100) (lf 12482723851) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31338833158153) (lf 13691076684) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687899719) (lf 123152416637000) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929895) (lf 7969714098252183502870) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288604689) (lf 94567060602924) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1116991671687872552) (lf 1450033) (lf 1450033)) (node (lf 15101190349) (lf 1103490771094913056) (lf 15101190349) (lf 15101190349)) (node (lf 991329) (lf 6272640672762163413028) (lf 991329) (lf 991329))) (node (node (lf 102815008792731) (lf 1035951066443415563) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802102669479) (lf 9150548925446248644652) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004270018969750) (lf 7231871349203642138632) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3309867) (lf 7305793463174249873470) (lf 3309867) (lf 3309867))) (node (node (lf 864779649745649808) (lf 136350985551916) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12819325103) (lf 1116992771199942710) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 7231862344203410636812) (lf 7181475939) (lf 7181475939)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 117659958689846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 963875879145504832) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 7305604288900155785236) (lf 15906676901) (lf 15906676901))) (node (node (lf 80999653353768227677749252) (lf 15301640203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 126458467762266) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 981901274516242516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 7453376400973216923670) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 1116992772206690358) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 123151745351720) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 7969624018563054534664) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 6789167522324991524902) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 10469310492) (lf 88521223397525) (lf 88521223397525)) (node (lf 35737953542185) (lf 1008905279020531764) (lf 35737953542185) (lf 35737953542185)) (node (lf 123159866687700) (lf 7969849198544423469064) (lf 123159866687700) (lf 123159866687700)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3506547) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631049378) (lf 12483166266) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 981890278997311552) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 6494001592850987663380) (lf 16577781959) (lf 16577781959))) (node (node (lf 253969) (lf 981870490002604060) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 16643981418) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495237412451287052) (lf 9150621008329054142554) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986798679) (lf 6789149501329412243482) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283269) (lf 117656804573256) (lf 117110136283269) (lf 117110136283269)) (node (lf 11363446580124630417428) (lf 125351439925288) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510599237829) (lf 6493929528659879837704) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227927) (lf 891803991993270310) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 11543085096) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629402) (lf 837769593765707830) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410617757850) (lf 6789068428839538032652) (lf 120410617757850) (lf 120410617757850)) (lf 3227975))) (node (node (node (lf 73735) (lf 10470121500) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 14630469704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 116555749425224) (lf 117111747289221) (lf 117111747289221)) (node (lf 2031846) (lf 882786897133862932) (lf 2031846) (lf 2031846))) (node (node (lf 1433735) (lf 9060614184) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 94562832187432) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 1103489669972656136) (lf 5302214727) (lf 5302214727)) (node (lf 16712130745) (lf 7305676353091263610912) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782145171) (lf 116555749425163) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 9150449846254446313516) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 7969714090555602108424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277089) (lf 972874282844225584) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808796176) (lf 98967589650476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732417495893935505438) (lf 8412670160794827784246) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913153249393488019486) (lf 6789095450437302304780) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3490125))) (node (node (node (lf 79174032212100) (lf 1105992) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 1117018059967332424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503516619794991923246) (lf 6493992586751244533782) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187981) (lf 1116987274916986924) (lf 1187981) (lf 1187981)) (node (lf 62125695672361) (lf 1116992771199516712) (lf 62125695672361) (lf 62125695672361)) (node (lf 13826097296) (lf 1103490772168654896) (lf 13826097296) (lf 13826097296)) (node (lf 794689) (lf 7305658340891777351716) (lf 794689) (lf 794689))) (node (node (lf 120409073885339) (lf 125351439925259) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 9150593961442522431532) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 6494019600652427411464) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522861) (lf 7969885260326791331908) (lf 3522861) (lf 3522861))) (node (node (lf 1008911880453062800) (lf 12080185396) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7084410014100092207262) (lf 864793390553235514) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789635) (lf 7969741114352389636108) (lf 15369789635) (lf 15369789635)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p32073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43be08382e3062543b60e780e89f330834120472f81263e62065c72f0195410602380672081415608584ed01d11c3638680a2810b0134042473f85ce0c5a39cc8310e711cb602f80cb00be1cb4421873f20a943ae31e825ea1d31eec38850e78e921ef2866c06b2199439625b84fe907720ec40e4853884a214a871c10b01d1418683080caa0570b5481550e18216437286fc7bd0f9f21443e750dd81260b8407444b1812a12c2831c0cb20c6055225ac0950969436e03582e301d1436606a90d781ce0c4a86ac35f0ed5434e01b80a2a1a3035418b50cf81961cb438a8078a19b190c24650cb8bde140a399c7330195432614d8312a18f017c0aa50c581a2038c18948538cc61292394c7290195091e12382509077214c41d8696a187017c135803b00e9430638a8782a17f03cc13782cf0ed542f637f81e0a07b06dc06880e307c2100418b476b80be41c4404876b049e003c002903ca0e3017c38c874320e1418683082528f5b20c43d650bb81a2038c18b50b985360c3a824c01501964124382477790121dda826c093209942de20c83b68f6f210c3db50b5841e0b12859c115205d1f163d887c4a1634054847470d8e1a032a857c0510566083c11e472b8e56032a856d08503bd415e1069056a1571c54390428987760a22854c50f0baa16ba811c06b2045429e0458288a13b041c209909c8f3f214c3cf50a580be03cc0dd81df02a641943ae4fc780ce01247e350a381fa0ae418950a1820e0c5a84fc0d1062d42761718316a0fb023c07e82b920f9426e5078a87025626e284cc2e304b9425e13d876f8f1e20dc3b7502385c6408a3fcc8530ff142562cc85728e631cc406547e390a61f8a849c31f06793f6e18f83be8ee31dc47ed8304a12307cc20c508f863e0cea813c0fb204d1cd639a88510e25423627780e8a05f01a40eb902ea1030c7c840508b909e1dc2025c04b1f4d422603381050105421e065906120551d9e4218766a10b1d7438ac8430e294146031826f20a1420e03080cb20c6056a840c33b20160efa3cec8550f3941fe08485ef03f91c7e428871ea0671a5c819880ea0fb014405a50778116018c103907705161d943b9c8510ee541868308766a0bb07cc20e476380c641da386c729109e1c72381c7630ed61c0c38687110f86417283dc72d0195417682e80788f7f210c3df50798ed620243e15077840e094283ac4250ab6120282fc06120bd41ce5a1828316091c2603080f504f2032c394872d0e061c24388873f20e301d40018152a0df012c7da407f809201fa836c06102a541ae04a906989d603a2833d0630195417e82f80caa0cb210c39f50638e7e4186421872ca0bf1cbc7e981528f0f1c343c3505d800e11ea813c08f034e409a39dc84f0e75416e030803b01e6416603a9029819640a4388505785de01ac1b8825c8e9b20c43a6505584ba0d5c0a95039a0721d8a829c1c102a5414601c8074a09f213c3b1474990a21d22826c20f05311eee42787baa097032c3a4904990a21caa823c75903c141160ef80cb20521d620c4c0910311410e068830ea08303e403f503f822a05823a0c74110621da281ec15300ea40ee39d9039909e1c4281bc75b206b214439a503390aa20e2818c70d0ed5209e4298826a05f0dcc0b0502d85ca03f418942478ed6032c3868730847f08fc00e8246831b02440c6502b840e093a0c6c11d03191e0618280cb0f0240a64278728a04f013c05a502580d60bbc811c20d04b9408603582ef041a097a80fc01f006208f280ec04d1f4d406e4f4858713c91e6e048818c8e1f1c3c3cd500ba0161e7280cc6b30b2e1b8a80bc21704321ab27f8c5d31fe106660b68198a02b211c3c5c8530f15404635a9010a0271afc23b855ca0230c941a7500f8d961abc1d586e2a01b0844019479590aa1e52805c8550f114026285852e907b20f434b50078ea61f9642487e48fef1fdc42a8750a00b1b1437750038ffe20343d250018fc23ffe42a87f69ffb17340d84ffb8b5e1a5c3fd884910791fb642a87ec9ff30f341e7833305253fde3a9878d90921e327fac5d3015207c40d84ff3843a0bb41494ff183de02a40d8450585d20a4a27dc4fb01aa14127f7c57f1fdb14242964feb803600bc2334fe9879a0f447f3c093041e0bac1494fe587d20f322bbc4330aed3f8e04a84f1086612d27f0c11502813f7e31a86ac9fbb050401682429fb7213c3c047a9909e1ea27ecc0d501ca07e27ebc06d09121b4c2434fd58f823f4e41887409fa312247e7c6350c7e1ab27e6c3270699084e06d80e10065084610882130d593f2e03684f1090d3f2637085a69f8f04240404fc58236149a7e1c6a10d4e15ca7e0c6cf196d3efe0e781f89f7b04047da4803909e200a0ffc115028507ee0ff80d103f53eee33886e89f731abc36286e29f6f198432d86c70dc53ed603380809f67041c20983168aef025427884ac8ae315dc35185709f6317b43744faf8ae615c43698fac9f4b02542168fa49f5b13b47d5c06d085612227d4c4ed0a053e9e033810501013e9626184eb09593e8e27684869f4308ec11980329f3f19c47cec69d1f37174c3744f9985da0a527cbc49d0cd1204642988109f2b1a747c9c6711f23172c3744f8f893a16ca7c6c125030d3e2e28c851b00653e2610a82e904c916b62ea850f0b592bf61cd83a515f9) (ReplayFast.packedGroup 6 0x1e28ecc0610ab620fc7ea815aa3af1cec38e51d5832e027a8e9c2d1080e0f6a8e8c6b50d62090a8e7c2d1080e1cc43d783daa39b03c425c80430e19472e2e681b49ebb00f4249847b21d201da7aad1c91eba125c7aa51c9892612547ab51c7808e02da8e2c2e7238713bc34251c18a3a16da8dfc1d3023a06128dec67109b546ee36786eea373048c1938184a36f040c04251b583a605828d9c1c706be41b28d8c51d0b8216da8d7c117039a067c0c251ad830a062409285b6a3570c4c8d4c0e709fd469e0818082a34b042c189464b8c8a192c3565027820e409c0d3804f057a0ae405b91672347173c35986e8a3431744374519f8da21bb28cec437086a1ab28cdc5ef09f546661729197881a461a8cac42f08cd464e2768488a2470af489151918822461a8c7c06d01d1463617386eea073080c8619039049d462e192834ca3134444152518782160c5a8c2c02702c1460e03481d701d1460617280fd062d45fe0168140a2fb1b3c378517b80ee42ae85580a0a2f3006c7da517783ae0b94206837307fd45d6173830ea2e70b9c18950ed80d243b28b8c63b091145be08584fea2db039c27e516b820e13fa7e4c5ef1f9145a61f380e8a2cf050c0a58119069945962108478a2c715440b1511583ae01a488a516182c600bc243515f83c202848aec71f0eb5456e217846aa2b30d6c82951578e6e1c828aac7170e321d7c3c381e50df60c228a9d08503c1454630c86ac88631c5439b9065086201da8a7c03700e9453618f83bca2971bfc0ef51498b9e152285ed0bd03bd451e1a28242a28b05543a08254802b05547e98014a28713b427e438d81f60e328a0c6e10cc144fe31186e8a27b00c4234513b8422090289cc6e10b4544de35786e8a26b156c0ad50478e52411a899c52b025d449e89383fe8e731ce400a513187720ffa897c5cf0dd144b627a8faaa2571ad435783b0a2531c2c3c4512785e61bb2892cfb103f9448e26a80b8a24313d4074511f8c4211aa887c4d30dd1434e1dc840107fd431e07f84d1017142fe215846a8ee3022c14e82050ee110c6097857f02a90c1e18386fd060906a60d486e8885f10c421786aca0f3014415f84d9017141de03a903b20a541d61ff82f320c31b3c376505b857e1ba282ac0491f693f760a385d103613f4608484fc90ab1d9c815438d8a06443c27f4385870a1a941c64853a0f211ea428c71500e91cb6035872c8ee30b343b8470d810e1c32123c063048d213e0319060909301b47e8470380ca1c0a421c1bb20b50a26045828890830234429483f89c241d241ec0551fb9054e0dd8152810301b4040483780da4152419c1bb218d20c60dd90be9057021c869481f85aa41da03cc05f00f101d602f807480f7017c03d407780be01da03ec05f00f9093e031824e8147021c05140a5810e0292145c08b051505c6044817082e702240b9447d80ca11f223dc06508f5027e043809e89430234250447980ca11e2240c065090111fe032847e84ab018c12a425180c60942129c06304a5056e030815a82ab01840aa415780c2055a0acc06102b1127e046849e8947023425140a1810e0282146c08b0519129604684a480ff01a403f4813909220f2406c849103d1fbe42487ee8f9b2124409470790861c1a39bc8430e6d1ca642787288e03213c38047b3909e1f323d3c7b30f4d1e4e3d987928eff1ecc3bf47ff901a1ffa3f4c80d0fd11f7e40687de8f9720343e54757901a1d5a412c8371055208641b88208fbb20dc3ee47c9906e1f2240ac83710291c2e42a870a90372154412480b90aa206a3d8c7b110151fd63d887f48f731ec43dc4809901220ca403c831100d1fce41887f28ebf20c43af470590a21c123dac8510f691d8642887608d2f210434b4839907e1a5a385c8390d2d005638580148e0f1c1c00a47058e0a0052380c701002942b6079805f215944761dd81c305ae0f6a88dc05f037203d41378039032242b2815c0632055414e089806120a5446602a8140a19b13b4866509980d6426280cc6c920313fce0498ff28a0b024c2824fa380da3e8a88bc1051f5112b604a84ac817b023c05e40b9811e02e21a8c6b506a10d4e35a835284bb01ac12e44af812a12ba259c09509650996035826484c301ac130425f80d6097a131c06b04c50a6604982988523024c148429381260a4a14ac09305290a5e04982968a931acc2a4448980da12220b0c06902c1059e034816682d301a40b4408380ce020a05bc08f016d02d604780b48177023c05d416580d205920b1c06902c5189635886248a9f1acc2a7454b8d66152a2a3c6b30a8d1536359854c869f1ad41a743558d6a0d521a6c6b506991b8e35786e29f1b02447c641878122061a0c2c0910309062e048818a891701b4245448d80da1232243c06d090d3f3635a8fcc9f9710cc7e5404d809a3ef27c4c06b1f114456179908c8ee31dc414550ada15a01d2889c1cf207f01a481f51118f1e1df641b877ca0a303d4828510f89aa3ec2886c241221719b4374510980d2073c0b051078ce20b0a882c2d101ee101c18251038df60792880c62108d143fe010802f0911123e036848ea1fb41943d550fb8dc2169287cc10909fd1ebe40487aea1ef0d6c3b547d78f621f5a3a3c84f0e8d43d604380f10546010404f4153821e054a879c20d21e30bc4875c06b21d5)) (q (ReplayFast.packedGroup 6 0x255e4ab809d12fa0a0c4cb497d811e024c0488ddd02da34e44ba4971844e184a482c091011e373c94f929106b6241470748fba2e6107246ec4252091236606c88d580520972461c313083922fe2cc928a917322e437a891c917714543678572917323ec73688b9118622bc75a86f5012602444b8899302da0a0c763839d11c122e645788fb1cda0254049897d0b82172c949828311aa22fc45d849d11723d2246ac2830126024446c88dd1d8e0e7446a48d9812a023c049809d1c06380424e839d11b1373e6ef8dcf06b6376a949c6f5132520e641c8e298fd214b270dce291c36064c6df4d398b823ad2457cd39115e22da47dc6f511f522be37a88ae9e171834781c8150f1d3bf618e833c9cd7023c0488e6a9def17242ca9208929f38940c98db6920b065c73448dd917605b44a748cb9196089411588dc9197232c11389049d8b089c94b4eb5812a02442dd48c38dea230a736c08f012225f4735c5cd03e606c26b5c2271ad534e67358d389ad7024c6b54e6b875a3adc0f9889a9ad73ad473583bb1dfa35ac1378f0a9cd73c0c73e835f1ded226e44d86fb115d354614186689a730364014825d004e0eb419b918501b600ac94992ad10be4abc43a92a5004e00641d68141019a3ed41c880d710de21e4432889502da223c69c8d511d8a4ac42cd81f9253d34e643280cd00323ed401480911cda34e4125826b114a39ac32a82429d8b033400c8fb5072202446a892b11d86155476252b186be09ac8404d51811e02446a68d0f06be065c6a8840f1a954abe2cb86af0a2a1b244248574a55b217c94992a5004e00641d6814101b200a412e8391230a21d49568878a54b025404885c325494a4e1d692af252621d2957c85f10de04ac44452939112217c43c802700320eb40a080d9005209741c8918525264ab6190809110de225419e816d0f12383c70c879d06be0efa949c3ad012a02442dd85c111360c841c8886f067a1e443f4922f2526223a955c49d0cd54aa629792a7867a3f763c987ea9d6f023c013801901223f740d64eb5811e024c0488dd91d6a0a7c75b52a58a2e16f2951c50f1f1d461606b9184a54318cc356529f811e02447538e19032e376a94ec2830786199c94dc8250f454a661139230a52f17dc306529581b203341895293812a024428e85be92fb1bdc37a897ca523023c0488ea91bbe065c70d48b9873a22e2947c6b50dd14a3604a80910a3a16f2945c6c90dc537ce0ca8df2a5130ba410a825ea07740ec8364b2f85c64a12594c05301712c665978b2908962c6210dc21b043a1ab2943c08b059a1cc2942c20d04bd129626f84250902437c252470180c6080c380528389c610943148480a50318a423f527f8226418a93ec4af096a1714915527b811a1384394527981fa0abc05c527783aa49d61e48184a4e70744074527188260c42937c4f5091949b61708312a4d713b427f526985c20ab41078290a4cf0744172841107fd496e034925aa4cb14748fe51e98b9a165428a91e8a4c717dc308526180b2456a92fd24f01d202441e8518fa31e0ed292cc6fd19a9495e37e8cc4a31f07440fe86c90b324944371925724b21b2492881d103fa07dc2cc83d1012205ec884918ea4bb164c3fa871aa31f0fdc376857109de463a92cc1d103fa166436480930dda445492c925b80da15c292cc6c903a207f492785990ae20da627a86ec86c70d8c3478368a12b1b2484a5257864e0eba92ac5ab093d494e02a8146a4a307448935133808a44ca927c09305d603a239ac4970a561cd403b524d821e044c6d947358e6a04ba925c4d524414926091879aa0c701848315247853e081c853524580b200ca921c6030daa1ab2055c30d0ce202ac16252418c4a19b433780bca47f0b34102829d051548f60e9811d02d148962789224a0cf06ec8338158a47707541e482eb07fd48e636583a90dc548de15e831981fa02e2188c31901a60c4291ac3e3065a0f2a919c5d3016606d2918c5f50c1948be284857d0a5d48b62e48546a45714742dc414b822e06120a2c14b00360512914c5170a8d489e2cd92188a0303fc280522588661222911c60b08df1f34414446588ca007c237522181fe02e290fc793067548763548624a4371ff43ee84bea433170c28b8548a42f0c9c1e852158fc6204430586910a59484e28b854ca42308dc1a9520f864e0d4a906c45d0a99482e28a854aa41314542a45207864a0d42902c45d0c49480e8059092a40307cc20b51ff8b8e47f60bf85b8a3f3022404691e70a161fec3f2852ea3db04ec2a649878c0217fc01949858a2e16da4acc95923da261a4acc9590ffa209433a898523e70234045866892ef07c40f580e892d304f41a9496385e61a124acd1f312ee47e44ac896912c616dc35186f10dda0bcc8e151fb8256066a4c5c77f0551258e4c391ed09e61a14179898b0de125668f9897723f2022404691e70b662564283850f12c61b3c2ca856f1f5a151a8fcc089011a17042e4896923ce25628fbc7dd0ff947d618f83c2a3e71bec4c351f1811a022c8f551ef87d21bc28f6c6ed13171b1437a898aa3d717dc33551e9827a15228f3c50b0b651f0e03187c30f7e40c483d800b04a1479604684e30e51478e04780fb01d1478600d823c907720ec316515d83be457404f51df80a602da8eec34b00aa090a8edc47b21d2) (ReplayFast.packedGroup 6 0x19c0358d7d059e01b46d380df00ba008c239867109aa36ac1498d2109be3614021829f0e1915662a192ef0a864b5a105c021002e1ad4359814684134adc69182090926082c35985950b36172429c857b1166222c35d86db108a1fb42ae850f112216dc374847381c2033c26384fe8417124c07080cf00da17a468588850dd2113427f866d1139082695b92f31a46009400b8209041617bc778420b8a863852104c06d00d601a4010801701e608247c08f6f1e7e3a8c2a181bb028e050c1a5818f1c623c62104c0f30af601ac034805d0bd2341c2ca859b0a86222c42b88b31d3a3da479d847708e61aec2ac86db108a082410582db059e3dec8cc8f589a0f03840678e5f1a0e3da437086e91cc713fc33686609cbf009400b8e149c63454c8614e238d6219b47cd4e1588d6119c33692ee9a4701b473192b725f6124c24a8cef00d601a402e8e671c96385472f85ef0bd238c407992fd096e133c26191571cca388c26f84251a4616a42db849f0a6e1f4488f8715218638f297ec0e1019e13fa8abc113037603cc25b84c309a239946e584df0326455a97dc0671a6d082e0dd80cb0e621d7c81881bb04aa0d5c1da840103c9082610582090e154be636d870b10894bde2ab888aa5eb1f043df8fd320f600240aa52f38bc64ada978c5cf25df008400b814725db050c975c6b51f354ba6330865f0bfa1892973c0df019e19843378312a5cb0b6c86a51dd8c424772971c5cf24114b8606e927f819e07f2677c025002e1acc358846b19dd447e0128017223d455e043803701421c8438e871520ca1ca403a824920d93abe0cb91569bc7378c75781951be1378e0cb81911bc5483628a85cf2419352e212849e9a4b070493f4d2381ba00847cd81869a23343c6928d0d0326348a687cd0f1a2206546a54d0f832e064468752df8456184a8abc0a122ae04ba96ec013000a476a96dc5c5251d4b661ad8d42a5af009400b861d08d54b5633786e89cf7155c73d4f5d88423d7277fceff04ea3c92969d12906754b46133826b1b19225e44b887f0b06222a963c861258e21c2967c06d00d2019c6d68d490aae369a966c06900da4b2e2b8888aa593171c0bf81aea58f092c45152c5899a1ba2961c3e908314b062e386e8a57f228c43f847711154af6137826b1e114aee3378237243a0d3295cc06d00ce36541378f4ea56f038495ac0cf0a054ace035806907da0e12958cfb5003a09728e9c1bd23a54abe16782468e071c0c12852ad824604640d752a983a6159c0b152a58b8e06d294fc421092211e2949c20325230b741285223803e009401580311f16152a8c2c2130911425e27a8488a08b190c9424ffd81ca03540fe4ffb837a10148224f498da21bba626c2d301e241ea615d01704b92ffe2d5817282b70704089815a97e7103c1e5443b88761ab25f4c119003a0ca40a04b5d819e0334216805700652b3e16a82549273068c0a54937838e056a48ec46300aa189245dc1b12396045c3cd464589e610ec257437ba0c245f42ca8ef70be222ec889837b0a2a1acc2b785471f5a1914356468f904a1ff2345c6b90d761af4347868b0dee1bd437c8c2b105e1e9c7a48be922fa0f5448e8937131a0fa45f58bbf0b8248ac0b583be926f45f41ea8c41178e170491583f502d60efc5ff491da2fa418417983d5123a24dc6268939178e1a041fe83f501d2313c5ff83bd077e0a0c0b5816d16ba2b3c05385cd12ee06c248ed17d20c20bcc1ea898d07e20fa45f9891d12362efc34083bd077e03a45fa828302d605b40fa8b511592029c7fe4c2b98563d265f7898d188d30ae6158be997d2263461d4c2ba2fa418433a82f31e9230ac4c683f117e6247448d868101d22fd4332849d09f22f6a615cf4922fa41841798675126e313449c8bc70d020ff40748c4f0cca127427c8c2a9e93418433a917d1ff60fb462091b11e92313a7fdd0610cea2fac8d88bf51e93126c3324ec78f26213436d4ebd941626d40958a8290d7216c442812b10d53ad6035825f005203a2737c32102da3fea736c6cd0dd9383e28a8e018dae1ab26e7c0491f4d1fae22685350fce1fac40a87930c221a4c19f499d889a264e2fb860a8d1b1a3434792a8931b1b444c4c3ed0de125f628e85b7244a15e24bac44b0c15255e0d881af009e02e24a2c4bb121b1f7c40b49078bee488c33248e5865604dc1a948e18cee17ec33248a580a602f241dc86510ea229443c8321115e217c47288e10d5e0364014825d01b60334047802b004e024c360824b0cb619bc45c890d058e0cdc310906f0c3212243568507120e19dc2fd883a920f241c4a28395124735d479584931e59243636288e491c3247447089890496196c04780930cde22e416282c7121a0bdc1108395212e423a472c0d90052097442f88af01b60254049865911721a14472891d11c226244ce8993073a092c482cf1f1e5e198c79a48e581b200a412e86f5131a248c4728997122a092c33b83951e6923662fb88c78c1a487c40c48b9811e024c3378237058d217e43c8875113622e4735885f115e23647359185118e05b47dc80270032166c0a185ef1209231e46385c1112923fe36286f0918f3ad444a48b9913639ac43a88b9115e461447f88c712ae172c4be8eb512e925f647f8e6b118e03640498029012205b44cb82831d8e39bc1ad825d1d79))) (q (q (ReplayFast.packedGroup 6 0x1a442d8e8919fa043c2188cf11e79216e29f80f3025203840679051218633a4678885b09fe037c067806d246613441898f5499e317a46784ce980da005c01191d119f1337610481292396337442d4ce18bc60c5407981e119bb03740c7802100da082418a853f1bc6061c2e081971c1233742ac8e0b092e33cc7064cdd80da33a4374453f8322063c06e80cf0042005c05b85cb0a7e061c0678017016e13242e58cdd0d3a16da66ec0cf002e02dc2e58cf08a7f01b467a8cf0862b01b4033820900d233846a2810f062a14fc6d28cdd1aba06ec0aa90650eba4adc2f48d1d01de346268ec5e90bc6019c03680691a8a06ec67081e1032e34666788d1c99c7065c6714d098116081c3824ce381de028266ed2b700ce01b429f85ef1b4914fe03680690af64b2a18ac06700da01a46a283150a7d1cde39b874a99af009400b85c91b550c56033806d062a15446ca91390b36338a44bc19722bd150601f80ef1d5d14fe6d385551b490c56033806d062a3652239c6a70a990c562a8806700da225c87d8da48417169c2d285cf0a2a1532104c0e1256a082c18a84730411143630f866088e71b842f4854108e50826104820b062a019c2f78d5a841314342f1820b0a7e0c54104806d00ce06fc66b8cdd1b2a364c27285e90bbe34246788d189a131c9c07080cf00ce0174010808701de010c39982db05aa13fc6c88d81096e02840c7819324ee353a2efc06700da36540348d410ab613943d885de99e31ba466dc0e1019e135427f4cd7862a17a4679820b0dd215060338021002e1ad4359814719ad1436105831500d6019c6ba85e90dc2019c0358cdb08e5082e18a806d00d614341058f2d1c8e33f4370854108e7212c374420b8a1a0c5423992b70bd201b41058cf10dd1082e10586e88e1b0d7c41845418042005c2a081430b9a169a298c6d30af111ce18a8cf30a6200f428683150412038406f80cf00da01a402e80231d2a11cc47781c909fe3dac77384b70ce2135427080f3052638247a382d50e1a0a7c1898f4e99e71b84425c0e1019e398a3e4c2a3014514c629f850d00da0c547b1857b09321b843e488b31096235a286c209062a14fc2498cf30ab6139407080cf0a06222c0e4857b0bc616642ca88b3110a235c42387e30a621434285815519ff17643d8874499e701a47498cef8dc2338e45986f5115514fe690853f1d3923be2f792b691af1a2c36d453f804a005c18a853f099a119a433c4950922364a18ac315004a008400b88670b9617342e4846711de050c46b48ef8042005c0a1806d00ce23bc69984971cb523be24a84911a61219e18a925b01c2033c27e84cd10ce225c46bc06d00ce34d473084931cb9219e18a86e701c2033c97884fc862b0c5410480e1019e01a402e802311de338c95b8867092612546828cf311ae384c7488e9b01ea09bc2ac91dd1f623a0c27f8e77007612dc26881bf1b0a375a46bc20910ce0c544778493092a33cc2ad925b19de235c8e44cf380d633bc79c486791de01b403588671e7a125c6778f3690cf082418a88ef19c64adc07080cf00da01a402e802310ce33cc7508e111d1e125c07a826f059e3a642ac91dd1f6213fc7408e75098600ec0df8e9f00ea49ec3884867862a23bc03688671eaa33fc74e4cdf853e3d2a433c2cf11de09bc07a82090392338c95b925b21aa337c0368d091efa17c4374840f10f6038406784ff0ce2219c4554d0381ea09bc167872920c61c44001807499c723bc03683150412496c035806919c63db474b8f311ea2156c46bc26f11ad338e036820924b601ac03484951d2a3cb495c8cdf8aaa235a477c3150412496c07080df019e01b40348067002e008c66f8ce31b1a36946a3855b09fe385433884d511de0a4c6818d1e9c2b019c67186e899bf082418a925b01c2037c067806d00d2019c00b802309fe337c6708d8b1a8a1554374867109aa23bc1498d031a39337e06780e109fe019c2a9849119de337c6c4806724b6037c00b80230dd219c426a88ef0526346c681d10d1ac133be6908e9c862b01b4033831519de34cc66b8d3509223a746984cef862a340c249849519de3a7472e4d038412496c03680691c22348c73043158412496c036806900ce0c546818d951a824bdc6cb4d03a4b601b40348d031eda3a54691c5551115340e92d8069092a3a5c672c55b11150c5610583149123342424b8d02862b0c542f892b6862b1ba407080df019e104c8b586710629082669192b7041233944488493092a385472f4e9d8ab21ba270ace151f05397e1048ce51cbe2242733c207048d399678186129cbf124c24a8e5f1a0b34846824e5f892a124c37485591f051d8e16a87628ab3038406785589c6309ac81c489199ca348c10488909a173eec18948678602219a683c92f06022572448c0e1019e01b47c38d0b092e3e04683889099cb08246724e15804a005c2a28dab8b96119a6d1c4911b153616167820305461c3405184750e421d9c1284cdf80da019c6718ce10922337a6bec267255d358614f82a31ac935264b28931060223ba690c025002e1acc358846a9a0f009400b84cd0a8a119a672d2cf259922463748559899e13fa104d2b71a46019c10485ef0bd236646b0806719ca1b842ac8d8f25ce1ba22acc06900ce35240dd80f701c2033c27f806719ca15646d186e9096e) (ReplayFast.packedGroup 6 0x383a4c5c4e7250125fe085926a92f300fc8ea428985ae0a22420c4df108120fe032883e91d7171c47548c98b8623221b6c21706d925ae01f8ce292b7073c0b1437b8d9e0dea4aac11d2551254e2e3926492a304748da494381fe448a496c3270795110631b8440924f12c42578031087247f414b48f98dce1bb437986a3079216e2479c6290e05179e2f381e091d705fc2dd48db8dce05fc2dc86ab07a1234e044808b23e919a633488ac90db1a941e546698cd221b2454c22b055119a633488a8919305fc44b4669811a022c33488f88fbf083412e46698cd20234043882d0fbe12f2334c089011a021c04588c90cde19b44a9895511d6234c33488e10cd619d44ac86930d9a1bbc34382a70ef21e741e186fd124e24b2469c087011620bc3bf82a705fe234a464c8c9010e022c4a8867111e626044bf8943054e0bfc46d4943811a022c3bc881b11f319a447086751cda2562464c087011623244a1899111f247c4115898b105d250e3388954919323244ad8087011608ac1548779103647c44a1495b92b6232247ac6e71a012326464867112a647c42fb88290f9a183411488d2919323d48f885f710521f3430682291191256e044808d010e022c11582a90ef61de43c687cd1ffe206c306861323e21a44349844d0b660d0437a86fb025226544ad896b244e25e2493c3e9124d3416362859b0dc534062a386a30dc533f6046808b0d0e19a267cc6fb121533de1f68f4899eb0b8c1314cf3805a006c121436d86da0982678c20d04c133be8ce919299d303d43814ce5881e463a23ec42108f9338607f80ba99bf0a748824cdd89e60bb43424703a5ba1c0a567c207159d1c1e3838df31d61336e2e4854899b3290c1d089fe962f113c2268b1699af080c16d824e81f303e48e348f1809207fa476c20f0481225e28b85b891231814019486b88563e8a433c63b212d141610a850490c3188402c8241056a10c437484cd09f514fe77f826f0a7d1d8607980748d37467c1ff4559823a40ba220c6a10d361a9c80b824d85c6097a0a9c7610ec9027e314929080bb01a402e8441013e054c24a8493049a3a6a0a9c06900ce33646a384911a8615640a9485b8ba606d242cc71100e9215e2e7854c8883110402eccef00b9212e285852c905700fc44b4775840635f2392c1bb01ee418a380c3572475177e077915c88834adc2ef809f0e021102383c1970322379a220c09f092a124c6828f830ab21102380c55b2599177e2ef809f0aae4b322efc09f00ce496c6728dac8887166c33042098c3a1ba202ec06700d201746a0824d04121d142218d5b03764adc2f185df1b31110e04f806710ce23bc6cb4209813e019c126805d10ce365c477806700ba08240348d41021e356c0dd81550aa2019c034805d1a82027c445855b1b31110666b86e880bb0174039886080bb082402e809f0926125407080df019e01ac1268f671a023cac86190511e263d341898307857610c4281424d8ab234840a9c0e1019e4b1427f405d860e017404f849501c2033c034815321963a5a0a9c09f092a038406790cb013e496c6728f7480bb1c4439d8713041200e404f8495025201ac034805d10ae110c7748e971e6211040a981bb021e3dcc26f8425049a1c12221cd210ab24adc218c5e90dd10c3e0e4855b02a909361268728860f1c4439d809f0926125410480691ece3a4c08792b70bde3da4772855b1065027e187806900da027c74a8f6d24b6348c7b7409f860e10c404f4441804a005c2618fa52432119a218c5591a42038406783159f62140a187c8ef013d0c1e04f831504120c1c036812901c2037c067802311de3d5495b85ed0a9e496c1878cdb09fe19b433882930862352422088f111da11342bf8f7e888301b4683857f19be3832218c1f310d60eb4425430fa56e17b403686e90d663f24448430781be3eca04fc315041201b42188ee7060e3b8c04f830f057a11040678017016e01b467b80e10dd2173427e4441861e0af40368cf7221d0c3e06f80cf0625027e03680691cea043c0358edb0072017401280171be2021c07684430e021c8404f80a1053612dc1878ed32186080c3898705206a11040978eed0a52119a187c06d00d239d40358edb01be033c00b8023047a0c3c1d3840d10e20d7c775470180da01a473a810f00d63b6c83291b323323baa221c06d1be203b40348e75021e01ac76d803901be03740678021031e378c0c283b90e023bac0e382db06be46cc86a874304d61ebc76983db08020c3c14d82ad08863b7a380c02101ba06141dc80df019e01b420692771dbe42e4221c06b00da3b6c10382d501da021c02e8025002e429c3ba87770e2a1c1c39290c310563b4c25b844122023bb2183c20900da01a42188e75021e01ac76d831501ba008482882cf0e22422c39d91b31dd6110c0c783071be2378c93b81851dbe0ee4923430784120c54218806d0886063c0358edb20a21c643c382cf04de03d40678017016a0a6c183444380da01a473a810f00d63b6c82887110e2640d438f80f500720174097812d0a520ce442d8eed0892110c0508d091be23b7c8578ed30e02023442c84c91de5216e0368025002e119c25b84d1014237c2218c06d00d210c40dd81bf1d4510c607080cf0862140a29fc26b1e1d10c618a820919c21d7466e853f0e2a03cc01c806d00d6)) (q (ReplayFast.packedGroup 6 0x1ab2982cfff02d64b127f4cfe906992a3e2bf8a8ea607160c53e52ff8ff61f9442550fb863a089487d52e78bf6112441c4ae186062b824a0c05d12812cee59d817f188e3a761f48e9ca5c311247f74b3b96764b849738bb4a5c32cec940c6f725b91ce633a86ec86470c8c39c812c96772cec9408cbd0df63312940c6f70dea32ea59dcb3b19274a045574b3b8dee1bd466692e11c464bfc2858c471926127477687fb0f1a2fbc5be831d072e0cec1128b3a9ed33da48dd53018d9e47ba776ceed0b654bfe35b8c48a5fb142c24e8589089214b497dc4bb25df1f743f352e1931a311a966c50b0b5d4b162858f8ea55300740188466a4ff162c2c68a60a27f0bfc15243a187420e8c4e34fc1955e29ac2c48a8a9dff0e7c4ee439b973227e44fe839b1425326602e887e920701744814b2986660f2a2becb290afa16145454b299932318c5944ca5a59a4aa264ccc99194a161c62e4c638b0216346314ccb812200a48ab4b9999963f0477f4b2998f615fc65b438582c60e1235bc5d11732117422d8463227e1adc193813d069e4a441a983ad04663fa459492a902ee49fa35bc6b7227f2e642e886b125c20c9c09e913f06a52e662e892ef1c464b1497786b78d6e2e6497bc6c523dd4bce25892f189e63dd2977c5d125c20c9c09e834f0a9a4b3c77483b4a5c31adc97086f725cf1bec5dd52e1976a4b7637a8bb29ddb05ac77652d78bf619dc33352cf8d4647ba962c327027a0d3c2a6929106a60eb428c851b04763e8406792e12589129e2538502a59b037c14952cb83a206ba962c0b903694af61e683cf01260cca95cc09101260f3a2c2c5850b1e297295ac0cd01ae07f475b52a9866600cc8dac17b22ad14168da817b0a094a9e5308587151d14168da850502ee058a5bbcb7b21522dda594d291036a06bc594817b019e00ca199c333066a00ca948c091011e06ca50bca17072a271a7fcc1fd03613a761e783cd01261a947fc46b78d6e4a443628e9c9ddb3bb48f74fc187423f02948c6b70dee4a0637d8ac0a3d70fa420b4fc1872628b277fceff17913a768f78d4f8dfe1bec52a4ccb872e0e8450b4c959d3a136a35bc8c90d6d21b617082928d6f3e5c358928123d6388c93283e923de23fc43686f30d6e1b347e08cbd199e2fc464a827f0cea353c66552818d4647bc932caad248f1bf45265215875e1b8a7cbc6f51559353e18e8f970a1e17ec6a74ff987d23fe41e791fd85da1bba8f6c6bb0d7a2f92282c32d07ea1b44282838ea3d70cb472f83f50da23fce1e58ff30d5940de097903703c1477621684aea3b30e5c51151d5844a0cea8e8c5070a8d472628a85970a8d471e108823ca36b0cb41fa83cca3670cb41fa83caa0731fbc3fd4d319a6240e28c7c04f016945ae5bd8c431ede2fb28afc02f003e05028aec6050d59141628283caa2af0f441e682eb0525454e1158ae0a29b015c234512382523bf288fc6d30d5944362859101889a2674714ce29102d3f262278fc898ab113c2268c54a1f70e5419d50f780b211aa85cc44f242942be2278f6b9ed61f9c29649279b8a23e62ad8dca91b71b9c46d892709e623e2833c1610af1414613f91eaa0730fa44365007a54e14d27e4c12b0d2a498a789cf13102d3e1e36583ab070d3e0e227860a830306041fc85b90d461bc25a9cb5304564a5a7c0c31d06753dee36a838a8b6b16d43564f4b82fe3d2a785c5f71e153dd636286ec9ee70c741c9833a9edf0c741c9822b06753db625f890d0c213dae40a89929ed319d43324f67897e24344c9443b887210ea7b1c09d097d3bce77987da9e9716e434e86e89e8f0cb41f183cc9e7f1a8c2dc4f3b80a202da78ccf0306811a5640b88190f261fa41a086950a653c4e3f485349dff0e5458a4ef38f9a182a778c525030616e2776c6a51fc93bae27584ae9dd30fd4771c6d10de13b7e2278fec9da70cb49214eb1886613c4257486d90da1bc23fbc7f723cd3abe09591f89d47401c9174ea18d9e1ab274fc1dd154d3a7627584b49d33173c22f91ec9d2f20a44a5c7cd1325247e4a5891f0726017274ad0030785312662486fb0dea3292624cca30dee32aa623cc470dfa1be437f8cd0988f312437b86f5188d312662986fb18912e5674a86f70df22e5274acbb50dfe2e6a5cbcbb90df22e5a744c2e105313a06017801f028d39de00f82429ceb3f742964e63805a1e6a730c51f0065397e1fa8f489cb704240d84e158b9644da709c6d30add3846805914c9c1f1fa440b4e0b89e60bb47054e0d85da1bca705c299006212d2704c58b0b1a31e26f9c1d3023a061a6f8c8470f161f8c19e86950a5d379e08485029a630fa46984dd78a421ab26d6c50b23ce40042964dab8256269a3fbc7f723f5369e34c86e89b33073420c4d95861a0b22619cca70dfa30ca6c8cb911b0b1bf45d2462b88ee18aa6c0c44d1fdd2e665cc86fd0dfe2eca5cccb950df62e626bec4870ca5357611c86249a9f204c4144d49972e1bf45db4d47839a03a26a2c06120cd26ce09589b29a871bd46664d41872e0e8c4e14d33842a0ba414c4d318de61bc43668cdc9a470ecc20b457d8b12162c2be8c6a9a4316242be8a5c9a3b162c2be8baa9177173445d482b81de20aa68cc27121ed31360438c4c9a1303cc0f04d07839247623e4c0410f91340613892bc97ff07145ff4ce38d66) (q (ReplayFast.packedGroup 6 0x1b0c18e8839089a30a2495cb9b0dfa2eea46dc17b199644a40c09325004a236c48bc6fd1581236e0bd88db07ee05dc665893b0d2d242661b86fd195523de0c092571885239e5f6934b22d516be0c0817b2252332c3578ee9264a009446d83f7126624bc484892b11ce1bf447b8965131e16bc48d48e791ce24d448b85af126124ae0bb8ccb0d2e05ea484c50b12561bf447586b717222eda475c023002e24244758391128d2e4635b9101174124ae5c889018046005c48088eb12560e4402e4b918d5e25760bd88db07ee05dc6658696925f24cc0c086af264a3ba44ae892f16af2db437e8b56925f05ec665912903024c9401286ad0be624bc50bc6fd17c23dcc64d492f82f6332c8948181264a009446d83f7125e285a4aecb910dfa2e944ae86b6972324bc35b8b909267060435793251dd22e644998bb512da08ac5ac86fd16f12ed661f86fd198125b64b686fd19624d345f5496d978a4d3461c4933830224cc37e896d0d6e2eba499c18112661adc5c94b9998621bf464f4b7f87d2236c35a814696ef0fdc70683ca923f247c49d4a1782f605dc34b490f8a16143c64e48eb84820d3246dcff30ddd1ade0bb8ccb02f64bfc34b402582ee1a8c29380250d2e0fdc8fe83ca8d2f13e427b80e8830305ec66585cd02fe0f348ab818111d63d2c1fb802311b63fd481c80e88d271aac99b44478ba215220bdc17b0d6e111c9a9890f19911a3e3478f8e888f1bdc0bd93530d6e1bec669417ba6a61a5c3498b7702f6174434b8447065a0c6c355935316fe1bd49ab8a1723b2153421f8b9504562df25cad35106752dfe5bb8697088e0c9c96e4b77a6a62abc34bc6f70d2e4d4c37d8cd4967b08ac78c9262942f0cb419383e91d3a067c69146978dee111c34b88c98d4a47ba34bd3530d2e1bfc5af8447063608ac19693531732236234bc447064e2e52223cb77088e4d4c349cd43199d111e0bd93570d66285c34b86f516ee14145be8b3d0d2e2ddc8ec869716ee47b459e822b0dea17dc0bd93570ba20ce49a983e9079609fc22386930ef60a9417b83b30829111e283844717dd1a5e0bd93570d66285c59e8b7726a62dfc115817b119232f42fb8cb70a1e14145f886c3063a1a5a5a9c6d30d5a2246301889088a31af42284b3d82f62d4c37a8b77167a2eca5d5c43f23a12e9e22b854c96a72ddc9a98b5317692e2e018824096ef1bdc0bd8b7726ae1acc50bc51517151a4e3e6878d06860cec0948693142e15325bbc50526ae2ddc9a98b531fca284c37d816b197242a43fd8abf0a1e17dc9a18bf8972b4d4c5ca4b8b87d21b3c7f991ba96ef4d4c0bd88c915492dce621839317d92d4e0bd8b3d827a0d4c9ab931307d2083c1e546978d2e1e4c19d839516791f8613f83c9082e10641c882f723120cea2afc51f248505ee35b817b0abe1f84487c6f5198d1f8637b855f82f61adc9a98ab482f7157c0bd471d97763dbc5fc455f8d9e4d52191c7b30e39087674b933a82f74d5c74e817f0a0a05ec191855f23da08743f08cb516e62e9c5f28cad0bee08ac18e83970a164b4a3f0c17b0abe1bd4666817b0646157c37a821d176614242c0850523da17dc5f78451863a0e5c97c421da6ae14140bd855f23da0c8c74e817f07d21ad4193892d2626083c10e8c631f9a0d4c1c881290db6211c3f184508abf05ec9a98aae88a314bc2859316888f0c741cb92d286472a040bdd3570a0a3a740bf816b26a6063c37b86fb088e05ec1918a991d3a05fc0b58abf0a1217dc66290a90ff61f349a18b52888f1bdc545432397562ec4489890f17722e2c68e85090baa42a42fb86c320a2157c3fd844708a2053c3f28813064648ba0bdd3571d3a05ec0bf816b07d24d4c35a8327125a4c4c018820f0a4e0d4c10d81290d9a2a6491787e70fc220547ff8b7721522ce494c8cbea6af4d4c6235355a3de49929a9d2f724c94d4678192628b5f08ac9a6455f8abe16ba463c6c50dc60e44463534d863a17dc28486c3269949966a792649c1f383c931533d87524cf28dac0cb100e1762894c02d23693dce115831d0a1e1b0c8948f72a69f08ac18e934d8e16203c94b534b8d864d2618e9128a68f02bc42d5345889a20e28a9c22922a54d0e18e86c310254d060b581aea67f165c904533d827a0d3a8e4c5d12391285e21f86109387285c1c9839f13854cee2fb8666a673089c4e053379d32115c199533584562362999c10103694cc61769004a65f17ec36086770c5b092c3165039895216ea2afd0390abd4cb60188526a5ff0fdc80282ed12594b3633986e8a0a34bfc9664dad893a113c4258dad0fce05ac412905107a14cae2178468a653162488052158d8a4852992d15707a200b49925327a33a123a992c0310a4e086a991c44f2643212c98ece0f0c253fa6094857b0a5d2cee19383ad1fd11ade98e8b3b064e1adc74e83e9125a4c4c706820f06a6067c20c831301aa1bcc342931f8d9a47ba98ec6c523de1ada98dc1af03624c6602781468d6f1adc93252fd8dfa2ab235bc6fb0d6e2a2498c86fb1c462af437d8a790df62a8c97e8a68a6331bfc37d817f1d3a2952981d30314b52a3e5478a60a62f141c2848ea119594c5607284fca6270fa44968e0d05254c4633a8f74a61f147c7d0530d82420592985c6cd0ddd4c2628f8ea0928f01744a34b0d86020bfc58653078a3e) (ReplayFast.packedGroup 6 0xd524c7c5d11f1600cc09a854892bb348498149479e4234046c3493f866e1ab2499ca131dfe295a497c3a5138124ae52b8a2d07322772488c6cb122124662e69136922b046408d86ac92230cc41c3490f8ba646f2484c5c70b6d240618f831d177923de08f8574917725dc07480a7117523ae29285b887cb0f948b448e98b9a1ba2464ca47148615fc52440238a4612ba00bc17b0b9a05dc2bd8b3b0046005a0c0c181150d1a4e4958a8a80470cb4665817b23660fd47a4892f05da24ca00bc1770046005a1cdc58d14f9008e0bd85cd00461a4c1bd901b11922a5436c839a9193161c66c8a67143224d44ff4693804615ec0bd85cd0d2645f492d83f907ee1a5c35bc02712b91a4e34989e70b0227a2349c6930db2160454a839b940a287c1cd89348d271bd454440238af60c9c011813d128e0d3c1c88918804705ec2bd8327199624bc01186f50df2309c61d857f1869009626386e8802f005c35b89f6802f005c0bb86b70af600940bd84f909ee2444349890f22fa24bc5bb925e8d2715ec484802582f6173401286ab063615242a38911025210fc3498997167a245235bc01702ee15ec90a4181952a15fc533402591d224fa00bc327199605dc2bd817b125e005c011cb7724b61a5a00bc17b0b9a1ad4374832711920ce40bb801709aa06c4484802511ee23ac37e8900802f1ad419388c90302263c36293250d6e067c011801704820d4a4c7c8c902ee2426484892b94d615fc54c4903922e295a012c1812252332c0bd86a3004a4c923f0ce65067514161ca89dc82ef05dc481892b02f6263c2ca85050fc1263e0bd896d8b9a2cea3f0c17b0b361f824a3cccb02f624bc49f83f70d2d240e48189418db2198248cc6f5128d240e4c7817b0b9a05dc35986e90ce62464481893f82f61734665892f079624cc14782ed0dde1a8c2a38e9908ae3292499c96d0d2d24660bd85cd02ee1acc3748673131e24ac47489038d56133c2a348f59e0e3c6c3318f1c91d30fe41fb83f502f6173435986e919961a5c1bd84cf1222151c47a85070722240c02e8941123224fc49988e8967310f41994b338856122a50bc5f70cc9263e0bd844302ed24ae0bb817b0b9a0c9c09e834f125607cc94781b50ce613648a0854e925705dc464817b23d21412464c13d02f61acc2e686e90ce62324193813d069e05ec2cd83b49193133c2a747e182f616be0f983e91a4505de0bb85af08a31bd455e4177925623240bd892b03e60fa420c8e9d02fe05dc98085050b5e1bd473583cb05c20a4c0118a170fc2263c5998dad1422114434b8bda96672ebc2288bea8fc32db45f08ba5063a08ac3f04a1782f624ac74e83e9079607cc20c82e10526008c0bb8e6b0b9a4a3c34b8672931f142c2848cb092db008c14949658a122cca228c5f708a124d618e93349263211c36d492b8b5e247e37a86f914a920e637a8b6c8e3b113c49a45af8b5e20e434f817b0b9a4b3438e930102f61c74487c32d064e0cd435286ab20c245f41fb83f9078e3fd42e6895d02c215e448891208e3b1a948f7871c91cf135442d471d865a0c9c35591ff123e24ac49885f711ce243c38e8a5691cf32cc28488e6926332745b78ca917c630dc650850f126120e60bd85cd226e20e4339495d8032051c948483982f60cb441c893b83e245f241cc83902f60cb419386ab23fe25740f983e9127525766198d49176a25745c086fd16b52576115895d190a2fd4627844d1ede3f74425495d8dfa30942269320907305ec19a883903e625741e3893b8832401417384f9062520e641c85f7065a0c9c18d86ab23fe24ec285896516721bf45ba8b6512da2d424b2c96504562d54226898f13331bf4534498f983e4d345e049658a1617dc4b28ba917422e244b6c6c32689259637e9101171d24ee2fb893b16e22d345b085090d8640cc4ce493b927608ac4b6493b97261bf45d74839865a0c9c41c893a8c5719dc315493b96ae2e642fb8d91142e30bc5e1850f126520e635591fe8b5f16bc49d883912ca4c0448f4965931e24ec2d78839260205ec4a98ee912ca142c6d6910118b125962e689651331263e4c7893b927616ba5b5c27f04392d56707884a967707cc2f84b3996b244345aa491fa4b23142488c91f122126665bd8bb117da31cc1158b73063a11345ca493b82f645f477481f1125e332c5bb83e90d2e24ec37e899883e317342cc88bf0be207c4672498f90722a2a499c6c3126525c61d6841692bb05ec0f985cd16764c6a499c5f7269d23de35786c512b916be497818102f644a466585cd0b5e07cc1f4841907960b84149801d004600c4293869724f206d45bf8699259916be47b85ae8e3b0ce437e871c91ef1b1447b86fd14ad24be1fc8177079923de3628ac08b5f16bc41c88f7121e24cc4b88505125e2e0c6288c9717ee113c73a8f6e925f17dc6d68c2d16d632344978bdc92e332745b78ca9186e17dc497850517c524ce2d7883911ee05ec2e689091266259635a92cc926b113462c4933974636b45cb48f78302330c6508b7b196632442fb8509089e14b43f388150c22089c59c48db889a25c241cc17b0b9a19cc89b45af8b5e23dc48788db0d6a24ac41c86fd0a0a1c72498c5f7125d1c7666a8b8519721c745fc85f7269524be36193491edd20e647b890f11b61ad44958c3718a230f42fb85051792))))) (q (q (q (ReplayFast.packedGroup 6 0x2abc3579247254e25d455586e92532173c2e18a71093a2a6a94cc6cd24522a9c7cb8aaf0d5e1b8c2bd8a61254e18cc55592470dd24af419386ab0c764a64540859f2202142c54d85c70b7e46fc2bc52bd8d5a0d3c283853b22022a02953cf971eea2aba94fc2ef204a097410b834ca5333e5c557849b12ea3dd293ccf490ca544be1778c2a92eb3e5c5578a610d5e491c9148aa70cea2aac2fb8a1710521f344ce8975150244bc53852638d660e1c1c581d71712338c0b1525b87d2105292cc3d50779491e27d867113da2aac5569229154e1b344e9822705fe4a5c40c877f054a28e48f79246a27b007489e5205a40a2ab292bc2ef06e230aa917c84b0a6a2a6c2e389b2a4532ab432a92058dea2aba8fec5cf08ba151a5c0cb81006510e628e8438a3db092c19083649cf307040dc81c51cf147a602f80f5059a032a8f0c6e70361430678282752181477635985c30dd140de08781bb206d47662e085cd030d474637382c496d312e41508b68a39f01449104ea99dee17242ca8e2f80ae151a2dac5b507a12d3e7178b4f032a3aa28e2c117023616e2828c5d10a9938b61ac8e2c9d5b024c1768cb09c5f065c5a74ddb832e06446ed4e2d85b6094a715c2ef04b923ce27388f29c4f0bb414c4e2189da123270fc5cf0a9d387608485f09bc337840ca81911bdd37866f081971d59377e6ef8dc4970f2e1c6dc4e199b9238840c98e2e9bdb38740c98e2a9bbf38b40c98e1e970f38640c98e26969f37b40c88dde90a71244210820709ce214a5a4cb49170e08945a74b498452089c5a448d591aa03a2782c03b20a120f601d80768f0b0d2c41e41e383c61d7c3c24d61812e2fd46b08d67092a3c3a6b0c29f1ac2125478251bb84de33128c4cbdb028145ee131825f06ee405a8b5c02b08d145a637a8ac6a283044c0aa5135922a0502894c11302e1448610a90ea9fe7130c7f9511b8b9217c2122c621048943068608304a21b13ac27f50cfa10a01d2863c6370d5939c60de8e70a0d311a40178140a0a309d403a50438aae164281ec03700ed40e65358ff98dea29a27fbc0d101ca13fa7f9c4eb23b93f9604e89f69ea3006c7a84f7386420efa7b7c0590066116c12247719b7a36dc3b88dba9ea300bc2344f4b937a1bd44dd4b3996720f2a7a4c21505d209725f6c11d17d93d0e02481469e3b13c4219848e9e3708fc7cc8f19864a0e9c02a834e9e0f003400982469dff29240ee89ae9d9b17042dc4e99822a059274bc2f104c539d60eb81669cc713ac2db4e0f82563bf2122c0590489310e3558c429c1b0c9499e45758a4215d2703c3a7202138161d3918a8a031324280406980d24af408e803299d30b3c6744e01839a024408490689baf07340c24dad80be433a6cbc039022206440798171187a01da6cac36d091e4c9c018837704c136461ad8271205535a6272929e82631cf481a81309a93024c17480e89a87137c21284789a4b04440dc81709a47125c25c917a9a1317940df8d088e6b00e439a4d21839244d244bc5c3112d1f1e3f187c69a3b03d403c4d038cde11cc312490f8166243a680c5c52071339633692048f9303c43e4497981de25e266cc5c1245505f62e3817c99ab170c9144cd3822a256a1bdc5c906f5333e16f903c999b06f48e74ccb80c24bd2429c62910a6027a664c1bb178133163b4871700ea00141284cc381123492660c30d061603a265fc0571fd6050a65ec6c50dda0bcc47f4cb98d9a1a0c3774cb7a38a1bca65ac05708cd32ce195834e99630424846419983323fdc8494cad83ea3292655c4a90b6d32a63788ca587e20fbc0744ca187de1bbc1739090993b13bc3764c9785920b1c18582989923029c6ca4bf78122023c5fb4c8d811e025426d45bd812202542de4c6382be0e2a628c4e10b56352a5c0c32f1701313e35186a5024d310e3528572987f1aa43508388987b1d24389464d8c9a1ab261dc1f3239514ce285853296a3118c5a84c39839a1e6a61bc1b50362045c9294c3580ae051a619c3310f352ed60e881ac9267147c21e492f8dae4c1a1d0c933176a0e844974b9784762e5a152c283054930be22d85190a9930b63698dd697f3398c1484bf7819a035c7fc4bc9812a2f225fac8eb1e86381c1508f1091d723ac14e82a31c0923ae6fc829f1e0d05f60be88ea97e3034498a4bed83a6058a5f2c0e320852f8e193834e97bb07543cd4bdb805a47825e4c42d00652f0e8ec8a089783043c0aa4bbd9dde3ce46d08f571cba446c76644ad85d60a62145c663051510e621c84ac97770e2c1c381d702c52ea63588ba90d622e049874b398d561aa459c4bb99b2e3d441378f30976f0bbc12f4bb5874227f20bac175035e073c0934bb18ab634925d4c3251c012e8e1dd89c4974314942e389090b7212bc0be8212973705e42dc4b979f422dc45cb4b998daa0cbc3564b9782660d3a5cac03900ed2e462158b70928f251c6b48d011df516162c292a684f7089413d4b8f844a423a5c4c38b170704843564b818dae375a5bfc13300652dc6194832b00652d4622d8b50865f0cbc5b84b7b80a6431a1b7c36f0d592dde072848896e715a459ec5630d59251e59e894696e30cc40194b6f9b16156c69f48cf80ba233a5adc2f104bd2d5e52d858b14c12d560318d0296a304f45a6c8e506a60ca40194b3d84ea099c6ba4997827a) (ReplayFast.packedGroup 6 0x4a141318db704ea4d8c6de8db10432461a12ccd0d00be06dc06880e30c4e18f432186411b9a3714273847f1b62075c0e981cf1b8236cc6da82df011203cc7ae872b0e62370c3b988090cfa096412e8f49040236ec144829b05fe0c4c6de425981ba035c673825926c60df40ae92451b6d11fe31e8dcd0c8637142738d0d1a3211fc6e54d199a1a0344071825d041a36dc13a8dbd062e086668682771b7e09d46de8413081a08646da447f9b8a156c6e68627036e0d5c0ac87450f8a11fc2408073001a004482f82df05a60b646e08dbd1b760fac68c4ccf81c643aa23ec47d1b852e8e1e98ba2999717242a64843999e36f223fc55b08fd14de1ab8f491b760b6404580e304ba08346db801d04c603447da8d0d1086139c3218dc4843334340798dc1036e039406880e300be339c66583570fbe09747a482631b6e00740188219042e36ec31386430c8218f413a86ad1b8a37346de84e726ca3d7438a8dc3107a12546e4853708ce0c4c7ca8502999734340798dc101ca339c9c28db704ee36fc9c58dcd05be332c6e28643251236546dd85510116372c2748d44a717039407193898c7a1a12665c1b705be139c47c8ccb1a8a022c9c3c00d1b7612043139288a70b038c3ef92850daa18f43775383a0a636ca9c0cf051b6d4dfe7a4808b1b751cb615683128227044c04481b701c61cb2934c35704b90fce81183f324d14df67da8d0ca6f713d42475379821636f29bbc2d105be36f46e6810b09de436a943c62705d236ec1718dbd05e2373403082cb01ce034c943936510121efc33f86631b8e190c6e2848108424d569aa84fea55f101c0f2400f838e01841af914520f6420c3b3800f04a94516004800b228941be04582070eea4abc6db826f20de34320adc2550e82056a9bacdcd26e713a46e54adf85820a7413a8adea6e3101c39487590e621ebc1ab837523a644746d883b91b66417c150810d26cd4dbe0dd81bd21a736c41bf8dc09707047c5c150c182c236c2853c2cd053a430486990a6a6bf15442ad935ea6db05646d8536b801e09421eec35707720fd46e0840507b94da61dc9367831e06127fdc1bd05a21ca21edc405037a022c16b80cb1ff61eb40c7911d07b636cc1dc8184a6cb022c16b907aa1c30b3c16a8dbd21c236ea9b1c27704d636fc1ba8db8a6c309e42208dbca48b10bc922512180d6339c78280751b6e00d4106803d006610bc6e144a585960b3416782d31b7636e48908dcc82d3095c10b8215041a0b041e59191042a083416386710dce085c1e882c11b76095c12c8627006200b403581b5030e16a40858eeb11aa372c6e391c109de05a46e68db10cc6156c252535f82d236c29aec4e51b954d6e0258db6a6b30404041509f80363ef2733c7df1b6d3466174909e90b3022c7334247998a1d7c68c81df1b62063c42c83591b82091c04580891b7636cc08e9276848f1ca41238711000a1d8242cc253109e413c0008858a6af099c1378db7009634329aac4c31b854d4e0e58dcaa1ab43546d8535184ea36da9a7c11d1b664d360e28dcaa69706fc6e552038c5210842738480a20b480c7ed41e3a20a101c0de81e2a5430ae45bd46398c724a829a4c66f25d149fe05381b49f833f045abcb5724fe163c5404e1b869a40446eac05502852d3e5a78e1a9ba315942b086ac854303cc0ef429f853e0a8414e8dd4853f374414f8e7ea68b007405b82c093cf279c4d0812b13bd2e6e2e38b9a958b2fd43838ac4a67b007c2444e25811638920a4c04f02914cee4e089cd0256267a99bd289165e0b1a99ad06319964c9e0088478a64b0f440ea83caa643274c4e381dd133d4c5e0918184a5230e544e451118a2a447a801c13d0ba24a4270cc66d20051c1e3838e18a007173c22e8c8c9f37006401482429d4b1a143764e2585ae417a70bc6711f3537ae80185b2929f253c70b4de99bd23a940ca8e249bc7023c04881ad01ae03340fe85cd2521237626f88dc971f2e3c88882a49bbf06546f54d159bc6377a1b3c14d06cd344e68a93171a260a7468b5317853e0a846b3531581b2035c42f83fea42f064c0f050e78a8611aa6bfc0930122485a6b2c83f21ce2ffa68acd151aca0a8c6bf5313806200bc19b52798bfa49e2239c5cf08ba11cc672515d8d9a45726aec66f08c63572987c0fd016d433e300823119c92fbe37b86f517dd079e86781e6a60f1bec557530393f24be650e812b1349243637b89d29047043c0e481548983130448686128e1f1c3c41152f58f761fc2969d0e91a85443626480ff221940ce819860a996345f483085f107de0fc465852cd8dea284295ecc5f0dea3182953c4d123bd31ee37d8c7aa48f284c1158ab4a45328144d7812b14f948162428570a3430c7c4bac283078518b6360862c84f71dbc13d43b7a40a0edc5118aad24522a9c4e989750dfa29341d68a091f2f4a645554c478d6646821dbd229154e274c4ba83b70452311a1dbc975076e311e50483a9074e311a1dbcaab067248a45538975072217dc94b880f1032206c3c9908f14720fd48d9827f0cce19d48028cf7076d25d69238f97155e1abc4ba86e8a53308a41ca922f863a2362538ca710ca525d64ba8aaa94e344bc1bc86ac92eb48a45538f97155e274c4ba8a090452298436686e30af64a5c40b87e914e22a04226922e94e3173c27d49759f2e)) (q (ReplayFast.packedGroup 6 0xb46e5840503b7371c5ff83bb03b5101625a84af0b8a16e21b0d07726f50d760b88255023a36cc0e183831b72018c0448121023e0ccc01780cb1b96339c2728dc50c96425a12ac021004e0324075908c82e304746d981c307aa047c0868021004e00b40648dcd04aa03ac07484ed09d637146e58dc70b5605c43e9884103b710146dd41719b9613ac6e385ab01861d3440381710bba063c2f181db1fb236d212acdcd023a36cc0e183831b72018c04483330c8e4dcc398907b20621efc3268551195e37143149203131612046e180130852109c12a835906c20d7480e8dbf0e16343442284950db637243708aba995f00bc8c9464d823a36cc044833303860e0c6dc806326e61cc4818802f0c9a18a47d18dc48c9b0f541c18db9023e047401680c9080a36ec567835702cd191e06486470da61b540b3464787aa1bba202c3cd05310e0e08e8db30112048408f833319ce19341ab838306fe0dd43568dc11b7e070c8928dc500ca32bc3238dcd21aa34cc2738dbb077649c439887af223a100420184051b7a42846da52719a6636ec00d8021004e032407580e91f6a13ac6868dc726c2198c58151258c9a047c0908ce707061ab4016864904bd194632486510d5943861dc8298a187339c06481670da6431a657c02d04bd1d2e41b8dbc8c9b00b412e4333a1860b2c016825d218619346e682d91b7634cc16f8dc1079236cc01780270042006c19983b9021a0d5c1bf8db1024e14946578dc51fc6372c6e38bff0e9641948294caf805e009c010801b218619346e682d91b7634cc19982df1b820f241bf81270a4a0f8c1698dbd059632bc6e390d1096932be01780270042006c861864d1b9a0b646dd8d3306660b7c6e083c906fe049c29085251b620d5c6d9810d1b9616ac2ad8d070cf632ba86ac331023a0dfc1e6464da1860b2c01690ea8c8f191c32650c999ce18e2861c0211b7242b616e8dcd019213bc870509d9eea0ed283bc4f324f941c60648162a077058c6d8415b85ba156c314815a9b2b139c2718dc51b8e025441b47ab9b6a06ec1ab80eb019a36f417880c91b2a36fc1b88dc126ee101c1f087ab0c7a1c5478ed285270136560dd835705e2032413c840920e21ebc1ee8d9520da3f4c38b8f051b6e18f49424d9583760434001924d26ce42b268ed3531b8119f6170867c9a3309bc68e4cd785ce42325d8c42109ce1244313847b0f8a1c6c01e88531b6a2ec46dc847f26ae36f25d8c03d0842139c248862708f61f1438d8bb11b7a03d403b4bb1892200f4429909d1b69214e079807688ff4d64686810b0192339c6dc847f04e209ac6df8db724e2104c15d912488ff36e431393591a1a11fc6df8fb324e20b8414d8dbb103e214c3318dc30e1b3fcc6e3447f892a139c23f8e2d25261d8c6e08db71b760b9433e447f8eda413c3e2871108f6001c03d43079b760804145c2d90515075e9448db8836f190c6dc4113807a370a06ec4e50e1a3712064c0c908fe3432064c0dd1b72018c0db80c91b8207440eb81d51b6a36c46d9924d1b9603cc04481131b8a1c341838fd322b220cc6df8551233221ac6de8dc3059e09bc421c03d20b10c1e0648dc11b9607540e88db501e6044c6e2870d1b66022406e8db900c606dc38b90c31b6e0c1c065470d89d213846e68ba31b8d0c1e06e8db901c60b541678842822703246e081d51b6602240e88db501e6372c0eb8db1249a03746dc81b701c613942ad830f16aa2ec47e98dbd05aa1c5c6dd90c30cfa36da064c0dd1b7206dc07280d101c60b6c0898db103a6073c6d98dcb1b6a022407980c91b7a1c3466b8759060d335e06e8db900c606dc93d87291b8e13a42728dcd1b8a2e8e21988668e1b10048c340c9822636c40e78db501e603746dc81b701ca0344137840701920c1e0f285e30a0503260898db1039e36d407981d31b6602246e580dd1b720b6c03181b70eb21d7c3948cc509ca189c0648dc4822703746dc835f05b606dc07280d101c6339c5d1811302b236d4079870d1b9638c46de85551b6e46941838dc8974703746dc835f05b606dc07187430f5e40c45d1826f1b7a461c667c40107c12e8e06e8db906be06dc07192e519ae40ac07a8db7108736ec6de867d855a469229bc21b0531032606180c901ba36e40db80e509c2371c2198f1d21aa074c93e421981ee03d46da93591a19057607a8f048227073c0e693831b61037610c811303ae073c6e08db501ba34340ae867c81bb037408981cf1b6a03cc0e98db303ae370410c80d101c601d4388871921161e1c29b825d1e9208041068dbb1b6e337c14490c91b7914de08981cf1b6a075c6e0821902bb0dd46df8405131a271a06ec11301c6037406b8ce7007600f46db8dc3041a097c12e86d506fa0574922411388fe044a1f9c64304bd044e6d88d0d07e6044a10bcdbb1b6e36f4160829d15b5044e6da81d11b82372c0e68db301c6085c12e8ccf06ae373482984e905be1d0c08987af01ea210a10bcdb503a237040e68db30432085c10a8ba31b750fce1f9938b1b990fce68680f3043206dc9b985371a320004001803b20be36dc16982d9270a36f41f98dba9a33086429b80f3036e346403a80092075346602f8219036e03cc29b907720b236cc16f81d51b8119f606880e32561086610c847f81a2020a12cc4e71b9908660718d0d04b2) (ReplayFast.packedGroup 6 0x43401080270192093404f80eb043206dc0748dbd06be0d6c2758dc11b7e372c6e3840d2262359204fc1571b8a139c0898db9002636c40e0808900c20ccc3989031084e36f49ab8383013e34340029058884f004c6d881131b7210141ad8dbf06be465c6e0440582ae10146e2424d82ae371427381131b7218a40098db103820224199810d06ae417c0dbc1571b8a004c6d8810d0042009c06480eb01d213ac6e58d071b8d044e01681b7022608641268dbc822706dc214802d0226109a214c15726ba37120dbc1571b8a00b40db82ef085209741ab935d084d10a631381571b8a004c6d8810d0042009c01680c901d608640748dbd09d642646e58dc706ae341a0dbc01302d6313c01681b7043236f484c82e3234e461c19883891a1a104c0798db4836f370431e81b702ae37146e6840589ce1012213c1571b8a10160098db101120704086833311f2420a0dbc1571b8a373427380131b620704044806106660434017802d06ae05c46de821904ba3d2439580e71b761d241dd81730b5212d42138dc682af004c6d883d3002636c40ab84751b720d7c6e084291a1a06dc65786270666009c064847f0e96004c6d884291a1a32bc3138333021a00bc10c826f091e13d46628fd30809123e01790611f4511fe17282eb1b7a36ec10c826f10b111d63218cae8853006c7d341b7885206dc6e04429995e055c0098db106be36e43279374836f06dc68684dd0042009c064810501d20bcc9ba41b7836e32bc0ab80131b62190c6dc835f04de37042148dbc836f030c06384dd195e189c0098db10666043401784870aa205547e98cc5036d10160aa8551090d085e6e0924f1b75055e276801b02ae3e9c6864157842e36f410c802f0912189c243833302ae3f4c8dd81b6842f008401380c9042e042c66b937487a707246e54157802636c4086855102ad085e0098db1021a00bc10b82e305ca0b846dc8dc11b76121c24485510c4e24dc1b0c741159d085e0098db1066604340178021004e032467380e901d6041c6da81bb20be02246d98123024a21220b8c2e3005a49a2089c35704c1004e199810d005e04746d9808902e24d3c0098dcd05ce0bcc17682f11b7a37046dd8db904320eec031847f022637146e583611b8e2ffc270904a822705c40098dcd05e236e41768dbb06660b9c6de8063023a36cc1798dc1077608649a78089021a044c0b9874d26ba032a089c01b02e2034c0098dcd05e236e41738dbd091e0bb46dd8405040e0ccc1288fb51a1a018c10c934f023a36cc04485a9042e1c4c39584df08ea371c68c8fa50225085e2d481710026373417382f3023e047417683d31b6637046dd83bb0036034c6de82f11b72123c10b820706663ed468680e7005e00b43b987b505120a3414d8241096a18243108dc71b86109424e8493007a1152247c26f26f910160b880131b9a0bc46dc8063023a36cc1798dc105da36ec1dd82e71b7a08649a780e701120ccc086802f0eca1d9c3a4907b02e6137c202447f80263734090811f2191004e9a78171023a36cc0448121023e0ccc67380131b7a0b9417082e31b8236ec6dc848f0eca17743138acf234e0d646868dbf08fe3f3c6e2447f9b72018c06484e70e5603cc6da841308fe41fc6e445dd82e2004c6de82e31b7204746d982e51b820b846dd83bb023e0f4c2ee8dc50c5228f22eec17101ce43fa247c11d1b6605c40098dbd05ca37041708dbb07760b8c6dc8207269e039c199810d005e1dcc3a4828d02e6198c202c5a907bf12d46e3401382e2039c090811f005e00b467380131b720f7c6e28651091e057c13043df823a36cc0b880131b720bbc6e082e91b760eec9a7821901120ccc2028d0d00be139c06587ad0bba36fc20183de8bbb047c090802d06ea430c130440582e2034c8bc4013a6ae08646e584e900250e0e10c86290eea4d6a009d34f00c604746d98089066641ec3df8731206203241c18dc50c52027c427801306ae12042a88166870705c40738121023e00bc673884883b704246da417183b6371c0b8811d024200bc20241db8c9637342ee8027004203240b880e901d60e0c6dc8063023a36cc0448333021a00b4271864d1b8a18a40848db50372032c42c874d1b96076c6dd464d82e2048408f802f19ce19347e7848e8c9b192c6e684e3004e0084064817101d203ac1c18db900c604746d98089066615446e581c50b56032c40385e08c9717740138021019205c407480eb070636e4031811d1b6602240908333021a00bc0168dcb038a10146e384e101961d345ff83b9053236ec42c86478c4e1a122eec027004203240b880e9070636e41aed35726f105c60b88dc1070636e408e811f0bba0d7432393571b7a469c68682711b7e0f448bb46478bba0d746dd84dd01aa05c46e083831b7204746d98333004e13b488a8dc51b9a372c31481c510b117760b88dc1070636e408e8db30242032412a8dcd09da13ac6e28dcb0b7e371c31485ab0bba343407a80f31b7a36d4208907f1b92125423f8c6c8bbb4d646da80f7234e36f2214c271233236fa1aec11d1b664d34275811d1b66022419984dd070636e403180cb0e9a0434016835c884f2ffc6e5435d9b96371c0edd0e117fd05c608e8db3023e043401683d502e20d743a6842709e6076c6e54427823a36cc017811f02420d743a683d5021a))) (q (q (ReplayFast.packedGroup 6 0x405c12f4291852206121b0c00d20e10bb60c28db2849b07240e590d2802703cc1ab805f001a03241268dbd05da36fc00983da85db09346de82e305ae022c9b780f306ae03241ba8db100263514712924d012220dc493401382160b8c06484dd1b2a436c0098dcc849b0b5c045936f01e6017c06482f7049a0c149b842918772474a126cdbd1b7e102413c81d907aa106c4e340dd89ce37241698219092a03746dd808b049a36e49ab88f2849b372424a905719e237041ba8db10aae071c99a40dd85a6086406e92890521075e24a84971b8a3eb46e1407980760b4c10c88f300f236e4388806b21160324169923f11e636ec6a48db881bb125447981d680cf18ec342406382c605842b1856906dd017603381051a1a09346de806300ba03746dc826f059e08641b086270c7637141768dc90dc2198418287030926370c3108db70406094482787111e090bb631d8dc50c4e019c0828d0d049a36f4277806300ba03746dc826f05da0f7a1b0c067020a34341268dbd09de018c02e80dd1b7209bc4e482ed0cbe1b846e440dd81a618f413183750f5636c2033c4ef0192037403342559b7649dc6d940dd849a36f4167825500c601746da8219001a03241b08dc90dc2197c313863b1b96371406e81bf013e15442ad903a86c3018c1268dbd04aa020c686805d1b6a0e4410c84ef05da01f438b875f043213bc064850311a2233c2f180e905e637040de92ae84ab13bc064825505234d5c6dc405d89de03249ac81091a1a0174137806784aa36e202ec3331b920864277805d06c236ec388829100cd0cce08484ef21950bb624b84951b86371431d8faa8523003482787632056189c1ab91091b620d7c4b18dc080bb4d646868109072213bc064809305da3ab4876806d00ba36c46e288ef1b92155c03e90e91a86371c66e86271fe611f2033cdb900ce0cca031cdbf049a36f42778063019a033c0698109020a36d468680671b720fcc6dd840526960b3c13c840904320a446e1803d22aa1d82148c2cf04320d5c7188db7041e09e402f8409001a01645e480331b8e10ac0468dc509be1e04398829b0f5e0f7414844059b7a36fc6da8d0d1b7210146d8800d019205821f9c24d1b7a36fc03181091b6a041468684ef00ce36e42028db1059e09e402f821907e510161ad883087e7022c00680c902c2372c1ab80dd037e421a1efcce9060b03746e5406781a64e22031cdbf1b7a13bc06480631b920f7c03380e9012636ec18293891b71019e6e4806700da34346e2849510fd0c166df826d1b920f7c10c84ef07e6413c1828711081236d41b0d35906c10fce3238762860b09b4167821906090f7e10c82cb05e60bb41788dc11b7636e41ac840304da40ac182c767209e1e0c3888305053a36dc02583619a1a01f424b84951b863714123c42b10cd018e27785031b7a08642f78dcb1b6a03740df83331b72018c13682470c4e1a1417982ed1b8236ec1ac885526c90cce064825585e218f475a4247881208640648063059e09b483782471b76343404982ed00ce03a2126c4ef19ce042c17381b789fe060c0858d0a830713fc2e5850282e30d5c1bf9187199e37020adc00d0192458a0abc2e302ae371412f8627019218f46e68d951eba03cc8c88db482af0b8c1f941238f3636ca089c1bf24f500860858cd6802700340148019005602546e384df1b8a18ec8c2400d82ae37149ae8dcb005a044c6dc800d05de49a40898db9001a0bbc0098db10392055c6e2855b004236cc199810d0246420c0458dbb024b0f246994123805a048a006c1131b7200b46e0815b001a08646de82e3024706dc313825e801b370409281571b8a04340098db102b634843a287c520ca044c6dc81c90ab600846d9812300c20ccc016908326ca00346dd848105d2189c13286d1071104960ab8dc5021a004c6d8815b1a421d143e29065022636e40e4855b00c20ccc092908326ca4e1a092c0211b66049467382191b7a0b8c8bd8627036d056e0898db902e236f410c8357002636c40e481571b8a156c0168261250e0972089c0131b62044c1af824d1b81044e0c18dbd02ae37140898dcd0c52056c0098db10392156c199810d036e4514841424d830636f408980131b620d5c1ad8dbf081a42720adc1571b8a004c6d8810d05c20b946dd8dc106be0d846904113830636f41738113004236cc017802d011602346dd815b1b8d044e0c18dbd05ce09540894183802636c40e481571b8a156c199810d0432060c68693591b6a0f7c6e69063005a022c6dd824d1c4d0f7e10c80131b6207240ab8dc50ab60ccc1c1c62926ae027a126c0211b66055c6e280131b6204341dc83c91b820d7c69090fd23a5060e10c80131b6207240ab8dc50ab600846d98333005e00b4137809f0c523734089808b011a36ec6e382ed02b713cc14c81830969044e0098db1066607240ab8dc50ab60434831409f8f863c1c24040218226027c6e68021004e032417390e3013e13bc6e64113813e373427781571b8a004c6d88dbd1b96156c10c81c10666022403084290e661ec401785e10b5216ac1ef409f822636e40098db1038202240ab8dc5066618a4273809f02b636f410c8383080a34341af847f1b81056e04f81571b8a044c6dc80131b620b841728dbb1b82081c1af815b1b95027e0ab8dc5022636e431480131b62) (ReplayFast.packedGroup 6 0x36f48298407199a36cc9b482a080bb08349224013800e042c1b090891a1a36f40098db904de01746e285670ad615b46e480790e22001c07580cf019a4224686800d19ce01f4782807503ae36dc01a8483201901e6401836100ba37146e585671b9236f40098db9059e42246868551000e03ac02f81091b6a06fc2f281131b8e176c2d48fe280bb36f40098db906c215446e582cf21123434137800709ca01740df81da80bb001c0758079013d004e6de8361000e03ac06690891a1a003406481610dae0dd41be8dbf04f2004c3889120802736f43d480c9001a05841ba8dbf06fe370420182d106ae372c12683e0800f01740038dc5211234340a980131b7209bc10c81230c4e3eb46e1803d01ba21443e840dd800e371427681230c4e122420f80dd1b8e3734064806d02e234749278dbb0cc60c1487284a0824703746e38dcd000e371427680c900da05c468e924f1b76198c0098db9040e0c140a982cf21123434137800d0ec61d943b987cf051a0ee427f84b7094616a40b7812282e303746e3808d000e3714276830500da054c0098db9059e4224686826f043203240e5885902e2085a0e5c153002636e4167821901ba371c04690891a1a017c18280071b8a09bc3138fad1086370a0b8c30502a6004c6dc82cf211234341378219001a0324427835702e103760038dc501ba10cc2768fd70ddd03760038dc5086613b4182806d211234340a980131b7209bc10c80c9249e36ec7d192250c4e072c3b1906f1b86413c01e87111a32125c6e4856702d1018e31d926e800f00340648007018e018a003c00d0192001c1ab90c107a60372116c4eb0395001e0098db900f24224686815304de0b3c129904f0e221db43e280dd043200340648075000e12042a8816302d30f4c6d840dd801a0324031c06322c6037203cc62900f103769ae8153002636e41678219070601e2031c06300f301746e6406382a6004c6dc8db1059e086427388f90705004e11682e91b76022c1778dc105e2373416581532112343467380131b8a190c8669193244a10dc6e384e30cc6018c6788357125e0db41be8dbf1b62071c38440639b760bdc8448d0d1b6e0b0413a82d68027004c386822d05d236ec1788dcd0cc6004c03182ef1b82039c06c815304320bdc8448d0d01ba095c6db877100f2101c0b48db484af083402c862119e21974121820b864a0ea41a740dd80d64224686800d19ce09d413c8db71b7e083467883770511004e8448d0d1b86124c031822d05d236ec0a982f7002633c456f8db6802742246868dc3092600f4031822d05e2373427382e91b76022c1778dc10596039c0a980131b6a095c13a82791b6e36fc06e86e10bde082c27e4257843242246868dad049a372a031c22d05e2373427382e91b76022c1778dc10596039c06c806b02a608648448d0d0c4e190431b825b04ae0a2c6e381cb1b8600f4210849300c6476a145cdcd09ce36ec04582f721123434331842500c62bec59184931b860a2c6db82c105af0a74573428b84324224686805f001a339c02c8621248a0a241218241064e36fc14d8b0308060f643c040638c4e139c10c90891a1a017c00680c919ce09d413c8db71b7e0a246e18493176211ec6e487bf00c641ec0e38db0851301643109147248908b603580c920d6371c144822d1b890a2603580c909da03a40158643232508b66e58153001a032402e8dcd045a0b4c21284df011a08648448d0d00be0034064907b0e621efc3d78289107e12046d8935f06ea0dfc1ab8dbf1b82100c1f0428985a608648448d0d00be479438886271e3908b612681c9218105c61af90c082a736f40a984ed00ba3734064806d21ba36ec16c818312fe12dc1718171098e133c6e38dc309c6198c21184a10faa202433f415385c6339c6e2815300ba373427f8183040608b418984b709ce422468682e11b7605c426384cf1b8e370c33184930942437c23d422d884a10849aa8dc6840713fc0c18fba8397130c27f4169a112343424a85030bde37220adc2e10e59054e6e280e702a60c5c171815b1b72422468681691b6a03cc26e80e100be0034064805d09d642b46e68dcb1b8e06fc046907b0f7e4a0c41f8551207505a620090891a1a104c2088dbf1b8209c416d83591c5a1da43d68dcb03960f820add0d70dce4cdc31e8dcd21ae0a6c17184dd01ce13ac6e5815b1b8d054e6e280e702a60c4c26e80e72112343402f800d01920a6c0b8831705620aec6dd8db70116081413582771b7236fc7d9840d1b6a06d46e080f3037a004c16b873119ea42643bb816905120bb20b8cce70dd1054e6e282e309ba039c8448d0d00ba13ac6e683131b96371c0a9803d0076370c6db8621057644dc33041538536056c6dc81531b6e19f46dd8663103d054e94981530405056e212815b09021ef43e087731fa61eb41168357049a05c49b6422da1323d241834171849a05c41bf82df1b81056e2ad815a84070a6c94982030eca08b43b986090cc20a2c89b82b11b75056e0ad8db085c70b8c6dc862706161cfc6e686291b8a48944bf8fad09da0c440c191bc87b7182432d430b85c636e4313830b22e60c4c6e680e70c5237147d5865b244a25fc0c1866d09b50c2e1718db90616189c064805d1b9a18a46e284ed106e00ac24442e38c4e0b8c597928906260b1c337865a86df)) (q (ReplayFast.packedGroup 6 0x1d8e28a922c8e9738740fb85f08e8714547d7922c8e831bb439fc6f1085217c239aca8b137a04ac509473181de028a381c703149d1cb652a89db073e284238ccc15159604ac5c6470f9ea21532386caad14aa07744dd46458c8a16da384cfdd06811c0e4ea839f14151a7e352869f0d5614da271c1b909c510a608484288e0306e46cb428b807a0a2a349c3ad1bc51a3e35991108cff022c8f4467d8b82398a2ecc02d0bb1199e80192b4802f182400b41778c1205da32ec4df1a9511ee2e4847a8ca3042c8ba464f8b9e2e9a326c5c11955192e076903c8a0313ac28046478aa635a2320c1911a4918c62e1898483af067c0eb462d8a2a3aa20c6c1d3031918a607f92a68bc3083c43045dd86622e222edc6c71af9176600d8ba087370e6c3494505872e14122b6c4ed07c115a667f8bc089eb015480644e381de485a252c141028a015c66a448f8382450223fc3c901a2034c5ee8bf9022e49fa177c2ef04c511f670b817a88f7166c2a4447582524d02220c5150add10de2fa862c885313bc00344279c3a13fa204c12b0a6910163068f0307b90e6e20285870735101652d858114b9100e4ae8a8f15010fce2e7854687c317bc7e842a380ae439a14fc2a3053e374a1efd31323390f7618f834086df0e241c582ef06dd0f661d4918a87a7187432d4383875a0d3435286e287031274347866486ff0fb4091437d864a2ea21bbc39913f90dd64cc8a4286db06ec0f04361863e1f821afc63d1d2d0d7636683598d021bb2182c06d17210ba6174830516550a8e04b829f1cfa0a8c745430b94320e645214041806e01040218d6c861346742434307803a00b40a1430596320ba42248b2085e304e4099889085db015c8ad42e9962e2c62171c9b7150a04ac50642d789ca17942a9847925ea1642167c6cd0de10a8689386f081871ef43898479018601da148ce99216645f2146c4e10bca1762145c4971a124214429428982221cd212fc5e515350966270925484af06c402781ae84ab015402881b284a7023446e425181a60ffa127c11b1cc109362768570843347b4387862c842f199c94d83bc840b261c11b805c83b7045c0c341d7822e07340c341cb809e02da0b8c23700eb1b9c03a816fa43a0d4a0b4c16902de35641358ed682df09d41338d5682d33b446aa826f1d9d0566016801b0481055e22f885682a73c6470241258ce20b22091c325074e105420b90ef070d03761f6917c819f0cb461940c98d624b52063c4770c610316071825e813f1abc365900f1f0e0e2420a8441167a2fb203ec67109fd01e618f822b23420a0c4548195068101d622d84630a8a2d3202ec66f0c49004e11a813f06a5003607f80b48017354c760826b1d7100261a683550232013c0d580b70b9e050a003c2f324e500160ea8bb4800703f4157926c8003000406e84a51b790006003800302120002001c0dd1b7a4224686826f000a36e2000c0012112002c6e38db526ba37140098db11a1a00246dc80030e221cec8278fcb244a1544313936b1065002e2708dca800736d40048db9002636c48448d0d01ba001c6de800126ba3714075807500f2000c6e18fad10d6189c2a891bb1fa620ca004c009000e034c73390891a1a03746de8009000e03ac06980c91e0a1c4438c908b0f0e00346dd8cdf00163702006c00900024d746e286431f11001606e8dbd00024224686800526a100260008357001236e40098db1000e42246868109021636d44188dbc80130d5c9ae8dc5018e004c6d8800701d6422468680051b6e042c6de8f050e221cec0ac855121990016106800701a6097c822863d04b23712000c007019e03348448d0d001a339c00480011b72001403e837106f20e046df827904ee36f46db820d00ba055c6e1407d800e422468690251b6e09d49bc400580fa0012005c205214d001600480011b7200140098db1000e03ac8448d0d00be4164001803b20be36dc1ab809e800b022c0448dbb024a36ca000c00b0012004c6d8800701d603746de80c50802000438887170e32048c3af87871b6a0c240dd91028003002c00380eb2112343403a807d00020012091d04f0e76004c6d8800721123434006840f03de36fc6c8915904a903160058009002636c406283d3000901f60098168800b03746de800b002636c400380eb01aa4224686805f0e5241ec82c8b550e221d9c002855100fa094423b8627091a3712062c0131b62001c07590891a1a022c04480c51b7636cc380876a81bb042c003400b86ba001a004c00726f200248448d0d001609d413780dd1b6e08346dc400b800e03ac8448d0d002636c46e081c700164b946dc400b80124224686800b007636dc04fc20d000e034c12e400b802636c46e081c72112343402f800701d6002c82c4079a112343401e809e801700246e080131b62001c069808b0002002c6dd80791b6e083c06e809f0e22413c09187df1b71048e1af824e81bb001c06990891a1a09bc12e8db8813f001c075908900ea343203cc009002636c46e090891a1a09d403c8db906be233203cd37f00133704003937900f202246d9800906ae004c6d881c7000e4224686800d019204246da840720da42943a1818f0f5e0a4203cc357002636c40e3800701d64224686805f0e5241ec3ac9065002636c40e3800701d64224686805f001a0324084810b1b6a) (q (ReplayFast.packedGroup 6 0x17044098a5d089e1b1437883f11a7217047ba8edf0fce1f744a485bb235a24c438e4949893612ea498c391075a27241b089fe8e3b01ac010905c8df30e0412a8b910df2317c6138bb118ae19f42bd859918d214248578c848df32e441c08255170a19f42bd859917421bf460d8c1f0a1242bc6124381924a09545c0871d12621be46448c7b00d626345ea8321129a13e41c08b1d190617d427b8ca51952080c37986a316ce19d4766816b253a321a498c6f90dea1c745c0892504aa24dc035898d17a60c844a484f907022c7464085f509ee32a465282030d461bcc5b28ecd0cea05ac94e8c848e3b4af438e893118f63222498c71d0dea24da38ec6f91702095433e857b0e3a315c644868b12fa42e4498497d931a2f4c1ce8b248e3b095437c867d17021bd462c871d0af617044be8e6d0cea321c48390af0936141c2db497d931a17044be467d8b822cf421386a30cf92c7603586cd06ba32a24c9c2791aed24965d38c031816249412a8c0f171a264c60084cb17692a3e338913693272ed436289250b82204c59e8c050af614248578c0c870301ac34c869d0c9a13e4654437f94861bfc53042eb8532389c17586ee84ab296c5348a5f070219841ba8bf9146209541bf8bcb1f7215ec4c989e513fe26a45bf812b0eee0f724c9ce6b163a48021bfc3810cc20dd45fc825506fe298a409c06b0b3232c21bfc3ab06fe286437d8b9f163e4a6463b437f8756217c2654255870219841ba8bf91462298c362837f0de20f5412a8b61179e0c846378283077a1e843e68993252d09561d686c506fe1bc41ea82551796142c45f8a19064229744d48a670d8605b42fb88130f423dca12ac50b075a1b141bf885f0de20f547dc857b0996167c5ff83210df62d8c63b82831ed60ef421f87a104aa1f945474bff8df62f42265c6c5163a1bc212ac06b25d6174c37883f1069e0d5435483290656492412a80331fe206cc65284cb06d224ca5fdc6fb18e92fe61c086610ce21abc7c88bcb8df629825dac6fb1811237646e929697631bfc63c4b858df62ec25c1d2391fd2082a58ec06b07de0fc434b4ad18ce202cc16348dd91ba20624c9c227163924f624e8906870329641c08a5e8caf047c817438194c6195c4c986c514ce17dc4a2893d18be1bf460e86fb18ba196c5c18ad102da0e04283850f18b641842cc863b0add0e061c08f8f0cea20048028cf70f4e0f547b98bca970701ac1ae86c5123219cc6508bb4932730346058c03180e2516227849d2622241a32bcb85257a195c3668b81128a31c46428739893a113c39c494597062e042278bc9093a25144c94bc98dea321a39cc739120d2ed645d80d119512ec637e8c20975300b49964ba7981e1bd46084ba18dfa30725c8cc7d0dfa308a5c6cc0f0dfa2fea5c4c0ff09fd2e1662c86f518ad2e0e37a8c72970331fc37a8c7c8e3b318438e8c7e96ff27fc1158a62866b0cd4193814096ab1b142e1859b16792d1e0ee8a60967b01ac69c8740965747bc35185c11a6216da4bec5a30d9e48ac4a8897c964330e40da4b1780d6023c0a480331f162bee22b83f292d30f240c4491b80d604e45bf48df8216436a459c11502c522ae5c181628c5717ec31548a7a46e06d2451c42108a52276336888b8b964a3a442c31d067d21fe57d835290f704f44b486ab20a10f5e09e89690d561522124c32104920f5c1b24871962e0d4a070ce3f1a5609ac71a40df8d6601b62e486e880d74adc64c839110f601ac37a88de80d732641c8806b10f64acc438406b916632641c888bf11160d5c64c83911f72166c2bd887f110a14240358655113a4404453406b99320e4445588bf01c2037c036806b257e228c96388a70d0a19dc7a0409d813a0aaa46fc8df25660e7448d4b19864e1f0a58bc6ab19b52c562e19212960709ac742487b90f622aa57dc6ab0a992b7e3378c46959f02cc09240bf817e01da565c13d20a21aac1a7487b8dfa21ea547c1292011262e6c48da31b1926161368d6692bb196c4a7c6c70dc51dfe13a8d7a80f3203c40c879d0efe1e4c03c49378dee31e2497c2eb0d3d249e78486e11e2123e62e8854e91df23bc4a748f38122351a477cde9032e06446ec48dd8efe0a92468ccd11c12328a467c09d00011c26204812b0e111be637c8c270dea30a237cc6f90dfa3222466c087011a37921e5c3cb0f35218637b8cc68bbf064c2ef485985fa0c0c5c248558b92153a428cf8b0a99213e4978b8090871bd46094841829a06ec73c81c91d650c065a38aeb06022c5241fd18701ce1eaa41bc4d723bd20c622584ba903f161c54b41c78c8230f43b041c3838607040dd81c71d55070e40f81b9038639ca40fce711cd116062c08a88901313cc25748078aaa123a401c1d5078e4c5a3f0c0f500be0b4c27390588fab042c8b984ef04051f4e06880e50a05183e2fa82290c1d1f1e85886da8f870fa41e547bf937604ac50847af8f5e06b23dec1ad036a171c5ee47b19faa123a3b0c0390ec11ebe952818c8f5b022c166907a8f57042c281476f8b0a29aa13ec76f04f91ea62bf8fef0f8e12623c3c0d501ca07da3c1c3fb19711e068fe86a719c91dde7ee90088eeb1bec3964773803245aa3b8c5fd00b91db604782c086c308a41b047698ed21d723b5c0890b5613848da4769a0ca123a3b3c0ed229d1d9653f812b140d) (ReplayFast.packedGroup 6 0x316a6d5cdab148d3706130801d1f4d36fe09d8135130d1a7e34f82c28f7f1efc5444d45a5c229e43158a7482eb05940b3811f02e933366728e19199a11ca009c8e5040a01743548012999f26d474f8a4e970303b45c041578d56055a63ec6a118f9306e1f48c1a8d0f174c34347438b2a1d0a5a8cb5110f525a63528d4490f7400c43d492f8a7a333a466c1d512d10f5e2e883d686d31b3c1b445d9805e1762327c08911990f161e2892e87571464327409f8756027a10cc6c1043136f602f905884a701941294d23864a386a0f3c0f303cd2ce695c8b389703010c691428d837e0a3216dc0f71ff5003e16d800e80d34ae40344171917205c2102c8b904092ca695c8b288c571afc31545f997023592222c4450bf2182a6ddc05722cd36e674c8cb302c92d468018b5083c73de47ab81e31ddd36c636986a91b622dc2654d1b11d6232a26a2c6ab1a8a3b32236c05708d936de226844b14d932663668c989b6b1ad4009932a8d031a045d34afd8dea2bf25ebc44d17ad02be057805a91a31b644684c99912232626d9c58d151136c6241865296a74a3428e8b529b5b1aac327815696c7120c6be415786522cf40ab8b7087ef0fe41fb8b629b4749443784d9783e6173461d8117036135261198bce92eb0c844ba487b827a21ec828823b1a91336e3018932978f28ac1ce89da8633335c15c83189627059474c851b19b52bf657e8b13073a2f1a47bc8f70d592c2e37e8b0a8b03160454b4cb78d9a193256ac6f515a92efe65b8418894b045c2524bb38dee2eca4b1d17d12c641825c3c31d177d1aee5c38ddb1bbe3a9a35cc6b90d75365640181d51b23052c1a74d419a822702654cca90a3a05f48334d7d8a3e15ba6b4c6ab0add35961a6835502722dc26abc91b16e20d3a6aac34d069e05646ea4d5381c60a4c6a94bcf86522f3a6a9c3e712592f9e19089488d771aec35e8be69a974bbc25f46458b821912662ccc50585191635086449a9308cc58f4bcb86422f2a6a3c6712345351640186f08b1f163c5564d3188b60ca459e4c338d6630ca692c0ff1e7534863588d1d8cda3e4268ccb2102f20a82686c5211649342e02b81429a0f05140004cffa2fa13e45c84ce996f630ea4a9c84b175d0e064a9838099cf07cc0bd4cdf8b921692322c6a70c8a1bb266ec9150285335e02880550369242648491be99a341cc5744ccf823630d2666c5ff0c022cf21c7c6a1071d23462c788d0998b3cec1624cc18da20ff43784cb18b821ba2657c031003e0902656c01b017132a628e8b9a994b0c941d3838898ff31fc1c54c99963e1ab2578d15315e1322635986ac990f1acc28b86ac99071bdc1db4c8187f603a263fc32506e6058c08a834e8b0f161c4e74b3d827e2cf2492c32d124a0f3263ec6a70c9215e263dce2f0a9131e6276830898ef045c0c54ad58dee2b5259ec137006519362e08b3c895716dc32684ab1dd531d65f6838e98e71a0c34080e890c31bd44304c6f822a0e2a2eec5dd177531b6127911e98c3147c5a94c5b822e050a3b1c5950ec531662e58ff6989f172c37c4c3d86420a0c5e54c3984360a5a454d19d10911f361cf89fe80f317dc03c466b8baa143c73746118bee1e843d187cd0efa209430888a9097219aa387cf8d030e076c387407980f218325e5c49d0a1e05b474a85b286af016458f425594d22f2c61c835704aa0dd433085c90b363ee461e88af17fd30f61f492b917fd30e65348bcb04aa0dd4330859b201e2862619c51516a530a6355922c8e7f1cfc3764c278d9a2244356454d8a9a21fc28d8519046a08bc0194c2581a646a2611c63d0c66498a15ec3e9057a0adc96181a1079d308620788fe983b174490c85490a3606ca606cc0d0de1306e1f6931517212d9e5fa8b670dea2d92609c6850de52c865ee86f086b31b3c1ac41b3964206ca608c41d07da0eca606c63117b9302e3cd81b0981348845ee81b0980f0ecc82e4c03862e0b02600c13d17c52ffe362873f1ee92fee15080050de12fe64bb80e901fe472a5eac1d525952f464a689a884ab09541ba83e911fe19825e7c30706a5214637a8c6880d701ac42848f380d623ca39fc06b0e7d213e035884e89eb01ac27a442980d610a20b8c06b02e108160358204849f01ac127489180d622425a9c06b16a50bc603582f080eb01ac03a4bb580d641aa5d8c06b248900860358020800f01ac0034b9980d62e624c3c06b130d2e9e0358ca8974301ac7b74b9f80d63ab2594c06b16512ce60358b3891ab01ac46a4b9780d633025c8c06b19492e360358cac970b01ac7004b8180d62e5a1bec06b06f90f9603583e4931f01ac4c74b7180d62dc25a8c06b16a11a5e0358696969b01ac5a6432f80d60cba45dc06b11752dfe035924e96c701ac92f4b6180d6478a4bbc06b12ed2c960358fa081d301ac074403380d600ca58fc06b1f152976413881c92fb0fe447f494d825627fa3a0c06b0d8a16643a0492597da0e2237cc671251d1a1e7dd801680473b3401185ba870314748be8b9b20e90956534838104aa1be42e28375151e132c4928bfb0df61b145b18c770bee0a0c37883d507da2f4419083bd042e1e8c343877d054a089c58f44cb9a72132a4a4c283042d204e1b98e748df31be453086fb14d11be637c8381124a09544098a5a926346b42dd48138cfa15ec5318a591a72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198432f83bd07223ad4214c34d0d4a1aac1aa85fd0d6a459c55b8019003e015c7d18dd91ce2107420a842914e13ad6441865f0cc217f41de8391046e3ad46e18a7910be324c20e8ecb83ea2c7275cd19d04260c2275ac8831d5529e635a8a789d57198411b91a51ce2039c44e87aa9d4f227432d488391063a9c755865a9d6709e413b82711df13ab64b885ef0b3d3aae1de839107062adc2cf889d111739c44454ea791060e0c1de859f1d4e3a7c754c39106aa459c00c83830b3e1ad41ae8b8d0faa1072753c3bd07220d548b3801f23160e0c2cf834d0d521a9435586b51d3e3a16897835d0bb5220e1de83911d0a1b1c44186e30b3e222e2f7841c91070ef47428f7505ce0e4436386e30b3e469432a86c705760c34947888b0b821a04450888911061ce444a4e9f8bde25c274ac6b5204a18dc70389151a453a2e3408e6c9d0b0ef435a865b046e187c7428e8912e2041c18980e31f6207e2744c2e506261b1406a8ea49d0b0e4435a841d1f7236be2cf85eb0dd130a601c80370001198e6c18daf0cc636a25f3c0f303c921fe02b805906a9052e1de814b17ce21fc6148e2f0af617242a7834b027e48b428c86a70d46277471883a70cbe19849a48dd924823e8c7388ff71cea27dc6898b9f24f139d62bd8497092a3d5413a8f149c5f17246ddcdbb0cc121fe1de814b17ce21fc6144ce1874e35fc457487f8b920e9c35a865f0cc217f47178e670026376443f8ff719c20d1c7388e750d46146429c89f717ea2e7c7d19278973f2e7c2f84e758d9a1ab2738c10b2355399e2e4861f251d38c66e7804b203a21fa717c5c91b7718749474c2997ce172494786b50cbe1984614889d0c3e18542f7834d083a105c35586a50faa25fc53841578a86115c0ab4aaf955e160c54c4b4d874e2d3490788ae97d3373c025835497cf198427d88c38cda468a447cdcf009640741a986ab0a950f4e07388c282970f4c0a5888e918703547ec88c2911f263447f83d525ee095432a888f14d10f4e2cd83d282970eb435a814b0dc61a8c7188fb69553408c84c834d17d20d5247dc6b51afe0c9c335cbe30c0636ea0a5c3ad1d0a052a302c63b1ee9052e0a583ad131a1b1497b8ca50cb61bc471783d507de2f9c302866b0d0a03547ec88fa887b10f45b8466b9ee211dc10b46058cee085e37d8aa882972a5c1d6898d0d8a4bdc4dd8aad145628fc37886c307e2085c32a8ab30bee3dd433a814b0cd62a8a301c6a90c0618146a2cb3d069d085e1ea865b1c5e085a652d26f1ee9085e5158a3f13ea2ae419082830bf64c4410b43bd877a15ec1cd899d875a3ee21dece89077a26745354a799c0e348c36a8914933b3a241de85a30cbe32dc3308d21133a2a2a4f8ce750de1267654c8a7b154a1124970849d25f50ef653c8ca525ee1b141de82550caa1bc41ea888f94ca28644e48e7114610ef653c8e95077a0eb436292f7194a26bc44786f107aa27c432a835d15222e344ce81291ccd27c632d8ab717cd0ef628486c5075a4bdc6529101077a19541ae88a1174e07d474543bd8cb61bc455b8d2107aa27c41de8a27185e286a4f8ca33185e28f21dec32113e20a0c1de8d450f4127c64df8e7113e135163f2880d1a892f9e54989e9143e28dc2fd867717cd3a5674a8a78804717040114e958d8a4bdc6528a1d146a1bc41ea89cd1d2a2a0c32a8e7115093a5636283ad11121bc4304865b06ba2e9c5c68e8b821610724cec44d1e26267253cca6915122a5c65292f70a1228fc51583210d86440455986551a422ae49738a789d133a241d68ac1075a4c1a744c59f1d123ee49834e899f722b02742c35d1cf139f628493289cf31eac739cde7083939c62fd86770431399e4b88e67083939be1a6834f00aa07fa324c649071539a6173868498ab315455e4e6797c60d546ca907d169d398e19986ec9b03113498e8d8094a7294c2608abe9853187c30e8c290699398671786608983130455e4e3f8c3e196a718d1fd09f538be95d854302e136ee29c86ac8983130462ac6fb15552ade95d82371b760d52260c3ad09823ee21e9c3ad0dc61b1c35185c9245a0f4c94744c18b362a1c2608c55075a22fc54a8a6714ee30bc55b4d9188921ea262acd210cb513062cd8a870caa2ac41d686550b3638bc2328ca518aa17bc20e84171dca469c1f483f1253e364c6c88f2b1d9626e453b89d9032609ac2604e2f8b3632946f4c5cb0d8e1ad47dd835d25ee217c27c8ba6994b0eb435a8e07064a1b2c691830702360454652838b0d5a317e31b8bb6985f112423b87a891a338244688c5e80d701ac2394c0d8a363032035ce1908ba173c3368c2f192a014403590cf001913ce66086d10b823ba4376893109e612bc0118897805e06120a5c631112e126c0a58de9120d16762ce8f309c5b023c06680d9062e0b12712c5c10be105be804884b025210fc0b74d91a372364270dc66f0d624b02700cc2f10fe118c5a64de9887e2c525d5c9690d59182e2fb860b17561c2a6f2c5f72065378e22e8b1482e305c445c823700264844617846316e1377e1e8932503b5376e22c8b709bb319b4974415782ae0d3a6d9cdb314d137561148f809ba717f43474dcd8b4e15ba6e5c5a71ad13726565900308b617e26e3c6fd15650b1e1638e890591371604190411b9e4cca6e1cd49064e3f345f191570476) (ReplayFast.packedGroup 6 0x1a8c0188ccd0296197c9a4801d24820ca47d18ff709f639c42c2821516cd161610f8b9f0ca5115e00483ad0cbe074433082330206007422b414b801207441d6814b046619820a5c10300120744018801d169a052c2a283ad1b7515361d68e2e88c72e445df414b83a20ca4018801d00120eb41d381030cc2197c9749349199a1b9c05e814b08c633542a384b30b0a0854321835f1fee39c47c683d10a9a180c73a8d132035180e5fa86031b42360c3318da91a3e2da46b846039eaa09d447a89f28a9b15345fa8ae715862b622c2c009075a4ba4373810308c6151c0e880310cc2333432f86150652087c7d186a30ca63fdc5cf84fa88c700241d6810303a2007432f845780622d3419486b50a7245720e8c0090206115c0e8445b91de09ac35d445799c20eb433084630c42116c59e8b4c83a3040c0e888e5001233841d686b50cc2197c97486e71c0204fc1a38c98829700241c884010296294a0e8c009069633841d681030cc208ec7338b1f0b4a152a04ac87f012a10b4301400983a238141aa8103001223ec1a6876f1a6216142e4928f027e0ca430184570ce51dbe0e885850ede1074081834d0d562e2a3b7c0090b0a0744081834d0d5648b42f7876e8a1b1ad4554912f0829074600481030a1a01644a788fb03a2002408185850a1a016442b86b51f6d253e2868621020600242c2850d00b2215c91c866090af17242a18e07069e23ec5b88157251e116c339450d8206161442b850c91f735fc42f450da45a1a8c37185c90a1a4a3a42bc585001217bc20e876f882e161e17291a48b0b00241e98e78894f16143b7438387e6386458f41d18466116c30140098206074400485c90192129c1c18660801307440818aaf069a0ca435286ab1f9a1ad464b800905860f1429b8b2d083500261a68355027e1aa4186930f0012339454786608a9b161c4ee44438dea2f1a0e8c1d1046e196a0e8c1030886074411a822f012a180c2168b1f245a129e2cd8e6083a3110c081822f046a0254301842d094e040c1178235012a180c2168b1f10ae169447d8a79082a0744373854c90af33541f984b11fb21072301cb711a89129e1178235012a2c7c2538b150a96215c25892f10b49129e186822f012a2cf425384fa888708dc08186030886253a301cb750c062abe33884fa8c07040c35a806d155d153611a822f0d6a07e406686030a9a2c7c1a485470d5a1b1c2d24b8b8bde48b2557c22f11f608dc4a7c94f0cc123ee08185a514f21b1c20a8b2d1fb207445b082c511f612b22c2c585155d2dd608182bb061a41f411b86610d8e1b8c2cd84fb0a06173c26d80db02ad2cd66bc84911aed2b165eb8bd895433ad44ee4a79875a10724ced0991c5610623bfc77f25a235c41378f108eff3c9c3bf8f0092e3015c235488b80aa084435684f50bfe09021dec621077913065dc84c104da09c46c644c19af609e47934451990635ea214cf4f1e9a124c6c3416f9e46124c7924103885241040b7818117d2373c025901d01060eb41a9920f179e4ba406980d10202040c2d18661053219bc8dc8ac4885305bc20084510982222c1c186610852197a445c99d098205bc0c084011116198432f823b046e18644b88451872211445294971913a02f44b886b51b86217c1ae86cd0de233746ca8b8d0e0e26e24cec16f11162afc37b8aaa92e30e9c53c488b89822672441cbc9190913062d1859f075a2a842608ea71115130655088830b460eb41aa9167003e0d343548e050b3e13044b8841503ea2aa45ba4aa18b460eb455b865b11fe130644185a3075a0d548b3801f069a1a9435486ab1c0a05bc26086b51d523a12441c8830b46167c550861f0caa3a7c2d183ad0d6a3a246d7841c9543168c1d68c7f11061b7455082211aaa2cd432d4b75862645cc07385da966b168c2cf857b02de25a46f48a7695430eb47038153064a0e2c1c48307048219545db48838b460eb455b82550b460eb455b859f0d6a2a844418f9308c92a8675685a29107168c97b888294ef2a1c5588aa1264629da441c59f0bde168c1d68d9502de130455b86dd0cb6220c1cd823518fe107483e8b3513722a1c4ec8ab114521aec226827125b12cd61868143004e3a2a441cc7f064a220c74a8388877b2e2c235439ba046409420a416f82de41041de86d90736168c6e7804b1f4e020c9078bcf0036034c068810102060a640c2870705822fd48b44b19805e007c0a1416f877a1b6432f931f077a2cd41c886d90736235c42387e31796197c4a085a3113a32dc36686b5163217f46a484d716ea18747f588a5197e062c0b7840f059d05be38389ad02de26c25bac65f0b461b3467092e90dce1cfa26bc05d0cde135c374469f9fda2dd226bcc9700a6135c41b930f232a034c34f4b19966a33841de86d90cbe2f2c76583bd0db20e6c59a834b0b462f2c4a0861f251e170411b889d047602f431084011d563fdc20c90571fce2ef458c8188977b1c1c5de89a9135a11244d54eb58dea276a668cf5504de320e79c84931e792cd61de89410db2197c21483bd12821ad430f8b351f622f2a596c0d316592f2e1de8b378db2320c32f4b35883a0ef436c8eaa965b038c0fc4ac38dea334459a8b3715862c145e58b2c9b7310c434b867298ff36e41928e6e94e313b43d54883864a1b541c383eb064a1b5463f43bd9106)) (q (ReplayFast.packedGroup 6 0x4e0a5800b06aa0c140648ab70a8a004a182c0ab0016002417ac8bf0cc1052e005834d0d4a1aac1aa80ab001222fc0a5841d222615e432f863b20c200220a5c00b0156002445f8661113a39c2058c595223502ae00580090d6a052c36490190156381c0a98325060e33747378c3f18be0e2a055c00b029602c40049019156e0f4c05586c911fe0fbc75240b18cb602ae00580090296406435a82f501560d3c1a68307046a226c30a40ab89f6052c004800b05ea19c41938329015608d40588c968157002436486ab0a1a0bd444d8329064e1b246d88e2701561a0217ac65520323554355832b11fe0fc40b086050a61052e0a58e0502ae00240a581531c0e381427d800b0dae0c9435a82f50d6a145409b821111163864120414b8cbe226c182800b0012120c0a58355069e0cac324414b80120c1427d814b00aa0d24330854d8d6a1532324cb250cc1052e005834d0296376433043d7a1b21eaa182c3d7060a197a1ebcd7f10be22e4330430580120c140058649069e0d3402a830707ad192600486d31b9505c60b88b4e87af1b4c1278dcc860b13ec32f8009060a198490683491ba50c16666866085eb169c66e8e6f1f850a7e19286b519ba39bc324420587ae15ca0b8cd1104e21aea0abc2370cc1052e43f830480b7444c65981608017016c0058e2302e1016e005805b02e2052c2e680c91ce1052e0058171029608141d685a702ad08165a88623188d055e00483ad19c2002c0b8805b0296055c2098621241e0d4c3528d69060a014c3d78c4282af1ad4099813d02720d1c65a8c610cbd052e1d6805b02e239c411b934880b7002c35a817100b6052c30e88e88297016c0b8862100b605c40058ce1075a0e9c0048b511fd6169c0a5920f06a61a946b4830500a6055c04a414b96a24aa47f586b502720d1c4c38c6d0cbd016e0b8800b074e0024102805b03e6173484881af01922f5438e920f06a61a94654924880b705c467083ad00121ad402d8345053d016e0b8800b10f60eb47e085a7040a338400486b5241e0d4c32f86ab0d4a0cac19493491ad230e432184850906219c019805b0296106417a81e916c10816005817119c204cc09c834b130e081431286e709f6002c84881f3068e04cc35a800902720eb432f8b53260204cc09c8c088e3b0d2c8e78c3a8cc749240d644d79566113454444ad8a8632fa03ac4951a29002e67083ad00121ad4005834509ad002e67083ad001205c4331835300ea0ca425683ad001605c43318ce100ea0d4c38e85a70ed21ad430e84308ed31aa402e8e708e3b002c33183530d4a00244bf8d6888b7116c688466382e233841d68009068e198c5e7871d095b22742d384ac8e3b05c400483ad00160d1c3318cbf269239c2331cdd30cbd18563698143049e337408a86350af1180e3698fdf0add169635a8ea1261234322c2c4971a21153611985fd0499002e005834519c20eb400486b509af05c414fc23b0466186414f44cb849626da14fc65f049b30b463080328263043c0988bc08017132c0b8889d02e2132c67083ad074e002435a824d0b2a2f3c32f86d30bfa002c1a9920f0d560cac26b8297053e103c0fa81ed221215e431d86430a5f12142c2429f801600241d6865f06a61aac1958419205e14c431d906083a3349c1338d28801705c41d684cb049a197c2fe80090da616545e783a707221ad40948347197e4d243568cdd1ba2141c28e8563009e074463b85ef052e16542a88401133a40e42bd800b13ee235c42387e30a5e20e2005c5e31a260a7c4208aa102d214fc2498be70ed2002a126c3a7001209341a9832b02ae00241a9832b083240bc621424d899600241d381710a9a0eb432f85fd197e189437385f103ea444c126454d801215343b1424d849a13fa2c2c2f501d1132e67083ad001213ec0b88ccd0b4e2f3c256c6b51bb211642308b7100660d4c08a8fc3185a197a1ebc0e5207d0c66017846a80eb01d47004171875a19820abd1091885052e35286ab24ae1dfc1eb40958f7a1062004c009029605c404a83ad02ae167c18c920120ba0b948518009029605c404a83ad02ae167c82e85d324020b9473581f30362129e0ea869686330eb4900905d05ca39ac6b28fcd069a00c42568ad106323fd4189431983aa132c9244157a006055c5654095801205c41d68095094e41742e681f306aa0c6461d44a7801204e40b88095075a480482e8e6b03e6246491b91e103aa1c747ba4095801205c41d6814b0b3e174409e8acb132e37246008f51227a025494784a703de41e431881b2894f17441d6813d251e2b2c43f88a714f105c6004814b0b4604f42d28c3b0cc221ec0b88b7a829700244b6814b08af388c27d414b82960eb44ae43d7921a27721abc10308ca1dcc89e813d07ae0d5c2a4429592da13ea10fc9db0df6274a10ac3091d72039c14a821e829700244b6800909f6174c330866d251d040e2e885d308c900260818009075a052c4478cdf1c61074619391571aa6076a0a5c14b03a200c400e8009075a040c35a8661046618745a685450dd1052e0a5810300120e9c0e8832900620eb4330865f04664d2466686010c4a1b9c441845719aa151c3518603094e297c7d18ff71f1a161410a83d114d628c437a8bd318ae2d945698c3d18d1180e0e88009075a198430082330c4a1b9c08184570a8e) (ReplayFast.packedGroup 6 0x19145d543a3a59a0e8c75a436f86de39622a4c54918f641a42a345ad8c1216b21c1c45d07051ef61ca8dd48f3f146457d476f92fa15323b5d2ff0a991d9636a8c228da7013c58b41c5838a1daa308c22b0c2111fe23f88cc8d7b225c77546a1836206d408b8bdc8d1b3cfc376458d8b1a160233ec0ad1281180636c854d259916be18e831f15f1083673585cd09560832158cc4707c60ac491a45ad889609521b7c6f50f7d057e0af836e8b1f0cb463a83cc815b02b448f45358a6a212c2c5c7651361110e29f87ab1add0e763538dbf20a10e6e65681aa86cf07cc2e68956815b263405641ab83e617346cb8c0a815b1aec4b280ac824f1a8c60640ad815a1bd451540ad824e02b44864127824e0e742bd896d123d049e1ce86b1024e19bc47441278dea0e7448f86bd0db6211c3c580ad0d761b6457a8b43224607cc3cf85cd035e05ac57491a10b5e2c12056c127015a069637a858e80bb174402e8dbf1a0502b6056839d024e110c56f86d312fd049e1ce891f015a1aec36c8adf0cf902b637a80ad0af60e7448f896d11a102b637a839d123e162c33786b108861a3435e86db108a1e5447488470fc60c741cd86e90b5a10fc02e86a70d521a8430085fd192e20ec0d281ab015a049c1b386f08b5b1b6437b8c49109632ea1cdc39b087e1ef21cdc6bd0db6211c41387f90fc60e6c1f4876f194e328c64f849d1dda16b43488f6919351dbe4258aa287370e6c647468d8b16386c1ce40ad8cde18044c380ad192d162e37a868d08861dbc46886d288870e7435884430ba24b5440f4443873a1af440f884d1c36253c35d92dd0b16110a4a9c50b1dd9253e36d88470fc61aec33786d925d210fc37a89531749213633786b111d1207e35d92810d1b247c1ce86bb0db219f67388c0688eb4b1423a900888871bd45d2439d88861aec6a0839d08861aec40f439d88860e5c35d839d13811606095868d1be21b6a221c6f51456110c37a86bb0b022e946d987bf129d160635d86f514221bd455e891f08861bd44ae89bb0d7a383c3c9884d0db61e247ff858d0af6315c2c0867d18e24c042858f8f02da303a4aec6f508861aec5d98e0912b9110e2218b36932f0ecc20e436787aa0d9a4bfc6f70dea2df2369c6bd1d8e43ea221c5c90192110c36949659a820e7440fc3a313f11b4e37a86bb0d6223d42fe868b13b625943c9884d0db6207c3168ef70da644d24b2c9f5142243ec51549378cde0b222c7c58f126d253e18e8397129e0cf24aecbef072e235c4238ad50f160e5c36c8e0f1891253e80a88d692071bd440fc81f14d123ee37b8bc28d9f1b3c47b48f58db2197a477ce431a5e09ac71b4569839215a2453c09317ee1b9c71643a593aa0e9452740a7814e396a38ec0910d2d0c0638e8300913b2b8c37f8adc911f18f472f488b8c7a467a441c093011e033406c8c0290ff1ad489d487b804e00ac29343fd87fa32021fdc69707f61bc242ccaa5093a29ea42bc47d09f521067c68df30ae520e627786f285630ac484848038dea27723dec3e900ba1a8437847ab8a7e35e41338d8a8e3b216462988590e3909968ab82651f19116622c8dd88ee7388c32c476f8dee2df210dc21b05d51da61f78cb88e971034378471d85fe2d7a35dc007123d1a964708a5d265d1a3e28589648d032c0437d8b048c931bd437b8c1880d7378c035461b921a0e745f746158c3e47722a6c0070a99161e1f881848af3038c07283f11825158e5858b308a9b247c4814537827e30ca298ccbd0d0914362248a72884f109c37e86ff198d109e62286fb1895105e37e86fb149900066f08ded0001104681786f087a706240ea86f08737212c6454305992a013c00642f5884e03943a5429fa2ae076c132c0e305264c92106cb9b01d105c637385490d560d4a020c0e704c900ee0208df90076347a083c20d02e2041a106cf771b3612547bc4171892e12446ce415788c2376a05cc0b90365054e6ad81531dc902e605c80d10f35054e2498ee682472d1c52141079b3e124c7be4009889e2a2a003c009000e2fa40258dcf1f4e020c1d383530036007c06880d50d561a940b0906122e215e202dc5370581002e2b1838a800f001c004805b001622fc2e6810701921982083d05d0b0e480202dc05b000e1ad470b84fa8157359411782351aad016e003845700160f5c00486610d924a2c7318a788027288c37d8a2a800f02ac0058009000e3814703815300261b5c19286b5189e08dc02d8d231cde14842bc829f06dd016e6da8762802702ac0058013082a002400386d7064a054c7038e050d6a016c1c5820d020e2edc2fe868f19b9041e0038e0500121b5c00583250156016c78d838a80b7002470286d7064a054c35a8e6f0a2a1d8c67182110c360902009c009000e1b5c1928e050156002c02d84110026048c3b18c4f046e36d202dc0070156002c00480b100271b5c19281531c0e381435a8cdd1cde0e2c63e8b2e800f02ac0058009117e004c0ab80130156002c00488bf11f6041c20a841d03ea07b402d8305069e1aac352857907360da400383d305e9041e182800b069e004c055800920fa408c45f81071006104455081711e95041e47d830500160d3c00980ab0012408c45f8417020e0c4c173866107a708ec6d8865e860b004c02a834911f602ac005800905ea15340a5c8bf0cbd))) (q (q (ReplayFast.packedGroup 6 0x95412885cb0df20c443268fc50d5a18dc34dc3310efe14de29b88c884a31ad458c80070c9a0d747e286391fee13fc128930a8d2b036406683168d1f3bbc77a84931abd198e4d68d81135d10ee21d8eea8997132c4d245c79e9233d416045639b9e41040418563241e0d4c06881010b8e198a18cc01b063117fe7fe8de68bbb034c8b6437f800e0dfa172c2e520090e9600383a5076916265ff84fa8ac7410499980828abf1f4c15045378dfa2a242bf8a968a6b1eac78745318bda1cfa239c2ef1d2e40121d2c22f0a150df6277850a8663271c196c6fd13b509e672b8d2d0926395212dd26f0dd908be2778f74844f11cc056415fa48e27da09bcf2d09ca3cca062c25b0a9a031432a8136818b031406d850b0a9904de0628227114103160af80c504b60e4409b85fd06fa462a09bc0c504b60c9435a815f0abe0e4409b83a500aa08bc113825b131a057c0628325074a0cc4541813700aa09e41c888bf0d6a05641888f9911223dec5b98dcf14c60cb42608589154d0cb658786fd168108be117824d006618dc196415f8722096c32d80c5026e404402a823302be0df2062c531018a096c32a854c8a63089c12d898d04f20e4434780c5818a153412d413784b60e448c540c5826e096c1c880c4874b096c1928391069d0316365832520220314119918a826f096c4c68227072204dc13cc3a5156904de19286cb04f2404409b899d2315142e2988f7487432edc5ad9004873f000438384911a290e2633782c682bf1ac435385ff02bd0cbe80583dc82bf1b5c197815f00650e1e2e28a8e865b1b5c19642778d5e385a12dc95d070e263413b8391074222fc682839f0caa0e2412d850b08ee14dc6c885348a6f0e1c69082768a6b272c4278a00873f273c502839f1491142e4eb8a51073e283213bc65b0a16089c55a8387072209da285c2270e0502ee4fb8a7b028a1cd405d88cf13790fae02c8032871325344e64385936e177212dc3851391089e12d82270a990cc609b853684e71a54309425b92ae089e11380d901ae009c36586090722096c1928d7f000e09cc19888bf02c62eec13c83890c7a1a6a198c273004e0064014918b048240440a18007114d09ce80c8029064a036401386cb177643ac7ba425b844e006401586cb0c120e4412d83310dc6166c235888907d60e142268f9b019a00647da80d911060c5c3ba88cb04e50cc644d822684b72194113c6cb0c120e4419888bf0dc6166c11383250ac609e2113c50b0662096c2e083910d961b8c2cd88bf0d5e182432d83eb129a0e1422682270a6a33048cf878306ba1b4431e8c7312ee03fc010897f0ab3156402d453586620e4412d86090cb622fc8cf89690a69089e304872d047e1dd4188822705fe3c3480e888b04d1142e1c88331117e182432d850b0d1f0c942b1d19f0a6b1b2c35786330c7a1772285c33107221b2c37186090cb6096c2e0859b117e0fac39689cd139211348cf86750c7a25fc2db86fd0936241c58843eb8d1e0cc21c2c7cd148509e6192827920220314117918a84b70e443658331117e182432d8563070a0fac192901114a604cc5dd825b19823ba429a43eb86620e4445f8563070a0fac36586e30c12196c2cd857b0a16330436887830a6b0d7445d450b8a16182412a844d220214d43f388151096184a285c50b0a122a321f5c33107221b2c371859b131a25321c2c3910d961b8c2cd88bf070a0e44192860914890e161c886cb0dc6166c2bd88bf0c120e141f587751376089c4a6850b04aa36042268a051c524b7a4a6ca03073e291a1c2c609047e0e4436586e30b3622fc0a2868f0eea1cb41888385044e0bfc71a8a31140628146c0894c94630e7c6d5468f8722182413b865a8ac70cc41c886cb0dc6166c45f8a31000e462c11085630d1e2e0c3f388150c264a5c2268b2294a71b2c37183250b361abc6918e6f0236431c1c54a45930a3552518c33107221b2c371859b0af6263439689bb139a272428591010dfa2c421f5c09f07d509de45f8cc104ed26ee4e88a07073e292a427c39f1489093e8c5822f046a404419286af1f72167c127884f0cb61b2c3578c270c6e318a1c3c98d070d269e5789153044e2d2a13cc325130a09e41a88159133b2eec81092850712038c0b14985864a462c808813902663e645dd43318662182432d8d4f076d1dd64f1839f13bd0e1e3ba89d3149a0e7c5044385934e0e7c4d143078dfe271a13cc307018b03145db8c6f177503161c48387018a22ca13bccf707da18f41c242739e1a09e46b6426984d23acc4c28d6284d309cc13482771ae52496492899c936f2dcc1c5499d937e08a44ef433187da23fa196c33118c5027e19683e3013e3d1a4c7d15f0755244621d84b2870b24441c249878b36403a4bfc6cb0d5e1a9c35585dc90232044918445f8f3e263c22f813b0a9d25f68a484690a9501e6115807892e33f2c43584da87d7417490083eb205a06aa492c22b26711b4636883f512491846141861123410fee66086d107f5257636c8957931a0e824a7c6d90a9a0e8a3b6c0930ed923462358971268d12ae35184aa919b18244a048978c7239b227ac83b09e9212e1148a0e908b39ac0f984f9163a13dc231483b806239da2acd05b186d0e6e8598559035d0d9e1b3839b0f35083e10782ea904f00bc0c3481f863e2e1a3fcc6b30a2e) (ReplayFast.packedGroup 6 0x12dc72085430ac51a4e0438d75006e09a46de468f82123b64234c1bf1e650a8e23482a3096e25ac72043eb82163c8416981051aea03fc6fd8037010e042476c80eb01aa033467d842b10d63f5c2a8868f0ace15847998e8709d206fc6de872504d2043410883ea8d1f21ac06a842b1fae04146ba81091db23cc42a8810b1e420b4c02f80ff1bf6021c07580d11e66179427481bf208e46d40c781930b52210475f4283863e08ac94b828311ba236440782f707221e7492c84148cef1b84331c4030efd193e2e980c88c6f0314516453b818a287c4e7853b0732001c52445fb89863e9411684fb227a11947a88b5d244d179e07990468b732f4452d45638c421192139c12b04e507ae0f5877e8abf172c34e86990b721bb437881d505e61a5a29dc9cf072a281229bc0ef0bcd14d621184b904b20c8c050418b8a8630d205cc0b9031514c637e8a1089cb00748bf44d399ae08f225ad0c51b31116618f832115d910f636c845901590c2e185800713fe4a440628a1886172664062830b161110be7089092827b04f47068dad015e0d3a10cc219173a001c21e8c1e884f0ea40574219887a307c10c898d1799086610c885118d50866634842718ca319c2fd84b511fe0f54602842f0cee086458d44b5887a307c1f4885111fe31aa13dc2ff049609ec87d443d8dfa31a21ffc2ff07fd10be58d80c5072a2f32213cc6904aa195437a8c6a87ff08945c74377818a270c4fc837713810fde6b38f0f092a3c421e3c35d19821e0c07443b186d60ec21dbc239046200ca1dacc2900ed0e9606289c287270ed400383b286ff019404684df20f50d5e0628afd125509a61348946868f15341aa83530d8a0cac20886ab0dc215cc0574329820e0cc217ac3a9240d0bc650e839314050ba64fb828314810906028905b048106de07280d101c606da163c0f10f5908d61e39248843b1cec3dd855b09ca4c9c187421b9752084210ac4c50049041e10a810713c507ae0f5821b043a099c3d585571a7908766b785571a75086e29f827504de39ea10ac2ff05fa29520f5c5350aae39fc5818d3e83031bf459840d78dfa2922057c007076a0e9432a8007076a1b841d280af0076035c34986c70d6a07ac0c0885683d71b1c003855f030324642e685312396335c15f924a82070aec18840af81ae001c1da86b50dc202bc081835702d3133c37440af8076035c057816909da13ec6f388e725d502be00383b50076035c1a986a90d56158c349816909f602bc97584c7087905a600383b50dc20e9401d80d706a60cac90786930d8e173468c8531035d035e00383b50dc2035a09fc6fb13b5035e06b8345000e0ed41d2803b027e05a432a86c70d6a060402c842f08d2078e26791a28303387c27d4169800e04fc1da83a501ae0d1401d837f0806001c0fd8655009605a465790f7076e181434781718df61c320b4c403000e07ec32a804b04421b1c35a823522b613ec37c8671076e1814347883f09a6333c77f82c511fe48ec6c0839f135904fe00383b5074a195406b803b0d6a04fc23d88550a32172402c86e9099e11a209fc007076a0e9406b834500761b1c35a864d027e0f4c3b78f8d0c723dd209fc6c70d6a193432a813f02b232bc2938896827f1b1c35a835d061209541108007046a313c8ad813f1a4a0e7c33189b4827f1e1c87c40d7800e035c1da83a50caa00ec09f8255000e0edc21386fb15122a5c73e8abc827f05c48d184fa81af422400383b501ae03661af8f7481af035c01d8871000e0ed41d28655241e095406c83110d35036600383b50d8e0ca435586b5189e086c16780d90dce0bd206cc2c723020b0a06bc3530077001c1da86e1000e0ed41d2803b06960d1c36386b50caa035c06c835f027e13ec3e9847d054104fe3638f490266001c48c813f09aa13dc27c818107ee4c2a06cc6d1027a1b1c35a8655027204cc6e7800701b2100c3bf84fb0ba6385c975847d17ee0bc410a865309aa1cbc5fa889c81b31b1c09980071232036427b84f909aa05a40c083f71259060668c91e103d60a820b4c5cd01261cfa083c2fd060627d206cc6b50d8e373c09e82ed0b9a31e448c85e3031e001c1ae90f909fe19cc06680eb014e0a6c06c82f1247609fc32981070cea05a417481e3030208744ea41698efe12d4464413f8ce603662e682c1034e17c206bc03b000e1ad418886371c2e45ba01dcdcf1d320d2c1d28007076a00ec6bf802901b2097406b83ff019a220c18b865510ea21e443288a11ad621a201dc007076a1b8400383b5074a373c1a583470d8e1ad432a803b11ca04fc44886ad190e14f428c82550a6e07ec41f853b1bbe3d247d181690efe4c843474169866207ec0b483b70b063bfa29dc0070d8e157a29bc007076a0e941a3834b00761b1c35a88e5027e2244356853b0e7d12d60b4840704a339d429a84911b1100ee00383b5074a19546e7834b068e1b1c35a8bcf16320bb4128803b03f6100c3818fa30d1e4c8441f877f1e9238ac496403b800e0ed41d2834706963a6412886550d8e1ad41768b19179e373c381864d0ed61dbc1ae8fc503b612d412e80e9090e18e407f8109021613e432785370efe00ec34782e91d3636847bf8f571f0a06ec3f04703800e0ed41d286d18caa0952128c6c7000e09442af463781ce4342128c6550d8e1ad458c8dcf000e)) (q (ReplayFast.packedGroup 6 0x125c4918f3109da13fc26a843080ff010c6fd81a71db2068c75f81b9009e063c042803309a249ac03f901d1ae901fe79685e319f603cc0f0875d0ebe1c5403f8efb107a057424a8f211e62044e4a1843080ff2dec95082b31e423c7c09b867e8087044c76c807f1aea010c795808519f6048c79885430862133c30e84648247063c019819f24d63cb424a864b02461c5a0cfc03701da12dc050872302473ccc3af8d08822701fc6ba80431e56063c042819f1d7e044c7438cd30aa23364076805f0bc617bc7d28f331e623cbc16d81c50b563cb4165889509da25da089c1c10bde3ccc79888070e7a1d2489485a90b563e94797407f808640747954043808603b407781131ae9010e04281231e6201fc7438dcf008610fc0c785e3006635d42f78ed908720db203fc1231e62010c21f8085031e178c0198f3300fe35d42f78ed9037e078421cc75d0eb61c5438f864b0142248c163c4b724d5048e0c78033058e3a1c09184791d7e15ec02180850bc6125c1458b810c9612dc797871709d61d7c2718ed92226334c36b843919b215dc2b74123858e3a1c0c78033033e3b6403f81231ae911e603f8d74858f1304021818f058e1f04391840b01423cb425b83eb89da0c6601984fe858f063c04285e31fa61d7c247836d1d7e067c76c428b8c9603b4855415599f60852091c28b1e65043616580e880231eec39d847900220552042c2c7010a0c640918ed90b3e15440868f2b006641546ba803d1f523cb41f584f58e221eec09b9164858f00cc82a82c6824700cc82a82c709ea140400381231351140627a8085028913d60198dcf1aea03cc2b08ebf09ea159438887b309f6140c2808f3309da3cbc79684b718a115960868f2b1b9e35d401e82c700ed13d60868f2b1b9e35d401e818f09e915860868f2b1b9e35d401e818f034613d66fd84dd01421c8438a82c70c95137601984b709722fc42ee8bb51e5d0b1e0868033058d0c6679880851f824a2c18c44a38bca497442943199e62021420141ff896e450a086c4fb021a0214267805725da30d20b9c1ff1d0d04360868cfb023604540b983191f861b3a18cc173010a0c642d38cfb0d92078e30b891482e7021408a8e87021a3cb402b81730b3e3cc20b9c0330aae086424a81e2821b015c0428cfb217e10ac23384b70ac23afc27a8d0b005a043408c81151d0e05cc2fe8c2d122a1b1c2be859c82e707042159225091612248968f2f0aa2039c26e8f33091e16ac39e87490f9e05cc25183b90532241227ac89b09ea021402b90bf0c2e046c08c842b19f6245431f8ea1091513d60428057217e10ac27a4561810a015c85f8091022e10ac68584f58bf2051a260c5551e650a8e82a8d74810b021427d41e39f6a35d2042c033010a3ea4796408585463cc429481e31db20214795849108420b5a16dc495083d02162618f2f03c63b641518f310a5200cc16d849501090b6e21282d785ae3cca0f1c2a303c60b6a234c4950aae107e969864a85b73cc479583f319aa14540eb8cd31e663afc74385550f62191a151c4b70a52373c2a18d751e5600f415182db1e5a248c45187b90e360fae32580771bf603d48138f2085b713b46f342a39e56373c6ba80331db20a8c163cfa912450a8e079803d00ee1c44389873b0f6a228c2298f2d083e004427684870aa2159c4198e8682273f1c76c4109828a050408d8546810b02146ba40eb9f3613d2051c0330105019e2b28561115100ce0758cfb021603fc08481051e4237ec76c8d75010e00dc02f80331e6a028c0ae80770ece3bec234868f0982019c7968923054618842f0871f0cc23c7c2fd82cd1e5e137c395406780663cd406a80d300cd028e0198f35020a35d40848ed901fe37ec0858f2101d6035406987110e261c5438f811308d21a3c79883eb1c82019c6ba805f006e021c49181370a86015c16d82c71e523c7c0518efb0f9243d425b818f03263fac93b8ebe8147158c31084b711da0a6c051468f892e125479582471e59102e3238f3285fb154c799411385fa3cbc0898f3285fb03ac07f8dfb02123b640198f3508d20fac7208ba305f9044e0848ed908d203ac0858f2101fe37ec0828d7507d6390438b875f0e22017c068811305a20b347948f1f0816077c0c781931d7e045c93a440b82163c84084840b1db10fae38b875f032e42f217ecf2d00663cd406881370e221eec17e85511e6608744598e8685fb11e48b28d43083e3cac79784c3101100ce799810b1e420b4c0828d7500be03fc6fd8037010e042476c80eb09d206fc39587290e3e1d646de80331c82065c4bc82fd03bd00ce0848ed9037e03fc6fd8087020a35d427480eb02163c84169868f1e620fac795805f189a1c5434d89230d26033467d80550d3a3a1c37c85510ac215943928211021a00cc21986d123391be667d8fa31c423f2c21a8fcf0da33cbc1a491cd0536407a34ec0d501a2159c8b0469b8c9635d2347c3eb1e56042c79082d3020a35d402f80ff1bf600dc04381091db203ac24b88530e223ccc27481bf0e51139e1e48f1e87d7042c79082d3020a35d402f80ff1bf600dc04381091db203ac1f58f2d09ce1a3c798849510a61c4423487288d1f0fac79684e702163c8416981051aea017c07f8dfb010e042476c80eb0d1e1cac38f86930547016401b8621054632bc14d80a312f2) (q (ReplayFast.packedGroup 6 0x3f4c3ae871702ba0b2c06081df080240746ba819f0ec1057679980031d0e043401b8e41021e010c79784e1037e0234831872501e63c848db8d74821b15442ad8162800705540218f2f1e6613840df808d19f640746ba805f036e3afc04881d3021a3cc400185a91be606340ae85e70bc6215a0aec09100660b2c07484ef1e6a0b7c16c84e71e510436079805f00863cbc79984e1037e023401985e502ba04342f3400383723cb480e81b71d7e076400180431e5e40746ba80f300be055479984e1037e02342f3872b0bc61f3c32e84b709f5000e08e81d3012200dc01982cb01d213bc79a82d305be0b647908f291e3e0f2493b80030f5d06e62b3886a836f35d407980371c82017c0aa80431e5e3ccc27081bf011a16ac0e386410e9a1d1c06587590596077c0d1c401033f0bec8c38f2082c721ac7964155806e39040c781970c5237ea09bc0371c823cc429580431e5e3a1c08790411bf6046e25c854081df017c24b80f32052058a042c0ef01e637ec040d0411ae9010e0428ed902aa010c040408582aa02146fd84eb09920f82042d089010a154404b808702aa00dc72080331aea03b409b81951d7e046c27884330ace23cc7998e870596043c0e4906309d2219c79a411b9aea154408d8f2b006e3cb449184f5076904de6ba80ed006e390408d8f2b008a05542f78137124613741454137810a00dc720811b1e5601140aa856d096e3ccc05091d70245021608d9089010a3f2c4914085806e046c72081371d7e06548448d751e56011414584b7010904de04380371c82068c743810f1e6607245c282cb1f963cb409b855b033e418a0d3c30f0ab61d143e29164834704744ad415582aa44346fd41558936028c7998d7501da05520cfc0ed01e235d40b9d1a71e410556797803309d605cc0aa84fc832714ac52d41739aea00cc11685e31e6200dc72080391e56125c29580770e221c5c3dd87f30c8e164479685511f95057601b8e41007213ac2768f2f1e5a12542a98149a5a601da091c0371c8215442b388231d0d046e2618080822b0c3c7994085806e390475f81951aea03b479582891e6213ac1f04049837600dc7208197199241943ae85371e65010e01b8e41099201246fd87210e461c7c04380ef20ca1d7c0428ebf008625547e58e870aa23322042c0ef006e39040cb81b92296138a021cf2d00ca00dc72080331e6604dc0df80430e562f041658e8703a62ed2040c4eb0631012601b8e41096e13244b58dfa808715442ad8bed1d0d00de0ae8f2d024600dc042811b008617243b185470a323e8a021c0491d0e04540918f2b006e3cc402188f11aea125c040411b82ba3cb427680491d0e048c79580371e62010c04285e30e2e1fcc08d84870aa21d8c4788d75092e164c0918043010a057479684870ec61aec0a2411b8086021401b812302ba3cb421a922d003e05cc024c15d1e5a33ec024802f0232046c03f404982463cac01b8f310066012424b82a280933ccc0248ebf006e3cc404285e30066155440387451fa61fd438b85910a520a8c040c043010a00cc3258dfb231e05240e54049824600dc021804903ae46bc66a814280933ccc0e480371e6215540ae8f2d02463cac04285e300663b640248d75007a058c25187170ebe2f9c200891e809301240404143828a050c02a8fcc82c700f4429415d82463cac01b8f31010a178c248815d0a52058c74390430fe208747994163810a057409180370ec614a479584211e62124466982d71db105760218085006605740b18dfb231e064c74381150293313c0a44193806e3cc40918f2b0922155c10c8037029a11c42b84163806e3cc40918f2b092211c40b18e870aae15c410c415d8066010c0e58dfb08e2058c743813702b9058e01b8f3102463cac248804311e235d432587110f76102a0aec0330086072c6fd80371e62048c7958491010a178c2ab91650f821f143f9871b0b26192c33e804b1ae9048e01b8f310086048c79686291bf60574797901d1aea0bf416d415d82463cb401b8f31203a35d424a901d1aea10b426180430c5237ec0918f2d0c961c5c3f9815d0a5232d20aec0371e6202142f182fd0b21048e09180370086021443588bf1a1614f41f591fd0cc1048e215811b023233ec03fc4ed109100de021808519f601fc09180371e56015c2a1842b1a1642fc65a81190b9619b44b891930bfa30b201bc15d0066021482a8d75024637ec01b80ed010e017c03f85e319f617bc2768ed91e6606fc0b18f2f09c2108c25c81931d7e02440d18be7034e1f443eb87150e4e067c39941a788023cbc021849f0b52076c0ea8f29080e2f9479041a381da00dc0c98ebf012212e40df805f006633ec3ae875b0eb21c5438f927b033f1d9c39882cb05f203a40db8f208327064c29a414b833e18ec0a58062833f41847368e2082c7021403f80431f9622fc2b387430a9a05120aec033010a01fc67d84ed00fa10c2091c033010a010c67d918f039619c4218407f80fe3cac02186291bf6150c02b80851e6617bc76c85e9095a316c0a184c31d7e471479781930b5626c203fc0850bde3b64799803320aa35d407981371e5a124c01e80770e221eec10e91651d0e154408a8e991982058a021c07f1e56010c6fd81a71db2068c75f81b9010a063c2f1803319f6373c6ba803d01e607843ae871500ee) (ReplayFast.packedGroup 6 0x3b64019802b1e5600dc24b80391e6100de00a80031db200cc01b803989da432a01bc03900563cac01b8e411e62482c0c94039807200fc0158f2b014635d40018ed90066125c8658f30807300fc0518d7500063b6467d80390c960e346fd403980863cbc023802b1e56108c01b8e41014635d401c87130f6a11543048254808f005401f8487003e00ac79580431e5e00cc67d84b7097203cc6fd403f89da0052015c015006613b427f8cfb0066005427680031db2133c18a4015a11233ec6ba8015124600ac26681688057000c76c8d75002a3cb424a8048802b00dc72080390056063c00a80431e5e3cb4212806500063b640468cfb083e350c0618dfb0f8a40d40d0871b1d7e01ec5ca811101ea1c140968f21044606a477d8051128500ae00880031db200ac2f785ed1e6600fc0018ed9039e010c79780371c82059c0b08951241246c408f8ebf069e16ac2c5403f80063b640198011039e26340fb402b80063b6400881cf006607e200ac55100063b6400881cf002a059c2f780031db200cc4c681fc802b3cb417e8f308023005400880371c823a1c08780431e5e3cb421284df00ca000c76c808d00561cf43e7871f0cba12842d48f330b563afc023818f034237ec01f80a101e202943828f2105360804140886d1e3d011e0018ed9039a427c0c3402b9e5a3a1c01b8e41021e045200ace871e5a010c79780371c8235d401c802b002a011c6a14015805600dc7208d7500720044743810f00863cbc796842509be01940018ed9011a125479883331e6a3ccc0e4830f002a1cf43a282010f9e1f142508481120a19ec83180f501da3c846fd82af10d900ae7438f2d0ab63cca008c0371c823a1c08780431e5e3cb426f80111e5612e46fd802b1246069c79940478f821f147e9871b017e2f02015c0031db2011c7de40119d0e12dc79680111bf6000c76c802b009a35d2015c0431e5e00ac2348f308057000c8cd8ed880233a1c25b80431e5e3cb426f80031db200dc7208cfb0c52068475f81c100563c8480e8d75007203d40088049a3363cc2008c4950aae01dc0088710805718a402989430351000e06080031e563ccc0df80431e5e00dc720808100be00ac6fd84b912d6046c390871f0baa41940498cc91e5a3a1c276812303a64582015c00300563cb40249041124500ae060802b00863cbc79984e1037e02340198cfb01ee159c0918e871fa6018406780ca809300ac01b8e4100063cac0228f33037e010c797808506fe1c54024405f80be030401580431e5e000c7958423006e39040228f3309c206fc0868dfb02263cb4042837f01261c543e7849f0892012603b80488227010c79784e1006e39040198cfb01ee15442b381231d0e1cf42b487cf0bc607fc24f410d884612e44b58323093d03de7d1801f09da03bc88780f389da03bc8a188e9016d03be26a807d2441024e01580431e5e3ccc27081bf011a0194042872a8103017c0218f2f00063cac2118f33006e390475f85ab0c821d3c3eb8259097211246fd87010101017e01b8e4100063cac0228f3300863cbc02f8ebf022206442d58093025d017e06080031e563ccc0df80431e5e00dc7208cfb01de178c08d8dfb00be03cc07b8d751e42011c089405f806e39040218f2f1e6606fc0018f2b01de178c08d8dfb021a3a1c820805e823712e4415405f818217a42f1802b006e39040018f2b008a010c7978f3309c206fc0468d7500be179c83d818f0e2a37cc03b91b10b6e248c2918fa2821b030407785e90bc600ac01b8e4100063cac02280431e5e3ccc27081bf011a00cc67d810f206e046c831818f1bf615442ad8f2d1f46007c05b8fbb016903be01580431e5e000c7958423006e39040228f3309c206fc046803309f6140c25b84ed1e5a0194042907b0e561edc38f845312d6055449140cf81e60202060c02b00863cbc0018f2b1e6613840df808d006e3904798852b01de35d40608ebf019e16a409b81d3023a37cc47c810d09223cb488b8f3100063cac0218f2f006e390479980c11d7e023427081bf005603bc6ba8137019e16a46f981d92082472a086cf331e6217940ec8c5d23b217c2067cf3102921fc401b8e4100863cbc79980031e56030475f808d09c206fc01580ef1aea14ac2f28423006604dc067828d0b22201424887cf0219033e0e9804319f615442a9923d1e5a13b47d1848d086a490c7698909019d05260218f2f00063cac79984e1084600cc3dd87b30c8e043624f82c71e59030608881910b5644cc049c7370c8100ae0158049814635d2015c06f005615440018cfb0092248c276848d0c7618fc79a830905be0b6479483c51e3d0126001806f021a00ac2a880371e563ccc01980491e5a13b47d1814b09fa0eac2cf404981820b2c0218f2f09c23d7431391c31e6a19e4534402b818200dc72080031e5601140218f2f00923a1c0498d75021a00ac7968923029100ae165803309da159c7d1848d0056460c794863b05be3cd2086cd751e563ccc01b8e411e621794295849714c2215452d409380923a1c0b9803305a20b341698f291e3e3cd40499114809300dc7208cc9021a35d40248155a08237ea086cfd30e2e41943ae80c1059600dc72080031e56011479981bf006601bc03b8761124613b428185e303460792001cf33037e00dc720815500063a1c0868cc920ca))))) (q (q (q (ReplayFast.packedGroup 6 0x457c775403b828a00ec0a1402580ee01940f985c1165607b44988d39171a1bc43518ecd1bae00bc25786990049019603b80f51656170403280bf0d1a1bcc1f88c1b09f203b205fc06500ee2cac2e080bf01a213e40768022817f03d403b8c1b11fe153407b80bf083503de07a82e72349019607b90910de21bcc173810b00c903de03b80f5131a306c085905d01ee3dd41c940f781ee34e41f7807707e22fe407a8c1b000e13e4322898d16561bac084812d190d04267408eea81ef03d403b8c1b1c4a042c82e8631236244e203bc0f51656170407380d501ca13ac27b84ef00ee24c207acb2b0b8203dc07a81090b6e13ac07a8d39022a043207ac0f7131a34e40bc811b172e417407a86c5072503d608e8d3901ee05e407a83ef1656263408d8bf9172e417449c800703e6048c1c9412da62612ba091c5c10d5e2d542ac411d92da34e407b817902362e5c82e85170a3a44e208dc5c10956327208ac5c10abe3eea086c5c1165603dc08485b7095e00bc0c28dd701a22c7423141098d4614942c386f081ef170476685bb0d1a148c7ca880881eb424441c8b96818f0d0c1a080c5063a28b202fcce50159013e027857b00be15ec14a409198423ee2027c6b3041215ec02f854f19aa151c8af81090d4e1aac00e80191aba015402780ad0966099414b8091157e028c06082e91c0502462bd858880bf1e043368e2308ba18642a7891d021101260248a0b00a701343368a1100be1bec70a8a08809b01345058049a59a0124509404d9422013437a8a130caa1ac4029809101ea0fb42398a0d13fe27043628a05194a11dc37690890faa110a029ca010dea284c02989ff0caa28344e090050cea45f450286bf018e207440687e3106a4b8437d86891406282417f85c90192277a029c655141a270412589f9131a0242026c0910dea284c97b86f5142619544ff86210096263467889c1141a27e4125861f14021b14358804d00a6166c2cc8a03185e2812026c9fb13fe13ec474864d1346281c1e9816d1a9a3b0424b8ec280930124304886f021a28340268a1101ee280402981118b9e0442086c62707b503de50580f7119a284a07bc1151416043407b8a02822b2844505805f01ee280c4c689f913fe112c4fd8321096e045450286c30df628242e4859b12da152450785071bc9045607a8a1081ef1b1429480f7009a2832089c5c90223166c5ff410d919a284c086844b13fd04361f490050cea2844507893d140e1bec5aa8a0881ef17d42278f83101e202c08689fb07d21bbc33a811101ee27e2088d1b316d6283a086c98d101617d44fc86c106421c2c2848a0520c219d407bc437138103d637a86fb14262824079c59901df03bc83040f18d8a368c1508c590be103be7dc86c50d5e45f4077902f024200bc433856e81df15c4621863b19dd03b635e91ac819f0e4c1a2836b216d032e2dc82e308ee48a2061ca5f14ce127452c40c190b22afa05fc98d0765029602a9188814729ec7f289bc81430f9c20c4039924a00e204ac5c9251d024e74c930d02e9024637e89fc810b1cd468340818362095c07f80ee80f703144b28a130a0a28b203bc6ed06ce0196351820c80bf4b3450940538df62822026c04d14061954505805f00a6281202fc9ff0a1215fc02f8a01215e283a02fc6af0b963eec4928d8080a7280c4378359009a1d0467f85c11402283c32a8a07128a282a026ca090df62842024c53113f9011e71e8e4b04d634da01bd0d9006d010e1fa858e807f125c7d68f0c807327bc505822513a900ce2e5867c805725dc37682f30de100562e98e23002a44dc7ce8c8d19562e6c01581ef01d21da432c402b802a4b6c2e98c8d005600cc7ce8cab226e00e42e98c8d1b4e042c01bc3131722463200ac671006e1a8c00a90d9252a042c5d34015807e001c00a80399822106200ac03f007219c47118037108a001c11f86a30a2e14742e981ef03d21adc2d0857d002a42243bf401580861bbc639801480870fb45c8835d05dd00fe01b86e5108a11f400385250a2e174c35b898d007e1da41ae804304ba0074023804d083201240548b90809b07bc0f488d48093051c04a4047808600fc1ae85d3006e145c33880070d6e431446f4043807e0d742e980370a2e19c442280070d6e00e4711823f0a46147435385db1b8a010c8628020808719dc134403f806e1a8c1be86ec807319c471180370dca211423e80070d4600e4048816b131a1bc437683d50cea013401f84ef174d00fe0f780a910b604a4085841d0722012201cc0370d463fc43388d0118361bc201bc0071c4619c442286e523fe00dc7f8816b03de02a442d81290ba6034c01f80430072263402385b71eea23fc24d867507aa01340298ae715ca2b6c50b929b1fb5014e3408fdb0f421e8c3c6882507ba08ac6a88b3e809b2bcc5078ad715de17dc22c8948809316bc19e87890f3a0efc4e240478a9a24345758b45160e057c57b8aff065e25d2021c23f19ae1534362887e807f263413186cd185500e601b810b006e07bc2e988451c4610746e284c72382198437085470cc500de2e985bd173632ac0748cbd0ba632ac5cd85bd172203a465c877280672b445678671121e32447cf82e117362ed2015ce230ba608fc0598671121e3e7c6d384a9173647bc5cb820f058900564c48e968007028c6ba80150006) (ReplayFast.packedGroup 6 0xea419280c502ba1b1435a80070cb609540b981750222167c1ac80670bfe20fc44d81530852093c0058149264105d62a683250752196c3b28f7482e7012c6e7920682df092c370800282cf4bf40038a4c82cb15341d48655064a1b1435a82330c320e841c2414b8a9a42ec0a541639afe0c9c35a8597015e19aa0a4c70d05fe05220aec54d1f720eb493241598c0a15320aac2671ad9052e36282a0829326844f181dd13d9044635a832505da498417a403d822200f209ecac50b5a11245ef413186b63a32088c1111b1209c4791411184da264a03fc04506b634fc2498e8e808b05bc6b9403d8852000c1378d92801f165c09e400d8d6a003421383a90aa2166436480451eaa00f4786834502224674791807f2326219c096851d0ad6189c7ac8f5b00e63a3427482dd001e330c7a98ec903e20754420403d884e1b242a883a90d6a0ce401e84971e220d2c1a281111ca64674793807f2326219c2b586551ebe3d8474884e905ba0724087812d026201cc226889f20c501162a886b50672359c6c68d8906960d142488d2b1b160114295919d00fe15ac6c78d3f039204c2006c8bf001a1b8c3638e2100533d544c5400d917e00340148f0d09263c3c8668269025904463218cf0805322fc01484291f46388432a8cae805303140968271005232bc7d180d902dd00a6119865504c238840b7400d8dba166c45f85e30d6a359c6c38d890bde35646c781bf005208ec30c861f123233740068d2b1a2e20ac0cb8449135900a60628caf02b23e8c0b28b6f0a7500660148019047903c6762811280230554008814a80ef22fc2cc83a901e1004608980111476001c0248111045228d40618d81146e28fc0798076802328fc0a48a410dfa1bec5178a3901e6030c0038a370092044451a857f0caa26340618a37147a11dc65281130d8a28544f884730286092c00886e11e7904460248111147605245208a3f0dfa1bec5178a390b9203244c389e1142a1954089811b1479044608881559482052637a8a3e822301240a58113022228e437d8a3e822321e40a481111465052e51786fd147d05264c38a150076030a0a1c395022504e65248d81148d030e53381391432044c53480c313ca40e437e8a4304aa001c024811b0caa299209cca690dfa263452140c386ea263450c82550cde40e453481130d5e1bec53080231f22030c32a86a514c904de1348112825f194c3398d3304ba1f7c9a2405780ae457c0a081e32299048e0f98b7b0361044e4ed8aa1025e272c43286fb13a6044c01189d10d8a048c4ea89cd0e722762097c3311d6a277409789bf0ce2385410f412f9d6a2774362812f23de2712097c12f025a012409189d5133e01e44ec412f824627540978017138a04b44df89d905060122097c9db0dea09dc4ee412d865a001c4e3412393b6200c09689d7043e04dc4e5812f139e1b1443289c908ee364409189cc826f348410f412f93b6200c079821e825b276c37a865513b9048e2cd85c90e7d047656f866f24a630d4312411b872a09ea08accf10b8d04362e8845e8213008c590410583aa08d207ac6ab04c9016602c83bc81db0f8c91a82b1212221b414791a481d717342cc8b3a80171ad43658325075248e410583d9130a04e47cc800b227502fe28a8ef70b2a18b44b68fe10ae5026e2c68a80813312740b68199220a424c0de878f0f121e444128fff0f3a1d5c7c785b123ea066c34885110a260a14143809b01321994274904880ef1bec51c406585fe089413e91d480b708a43098f03067d00ee22582291cca1ef2015c22910210096913859b0949008e05f8e6d005625a40758023017e39b434182cf1a7200942538ecc804b00ec05f8cb70a3a168a011c02b007602fc65b86cd0ff2008c8d885a2804702fc1ae8023059e1b3401584f3004a0754150891f24761fe4322896900b600ec2a685b506ae1cd48958cec8057016c05f86cd1a720d7401592c9004a019403b83fb09922fea03bc0bf00b639b434182cf06ba34e401181d517f1019605f8cb7236218c401d85a280b702fc7368683059e34e42e0805b0c6216ec0ea869700ed016e05f805b0bfa1ac42e091c50076153473682cf196e1b340128d3906ae062c0648dcf0ca201941fd8eeb08763ac474083b106f21ba430f805f04d20c042148b2680cb02fc076803b00c903b605f805b0bfa00ec2a686cd12d2321c0a2405b8076153405f8e6d00b625a40a280eb8d66145c31c405b81d6016c01d80bf00cb32dc012838100ca145c2d140eb80b617048e2803b0a9a02fc36680250c6216ec0a2817f1a31019601d854d017e39b434182cf0d9a009469c8ecd03aa0a8434b91ff00c9016e05f8e6d0d0634e4660869700b601de01d854d017e32dc74085a31dd646c202dc0bf1cda1a0c6608d391dd20f1c07f8cb7021617048e2803b0a9a1b3435985171b7203ac02d403b9a7202fc1ae8e6d0d0603d4074810b196e17043a08b55004a1a5c08280230dc218ec32a825508ca01dc4b484f301da3bc401d834f06ee012421482791b564cec18187be80ef02fc65b86551cda18f437080f50d5e34e42e087410d9a1a0c34b864511560d7401180e9020a042c012817d02fe34644bf838b0b6e0c94775883b00ed03de37e8daa81eb02fc16785c103aa16ec7fb86af042902fe32f811b0a1501de134833080cb)) (q (ReplayFast.packedGroup 6 0x11c03a801e808f457c0a284890a2a081200fc037009e489402b86c91f720eb41c8900f0d5e04544a8856b0b7e007c09c812d00d202dc04b8121151e04c402484cb0b96103483e82af11de011c1e7801121261e443ab819d03360eec0b6825f1c9d01a68078fb9025a04e400f86af027a00b4017811f0d5a196c30c838900ce1034034413da01e1abc0b080e5040504b61d686af027a058488480e5091204b41ef413d875a00bc5ed848921b2019a09cc0d101aa43fc0b0401f8036007c099cb7702c104c60338419042201448178243023e4542090c413039e442407d806703f2006c6798bdb016e172c0644115809e1b248c9851f0ae5000600085850e0d015e027803700ae3eb47dc901d0d920eb40878d291c92391c24a80c280af00dc7dc83ad00ae422405580c2821f11040a2405780ae01d60418fa701aa4cf202bc0c32326457c7228d29092e3922027ce21201e287c549824b08e6086402790890155013e7dc8391075a012401b900f143e01d477e878f102a2a4c125843f0c1e2a442398fb9203a08641d68057009e34a424a8e46809f05142a2804e80af1abc72481450dbe117402b40759526403c7dc8a1f049600dc4d783ad00920864094812b14fa42240908075026218a408a8dff032e065476e8ec3039a043a08acf8919e233d408a8bf513d104862458b33244501d67dc80371526403c50f824b18423ee410c89af02520eb4024812b14fa4224807812100ea18a4098c0ab10aa387c2ee826282433ee44d78129075a01240958a7d021e075447f4075825201d4687410fa4323e348a4847b09f503ae644861712f902a680e8dcf0a9d00de09080e1021e03ac01b82771f72174c207839b0ae23ee41d6840f0d5e1b2432a85d3073602a489b813d02d63adc1ea8391090a00e4840801108fa13e41f240a98ba614849568fcf0ae900de8078fb90d9203ac13b8109006e104c0f481ef03e6339c054802d0a420a5c709863b0c8618d409840a982c248146f340378d9203ac13b8fb9075a403c08485d30d5e1064862813302c204e400e813f2392051c42d80a9006d04fe3648b630caa040c468413d8ba64c6c8f084d9239104e686286af0ba604cc086886d263604e419b893b08f904e6301851d079504ce29092ad0c0503ae07584fa826314bc329412da18a0282087c10f02422ae410b900f127504867dc83ad0722403c090812d0ba644da096c6710cda012450f89e9152224d454a41218432043c7dc83ad201e2a4c32a8049143e29bc01d8a9082230c7402d410f8c4e196c711829482134ae445741078df6288a081c5150ae503867dc83ad009102be26784fa8157114459a8497092a3cda020c48b091a00c4020407f872a221203bc8d7108e1e2c1a192cc801b424c51c400b931e0c12001c07f0a9a002c00183ad075202bc03b865b1afe003203fc07f0006153437083a9015e05642b8400d800600341a2854d075218642d280ae80ff000c00683450a9a1b141d486b513e210440909061005a00bc35686390c32181a006c54d0016000c006837b084d00362a686c50006002c006832b08221aac84a842680cf03840e8827504de38ca022caa3007b1bf4525400d8a9a000c1d4800b0dc2003449d906106a60a4458c88670ae1003600184270a99000e001918b001615347dc8003064a22fc35a81650cb63dd4879897f0c71000e05581031afe01fc001800d069201542a686c50d6a002c45f8d050046086c1108dcf000e054c4f889190266246c30f8eb9176232bc12a8c4f022600f409e804500ce0c0c26b4103800600342a686c50d6a002c45f8d050046086c0038da30156173448c81330c3e042412081b08157000c0068055001615343628d050d6a337430c865b0c663dd203fc003001a0d242a6800b000e008c36283112176040c15689191bbe0a82006c54d000e1b147e6800d21760a82006c0031b9e054c09b400386aa153400580071a0a0884025812d0186000c188810700b20032001c54d001622fc36289f1000e3ee45f18da30096030c011812d0d6a341410d822102a615ec62782370ac60bac9798a7700ce01fc0018dc71b6e4a5c7728e931b263d147b28e55102e06ec087807300e2081c16a87cb04a6126203fc0070dfa0442033c139149d0116214804500fe04c2005c54d02ba1b84005400f85ce0b92005c00b0a9a019c003865504aa05240a98157027e003c05583290c0a0c44214805904d102ae2a68067000e002c0ae800f0b3e052c1c0865504ee229c055846525e6120c66d414b827e002c003815302ae000c0a481fb0296356c137883f1dc1052e003817102cd003e09f815702ba002c2a680670292001c0b386c502c6003c0fd817102a6000c6ad826f02963b82007c667001e13ea09fc13f02cd055e005800702ce1bec088415381b215320a4c04b1b9e0d1a088c9db14560e6452a40678cb6115c00580070a9a11cc0b3815d0d6a019c354832b17d20c1c088861f0c421ba427d889b11862c942cf8149098a24ca0a4c54d06d2142a088c269062222e495d835502ae12b2033c15d00ce167c0888ccd09f504462a686c50d6a08cc11d86190d5a146428d82130a15019e00380670622002c2a6847302ce04441a88dcf04d20c1a088c54d0c3216946bf931511fd019e11b834c801705742a683a9001605948c5400b8a9a) (q (ReplayFast.packedGroup 6 0x92c4d68e471af237f42b1853f032e104c76d402fa1120004089801b201e030c23b802b049602ac6128262805b422400081130036403c07f8629016e007413080c308ee02ac125802b9436364450e40019f720eb402480010b9602442f8401585060042000c001005a00540158113003615447dc83ad201e100c0178037007200fc71d930305c616e423b824b1e2e0104780403f844a279c729827504ce34d46e08e488073195401c8e3b1e22279c17f87be806f00041eb402f87ae006c2a88fb9075a407c11f86550916403c678804b0226016401f4001802a00bc0258387005a00ac0898fb9201e1abc01b86550472188467880470826103415c82ad14e2030c31080ab0fa6085459c81890001011e00d85511f72044c1d68e21007f100c0618cd11a6a032c6d24037805e006c2a883870d5e00ac7dc86df043619c41d6824300a223fc8f7840d05d60b12017d089005a00540158fb9005e195436f8113003615447dc900f13e223fc6528473081a07aa017c1131f720eb41c8900f11fe3dd4206835f00ce3af4981909b045248ba016c0151f720eb435785d308fa388c0169233070e02cc20981b319e62b3a016ce231f721abc23e8113075a0e4401c8011063e00b44f788d913e500b6008802d15620ffc559402d863e31542fb88c6802b00ac7dc83ad028a174c89b809109aa00ac7dc83ad028a1abc13b85d3072204a423e81b102d6045c0089105186a0f5425a80150f3500ae7dc83ad005a00bc272802b070601543c0402b9f7200b40178785075a00ac6a3803880573ee43cf85cf0152006c2a8900f1d320eb4272803f006e2a3c015403f8226006c2a88fb9201e104c5968fd904ba121c0f540378a2e00fa015cfb901860eb4272801b0aa2403c74c85cf01521e7c0898401006e22bc63b803f0a3624bc58f86d3005600d47d183d703d60fdc73a8f491c563b5475d8df911d6070c2ef403f8b9e1abc0b483f2806f3ee41d684e50b9e0a7c07a8c7b066900be2e7854f015e44da016c6af08fa00b422388f9183a13647ce402d8036388c089802d005e030c2c18f97154d00be0168129201e3ee4357847d115e043410085cf003615440498e230152044c1d683911a8e08fc12a8039063a1b0c7418d7100fe01840a8814f0f1e1e2400888150f2a09240178ab313de0ffc558402f8f3a234c3f6807100e6111430584050c26412455586910926175c2ae402d8252388c7dc8113075a0e448078d4716920d0c3c78815144a4a5c514401b82260384016801b005e195455986fb01e62a9a017c037003600b406186c71f720eb41c886af005e145401f860302520c6c08c805b028210fc31683f309f500fe28a822916c60e44905843f0ade184c242884910320c6c90f402f9f720e448078229005e184c40c879306863e0497c402f889a287494c8a86805b3ee41c8900f04320384016802f0452287c18e833b00761e3c53788150c2610fc2268e1f14f900be00d8655152100b68078fb90722006c32a80e1025200b421f8a1f02222a42016cfb9006e006c32a87851b9e0eb48af812901c208641c8900f005a00ac50f8a91063a016c24984971f463c5a016c01b01c219541148a90805735c46b684911f4635ba00fc049085e004200dc0371f720eb480786af009e1b2400f812900ae006c025802b24160b8c2dc9303049602ac8c991ef07bd00ae310865a80371b247dc874b005a04a4364900f00ca006c99f920b106e03440b0811f005d006e03280571f7200b401f83ad201e0b8c2dc9303029a1b247dc9041075a0e4480786af04961b0400d841907aa40bc02483630a42047c3cb87990d5a00ac41085f31d7a18bc30b84710155006e07d91091f7e006c02380b7056e3852032cfb9075a1b2408182e3201e00b402492f90d820c74125803f0722019420c83d506ca1e5c0158ebd0cde3f0c314862480cb00b401f80fb0cb619bc7e18101019100fe7dc802d02520eb4807803f05c6279c02492f902361efa01fd20b25c62292016c02d1f721b243a5402d805a24dc32d402d8d923ee41d6900f007e09fc016810313ce012411280650f1e43ec97c40658efa44fc3df402d9f72403c034900f1f721b2401f806512a200b408f915680cb10440168296807f1b247dc83ad0722403c032895100de01d4008806902521b2401789e70b7200fc024402f8a4200bc00d80eb241501d6355811f262604cc2b7406f87a2195c1e740658d923ee41d683910206279c2dc8049007e004462186c91f721abc5f980a107a23f0c356851d1f1900fe1128bf5063e1efc17f80651bea01bc01f8d6080af403c239401f809e403c00f826104c600b401880e301ce05842448570808f02d488380b6803f013c364803700ae007c03a80470ade41f4290900f1f7201a42b8404780ea403c7dc86c9075a043c02380830ade1a9c2b88067201e058407180fd0cb60c4c064866f020320dc31240838d92040203ad00f1f721b241d6810f008e01d404184130ade1474265845b1be615c2080c5210add020e8078fb9081a042420983ad0d92043c6be86af0cb6188430c80830ade0edc28e90c51f1a0002041c52111ed01d603a85708003030c00084ca80eb1b248078fb90ade1484034d109205e1062023d01d2082020c06881010ade14747c680c3073e132a00fc04f0d9200dc7dc83ad201e) (ReplayFast.packedGroup 6 0x29ec55a805b00462afc55a891714ae07cc2e6801514f6030400481b1012e3d9a004c009156a245c52b81f3157e05ac00b894b0ff5005e00a8aa514f62afc7c7850f01622a62004c00902522ad448b8a5703e6173400a8a7b157e2a2c2278017012e06c40b58023154a14cc80092c4802f002400a854d1d0211b455a8a7b1516113c094891714ae07cc0c780470bc6012400b85d926323d0c0a38def1a3637dc01a822903cd005e53d8aa50182352c2994009957e2ad448b8a5703e6173400a8a7b187606bc04b816b001200dc5458023154a030400b4037922e295c2e681f3035e05ac61d8097002a29ec01b805b1532008c55f8a7b154a030428784bf23ee3e3a00bc44f24364b12004c91714ae17340f981af02d630ec04b8abf156a17dc00a8a7b0a9a01244fb815f0c2200449648177018215ec7b68ce911f2002200ac91714ae2afc2a6804900ae01844fb8d21156a005c00a40618c9e198202bc5cb008e153402480571a422ad40328fbb1a8e05140304065957e348455a80570a9a01244fb815f018e1e3c40a80f080c300fc6754057937a2afc2a6804902521cd40358ab500ae004403c8d4713ed015e55f81290a9a1cd40358ab50bee3bdc54c80c30d66172c48b8a571f76057c560860d101e202c3158040808f245c52b854d00c2019409480470ce2015c0598c3a80af037c39a404784421534024804710321e4c02b804710321e4c032891714ae0184110854d009201a439a80df056a0aec91a8a2d1f020e4492d4069808e203c7ff8a7b00ca04a4030891714ae2afc2e681f3187606bc96482bf02d62a9462392c51515011e0238ab504424a5c55f4065957e011c55a82210a9a012478580c680c3011c2a6823e80b7112c5354057802201ec8474047808e1ac430f854d0dd223a42e48734808f08842a68049008e1e3406340478a9a011c337807b00a2004469080070a9a01243588cb1154a2afc4588a7b013223a44de4051922e295c358866f19622a943fd8d2101be03044a98a8a808f1fec3588221157e245c52b854d13ee011c0088d2114f6014447485cd03e6188c02b809723c230dc0b5817f0ec62a949518a9880af245c52b81f30ef60aac17b92c280a329ec4fb877b0ea6245c52b89bd014602740ce82f703b24b0a023c9f70ef62afc5608221054a0bfc4ee4041a63e2aea01fc22913b9001e00380471302000c485803f0452276a01fc047000e26040208990800f1ac4023805112de000c48580070dee19a44bd80df11d2257c01f88c080a3001c01180470dee25ea027d0fb13b5011e37a800680834a5c23791f0800f001c43e86fd115900fe044808d010e1fda01dc36b2009001e01d803f000e010401d803f000e011c0248001000e15ec3578669196221747578892808f00ec01f80010b36221a020c669123100fe01f88c5132a266c02388fd009e25840208089010e022c8fd87550efa209467e82a6809f00ec02b89830d620144036404780ae260c3588051007602240468cb112e6013c3ff80470b66258428785c9012a259c6d380be809f266c028899501161e94416804f23e64b5c494867512b20fa4985405780a2265401d91f1105a011c06f896080a3000c334404f807e00ec044808701160ee446983c10786244c1ea83210d6a248465883a72316381c63b841520fa0ab46ee4047807e231401d8089011a021c3ab87ff23f6479c48989730d6a32c201fc9950006244c01f804f130647c441787a711a6011a027c04f109a00ea027c03f11fa26544718041010e022c112804f0ef20aa2027c0890f3a4684023c3e9125100fe01f80418006244a01fc03b01120234011917d12e6259c287803f125237ac469403f80760ce42e686691b4e47ba01dc03f113222d400180010af602244498669008233e44438597111a030c28785d521521fec40087ef0f4e404c469895910ee027c43191a310e6220432a803b113d0106024808d0112479c40087a70ffa1f74000857b23f21abc043812b11a621dc42e847d097a220201fc089010e000c44c80411226011c49488d30f4a1d5c01f88c523f619a48ee8960807f000c48980471252234c3d18825007e260c8f88994807f000c358803e808f000c967930112ce011c8ff88c4808f244c04480870cd247744b0812b1d4647ea020c041000633e2020c0030cd21abc960885d0082170c89b4041808204ac44340418d8a0224043819b0ea21e7446991ef10ed00fe33492c0807305ec0f991ea801b0034024403786f6351c27d402f9652209c1e7402da16a0b22015c0cf0839009619d8a1080370cec02440018036000427d401b805a3ee401583ad006e00942e480010226006c80786af1c3a17c4374841303da00bc3874037805a3ee401585c900361544807800102260eb43578e1d0be21ba42078413005e152435186a70d5631e41e6865b09fe039c277812e805f172405485511626195471084ff01ce098c71f81ea805b07cc88d802b92da0004089801b1f720eb4807802b0caa11940a28049018600b401b802f143900de2bf8e5d1b6e1432017ca6d00762a0a016c0491d7a4c0c1148d81007629b2015c01b0aa238847dc83ad0002006c1c8900f00560b8c02480c314ea289c542831d089215fc803402b9f720eb40a280010226006c8079089005a030c0178477087e4aa401587a904c2)))) (q (q (ReplayFast.packedGroup 6 0x564a0800b166e03244c680030db20ecc42685c9028a0e8c2f5890306dd002e00b80dd000600344a080151c46348400c806b014a002a00cc0030079005e001800d128200547118019001600d402789030746235c423878b1ff21bd450889db103e475400b400b8cda173c113845d001500664a080151c46000c5ed8019223201aa00cc03512820144358800d131a186401c401796da16345634015802e00641bd8903128200d44c680ad0442253c00a401980a2327401a898d10be250400b80ad04420144358800d000600645c6803712c6086c01285cd09a500de00b8035131a217c00c8b8d07e21b64001803720c200844cb4037928217f401a898d015a0144358800d00710096001868b004900664a08017006a2634056822100a21ac400680030dde45f400c85fd0071006635c8e692122009200bc017006a25040568221006e186c0234017806a25040568003044201443588037002e000c5ed80190af6240c28a8211007e2e842a54037928202b401a8221018a069401b403980062f6c01c404796ae00da01cc21b007224fa01ac05123dd009648186f51422207c0298047004a0e5c01a8be080a7284448180770f8e1c62028c6cd11e9011e50883971591005600188d7108e1bd43c5801480870c345d3400d919a00340118860802b0054508403d97de1bdc37a928115aa0e5c04d8a68806f000c345803c801b1ac4023800d0c3e4b02006c04300461b642d380030086051401186d900a601441d18e59076600dc774800c80a3010c011805080a7008c5ab405180061bdc94089b31501013e36c80110cbd011e35880ad0b8a442a021c615118602b200bc8fb0006005c46b400d908e1e2c37b800c8027004c0894041998a389c00e80b7005900fe02a8003238d00f602487c70c9100e680f8bdb0a4d0046008888f0daa010c008c903007a19b42fe8601018a00dc423878b007e423c1108625087e00e432780110fc6010437a869f16d901061128eb4807f00e401e866d0d6223a4324403d8c0200dc423878b018a00f40568221211e210a01ec601018a00dc423878b015a088484780110fc61bd460a8c1725c229a201cc0110c020ce401b88470f16031401e80ad044200e201ec0110db200f4690857c807b348436c803d0022312201ec66d0bfa00f4110862508c210fc21e8601006e211c3f180c50b0217f4358852d1fda141c45e8b98807b00443008339018a00dc423878b0073423c1a186f50e31004630085fd00be00dc423878b044203148478010806f247c06280dd0d16240c36d403582561ddc1a0401380060e8c0248035018a0e4401b865506161abc1ca8a270026341445f8a1d143e11dc6c88d1d1435004e0628012806f0e540628a25074a095432d88ff04520e447dc857b072a03145158037143a166c0834037818a0fa450a831f10ea0fc41c886fb089a1c2451189a500460d7482e81ab01fa2e4201ac3950c6d007e0108f748037006c001801f00a62eb200fc00100362a7432a898d153e27445108473028605ba00dcaa30dfa007c01b801b14fe000c08989a714be113430988190f2601244f590fb131a288200dc0370c12000c00f8039022608fc4d38a5f0d5e30c45c98b590622006c22688db1e1a00d440c84650f261a1c3de8bfd178a03141b04039806e007c52f8003175e327c6208b79089a4b7c40c8793131a013c5f540379546044c00f8003009229fc5258037018a0e54510403794be11341148613102e1fa4000857b08121bec1b087eb153626c400881290b9a44dc15e8c3a806b09cc566401f954600f4000859b003d005e37b88470f16005a012c0c5072e2faa00fc6fb1535006e5868ae116b1005e02489010035005640f80248013000c1d740079926153402380150012008c060800713ee028c00b8735028a02ec04280d301aa02f407e84b1003a394471c8293053a393200bc009002a001c051802301822a9453d89bd157e245c52b80170d2212f43ec8fff1f1e05ac0b68e9d0021005e560800713ee005401180c1154a00244de8a7b157e245c52b8017087e3d8c3ec881b2556238402082e8802f002400a80070146008c0608aa514f6245c52b854d00921d8c54c850f097a1f6c9a1898d1459001e00a8023018229ec55f8007002e2ad42fb80c308963bcc41840178b920322003c00700462a9400a8a7b001226f40238abf122e295c2a6804911622a2c39a8017156a01ec3378099002201443c687e51c1e0cf42998a2d063610fc1f18f47246a18943b892891be60e3a00bca8b0012153400a8a7b137a2afc024803f1f91002601180091582005453d8047157e245c52b854d00922a9406080171516007c01a8abb0ee2030c4fb811308920bfc1128e711e1900d60f985cd11c220a441687e50ffe25b42bd8474803f2a9400b8a8b002a030448b8a5703e6173453d8abf0a9a10fc7f584bb26364c143ec4017802a03040048ac1122e295c0f985cd14f62afc2a6801f087e12ec3ec8fff1036005c470816b157606bc2fe8135023a048a00fc0090d6200540238abf122e295c2a688b700ba0e743128035199604a409d803705d200e491b909120ba0f541c8801e80733fdc0d54037807203b41d9403583e6173435186ab1942244401a801d04ae0a4c3e18126806b146c0f985cd12da14e461d81af017248dc9614009802a) (ReplayFast.packedGroup 5 0x1c00186e100c6003c06180132112005421482790f7e4cec17f89e6801f0024370859b000e40740088059001e119c690846a801f00243708f75003a003a008d01d1eea000c0188245001f00548788136801300240088fb90032003c3028b32801f23fc7dc837100220064409800f0002001c80e8311022607ac06b8016803345f48308373048e15c2008c0ef1f72000c00083af0d8a004400c825a8023044c0038001062242240078011018500661ae863b0076009200bc31103d62a5a008cfb9000600041d7802f06e23b8a007c04b000e0004001823f0622030c310901f0caa464c1948028800f001c0008fb9001e023c01f400f9eea001c00785f11f721b14378919900061b9c01691d1197a000414c8ee92429003e00384ef001e000c2f68cbd17fe3e6c32a8684800f003c02585e90192166c001800f0bde17a400c8c37028a008c2cc80171eea13bc061800700421b8401384ff0216107400880490072004c0958278804f17a401340218bd2009c232401780c63dd2007c02b021600ac007801700020c5a00bc02b0bd2008406d80168043009c27f4017802e01f47ba80e5004100ae7ba84ef0eda00dc01586c5058200f47ba86f1004601045d383f900fa382c27f84db203a00d201ec03700561db45ff8037024a17bc2cd80d5006e00ac16080230d8a1bc423f80a70dc2000c0a28013000e2d3c2858655007100462cd8011148d00e64dc89b5135a25144d54037806e1b9c2e585cd0b920b0c07c8039007a0004021928900060134089806701ee1efa021c003028901060748b7f266100fe362800301fe1bc47ba84ef07fa0eba01ec35d171100e62f48037804e00ca01ac00307f60ebc06c8136806703fc11784fe805f02ac3bf844304a239d4248815480571b9c16440099f7200040044015802a1f52013c0151f75009600a8308803700542184019802a416a00bc0150dd1002e00a86ac800f011400d800b000d0056357800d801a001a008c003002a09542cc84011506060432d835d002208a400c801706062a2200cd0bb0d2a007a00bc57b124e20ec025848721ee10a200ac0c505e100460018d84801b247c005c01511ea250400580c9166e17f41ae8033047208c43588011001a09340668182801b250447a85fd0d9a1ac400886ad0016032459b8033002e1da48268d2106ba00342e4884d10f6010c69291d08023002c4a080c9166e00cc00b88f506ba1b34008823100061b6419b8027008600aa008c94101ba004200bc00b1282032459b80330472213400683e9263e10642bc830d02b600ba00ac00b12822cdc4268d210cde07d44c68015260241848be92670081)) (q (ReplayFast.packedGroup 2 0x1b1437885e90bde001c1fc89191d6e020434b81050016142c2fe8672801f0014004859b1eea1b14001814509de17a42f7800f022e020400d400f80060514378802326321a82002c0050012003c2f485ef006606d2002c0090d8a003c3788cbd0bde001426a801a800b06b4002871c801f00247ba85990b36) (q (ReplayFast.packedGroup 1 0x105a002ca550003003400086e1001a000c44d800d0d8a1bc41f88003003e32747394003801e008c00280090b32166c0018e811f8a05147ba84ef197a) (ReplayFast.packedGroup 0 0x300022ab437f80048007000c00640018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32073 : (runProg 6 (evenMask 217) (s32073,get4 s32073 0) p32073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h100 h104 h111 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s32073 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z4788 u12 12) u76 76),Z811,Z811⟩,⟨Z1606,(R Z5521 u100 100),Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6972,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4007 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1030,(R (R Z4861 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1791,(R (R Z5699 u100 100) u120 120),Z1791,Z1791⟩,⟨(R u127 Z2868 127),Z7208,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4262,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,(R Z5108 u84 84),Z1197,Z1197⟩,⟨(R (R u104 Z2080 104) u120 120),Z6538,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨Z3317,Z7497,Z3317,Z3317⟩⟩,⟨⟨Z641,(R Z4683 u120 120),Z641,Z641⟩,⟨Z1385,(R (R Z5307 u117 117) u120 120),Z1385,Z1385⟩,⟨Z2245,Z6819,Z2245,Z2245⟩,⟨Z3545,(R Z7800 u111 111),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z4805 u12 12) u76 76),Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z5591 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),Z7064,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z269,(R (R Z4028 u12 12) u76 76),Z269,Z269⟩,⟨Z1082,(R (R (R Z4879 u12 12) u76 76) u117 117),Z1082,Z1082⟩,⟨Z1894,Z5766,Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z7274,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4363,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5132 u84 84) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),(R Z6728 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3375,Z7578,Z3375,Z3375⟩⟩,⟨⟨Z680,(R (R Z4734 u12 12) u76 76),Z680,Z680⟩,⟨Z1407,(R (R Z5360 u100 100) u120 120),Z1407,Z1407⟩,⟨(R Z2291 u76 76),Z6859,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3841,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R Z4824 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1713,(R Z5629 u120 120),Z1713,Z1713⟩,⟨(R u116 Z2648 116),Z7097,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4111 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z4901 u12 12) u76 76) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5832 u117 117) u120 120),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z7324,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4498 u100 100) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5180 u84 84) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2175,Z6754,Z2175,Z2175⟩,⟨Z3427,Z7617,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5431 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6892,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1757,(R Z5670 u100 100),Z1757,Z1757⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),Z7154,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4180 u84 84) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z5065 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z6002,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3117 116),Z7434,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z540 u76 76),Z4583,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1359,(R Z5250 u100 100),Z1359,Z1359⟩,⟨Z2217,(R Z6790 u111 111),Z2217,Z2217⟩,⟨Z3489,Z7729,Z3489,Z3489⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4770 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1578 u63 63),(R Z5470 u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2427 u63 63),Z6924,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R (R Z4792 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1623,(R Z5525 u100 100),Z1623,Z1623⟩,⟨Z2560,Z6994,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4012 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R (R (R Z4865 u12 12) u76 76) u120 120),Z1044,Z1044⟩,⟨(R Z1814 u100 100),(R (R Z5705 u100 100) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),Z7220,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4302 u120 120),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1207,(R (R Z5115 u84 84) u100 100),Z1207,Z1207⟩,⟨(R u57 Z2086 57),Z6638,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,Z7512,Z3322,Z3322⟩⟩,⟨⟨Z649,(R Z4700 u120 120),Z649,Z649⟩,⟨Z1390,(R Z5324 u120 120),Z1390,Z1390⟩,⟨Z2253,Z6831,Z2253,Z2253⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R (R (R Z4809 u12 12) u76 76) u117 117),Z879,Z879⟩,⟨(R u1 Z1675 1),(R Z5596 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,Z7072,Z2632,Z2632⟩⟩,⟨⟨Z288,(R (R (R Z4035 u12 12) u76 76) u117 117),Z288,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4884 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1899,(R Z5784 u117 117),Z1899,Z1899⟩,⟨(R u121 Z2962 121),Z7297,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4415,Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z5138 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z6735,Z2136,Z2136⟩,⟨Z3382,Z7588,Z3382,Z3382⟩⟩,⟨⟨Z693,(R (R (R Z4739 u12 12) u76 76) u100 100),Z693,Z693⟩,⟨Z1424,(R Z5387 u120 120),Z1424,Z1424⟩,⟨Z2295,Z6870,Z2295,Z2295⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,(R (R Z4829 u12 12) u76 76),Z922,Z922⟩,⟨Z1723,Z5636,Z1723,Z1723⟩,⟨Z2655,Z7103,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),(R Z4123 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),(R Z4963 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z1954 104),Z5841,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3047 121),Z7345,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z491,(R (R Z4504 u100 100) u120 120),Z491,Z491⟩,⟨Z1322,Z5193,Z1322,Z1322⟩,⟨Z2185,(R Z6761 u111 111),Z2185,Z2185⟩,⟨Z3443,Z7646,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,Z5441,Z1487,Z1487⟩,⟨(R u126 Z2386 126),Z6897,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3984 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),Z972,Z972⟩,⟨(R Z1761 u100 100),(R (R Z5677 u100 100) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7173,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4206 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R (R Z5070 u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6074,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7449,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z545,Z4631,Z545,Z545⟩,⟨Z1366,(R Z5264 u117 117),Z1366,Z1366⟩,⟨Z2225,Z6796,Z2225,Z2225⟩,⟨Z3503,(R Z7745 u111 111),Z3503,Z3503⟩⟩,⟨⟨Z787,(R (R Z4775 u12 12) u76 76),Z787,Z787⟩,⟨(R u127 Z1583 127),(R Z5478 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u104 Z2491 104),Z6932,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,(R Z5530 u100 100),Z1640,Z1640⟩,⟨(R (R Z2585 u54 54) u58 58),Z7046,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4018 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R (R Z4870 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1820,Z5730,Z1820,Z1820⟩,⟨(R u57 Z2945 57),Z7244,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4306,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5123 u84 84) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),Z6716,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,Z7518,Z3351,Z3351⟩⟩,⟨⟨Z653,(R (R Z4711 u117 117) u120 120),Z653,Z653⟩,⟨Z1394,Z5342,Z1394,Z1394⟩,⟨(R Z2264 u12 12),Z6839,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R (R (R Z4814 u12 12) u76 76) u100 100),Z897,Z897⟩,⟨(R u65 Z1695 65),Z5609,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2638 u52 52),(R Z7079 u111 111),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z292,(R (R Z4041 u12 12) u76 76),Z292,Z292⟩,⟨Z1106,(R (R (R Z4890 u12 12) u76 76) u117 117),Z1106,Z1106⟩,⟨(R Z1921 u117 117),(R Z5793 u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7303,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4434,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z5154 u84 84) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2160 u58 58),Z6740,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3388,Z7593,Z3388,Z3388⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4743 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1443 u76 76),Z5395,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6884,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,(R (R Z4833 u12 12) u76 76),Z940,Z940⟩,⟨Z1732,(R Z5648 u117 117),Z1732,Z1732⟩,⟨Z2659,Z7122,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4144 u84 84) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z4992 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1963 104),(R Z5850 u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7400,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z512,Z4531,Z512,Z512⟩,⟨Z1338,(R Z5219 u120 120),Z1338,Z1338⟩,⟨Z2189,Z6770,Z2189,Z2189⟩,⟨Z3451,Z7693,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5447 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z6903,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3665⟩⟩,⟨⟨⟨Z157,(R (R Z3990 u12 12) u76 76),Z157,Z157⟩,⟨Z978,(R (R Z4852 u12 12) u76 76),Z978,Z978⟩,⟨Z1765,(R (R Z5684 u100 100) u120 120),Z1765,Z1765⟩,⟨(R u126 Z2818 126),Z7179,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4230,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5080 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z6142,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7465 u111 111),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z621,(R Z4640 u120 120),Z621,Z621⟩,⟨Z1372,Z5277,Z1372,Z1372⟩,⟨(R Z2237 u111 111),Z6802,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3517,Z7753,Z3517,Z3517⟩⟩,⟨⟨Z799,(R (R Z4779 u12 12) u76 76),Z799,Z799⟩,⟨(R u127 Z1589 127),Z5492,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6939,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5569 u120 120),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2590 116),Z7055,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z262,(R (R Z4023 u12 12) u76 76),Z262,Z262⟩,⟨(R Z1075 u117 117),(R (R Z4874 u12 12) u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5754,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2949 121),Z7265,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4322 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5128 u84 84) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),Z6721,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,(R Z7549 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4722 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1399,(R Z5349 u120 120),Z1399,Z1399⟩,⟨Z2274,(R Z6845 u111 111),Z2274,Z2274⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R (R Z4819 u12 12) u76 76),Z909,Z909⟩,⟨(R u65 Z1703 65),Z5617,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2644 116),Z7089,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z296,(R Z4052 u84 84),Z296,Z296⟩,⟨Z1114,(R (R (R Z4895 u12 12) u76 76) u120 120),Z1114,Z1114⟩,⟨Z1931,(R Z5814 u120 120),Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z7312,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,(R Z4460 u120 120),Z483,Z483⟩,⟨Z1288,(R Z5170 u84 84),Z1288,Z1288⟩,⟨Z2166,Z6748,Z2166,Z2166⟩,⟨Z3417,Z7608,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,(R Z5413 u117 117),Z1447,Z1447⟩,⟨(R (R Z2344 u111 111) u125 125),Z6888,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3931,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z958,(R (R (R Z4838 u12 12) u76 76) u100 100),Z958,Z958⟩,⟨Z1744,(R Z5661 u100 100),Z1744,Z1744⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7133,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4160 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5058 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1969,Z5962,Z1969,Z1969⟩,⟨Z3071,Z7413,Z3071,Z3071⟩⟩,⟨⟨(R Z518 u12 12),Z4571,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1346,Z5239,Z1346,Z1346⟩,⟨Z2204,Z6782,Z2204,Z2204⟩,⟨Z3469,(R Z7709 u111 111),Z3469,Z3469⟩⟩,⟨⟨Z758,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),Z758,Z758⟩,⟨Z1565,Z5458,Z1565,Z1565⟩,⟨Z2423,Z6918,Z2423,Z2423⟩,Z3671⟩⟩,⟨⟨⟨Z164,(R (R Z3996 u12 12) u76 76),Z164,Z164⟩,⟨Z987,(R (R (R Z4856 u12 12) u76 76) u120 120),Z987,Z987⟩,⟨Z1787,(R (R Z5690 u100 100) u120 120),Z1787,Z1787⟩,⟨Z2832,(R Z7199 u111 111),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z361 71),(R Z4243 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1183,(R Z5088 u84 84),Z1183,Z1183⟩,⟨(R u104 Z2071 104),Z6374,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7490,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z629,(R Z4659 u117 117),Z629,Z629⟩,⟨Z1378,(R Z5289 u120 120),Z1378,Z1378⟩,⟨(R Z2241 u111 111),Z6811,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3527,Z7772,Z3527,Z3527⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4784 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u127 Z1595 127),(R Z5506 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2515 57),Z6955,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4789 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1611,(R Z5522 u100 100),Z1611,Z1611⟩,⟨(R u121 Z2547 121),Z6976,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4008 u12 12) u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1032,(R (R Z4862 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1805,(R Z5700 u100 100),Z1805,Z1805⟩,⟨(R u127 Z2869 127),Z7211,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4266 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1200,(R (R Z5111 u84 84) u117 117),Z1200,Z1200⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),Z6602,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨Z3318,Z7503,Z3318,Z3318⟩⟩,⟨⟨Z644,Z4687,Z644,Z644⟩,⟨Z1387,(R Z5308 u117 117),Z1387,Z1387⟩,⟨Z2247,Z6825,Z2247,Z2247⟩,⟨Z3547,(R Z7812 u111 111),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3792,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,(R (R Z4806 u12 12) u76 76),Z866,Z866⟩,⟨(R u1 Z1666 1),(R Z5592 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z7065 u111 111),Z2605,Z2605⟩⟩,⟨⟨Z270,(R (R Z4030 u12 12) u76 76),Z270,Z270⟩,⟨Z1088,(R (R (R Z4880 u12 12) u76 76) u120 120),Z1088,Z1088⟩,⟨Z1895,(R Z5771 u120 120),Z1895,Z1895⟩,⟨(R u121 Z2956 121),(R Z7275 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4364,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),Z6732,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,Z7580,Z3376,Z3376⟩⟩,⟨⟨Z683,(R (R Z4735 u12 12) u76 76),Z683,Z683⟩,⟨Z1409,Z5371,Z1409,Z1409⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6860 u111 111),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z914 u84 84),(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1714,Z5630,Z1714,Z1714⟩,⟨(R u116 Z2649 116),Z7098,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4112 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),(R (R Z4918 u84 84) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z1951 104),(R Z5833 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3034 57),Z7328,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4499 u100 100) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5187 u84 84) u117 117) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2177,Z6756,Z2177,Z2177⟩,⟨Z3428,Z7639,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5433,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6893,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1758,(R Z5673 u100 100),Z1758,Z1758⟩,⟨Z2735,(R Z7155 u111 111),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R Z4183 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5066 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6014,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3120 u128 128),Z7437,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z541 u76 76),Z4603,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1362,(R Z5251 u100 100),Z1362,Z1362⟩,⟨Z2219,Z6793,Z2219,Z2219⟩,⟨Z3498,Z7741,Z3498,Z3498⟩⟩,⟨⟨Z782,(R (R Z4771 u12 12) u76 76),Z782,Z782⟩,⟨Z1580,Z5471,Z1580,Z1580⟩,⟨Z2454,Z6925,Z2454,Z2454⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R (R Z4793 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u64 Z1626 64),(R Z5526 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7009,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4014 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R Z4866 u12 12) u76 76),Z1046,Z1046⟩,⟨(R Z1815 u100 100),(R Z5714 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2939 57),Z7227,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4303 u120 120),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1210,(R Z5117 u84 84),Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z6642 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z7513,Z3323,Z3323⟩⟩,⟨⟨Z650,Z4703,Z650,Z650⟩,⟨Z1391,Z5325,Z1391,Z1391⟩,⟨Z2254,Z6832,Z2254,Z2254⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R (R (R Z4810 u12 12) u76 76) u120 120),Z882,Z882⟩,⟨(R u65 Z1689 65),(R Z5605 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),Z7074,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z289,(R (R (R Z4038 u12 12) u76 76) u120 120),Z289,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z4885 u12 12) u76 76) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1908,(R Z5786 u120 120),Z1908,Z1908⟩,⟨(R u121 Z2963 121),Z7298,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,(R Z4422 u100 100),Z459,Z459⟩,⟨(R u121 Z1271 121),(R Z5142 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6737,Z2151,Z2151⟩,⟨Z3384,Z7589,Z3384,Z3384⟩⟩,⟨⟨Z696,(R (R Z4740 u12 12) u76 76),Z696,Z696⟩,⟨Z1427,Z5388,Z1427,Z1427⟩,⟨Z2310,(R Z6871 u111 111),Z2310,Z2310⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R Z4830 u12 12) u76 76),Z926,Z926⟩,⟨Z1724,(R Z5640 u120 120),Z1724,Z1724⟩,⟨Z2656,(R Z7104 u111 111),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),(R Z4128 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z4976 u120 120),Z1129,Z1129⟩,⟨Z1960,Z5845,Z1960,Z1960⟩,⟨(R u121 Z3048 121),Z7354,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4506 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1328,Z5200,Z1328,Z1328⟩,⟨Z2186,Z6764,Z2186,Z2186⟩,⟨Z3445,Z7669,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5444 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),(R Z6898 u111 111),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3986 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R (R (R Z4847 u12 12) u76 76) u100 100),Z973,Z973⟩,⟨(R Z1762 u100 100),(R Z5678 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7174,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4211,Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5071 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6114,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u127 Z3255 127),Z7454,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z599,(R Z4635 u117 117),Z599,Z599⟩,⟨Z1368,Z5266,Z1368,Z1368⟩,⟨Z2230,Z6797,Z2230,Z2230⟩,⟨Z3505,Z7748,Z3505,Z3505⟩⟩,⟨⟨Z788,(R (R Z4776 u12 12) u76 76),Z788,Z788⟩,⟨Z1585,(R Z5485 u120 120),Z1585,Z1585⟩,⟨Z2493,Z6933,Z2493,Z2493⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R Z4797 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1649,(R Z5539 u120 120),Z1649,Z1649⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7049,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4019 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z4871 u12 12) u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1822,(R Z5735 u120 120),Z1822,Z1822⟩,⟨(R u57 Z2946 57),Z7249,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4307,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5124 u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),Z6717,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3352,Z7523,Z3352,Z3352⟩⟩,⟨⟨Z654,(R (R Z4712 u117 117) u120 120),Z654,Z654⟩,⟨Z1395,Z5344,Z1395,Z1395⟩,⟨(R Z2267 u12 12),Z6840,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,(R (R Z4815 u12 12) u76 76),Z899,Z899⟩,⟨(R u65 Z1698 65),(R Z5613 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2640 116),Z7082,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z293,(R (R Z4042 u12 12) u76 76),Z293,Z293⟩,⟨Z1108,(R (R (R Z4891 u12 12) u76 76) u120 120),Z1108,Z1108⟩,⟨(R Z1922 u117 117),Z5794,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7304 u111 111),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z472,Z4438,Z472,Z472⟩,⟨(R u121 Z1279 121),(R Z5157 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6741,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3390,(R Z7594 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4744 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5400 u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6885,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,(R (R (R Z4834 u12 12) u76 76) u117 117),Z942,Z942⟩,⟨Z1734,(R Z5650 u120 120),Z1734,Z1734⟩,⟨Z2665,Z7124,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),(R Z4147 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z4999 u100 100) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1965 104),(R Z5860 u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z3058 121),Z7404,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4539 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1339 u94 94),Z5220,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2194,Z6771,Z2194,Z2194⟩,⟨Z3454,Z7697,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1499 u125 125),(R (R Z5451 u100 100) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2394 126),Z6905,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3666⟩⟩,⟨⟨⟨Z160,(R (R Z3991 u12 12) u76 76),Z160,Z160⟩,⟨Z981,(R (R Z4853 u12 12) u76 76),Z981,Z981⟩,⟨Z1770,(R Z5685 u100 100),Z1770,Z1770⟩,⟨(R (R Z2821 u117 117) u120 120),Z7193,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4231,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R Z5082 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z6206,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7468,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z625,Z4643,Z625,Z625⟩,⟨Z1373,Z5278,Z1373,Z1373⟩,⟨(R Z2238 u111 111),Z6807,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3519,Z7755,Z3519,Z3519⟩⟩,⟨⟨Z800,(R (R (R Z4780 u12 12) u76 76) u117 117),Z800,Z800⟩,⟨Z1591,(R Z5500 u120 120),Z1591,Z1591⟩,⟨Z2507,Z6942,Z2507,Z2507⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z4802 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1657 u128 128),(R Z5587 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2596,Z7058,Z2596,Z2596⟩⟩,⟨⟨Z265,(R (R Z4024 u12 12) u76 76),Z265,Z265⟩,⟨Z1076,(R (R Z4876 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1871,(R Z5758 u120 120),Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z7268,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4358 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5129 u84 84) u100 100),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,Z7553,Z3359,Z3359⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4723 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1401,Z5350,Z1401,Z1401⟩,⟨Z2280,Z6848,Z2280,Z2280⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R (R Z4820 u12 12) u76 76),Z910,Z910⟩,⟨(R u65 Z1704 65),(R Z5622 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2645 116),Z7091,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z297,Z4080,Z297,Z297⟩,⟨Z1115,(R (R Z4896 u12 12) u76 76),Z1115,Z1115⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5820 u120 120),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z7316,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,Z4462,Z484,Z484⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5175 u84 84) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2169,Z6750,Z2169,Z2169⟩,⟨Z3422,(R Z7609 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,(R Z5415 u120 120),Z1461,Z1461⟩,⟨(R (R Z2345 u111 111) u125 125),Z6889,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3642⟩⟩,⟨⟨⟨Z87,(R (R Z3974 u12 12) u76 76),Z87,Z87⟩,⟨Z961,(R (R (R Z4839 u12 12) u76 76) u100 100),Z961,Z961⟩,⟨Z1746,(R Z5663 u100 100),Z1746,Z1746⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),Z7145,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4167 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5059 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R (R Z3095 u52 52) u58 58),Z7416,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z519,(R Z4575 u117 117),Z519,Z519⟩,⟨Z1349,(R Z5243 u117 117),Z1349,Z1349⟩,⟨Z2207,Z6783,Z2207,Z2207⟩,⟨Z3470,Z7711,Z3470,Z3470⟩⟩,⟨⟨Z773,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),Z773,Z773⟩,⟨Z1574,(R Z5461 u120 120),Z1574,Z1574⟩,⟨(R Z2424 u63 63),Z6919,(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3674⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z3998 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z992 u52 52),(R (R Z4857 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1788,(R Z5691 u100 100),Z1788,Z1788⟩,⟨Z2838,Z7202,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z362 71),(R Z4244 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1187,(R (R Z5098 u84 84) u117 117),Z1187,Z1187⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u120 120),Z6410,(R (R u104 (R Z2077 u100 100) 104) u120 120),(R (R u104 (R Z2077 u100 100) 104) u120 120)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7491,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z631,(R Z4663 u120 120),Z631,Z631⟩,⟨Z1379,Z5290,Z1379,Z1379⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,⟨Z3530,(R Z7773 u111 111),Z3530,Z3530⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4785 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u127 Z1597 127),(R Z5509 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2518 57),Z6961,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z4790 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1612,(R Z5523 u100 100),Z1612,Z1612⟩,⟨(R u121 Z2548 121),Z6978,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4010 u12 12) u76 76),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1038,(R (R Z4863 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1808,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1808,Z1808⟩,⟨(R (R Z2874 u117 117) u120 120),Z7216,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4292,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1203,(R (R Z5112 u84 84) u120 120),Z1203,Z1203⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),Z6614,(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨Z3319,Z7505,Z3319,Z3319⟩⟩,⟨⟨Z646,(R Z4695 u117 117),Z646,Z646⟩,⟨Z1388,(R Z5310 u120 120),Z1388,Z1388⟩,⟨Z2248,(R Z6826 u111 111),Z2248,Z2248⟩,⟨Z3548,Z7814,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,(R (R Z4807 u12 12) u76 76),Z875,Z875⟩,⟨(R u1 Z1672 1),(R (R Z5594 u100 100) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z7068,Z2611,Z2611⟩⟩,⟨⟨Z272,(R (R Z4032 u12 12) u76 76),Z272,Z272⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4881 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1897,Z5772,Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z7293,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4376 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5135 u84 84) u100 100) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z6733,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,Z7581,Z3378,Z3378⟩⟩,⟨⟨Z687,(R (R Z4736 u12 12) u76 76),Z687,Z687⟩,⟨Z1412,(R Z5379 u120 120),Z1412,Z1412⟩,⟨(R (R Z2293 u76 76) u100 100),Z6865,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,(R (R Z4827 u12 12) u76 76),Z915,Z915⟩,⟨Z1715,Z5632,Z1715,Z1715⟩,⟨Z2651,Z7099,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),Z4115,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1126 u94 94),(R Z4933 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z1952 104),(R Z5835 u120 120),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7329 u111 111),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4500 u100 100) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1316,(R (R Z5188 u84 84) u117 117),Z1316,Z1316⟩,⟨Z2180,Z6757,Z2180,Z2180⟩,⟨Z3430,Z7644,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,Z5435,Z1484,Z1484⟩,⟨(R u126 Z2382 126),Z6894,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R (R (R Z4844 u12 12) u76 76) u100 100),Z969,Z969⟩,⟨(R Z1759 u100 100),(R Z5675 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7160 u111 111),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4184 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z5067 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),(R Z6018 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3204 126),Z7445,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4610 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1363,(R (R Z5255 u100 100) u120 120),Z1363,Z1363⟩,⟨Z2223,Z6794,Z2223,Z2223⟩,⟨Z3500,Z7742,Z3500,Z3500⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1581,Z5474,Z1581,Z1581⟩,⟨Z2461,Z6926,Z2461,Z2461⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z4794 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,(R (R Z5528 u100 100) u117 117),Z1637,Z1637⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7018,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4015 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R (R Z4868 u12 12) u76 76),Z1049,Z1049⟩,⟨(R Z1816 u100 100),Z5723,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z2940 57),Z7240,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,(R Z4304 u120 120),Z387,Z387⟩,⟨Z1222,(R Z5119 u84 84),Z1222,Z1222⟩,⟨(R u57 Z2093 57),Z6713,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3326,Z7514,Z3326,Z3326⟩⟩,⟨⟨Z651,Z4704,Z651,Z651⟩,⟨Z1392,(R Z5337 u120 120),Z1392,Z1392⟩,⟨Z2256,Z6835,Z2256,Z2256⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R (R Z4811 u12 12) u76 76),Z887,Z887⟩,⟨(R u65 Z1692 65),Z5606,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),Z7075,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z290,(R (R (R Z4039 u12 12) u76 76) u120 120),Z290,Z290⟩,⟨Z1103,(R (R (R Z4886 u12 12) u76 76) u120 120),Z1103,Z1103⟩,⟨Z1919,Z5789,Z1919,Z1919⟩,⟨(R (R u121 Z2964 121) u125 125),Z7299,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),Z4427,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),(R (R Z5145 u84 84) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6738,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3385,Z7590,Z3385,Z3385⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4741 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1433,Z5391,Z1433,Z1433⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6878 u111 111),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,(R (R Z4831 u12 12) u76 76),Z928,Z928⟩,⟨Z1726,(R Z5644 u120 120),Z1726,Z1726⟩,⟨Z2657,Z7112,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),(R Z4131 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z4983,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1961 104),(R (R Z5847 u117 117) u120 120),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7373,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z493,(R Z4508 u100 100),Z493,Z493⟩,⟨(R Z1336 u94 94),Z5214,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2187,Z6766,Z2187,Z2187⟩,⟨Z3446,Z7689,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5445 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z6900,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3987 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,(R (R Z4849 u12 12) u76 76),Z975,Z975⟩,⟨Z1763,(R Z5682 u100 100),Z1763,Z1763⟩,⟨(R u126 Z2815 126),Z7175,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4214,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5073 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6130,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7461,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z609,(R Z4638 u120 120),Z609,Z609⟩,⟨Z1369,(R Z5274 u120 120),Z1369,Z1369⟩,⟨Z2235,Z6798,Z2235,Z2235⟩,⟨Z3506,Z7750,Z3506,Z3506⟩⟩,⟨⟨Z794,(R (R Z4777 u12 12) u76 76),Z794,Z794⟩,⟨(R u127 Z1586 127),Z5486,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u104 Z2495 104),Z6936,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z4799 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5548 u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2587 116),(R Z7050 u111 111),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4020 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u117 117),(R (R (R Z4872 u12 12) u76 76) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1827,Z5736,Z1827,Z1827⟩,⟨(R u57 Z2947 57),Z7250,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4308,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),(R Z5125 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2112 121),Z6719,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3353,Z7539,Z3353,Z3353⟩⟩,⟨⟨Z657,(R Z4715 u117 117),Z657,Z657⟩,⟨Z1396,Z5345,Z1396,Z1396⟩,⟨Z2269,Z6841,Z2269,Z2269⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨Z907,(R (R Z4816 u12 12) u76 76),Z907,Z907⟩,⟨(R u65 Z1700 65),(R Z5614 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2642 116),Z7084,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z294,(R (R Z4043 u12 12) u76 76),Z294,Z294⟩,⟨Z1109,(R (R Z4892 u12 12) u76 76),Z1109,Z1109⟩,⟨(R Z1923 u117 117),(R Z5798 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7308,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z473,(R Z4454 u117 117),Z473,Z473⟩,⟨(R u121 Z1280 121),(R (R Z5162 u84 84) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6744,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3413,Z7596,Z3413,Z3413⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4745 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5401,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2339,Z6886,Z2339,Z2339⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R (R (R Z4835 u12 12) u76 76) u120 120),Z943,Z943⟩,⟨Z1735,(R (R Z5659 u100 100) u117 117),Z1735,Z1735⟩,⟨(R u116 Z2694 116),Z7129,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4148 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5039 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1966 104),(R (R Z5869 u117 117) u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3059 121),Z7407,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4543 u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1340 u94 94),(R Z5235 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2196,Z6779,Z2196,Z2196⟩,⟨Z3455,Z7705,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,(R Z5452 u100 100),Z1553,Z1553⟩,⟨Z2402,Z6906,Z2402,Z2402⟩,Z3668⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3992 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z982,(R (R Z4854 u12 12) u76 76),Z982,Z982⟩,⟨Z1771,(R Z5687 u100 100),Z1771,Z1771⟩,⟨Z2825,Z7195,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R Z4239 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,(R (R Z5085 u84 84) u120 120),Z1177,Z1177⟩,⟨(R u71 Z2022 71),Z6266,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7470,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z626,Z4644,Z626,Z626⟩,⟨Z1375,(R Z5282 u120 120),Z1375,Z1375⟩,⟨Z2239,Z6808,Z2239,Z2239⟩,⟨Z3521,(R Z7763 u111 111),Z3521,Z3521⟩⟩,⟨⟨Z804,(R (R (R Z4781 u12 12) u76 76) u120 120),Z804,Z804⟩,⟨(R u127 Z1592 127),(R (R Z5503 u117 117) u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2509 57),Z6948,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z4803 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5588 u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2598 116),Z7060,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z267,(R (R Z4026 u12 12) u76 76),Z267,Z267⟩,⟨Z1077,(R (R Z4877 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1879,Z5759,Z1879,Z1879⟩,⟨(R u121 Z2952 121),(R Z7269 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4360 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5130 u84 84) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z6724,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3372,Z7563,Z3372,Z3372⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4724 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1403,(R Z5354 u100 100),Z1403,Z1403⟩,⟨(R Z2289 u100 100),Z6849,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z911 u84 84),(R (R Z4821 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1706,Z5623,Z1706,Z1706⟩,⟨(R u116 Z2646 116),(R Z7092 u111 111),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z298,Z4088,Z298,Z298⟩,⟨Z1118,(R (R (R (R Z4898 u12 12) u76 76) u117 117) u120 120),Z1118,Z1118⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5821,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z7320,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z485,(R Z4476 u100 100),Z485,Z485⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5176 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2171,Z6751,Z2171,Z2171⟩,⟨Z3424,Z7614,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4749 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5424,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),Z6890,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3644⟩⟩,⟨⟨⟨Z88,(R (R Z3975 u12 12) u76 76),Z88,Z88⟩,⟨(R Z964 u84 84),(R (R (R Z4840 u12 12) u76 76) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1755,(R Z5665 u100 100),Z1755,Z1755⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7148,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4168 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5060 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨(R u116 Z3105 116),Z7419,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z531,(R Z4578 u120 120),Z531,Z531⟩,⟨Z1352,(R Z5244 u120 120),Z1352,Z1352⟩,⟨Z2210,Z6786,Z2210,Z2210⟩,⟨Z3471,Z7714,Z3471,Z3471⟩⟩,⟨⟨Z774,(R (R (R Z4766 u12 12) u76 76) u84 84),Z774,Z774⟩,⟨(R Z1576 u63 63),Z5462,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R Z2425 u63 63),Z6920,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3675⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z3999 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z996 u52 52),(R (R Z4859 u12 12) u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1789,(R (R Z5695 u100 100) u120 120),Z1789,Z1789⟩,⟨(R Z2850 u63 63),Z7203,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4247,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,(R (R Z5099 u84 84) u120 120),Z1193,Z1193⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6422,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7492,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z632,(R Z4664 u120 120),Z632,Z632⟩,⟨Z1381,(R Z5295 u120 120),Z1381,Z1381⟩,⟨Z2243,(R Z6815 u111 111),Z2243,Z2243⟩,⟨Z3531,Z7778,Z3531,Z3531⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4786 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u127 Z1598 127),Z5513,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2535 121),Z6964,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4791 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,(R Z5524 u100 100),Z1614,Z1614⟩,⟨(R Z2556 u117 117),Z6988,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4011 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,(R (R (R Z4864 u12 12) u76 76) u117 117),Z1041,Z1041⟩,⟨(R Z1813 u100 100),(R (R Z5703 u100 100) u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u64 Z2887 64),Z7217,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4300 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1205,(R Z5113 u84 84),Z1205,Z1205⟩,⟨Z2083,(R Z6618 u111 111),Z2083,Z2083⟩,⟨Z3321,Z7508,Z3321,Z3321⟩⟩,⟨⟨Z647,(R Z4699 u120 120),Z647,Z647⟩,⟨Z1389,Z5321,Z1389,Z1389⟩,⟨Z2250,Z6829,Z2250,Z2250⟩,⟨Z3550,(R Z7827 u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,(R (R Z4808 u12 12) u76 76),Z877,Z877⟩,⟨(R u1 Z1674 1),(R (R Z5595 u100 100) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z7069,Z2613,Z2613⟩⟩,⟨⟨Z287,(R (R (R Z4034 u12 12) u76 76) u117 117),Z287,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4883 u12 12) u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1898,(R (R Z5783 u117 117) u120 120),Z1898,Z1898⟩,⟨(R u121 Z2961 121),Z7294,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,Z4379,Z436,Z436⟩,⟨(R u121 Z1268 121),(R (R Z5136 u84 84) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2131,Z6734,Z2131,Z2131⟩,⟨Z3380,Z7584,Z3380,Z3380⟩⟩,⟨⟨Z689,(R (R Z4738 u12 12) u76 76),Z689,Z689⟩,⟨Z1421,Z5383,Z1421,Z1421⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6866 u111 111),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z916 u84 84),(R (R Z4828 u12 12) u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1720,(R Z5635 u120 120),Z1720,Z1720⟩,⟨Z2652,Z7100,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z4116,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),(R Z4934 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z1953 104),(R Z5840 u120 120),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z3046 121),Z7333,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4502 u100 100) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1317,(R (R Z5190 u84 84) u120 120),Z1317,Z1317⟩,⟨Z2183,Z6760,Z2183,Z2183⟩,⟨Z3441,Z7645,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,(R Z5440 u120 120),Z1485,Z1485⟩,⟨(R u126 Z2384 126),Z6895,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3982 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),Z971,Z971⟩,⟨(R Z1760 u100 100),(R (R Z5676 u100 100) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7167 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4202,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6030,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),Z7446,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4615,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1364,(R Z5256 u100 100),Z1364,Z1364⟩,⟨Z2224,Z6795,Z2224,Z2224⟩,⟨Z3501,Z7744,Z3501,Z3501⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4774 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1582,Z5476,Z1582,Z1582⟩,⟨(R u64 Z2464 64),Z6928,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1638,(R (R Z5529 u100 100) u120 120),Z1638,Z1638⟩,⟨(R (R Z2584 u52 52) u58 58),Z7037,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4016 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R (R Z4869 u12 12) u76 76),Z1060,Z1060⟩,⟨Z1817,(R Z5729 u120 120),Z1817,Z1817⟩,⟨(R u57 Z2941 57),Z7241,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4305,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R Z5121 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),Z6715,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,Z7515,Z3339,Z3339⟩⟩,⟨⟨Z652,(R (R Z4710 u117 117) u120 120),Z652,Z652⟩,⟨Z1393,(R Z5340 u100 100),Z1393,Z1393⟩,⟨Z2259,(R Z6836 u111 111),Z2259,Z2259⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R (R Z4813 u12 12) u76 76),Z895,Z895⟩,⟨(R u65 Z1694 65),Z5608,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),Z7078,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z291,(R (R (R Z4040 u12 12) u76 76) u120 120),Z291,Z291⟩,⟨Z1105,(R (R Z4887 u12 12) u76 76),Z1105,Z1105⟩,⟨(R Z1920 u117 117),(R Z5792 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7300,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4430,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5151 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6739,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3386,Z7591,Z3386,Z3386⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4742 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5394 u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6880,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,(R (R Z4832 u12 12) u76 76),Z938,Z938⟩,⟨Z1729,(R (R Z5647 u117 117) u120 120),Z1729,Z1729⟩,⟨Z2658,Z7114,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4142 u84 84) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z4988 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1962 104),(R Z5848 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7398,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z509,Z4524,Z509,Z509⟩,⟨(R Z1337 u94 94),Z5216,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2188,Z6769,Z2188,Z2188⟩,⟨Z3449,Z7690,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5446 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z6901,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3663⟩⟩,⟨⟨⟨Z141,(R (R Z3988 u12 12) u76 76),Z141,Z141⟩,⟨Z976,(R (R Z4850 u12 12) u76 76),Z976,Z976⟩,⟨(R Z1764 u100 100),(R (R Z5683 u100 100) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2816 126),Z7176,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4218,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5074 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6138,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7464,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z615,(R Z4639 u120 120),Z615,Z615⟩,⟨Z1370,Z5275,Z1370,Z1370⟩,⟨(R Z2236 u111 111),Z6799,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3512,(R Z7751 u111 111),Z3512,Z3512⟩⟩,⟨⟨Z798,(R (R Z4778 u12 12) u76 76),Z798,Z798⟩,⟨(R u127 Z1588 127),(R Z5491 u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u104 Z2498 104),Z6938,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z4800 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5556 u120 120),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2589 116),Z7054,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z247,(R (R Z4022 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1074 u117 117),(R (R (R Z4873 u12 12) u76 76) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1833,(R Z5748 u117 117),Z1833,Z1833⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7253,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4318,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5127 u84 84) u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),Z6720,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,Z7548,Z3355,Z3355⟩⟩,⟨⟨Z663,(R Z4716 u117 117),Z663,Z663⟩,⟨Z1398,(R Z5348 u117 117),Z1398,Z1398⟩,⟨Z2271,Z6844,Z2271,Z2271⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R (R Z4817 u12 12) u76 76),Z908,Z908⟩,⟨(R u65 Z1701 65),Z5615,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2643 116),Z7086,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z295,(R (R Z4044 u12 12) u76 76),Z295,Z295⟩,⟨Z1112,(R (R (R Z4894 u12 12) u76 76) u117 117),Z1112,Z1112⟩,⟨Z1924,Z5800,Z1924,Z1924⟩,⟨Z3018,Z7309,Z3018,Z3018⟩⟩,⟨⟨Z476,(R Z4458 u120 120),Z476,Z476⟩,⟨Z1282,(R (R Z5169 u84 84) u120 120),Z1282,Z1282⟩,⟨Z2164,(R Z6745 u111 111),Z2164,Z2164⟩,⟨Z3415,Z7605,Z3415,Z3415⟩⟩,⟨⟨Z705,(R (R Z4746 u12 12) u76 76),Z705,Z705⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5412 u117 117) u120 120),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6887,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3895 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z956,(R (R Z4836 u12 12) u76 76),Z956,Z956⟩,⟨Z1743,(R (R Z5660 u100 100) u120 120),Z1743,Z1743⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z7130,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4154 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5057 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,Z5958,Z1968,Z1968⟩,⟨(R u121 Z3060 121),Z7412,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4548,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1341,Z5237,Z1341,Z1341⟩,⟨Z2198,Z6780,Z2198,Z2198⟩,⟨Z3456,Z7708,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1564,Z5454,Z1564,Z1564⟩,⟨Z2406,Z6913,Z2406,Z2406⟩,Z3670⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3995 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z984,(R (R (R Z4855 u12 12) u76 76) u117 117),Z984,Z984⟩,⟨Z1773,(R (R Z5689 u100 100) u117 117),Z1773,Z1773⟩,⟨Z2826,Z7198,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z342 7),(R Z4242 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5086 u84 84),Z1182,Z1182⟩,⟨(R u104 Z2058 104),Z6322,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7489,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z628,Z4655,Z628,Z628⟩,⟨Z1376,Z5283,Z1376,Z1376⟩,⟨(R Z2240 u111 111),Z6810,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3524,Z7769,Z3524,Z3524⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4782 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u127 Z1594 127),(R Z5504 u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2512 57),Z6951,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R Z4804 u12 12) u76 76),Z859,Z859⟩,⟨Z1659,(R Z5589 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2599 116),Z7061,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z268,(R (R Z4027 u12 12) u76 76),Z268,Z268⟩,⟨Z1079,(R (R Z4878 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1893,(R Z5765 u120 120),Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z7272,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4362,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5131 u84 84) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6727,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,Z7568,Z3373,Z3373⟩⟩,⟨⟨Z679,(R (R (R Z4733 u12 12) u76 76) u84 84),Z679,Z679⟩,⟨Z1405,(R Z5356 u100 100),Z1405,Z1405⟩,⟨(R (R Z2290 u76 76) u100 100),Z6852,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z912 u84 84),(R (R (R Z4823 u12 12) u76 76) u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1712,(R Z5628 u117 117),Z1712,Z1712⟩,⟨(R u116 Z2647 116),Z7096,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4092,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1121,Z1121⟩,⟨(R (R Z1949 u46 46) u54 54),Z5830,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z7322,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z486,(R Z4478 u100 100),Z486,Z486⟩,⟨(R Z1312 u58 58),(R (R Z5179 u84 84) u117 117),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2173,Z6753,Z2173,Z2173⟩,⟨Z3425,(R Z7615 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5428 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6891,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3976 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R (R (R Z4841 u12 12) u76 76) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1756,(R (R Z5669 u100 100) u120 120),Z1756,Z1756⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R Z7149 u111 111),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4178 u84 84) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R (R Z5061 u84 84) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5998,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z3106 116),Z7427,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z535,(R Z4579 u120 120),Z535,Z535⟩,⟨Z1358,Z5245,Z1358,Z1358⟩,⟨Z2212,Z6789,Z2212,Z2212⟩,⟨Z3472,(R Z7727 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4768 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1577 u63 63),Z5467,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2426 u63 63),Z6922,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1023,(R (R Z4860 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1790,(R Z5696 u100 100),Z1790,Z1790⟩,⟨(R Z2851 u63 63),Z7204,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4248,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1195,(R Z5100 u84 84),Z1195,Z1195⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),Z6506,(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7494,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z635,(R Z4679 u117 117),Z635,Z635⟩,⟨Z1384,Z5296,Z1384,Z1384⟩,⟨Z2244,Z6818,Z2244,Z2244⟩,⟨Z3534,Z7799,Z3534,Z3534⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4787 u12 12) u76 76) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1600,(R Z5518 u120 120),Z1600,Z1600⟩,⟨(R u121 Z2541 121),Z6967,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32073 ok32073)
