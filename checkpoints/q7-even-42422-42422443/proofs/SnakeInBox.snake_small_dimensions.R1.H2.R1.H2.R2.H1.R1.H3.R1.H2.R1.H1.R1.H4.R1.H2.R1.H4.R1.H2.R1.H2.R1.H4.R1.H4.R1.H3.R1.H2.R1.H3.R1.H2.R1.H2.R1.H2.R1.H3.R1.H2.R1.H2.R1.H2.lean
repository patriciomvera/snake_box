import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s33219 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326245) (lf 765702103854563364) (lf 155653)) (node (lf 12953329821) (lf 1135014320964337722) (lf 12953329821) (lf 12953329821)) (node (lf 1663171) (lf 981880382318870574) (lf 1663171) (lf 1663171)) (node (lf 8121032807) (lf 105014769844266) (lf 8121032807) (lf 8121032807))) (node (node (lf 9597722763) (lf 3162451) (lf 7748542335944778924082) (lf 9597722763)) (node (lf 90068884532267570048622626) (lf 819734300642869264) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16040714443) (lf 9298059833138968330294) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 8117197971152999383048) (lf 1990771) (lf 1990771))) (node (node (lf 1319057) (lf 878297594512916496) (lf 1319057) (lf 1319057)) (node (lf 31339638579221) (lf 9150395794262824747036) (lf 31339638579221) (lf 31339638579221)) (node (lf 2040023) (lf 9150666034429723279432) (lf 2040023) (lf 2040023)) (node (lf 13872528070710259417144) (lf 1044909887589253128) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 828750302433935496) (lf 136350381572140) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8120705081) (lf 1080963973643681836) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 1004423672578670604) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 9003056020057410568204) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597587) (lf 3522863) (lf 8117477209723059650596) (lf 1597587)) (node (lf 1466531) (lf 927851487487967304) (lf 1466531) (lf 1466531)) (node (lf 8486466157489772093634) (lf 8855274923874838855732) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621449416) (lf 1098983324385181746) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3020136461) (lf 3408225) (lf 909828287046959160) (lf 3020136461)) (node (lf 7315234859) (lf 8855247882485865283600) (lf 7315234859) (lf 7315234859)) (node (lf 131956429406408) (lf 900822185693216826) (lf 131956429406408) (lf 131956429406408)) (node (lf 2007157) (lf 6125057697579801018376) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 1116982327450206224) (lf 12013756563) (lf 12013756563)) (node (lf 7852171285) (lf 864776895999770652) (lf 7852171285) (lf 7852171285)) (node (lf 138003407855819) (lf 9150666042126304673878) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018041) (lf 7305649320498383061004) (lf 17249018041) (lf 17249018041))) (node (node (lf 2214830101) (lf 1008913530592428078) (lf 2214830101) (lf 2214830101)) (node (lf 102816351084699) (lf 1008911876090232876) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 1004411578487455764) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 747678909252026388) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 7748434242956652068902) (lf 10000375941)) (node (lf 6912598055) (lf 123158389325908) (lf 6912598055) (lf 6912598055)) (node (lf 1908937) (lf 9298059832039456702516) (lf 1908937) (lf 1908937)) (node (lf 68727060930661) (lf 1044943978019749958) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301985295) (lf 3285391) (lf 1044943972449714246) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 8855337954478412857360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361344659) (lf 8855337980866691924032) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641205941) (lf 8117315064743311228936) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147925125) (lf 107212853379100) (lf 12147925125) (lf 12147925125)) (node (lf 1098979476296204436) (lf 1134992876326518812) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51133398294557) (lf 860285394489851912) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 8117333081340843999244) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489084556) (lf 1080962877555081268) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3959791645) (lf 123151745450028) (lf 3959791645) (lf 3959791645)) (node (lf 8929278100447367282850) (lf 860288694903832612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 828743702544842772) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 7305712387385840779306) (lf 13356032135)) (node (lf 3825524745) (lf 1135030264486920288) (lf 3825524745) (lf 3825524745)) (node (lf 1053955576127045770) (lf 9298167918430513791028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 122610311331932) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224988445433233416) (lf 3424633) (lf 9003056058540317540434) (lf 1224988445433233416)) (node (lf 92487031301390908245950482) (lf 85767544471580) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 47834326425623) (lf 9150666030031676768320) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 8560117987306438590472) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659209) (lf 105564055535660) (lf 10134659209) (lf 10134659209)) (node (lf 135801968418967) (lf 837768490630152236) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053766813) (lf 860268902083624972) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105000128732) (lf 9002839847275296391180) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1269903) (lf 1116992774085738550) (lf 1269903) (lf 1269903)) (node (lf 1564735) (lf 1135043453861691436) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1004403883113906214) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 1044916484659019796) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3506473) (lf 8560090981101837107236) (lf 1106053)) (node (lf 1843361) (lf 107215269298240) (lf 1843361) (lf 1843361)) (node (lf 696325) (lf 1135002771931168814) (lf 696325) (lf 696325)) (node (lf 8121098345) (lf 1004403883919212594) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476787339) (lf 3408215) (lf 9002920932959310135346) (lf 11476787339)) (node (lf 102816082649227) (lf 79170474704912) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714383) (lf 8855401025763917086774) (lf 16040714383) (lf 16040714383)) (node (lf 8255332403) (lf 6051198663690790535176) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 878301992559493136) (lf 3422724115) (lf 3422724115)) (node (lf 7852171315) (lf 7379517370382741323804) (lf 7852171315) (lf 7852171315)) (node (lf 136354475983048) (lf 1080981565829988436) (lf 136354475983048) (lf 136354475983048)) (node (lf 136905775554745) (lf 6272559594774731063308) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361555) (lf 810743601377476654) (lf 10537361555) (lf 10537361555)) (node (lf 12953526455) (lf 900822184887795756) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695200) (lf 122604942622732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 6567779561946705330196) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 8560235096289913225252) (lf 1409359877)) (node (lf 6778363941) (lf 1008916280780783688) (lf 6778363941) (lf 6778363941)) (node (lf 8486466157489704943750) (lf 7600923348458071916596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 909832140437930040) (lf 7449960491) (lf 7449960491))) (node (node (lf 702640716170477700) (lf 3514795) (lf 8560280143281303289912) (lf 702640716170477700)) (node (lf 59926403915789) (lf 8264961079325340647440) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080987069697294480) (lf 9298059835337991585850) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 68727329169461) (lf 7305649318299359805448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 783715955829489692) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025331) (lf 9298023790048298139676) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675210) (lf 9298240000213807661152) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 8560027917512914272268) (lf 8389615707) (lf 8389615707))) (node (node (lf 6241361933) (lf 1135014320159031342) (lf 6241361933) (lf 6241361933)) (node (lf 855786745484361882) (lf 927851479636181036) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 1004423673115541524) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 8560054943508725055508) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3506497) (lf 9002812839971183280166) (lf 1105927)) (node (lf 56628540137479) (lf 138551552344148) (lf 56628540137479) (lf 56628540137479)) (node (lf 1663051) (lf 9150512901047276126260) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 1004423676739420234) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892722831) (lf 3457393) (lf 945866979670638666) (lf 13892722831)) (node (lf 16174817425) (lf 1080943082922999824) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970752647314) (lf 981890277923520576) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863540) (lf 7305676339897124077576) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3691175955) (lf 1080971123422527516) (lf 3691175955) (lf 3691175955)) (node (lf 65424633258023) (lf 8855446047466539712540) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321749) (lf 891817738707189768) (lf 6510321749) (lf 6510321749)) (node (lf 8658067573) (lf 7453286323483111211020) (lf 8658067573) (lf 8658067573))) (node (node (lf 270359) (lf 837769597188259894) (lf 270359) (lf 270359)) (node (lf 4362510365) (lf 1008923970718318636) (lf 4362510365) (lf 4362510365)) (node (lf 860261) (lf 909832139095752740) (lf 860261) (lf 860261)) (node (lf 3326211) (lf 7748542319452104507412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4899086345) (lf 3162443) (lf 8560181056392919564330) (lf 4899086345)) (node (lf 7046897701) (lf 702640709660016656) (lf 7046897701) (lf 7046897701)) (node (lf 893003) (lf 7084387493895012302902) (lf 893003) (lf 893003)) (node (lf 8855513644349823500462) (lf 1099005865245966440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79724190736521) (lf 3539321) (lf 1098999263142969436) (lf 79724190736521)) (node (lf 133602945179827) (lf 1080949679992438812) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248573974) (lf 9150512912042392404040) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 891787500258377736) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237129) (lf 113260637044780) (lf 1237129) (lf 1237129)) (node (lf 9076653869361651826838) (lf 98961684070444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520860) (lf 860278797688422412) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056879) (lf 7748542315054057996300) (lf 1056879) (lf 1056879))) (node (node (lf 1564823) (lf 878307492936286266) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 8264952088618760306734) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 1004423674323501094) (lf 16040927463) (lf 16040927463)) (node (lf 3227925) (lf 6567788577942053109796) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 8117396144929766834212) (lf 1597573)) (node (lf 1335331) (lf 1008911880586788928) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854519879) (lf 819754093865517108) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136905372803303) (lf 909832140035276850) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3359067) (lf 990889781804892210) (lf 13624500363)) (node (lf 1053944579064422562) (lf 1134986279256424464) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893181585) (lf 7379562422871689527354) (lf 13893181585) (lf 13893181585)) (node (lf 16846332147) (lf 6789068426640514777096) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 878307490117713936) (lf 5570453523) (lf 5570453523)) (node (lf 3825639461) (lf 7084387479601361141788) (lf 3825639461) (lf 3825639461)) (node (lf 104576584825608357357961242) (lf 1117012562409111636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 7748299120674179547148) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 878304193596047406) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184565) (lf 1080966172666970156) (lf 136902151184565) (lf 136902151184565)) (node (lf 17248821469) (lf 1004392886789505044) (lf 17248821469) (lf 17248821469)) (node (lf 2105473) (lf 7748371182666264117268) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3473719) (lf 9003001990056021557284) (lf 2483134469)) (node (lf 125906229436549) (lf 113262784577614) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 1004423675531460664) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771370446980) (lf 3260771) (lf 9003056044246666379320) (lf 85771370446980)) (node (lf 11142328850567594852366) (lf 9297996761853464100880) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227757764691) (lf 9150593969139103825978) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434528969722038816768052) (lf 8560027915313891016712) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981059645083369476) (lf 819744752848519196) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101716973625493) (lf 8043681221830785957916) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956382669815962) (lf 105014769737770) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 6567788564747913576460) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230797) (lf 878304193998700596) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 1008916274136809516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 81371108990996) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 7453286327881157722132) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 8560181054193896308774) (lf 9597689991)) (node (lf 819750800901554310) (lf 1117010368419266646) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7181262859) (lf 1116991671688134708) (lf 7181262859) (lf 7181262859)) (node (lf 7584211047) (lf 122609103372362) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 3424627) (lf 9003002010946742485066) (lf 13892706439)) (node (lf 131954281660560) (lf 9298275985030361579536) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852433491) (lf 1135012667535818816) (lf 7852433491) (lf 7852433491)) (node (lf 2023543) (lf 7748434226463977652232) (lf 2023543) (lf 2023543))) (node (node (lf 1237127) (lf 95668450738220) (lf 1237127) (lf 1237127)) (node (lf 93696104730989123407757334) (lf 9298239962830412316700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321693) (lf 945860934235734024) (lf 6510321693) (lf 6510321693)) (node (lf 8389501021) (lf 801717706734059532) (lf 8389501021) (lf 8389501021))) (node (node (lf 188431) (lf 927848737836482614) (lf 188431) (lf 188431)) (node (lf 8389140509) (lf 1008926169741606956) (lf 8389140509) (lf 8389140509)) (node (lf 7315693605) (lf 1044940127917113380) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 9002920916466635718676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9731907717) (lf 3391821) (lf 990885383758381098) (lf 9731907717)) (node (lf 1333122668064702472) (lf 7084252365015470014480) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 761869) (lf 9297996782744185028662) (lf 761869) (lf 761869)) (node (lf 1657395039200723052) (lf 6051162634893771505672) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1187983) (lf 3416479) (lf 1187983) (lf 1187983)) (node (lf 133603213631667) (lf 783712102706954268) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650887) (lf 1080973869248577608) (lf 16577650887) (lf 16577650887)) (node (lf 2039929) (lf 9002920909869565952008) (lf 2039929) (lf 2039929))) (node (node (lf 1319061) (lf 117660831105068) (lf 1319061) (lf 1319061)) (node (lf 3825655861) (lf 1080962874132037676) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 860285394758287372) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 9002920912068589207564) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830097) (lf 981891933633462330) (lf 2214830097) (lf 2214830097)) (node (lf 1564847) (lf 7084387489496965791790) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 860285396771553322) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 7453376408669798318116) (lf 1204363)) (node (lf 417827) (lf 1116998271643877440) (lf 417827) (lf 417827)) (node (lf 118211393167559) (lf 7084387492795500675124) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465828) (lf 1004423675128807474) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 24740957921293) (lf 3490139) (lf 1098976173398786098) (lf 24740957921293)) (node (lf 3020251173) (lf 7084360451406527102992) (lf 3020251173) (lf 3020251173)) (node (lf 16175079625) (lf 8855301948771138011194) (lf 16175079625) (lf 16175079625)) (node (lf 16577880243) (lf 8117233999950018412552) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 963877532305375248) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 8855274910680699322396) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439131) (lf 1135030259721961556) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 9002677717688710758412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373275) (lf 927848737299611694) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 927847081589604396) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 860285395295158292) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 6567788569145960087572) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 303109) (lf 3178813) (lf 6567806593440074252326) (lf 303109)) (node (lf 1026919682161262724) (lf 1080977173353726030) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012103) (lf 900818887158333492) (lf 15638012103) (lf 15638012103)) (node (lf 1126030764498567338) (lf 1099000916973879352) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1140973575) (lf 3178861) (lf 8560199086184591867974) (lf 1140973575)) (node (lf 16040452267) (lf 7896071233846752313360) (lf 16040452267) (lf 16040452267)) (node (lf 63228026216531) (lf 7600959383852160712768) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641320629) (lf 6567788562548890320904) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925139) (lf 864780749122306076) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319140) (lf 9298059818845317169180) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057755) (lf 860277697908342792) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 6567806579146423091212) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572181645) (lf 107214463991860) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140539) (lf 113255335444524) (lf 8389140539) (lf 8389140539)) (node (lf 1925315) (lf 1004393987374891044) (lf 1925315) (lf 1925315)) (node (lf 9482761497348356702400) (lf 7453313349478921994260) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 8560280133385698639910) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 1117012567442522202) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 8265123228703135580212) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 115461539594322) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 3309941) (lf 8560280157574954451026) (lf 9346855575561)) (node (lf 32439284424723) (lf 837755296490553372) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241820693) (lf 9298140903429819285568) (lf 6241820693) (lf 6241820693)) (node (lf 7986798647) (lf 7305739390291907379208) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 100066497314860) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 900815587817930796) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 105012488142856) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975708) (lf 7748461250260765179916) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319055) (lf 1008906383028650038) (lf 1319055) (lf 1319055)) (node (lf 8388976669) (lf 1117015860944044076) (lf 8388976669) (lf 8388976669)) (node (lf 16443580645) (lf 1099000915631702052) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 9002956945263654748180) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1138699) (lf 3440975) (lf 1098971775352274986) (lf 1138699)) (node (lf 58827026571307) (lf 8855139796094808195088) (lf 58827026571307) (lf 58827026571307)) (node (lf 61028197556295) (lf 9150449851752004452406) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974511) (lf 6789032397843495747592) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 8929061900174174208146) (lf 810733700471226396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16711950551) (lf 9298140907827865796680) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515496) (lf 9002956938666584981512) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12416458889) (lf 123158389325868) (lf 12416458889) (lf 12416458889)) (node (lf 8120639543) (lf 864791188308672556) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 1004411577950584844) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 8560280119092047478796) (lf 2105567) (lf 2105567))) (node (node (lf 6509830161) (lf 1080971125435793466) (lf 6509830161) (lf 6509830161)) (node (lf 17248559289) (lf 8265006131814288850990) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 945860936517435434) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 7305676355290286866468) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3375401) (lf 9002776810074652622884) (lf 155655)) (node (lf 15100813469) (lf 900827140743299136) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 1008901980485746734) (lf 1728707) (lf 1728707)) (node (lf 7047274569) (lf 122606955888682) (lf 7047274569) (lf 7047274569))) (node (node (lf 10403029131) (lf 3293523) (lf 8117477217419641045042) (lf 10403029131)) (node (lf 90068884478223274941366282) (lf 837748699420786704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197967) (lf 1080963973643927606) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 8559919828922833928200) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 810737552788455440) (lf 1204243) (lf 1204243)) (node (lf 64325255864371) (lf 9297969746852769595420) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843401) (lf 9298239987019668127816) (lf 1843401) (lf 1843401)) (node (lf 13872528070710125199416) (lf 9003056017858387312648) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1269787) (lf 136352529055788) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 1116992771199516716) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 1044940126306500620) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 1098955282677858316) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 8560199067492894195748) (lf 7158066364012550996100)) (node (lf 1351717) (lf 109964249694280) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 9150422829054728552500) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 1099000916571226162) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 8560235107285029503032) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 9150395787665754980368) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159128375440) (lf 8265042167208377647162) (lf 123159128375440) (lf 123159128375440)) (node (lf 68727597867093) (lf 6272631650169745866760) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 1116999919636250640) (lf 14161240211) (lf 14161240211)) (node (lf 64324987297813) (lf 8265006121918684200988) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 9298167939321234718810) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712016057) (lf 7453223273088327909388) (lf 16712016057) (lf 16712016057))) (node (node (lf 1946329101) (lf 1080971124630487086) (lf 1946329101) (lf 1946329101)) (node (lf 138001260109995) (lf 1080969471201902636) (lf 138001260109995) (lf 138001260109995)) (node (lf 13060808272824844976162) (lf 909832138022010900) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8657969217) (lf 9002758786880050085908) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 8117369124431514189862) (lf 11074117765)) (node (lf 6912663591) (lf 131952334995540) (lf 6912663591) (lf 6912663591)) (node (lf 1646729) (lf 927840484922605620) (lf 1646729) (lf 1646729)) (node (lf 8389533805) (lf 108864469827654) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956875) (lf 3375473) (lf 9003056051943247773766) (lf 9731956875)) (node (lf 12953444497) (lf 9150485859658302554128) (lf 12953444497) (lf 12953444497)) (node (lf 1089990970954113218) (lf 9150485886046581620800) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664461493) (lf 8560036922513145774088) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626117) (lf 963877533110681628) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 1004400582565707784) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 8560054939110678544396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990878240020267148) (lf 1080971125033140276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389091373) (lf 131948912214060) (lf 8389091373) (lf 8389091373)) (node (lf 1876069) (lf 1004403882979688484) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 9002839851673342902292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 8560090984400371990570) (lf 7305658333200028598407)) (node (lf 7046897703) (lf 1117024662070427760) (lf 7046897703) (lf 7046897703)) (node (lf 1053962173196812426) (lf 9150666023434607001652) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 1099000919389798492) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971784716) (lf 3449251) (lf 1098993765584830546) (lf 1224996691971784716)) (node (lf 92487031319405306755432466) (lf 963856087935975452) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248672326) (lf 9298239982621621616704) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130743) (lf 828737105475076104) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 107215269134380) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 864790088797028396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 1004384090159480844) (lf 139103322218653) (lf 139103322218653)) (node (lf 140754468896988) (lf 8560181039900245147660) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1564827) (lf 1135007172595253302) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 6862999539014284247086) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 1004411579695415334) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 9003056024455457079316) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3522857) (lf 9002812838871671652388) (lf 1138821)) (node (lf 12953329809) (lf 963877535526600768) (lf 12953329809) (lf 12953329809)) (node (lf 1459221260487163908) (lf 6863008549512073887796) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7584161865) (lf 891817741525762098) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624270987) (lf 3424599) (lf 8560235103986494619698) (lf 13624270987)) (node (lf 129205167055019) (lf 1008885487811002384) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 9150593966940080570422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 6124985639985762959368) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 5570207763) (lf 5570207763)) (node (lf 29140480991253) (lf 819740899725983772) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 1117010363385823316) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 6567707499954620760076) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361547) (lf 878300895061114926) (lf 10537361547) (lf 10537361547)) (node (lf 136902151184567) (lf 102260219002924) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695200) (lf 1098983321835044876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 6789140490831622602772) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483101701) (lf 3326259) (lf 9002956954059747770404) (lf 2483101701)) (node (lf 3557072901) (lf 1080973874818842696) (lf 3557072901) (lf 3557072901)) (node (lf 1646665) (lf 864790090139303988) (lf 1646665) (lf 1646665)) (node (lf 8255266859) (lf 1004413779926663224) (lf 8255266859) (lf 8255266859))) (node (node (lf 702640716170477700) (lf 3539297) (lf 990893080339775544) (lf 702640716170477700)) (node (lf 7315234829) (lf 9150404794865009737744) (lf 7315234829) (lf 7315234829)) (node (lf 131956429357200) (lf 1080966172667183162) (lf 131956429357200) (lf 131956429357200)) (node (lf 112434676557187077582389332) (lf 7453223270889304653832) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182836931262867980292) (lf 878297595318222876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 7600959364060951412764) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191345281055680184474) (lf 9298276029010826690656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 738667311950757900) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127537679366701088780) (lf 819754099167117364) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126004372998078634) (lf 109956800512044) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 1044940126843371540) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 765693307761541140) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 8117396146029278461990) (lf 2617319431)) (node (lf 100617059360903) (lf 981902379597906006) (lf 100617059360903) (lf 100617059360903)) (node (lf 6107553867) (lf 981883680853753908) (lf 6107553867) (lf 6107553867)) (node (lf 110016824881924623630630956) (lf 1044946177043005514) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745222795) (lf 3482023) (lf 9002956974950468698186) (lf 11745222795)) (node (lf 12886327440) (lf 9150593946049359642640) (lf 12886327440) (lf 12886327440)) (node (lf 8929206034056095482002) (lf 1008911876090396736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498612) (lf 8560054936911655288840) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3691175943) (lf 1116999920441557020) (lf 3691175943) (lf 3691175943)) (node (lf 93694038668630720082395158) (lf 9150593952646429409308) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057749) (lf 1004411577682149384) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 7748434228663000907788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 878304194132918326) (lf 270351) (lf 270351)) (node (lf 8389140533) (lf 1080981565829988396) (lf 8389140533) (lf 8389140533)) (node (lf 7047258149) (lf 945860936114782244) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 8117477200926966628372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 3260747) (lf 891806191956049962) (lf 9740205138888510980100)) (node (lf 7046733833) (lf 6641530507245635469328) (lf 7046733833) (lf 7046733833)) (node (lf 614413) (lf 837769591886659638) (lf 614413) (lf 614413)) (node (lf 1974385) (lf 134153237332076) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 3187075) (lf 1099005860212736104) (lf 9731956877)) (node (lf 102816485367955) (lf 1116978477548273692) (lf 102816485367955) (lf 102816485367955)) (node (lf 14430134471) (lf 9298086864632337252424) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 9002902895471056437256) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515671) (lf 113262784528428) (lf 1515671) (lf 1515671)) (node (lf 9076653868811560468630) (lf 963869282075574316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 1004393985764278284) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 8117477196528920117260) (lf 1007735) (lf 1007735))) (node (node (lf 1826967) (lf 900827140340645946) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 9150395804158429397038) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 105014501408806) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 6789149506826970382372) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 8560118002699601379364) (lf 1138823)) (node (lf 303139) (lf 1008913531800387648) (lf 303139) (lf 303139)) (node (lf 12027664488512367419398) (lf 8264961099116549947444) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136905372803301) (lf 945860937054306354) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 9003001997752602951730) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 7084333429808762830864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16175079631) (lf 864793388674187322) (lf 16175079631) (lf 16175079631)) (node (lf 16443662547) (lf 7305577260705321746440) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 900827137522073616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825639445) (lf 7379535384781250838556) (lf 3825639445) (lf 3825639445)) (node (lf 104576584825608357357895706) (lf 1135026961187029076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018101) (lf 8117234002149041668108) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111123) (lf 864786796906020910) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 1116994970222805036) (lf 16711622837) (lf 16711622837)) (node (lf 15101304993) (lf 1004393986301149204) (lf 15101304993) (lf 15101304993)) (node (lf 8658067577) (lf 8560027921910960783380) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 106501) (lf 3506487) (lf 1044925280752042020) (lf 106501)) (node (lf 98967120789636) (lf 963883583041880142) (lf 98967120789636) (lf 98967120789636)) (node (lf 7047028745) (lf 8855301945472603127860) (lf 7047028745) (lf 7047028745)) (node (lf 16846250187) (lf 1044940129259290680) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771571798148) (lf 3309923) (lf 1098979471933669432) (lf 85771571798148)) (node (lf 11142328850567594819598) (lf 7379562399781945344016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026200147) (lf 9298167921729048674362) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676543674628493180980) (lf 738665112927502344) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 878301993364799516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702591025317) (lf 8265042150715703230492) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 1004379691844468744) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 6789149493632830849036) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 864790095440904244) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362559541) (lf 1080973869248479276) (lf 4362559541) (lf 4362559541)) (node (lf 1892547) (lf 122605479493652) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 8560090972305744085012) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 909818391442309158) (lf 10134560903)) (node (lf 1035927981531652258) (lf 1135024766928781398) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979639883) (lf 1135006070466052148) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 1098989372571549770) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3178869) (lf 1044946171472969802) (lf 13892968591)) (node (lf 16107700368) (lf 783712100156801052) (lf 16107700368) (lf 16107700368)) (node (lf 5704933397) (lf 8265105220901695832128) (lf 5704933397) (lf 5704933397)) (node (lf 8121147479) (lf 8560090965708674318344) (lf 8121147479) (lf 8121147479))) (node (node (lf 1499287) (lf 107214061027372) (lf 1499287) (lf 1499287)) (node (lf 101717107957927) (lf 9298275991627431346204) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 1004418174752014344) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 9002812825677532119052) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664369572614215221262) (lf 963870386754863158) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 3557138461) (lf 1080983764853276716) (lf 3557138461) (lf 3557138461)) (node (lf 958565) (lf 105014367191076) (lf 958565) (lf 958565)) (node (lf 3326217) (lf 8117513229723985657876) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13490004101) (lf 3539277) (lf 9003001993354556440618) (lf 13490004101)) (node (lf 1400875) (lf 7379400270195359711248) (lf 1400875) (lf 1400875)) (node (lf 892941) (lf 7379562420672666271798) (lf 892941) (lf 892941)) (node (lf 1657395039200723048) (lf 6124949611188743929864) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 88520417976457) (lf 3359103) (lf 88520417976457) (lf 88520417976457)) (node (lf 6863008549520194945170) (lf 6862999529118679597084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036119) (lf 1117002666804412488) (lf 14430036119) (lf 14430036119)) (node (lf 66528440393833) (lf 8117513223126915891208) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416360585) (lf 119857706909740) (lf 12416360585) (lf 12416360585)) (node (lf 66524279136309) (lf 1116991671687872556) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 1004400582834143244) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 8117513225325939146764) (lf 2105595) (lf 2105595))) (node (node (lf 4362346525) (lf 1008908582051905594) (lf 4362346525) (lf 4362346525)) (node (lf 1581121) (lf 837765193840148526) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 860288695306485802) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 747687705345048612) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3440943) (lf 8560181053094384680996) (lf 1335435)) (node (lf 1351843) (lf 1116999922857476160) (lf 1351843) (lf 1351843)) (node (lf 113812943986823) (lf 7379535397975390371892) (lf 113812943986823) (lf 113812943986823)) (node (lf 1080992019110461640) (lf 1044940128856637490) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1946296333) (lf 3539291) (lf 8560181064089500958776) (lf 1946296333)) (node (lf 24741897609229) (lf 7379508356586416799760) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101141137) (lf 9150449853951027707962) (lf 15101141137) (lf 15101141137)) (node (lf 16846315731) (lf 8559955857719852957704) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 981891930814890000) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 9150422815860589019164) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 1117024657037197396) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114361) (lf 6125057699778824273932) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618171440365453450) (lf 107214061338670) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3959840811) (lf 105558753935404) (lf 3959840811) (lf 3959840811)) (node (lf 942181) (lf 1004400583371014164) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 7748380189865518874644) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9463472261) (lf 3244349) (lf 8560054953404329705510) (lf 9463472261)) (node (lf 1026919682161262724) (lf 1117005970372755534) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512009) (lf 8265042163909842763828) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930667) (lf 1004413780866187334) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154255887) (lf 3244397) (lf 8560280150977884684358) (lf 3154255887)) (node (lf 11745419407) (lf 8265006115321614434320) (lf 11745419407) (lf 11745419407)) (node (lf 63228026183699) (lf 900825484228100160) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104664576181) (lf 6789149491433807593480) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626131) (lf 878307490923020316) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296319124) (lf 981870486714220572) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555816989) (lf 1004392885984198664) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 6789167508031340363788) (lf 16846315707) (lf 16846315707))) (node (node (lf 720662262378037388) (lf 963877534721294388) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3959857197) (lf 1008919572671741996) (lf 3959857197) (lf 3959857197)) (node (lf 1925283) (lf 860280998322323492) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 7748461254658811691028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 9003001991155533185062) (lf 13355835527)) (node (lf 3825524773) (lf 1135026965952036954) (lf 3825524773) (lf 3825524773)) (node (lf 129206509461643) (lf 9150566944242804670516) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 122609640243282) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143082815497) (lf 3342709) (lf 990907373990936658) (lf 18143082815497)) (node (lf 63225878470707) (lf 864776894657429532) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852433429) (lf 8855446067257749012544) (lf 7852433429) (lf 7852433429)) (node (lf 7986667575) (lf 7453313342881852227592) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 107214597963820) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669479) (lf 95663149137964) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 122604674187272) (lf 8389369885) (lf 8389369885)) (node (lf 140754468946164) (lf 8117396131735627300876) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1564833) (lf 1008913531129298998) (lf 1564833) (lf 1564833)) (node (lf 11658630516849915559964) (lf 1135030259721961516) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15638241445) (lf 1004396186532397094) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 8560280123490093989908) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2885787659) (lf 3457359) (lf 9002839868166017318962) (lf 2885787659)) (node (lf 32438747488267) (lf 9150287701274697891856) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339945998) (lf 900819986669961270) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 7305541231908302716936) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 8043591149838238384156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843415) (lf 8855446071655795523656) (lf 1843415) (lf 1843415)) (node (lf 113643749955258445950943288) (lf 8560280116893024223240) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319049) (lf 131952334995500) (lf 1319049) (lf 1319049)) (node (lf 4362543157) (lf 900819985864507436) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 909832137485139980) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 990868891083964428) (lf 2105535) (lf 2105535))) (node (node (lf 6510092321) (lf 1116994973108994106) (lf 6510092321) (lf 6510092321)) (node (lf 17248559265) (lf 900815588623450158) (lf 17248559265) (lf 17248559265)) (node (lf 9076870068535266164902) (lf 990896932791222314) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 7748398213060121411620) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155659) (lf 3424553) (lf 6789203550022498926628) (lf 155659)) (node (lf 1319057) (lf 927847087293972544) (lf 1319057) (lf 1319057)) (node (lf 696393) (lf 1080959575597416494) (lf 696393) (lf 696393)) (node (lf 7584161893) (lf 1098983323848310826) (lf 7584161893) (lf 7584161893))) (node (node (lf 11476770955) (lf 3424597) (lf 8560199075189475590194) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 864770297587662864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 1116992771199762486) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 630578721870413832) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 878300893047848976) (lf 1543675923) (lf 1543675923)) (node (lf 3557187621) (lf 6863008536317934354460) (lf 3557187621) (lf 3557187621)) (node (lf 2040033) (lf 9298276015816687157320) (lf 2040033) (lf 2040033)) (node (lf 136905775554793) (lf 1098953083654602760) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 138549404860460) (lf 6107144219) (lf 6107144219)) (node (lf 12416639157) (lf 1135007169977434156) (lf 12416639157) (lf 12416639157)) (node (lf 1585337444088922204) (lf 1044957718492545036) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2023663) (lf 6125057704176870785044) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3227955) (lf 909817291930681380) (lf 1089541)) (node (lf 3557138469) (lf 963880284506996808) (lf 3557138469) (lf 3557138469)) (node (lf 8486430125394151096454) (lf 9297996781644673400884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 891817741928415288) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720907) (lf 3473761) (lf 945857084065988664) (lf 86321394720907)) (node (lf 3020201997) (lf 9297969740255699828752) (lf 3020201997) (lf 3020201997)) (node (lf 131955221397648) (lf 8855337977568157040698) (lf 131955221397648) (lf 131955221397648)) (node (lf 68727597867061) (lf 6567779555349635563528) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 89620667007004) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740197) (lf 8855301932278463594524) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003407855771) (lf 9298276025712291807322) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360888) (lf 7748371178268217606156) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237020685) (lf 1116999921649516590) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109979) (lf 1116998268757737516) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 1004413777510744084) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 7453250299084138692628) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 8560090982201348735014) (lf 11074183301)) (node (lf 30239724199943) (lf 131954482479188) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638012041) (lf 8043708256622689763380) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930605) (lf 122608834936902) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956871) (lf 3408241) (lf 8117513259410799607882) (lf 9731956871)) (node (lf 16174817455) (lf 9298059812248247402512) (lf 16174817455) (lf 16174817455)) (node (lf 981902380672499858) (lf 9298059838636526469184) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 747672312182259720) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 810733704834072708) (lf 981891931620196380) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772796967) (lf 8265123215508996046876) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 860288693024784392) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 765688909715030028) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489035404) (lf 1135006073083625524) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8389091357) (lf 136347495596076) (lf 8389091357) (lf 8389091357)) (node (lf 7315726437) (lf 891817740586237988) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 8560181044298291658772) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3490121) (lf 801734199408476202) (lf 1122313)) (node (lf 7046750217) (lf 1135039060579942512) (lf 7046750217) (lf 7046750217)) (node (lf 8634058124478159274122) (lf 9298239976024551850036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 127556167499880) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784712) (lf 3473785) (lf 1044956067077619804) (lf 1224996691971784712)) (node (lf 102816619602099) (lf 981870486713892892) (lf 102816619602099) (lf 102816619602099)) (node (lf 12617996332616565440534) (lf 9298276011418640646208) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880279) (lf 9002839845076273135624) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237141) (lf 109962102112300) (lf 1237141) (lf 1237141)) (node (lf 9076653869361651925158) (lf 900818886352863276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295962) (lf 860277698176778252) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056891) (lf 891789699281633292) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 1135014320695902262) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 7084360467899201519662) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 1004413778718703654) (lf 7047274535) (lf 7047274535)) (node (lf 3522835) (lf 1098959680724369428) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 7453313358275015016484) (lf 1204357)) (node (lf 15100813457) (lf 981891934036115520) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 7084369478396991160372) (lf 1630279) (lf 1630279)) (node (lf 8121032777) (lf 1004411580500721714) (lf 8121032777) (lf 8121032777))) (node (node (lf 11476885643) (lf 3490135) (lf 945853785531105330) (lf 11476885643)) (node (lf 129204361715851) (lf 1080943082922672144) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101190345) (lf 9150666024534118629430) (lf 15101190345) (lf 15101190345)) (node (lf 111830139851395719213236274) (lf 6272559592575707807752) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3422740499) (lf 878304191582781456) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412517) (lf 8264961085922410414108) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398278219) (lf 1008926169741606996) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 6789068428839538032652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643867) (lf 878301994572759086) (lf 12550643867) (lf 12550643867)) (node (lf 16711622839) (lf 981886979388424236) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922144) (lf 1099000914021089292) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958079) (lf 7305649324896429572116) (lf 1958079) (lf 1958079)))) (node (node (node (lf 73733) (lf 3359031) (lf 8560280132286187012132) (lf 73733)) (node (lf 6778429477) (lf 1117002671837872200) (lf 6778429477) (lf 6778429477)) (node (lf 7047028807) (lf 7896071253637961613364) (lf 7047028807) (lf 7047028807)) (node (lf 7181262891) (lf 945860937456959544) (lf 7181262891) (lf 7181262891))) (node (node (lf 79174300680324) (lf 3162467) (lf 9003002001051137835064) (lf 79174300680324)) (node (lf 11068532857727317475340) (lf 7084387473004291375120) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 1135009369000935482) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389300) (lf 7748371176069194350600) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182981046450943836164) (lf 810737553593761820) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702322573477) (lf 900805693018800156) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956933029675162) (lf 9298276037806919712880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 9002749775282748817420) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 878301994975412276) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 963880277192015916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 81371108728852) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 6789203541226405904404) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8560118003799113007142) (lf 4764803079)) (node (lf 127005875364007) (lf 1008923977362178134) (lf 127005875364007) (lf 127005875364007)) (node (lf 7181295691) (lf 1008905279020630068) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 1044957722653294666) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3506545) (lf 8560280153176907939914) (lf 13892706443)) (node (lf 16107700398) (lf 9298167898639304491024) (lf 16107700398) (lf 16107700398)) (node (lf 6241820755) (lf 1080969471202066496) (lf 6241820755) (lf 6241820755)) (node (lf 1135041812513980596) (lf 765686710691774472) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838921751) (lf 1134996726765027356) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 9298167905236374257692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555767837) (lf 909832137216704520) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566573) (lf 8117369110137863028748) (lf 8389566573) (lf 8389566573))) (node (node (lf 221207) (lf 878307492667850806) (lf 221207) (lf 221207)) (node (lf 4362444829) (lf 1117010363385823276) (lf 4362444829) (lf 4362444829)) (node (lf 7852630117) (lf 1004418176631062564) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 8560199058696801173524) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9731907719) (lf 3293515) (lf 8560199070791429079082) (lf 9731907719)) (node (lf 7046897673) (lf 6715317483540607893520) (lf 7046897673) (lf 7046897673)) (node (lf 7315480589) (lf 8264979114614571089974) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132323242088) (lf 134155384815724) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956877) (lf 3375485) (lf 9731956877) (lf 9731956877)) (node (lf 133603213615283) (lf 1134992876326191132) (lf 133603213615283) (lf 133603213615283)) (node (lf 16577650899) (lf 981894675970031688) (lf 16577650899) (lf 16577650899)) (node (lf 16577650871) (lf 8117477194329896861704) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805747849) (lf 10939433004) (lf 10805747849) (lf 10805747849)) (node (lf 1515577) (lf 981883680853491756) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 860280996711710732) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 8560199054298754662412) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 927848738104918074) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564859) (lf 6863008546213539004462) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 122606687453222) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 7453232293481722200100) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 828752498637864996) (lf 1204359)) (node (lf 319523) (lf 1080969474624847936) (lf 319523) (lf 319523)) (node (lf 12027736546106405347334) (lf 8855256909476329340980) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136905372803273) (lf 1004418177570586674) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1155085) (lf 3440987) (lf 1044932977333436466) (lf 1155085)) (node (lf 1053944578863022218) (lf 783705505637187600) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190289) (lf 8043645209526441345082) (lf 15101190289) (lf 15101190289)) (node (lf 16443662515) (lf 7453151213295266594824) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 927848735286345744) (lf 10134659219) (lf 10134659219)) (node (lf 7852204085) (lf 837755298235498524) (lf 7852204085) (lf 7852204085)) (node (lf 121510733439179) (lf 1080987063388209236) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283577) (lf 8559955859918876213260) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627467) (lf 878307492130979886) (lf 12550627467) (lf 12550627467)) (node (lf 16711688377) (lf 1135009369000722476) (lf 16711688377) (lf 16711688377)) (node (lf 2105569) (lf 860280997248581652) (lf 2105569) (lf 2105569)) (node (lf 8658067569) (lf 9002749779680795328532) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 9003056033251550101540) (lf 2483200005)) (node (lf 125356406513826) (lf 981897981551394894) (lf 125356406513826) (lf 125356406513826)) (node (lf 1477237857281687560) (lf 9150449850652492824628) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16846250155) (lf 105015709368376) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3342691) (lf 7748542346939895201862) (lf 1171471)) (node (lf 11745452199) (lf 7600923328666862616592) (lf 11745452199) (lf 11745452199)) (node (lf 50033483997203) (lf 9298239979323086733370) (lf 50033483997203) (lf 50033483997203)) (node (lf 112434676557187076642734132) (lf 9002749773083725561864) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10182981059645553156100) (lf 837759151358033948) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 134702322458773) (lf 8855337961075482624028) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555817045) (lf 860268901815189512) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 8560036924712169029644) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 878307492533633076) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362559533) (lf 1117002666804314156) (lf 4362559533) (lf 4362559533)) (node (lf 1892515) (lf 1098983322371915796) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 801722104780570644) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 8560235097389424853030) (lf 11208302727)) (node (lf 1035923583015338118) (lf 1008926176385433690) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519692063694858) (lf 8265105214304626065460) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584210991) (lf 1099000918181838922) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3228021) (lf 9003056054142271029322) (lf 7600842263877932630150)) (node (lf 1466419) (lf 810733698323677212) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 8265123235300205346880) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 801715507710803976) (lf 8121147447) (lf 8121147447))) (node (node (lf 1761431) (lf 98966985670700) (lf 1761431) (lf 1761431)) (node (lf 101717107957911) (lf 810743593928343596) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369941) (lf 990896930509520904) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245789) (lf 7305739392490930634764) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319067) (lf 981884785264377910) (lf 1319067) (lf 1319067)) (node (lf 8389042221) (lf 1135026961187029036) (lf 8389042221) (lf 8389042221)) (node (lf 7852564517) (lf 122606553235492) (lf 7852564517) (lf 7852564517)) (node (lf 3457291) (lf 8560235087493820203028) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13490069641) (lf 3359055) (lf 1044928579286925354) (lf 13490069641)) (node (lf 32438747504683) (lf 702640712344371216) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495254456089526284) (lf 864791189650931766) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1657395039200706664) (lf 6272523563778688778248) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 8929061901273753084066) (lf 7084360458003596869660) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 1135017065582329928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 8560235080896750436360) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1220745) (lf 119859854393388) (lf 1220745) (lf 1220745)) (node (lf 4362543159) (lf 1135006070465789996) (lf 4362543159) (lf 4362543159)) (node (lf 778331) (lf 860288693293219852) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 8560235083095773691916) (lf 2105591) (lf 2105591))) (node (node (lf 6509830173) (lf 1008913531397734458) (lf 6509830173) (lf 6509830173)) (node (lf 11806492703664705568800) (lf 9150422825756193669166) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 891817740988891178) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 9002758795676143108132) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 891802893421166628) (lf 1597579)) (node (lf 1368227) (lf 1135012670153392192) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 837768492375031860) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 105015306715186) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3020038157) (lf 3318163) (lf 891813888537444408) (lf 3020038157)) (node (lf 59926403964965) (lf 810727103401459728) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174882961) (lf 9298023806540972556346) (lf 16174882961) (lf 16174882961)) (node (lf 16846315699) (lf 666607518889443336) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 9297996768450533867548) (lf 3557072917) (lf 3557072917)) (node (lf 121510733373595) (lf 1135039055815114836) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018089) (lf 6272631652368769122316) (lf 17249018089) (lf 17249018089))) (node (node (lf 1286173) (lf 963877534318641198) (lf 1286173) (lf 1286173)) (node (lf 3959775259) (lf 963875879145439276) (lf 3959775259) (lf 3959775259)) (node (lf 876647) (lf 860288693830090772) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 8117315071340380995604) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10000343173) (lf 3309885) (lf 765703203366191142) (lf 10000343173)) (node (lf 1368103) (lf 1135020368882270286) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 8855337974269622157364) (lf 15638012103) (lf 15638012103)) (node (lf 7584194667) (lf 1004418178912763974) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301739535) (lf 3260781) (lf 990900776921169990) (lf 5301739535)) (node (lf 16040452263) (lf 9150449830861283524624) (lf 16040452263) (lf 16040452263)) (node (lf 12470512451469814947858) (lf 7896107289032050409536) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 139104933028069) (lf 7453232278088559411208) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312389) (lf 900827138327379996) (lf 10537312389) (lf 10537312389)) (node (lf 9002839869819446395028) (lf 1008892084881096732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241869909) (lf 1004393985495842824) (lf 6241869909) (lf 6241869909)) (node (lf 16846250203) (lf 7305676342096147333132) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 981891933230809140) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3959857181) (lf 1080977167783411756) (lf 3959857181) (lf 3959857181)) (node (lf 1990851) (lf 860285396368900132) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 8117396136133673811988) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 1044926380263669798) (lf 11208417415)) (node (lf 2617548809) (lf 1080987068958376032) (lf 2617548809) (lf 2617548809)) (node (lf 1053962173398212802) (lf 8855446060660679245876) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 1098993770618060882) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 9003002015344788996178) (lf 10035172900632860393480)) (node (lf 63225878437907) (lf 900805692213264412) (lf 63225878437907) (lf 63225878437907)) (node (lf 12544308438262509879316) (lf 9150593972437638709312) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130803) (lf 7748461248061741924360) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 102265520603180) (lf 14429642887) (lf 14429642887)) (node (lf 100617327796375) (lf 1008901980485435436) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 1098983321566609416) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 8560117989505461846028) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826977) (lf 1080963977066709046) (lf 1826977) (lf 1826977)) (node (lf 11658900736126495391788) (lf 1117024657037197356) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 16443547813) (lf 801731999512805414) (lf 16443547813) (lf 16443547813)) (node (lf 3440913) (lf 990873289130475540) (lf 3440913) (lf 3440913)))) (node (node (node (lf 5033517067) (lf 3490127) (lf 891810590002561074) (lf 5033517067)) (node (lf 58827831894059) (lf 9297861653864642740240) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339913230) (lf 8855337975369133785142) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974505) (lf 7453115184498247565320) (lf 1974505) (lf 1974505))) (node (node (lf 1187981) (lf 878287698908119056) (lf 1187981) (lf 1187981)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 16711868617) (lf 9150593976835685220424) (lf 16711868617) (lf 16711868617)) (node (lf 13872528070710259515448) (lf 990866692060708872) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1515681) (lf 131954482479148) (lf 1515681) (lf 1515681)) (node (lf 66524816023605) (lf 100061195714604) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 945860934504169484) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 9003001976861882023948) (lf 2056439) (lf 2056439))) (node (node (lf 1319069) (lf 1116999922454822970) (lf 1319069) (lf 1319069)) (node (lf 1153027620231119008) (lf 927837186387722286) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 1004423674591936554) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 8117333094534983532580) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3457321) (lf 7305712384087305895972) (lf 9518673074317735018500)) (node (lf 1581217) (lf 927848738507571264) (lf 1581217) (lf 1581217)) (node (lf 827477) (lf 1116988373153251374) (lf 827477) (lf 827477)) (node (lf 66528037642313) (lf 860288695843356722) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3359063) (lf 909824988512075826) (lf 13624254603)) (node (lf 90068884532267569981440010) (lf 900799095143497744) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893165199) (lf 8265105215404137693238) (lf 13893165199) (lf 13893165199)) (node (lf 7986896947) (lf 9002641686692668473352) (lf 7986896947) (lf 7986896947))) (node (node (lf 1812111379) (lf 819744752043212816) (lf 1812111379) (lf 1812111379)) (node (lf 3557187605) (lf 7084369465202851627036) (lf 3557187605) (lf 3557187605)) (node (lf 2040009) (lf 9298167932724164952142) (lf 2040009) (lf 2040009)) (node (lf 16712130805) (lf 6124985642184786214924) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107389979) (lf 138551552344108) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297269) (lf 864793387331960876) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585320401457348640) (lf 105012756578316) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2023647) (lf 6272631656766815633428) (lf 2023647) (lf 2023647)))) (node (node (node (lf 872488965) (lf 3277107) (lf 8117513238520078680100) (lf 872488965)) (node (lf 3020201989) (lf 981894683016511560) (lf 3020201989) (lf 3020201989)) (node (lf 8486466154191170060422) (lf 7379562419573154644020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 1004411580903374904) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720901) (lf 3490145) (lf 9002956965054864048184) (lf 86321394720901)) (node (lf 7315234853) (lf 7084369458605781860368) (lf 7315234853) (lf 7315234853)) (node (lf 131956429406352) (lf 9150485882748046737466) (lf 131956429406352) (lf 131956429406352)) (node (lf 66528305913909) (lf 6789140484234552836104) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 107212853051420) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 9150449837458353291292) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407790235) (lf 9150666047623862812768) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 8117306059743079727116) (lf 2056315) (lf 2056315))) (node (node (lf 6241361941) (lf 1135002774548742190) (lf 6241361941) (lf 6241361941)) (node (lf 138001260044443) (lf 1135012667535654956) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 945860935041040404) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 8117333085738890510356) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 738671712145571973) (lf 3473729) (lf 801732000385220646) (lf 738671712145571973)) (node (lf 56628540203047) (lf 136352529055828) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012041) (lf 8265069185507607035956) (lf 15638012041) (lf 15638012041)) (node (lf 7584194605) (lf 1099000917913403462) (lf 7584194605) (lf 7584194605))) (node (node (lf 11745239183) (lf 3441009) (lf 8560235117180634153034) (lf 11745239183)) (node (lf 16174669969) (lf 1008885487811330064) (lf 16174669969) (lf 16174669969)) (node (lf 1089988771729391762) (lf 8265069192104676802624) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9298276040563618513076) (lf 9002758780282980319240) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 9298140883638609985564) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 1004403881100640264) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615733) (lf 9002776796880513089548) (lf 8389615733) (lf 8389615733))) (node (node (lf 270363) (lf 1135014320561684532) (lf 270363) (lf 270363)) (node (lf 4362510381) (lf 138546787287084) (lf 4362510381) (lf 4362510381)) (node (lf 7852597349) (lf 1004411579561197604) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 9002902902068126203924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1140924423) (lf 3539273) (lf 828755797172748330) (lf 1140924423)) (node (lf 3825508361) (lf 1135043458626453624) (lf 3825508361) (lf 3825508361)) (node (lf 761931) (lf 9298276004821570879540) (lf 761931) (lf 761931)) (node (lf 16040714415) (lf 127558314983528) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971768328) (lf 3506553) (lf 9003056064037875679324) (lf 1224996691971768328)) (node (lf 100617462112403) (lf 1008892084880769052) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856248672278) (lf 7896134315027861192776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 8117459179931387346952) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416376969) (lf 109964249595948) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 927840484519739436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160135155868) (lf 1004392886252634124) (lf 123160135155868) (lf 123160135155868)) (node (lf 1056887) (lf 9002902897670079692812) (lf 1056887) (lf 1056887))) (node (node (lf 1237135) (lf 864793393975787578) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 810743596075876398) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 1004418176765280294) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 6272640672762163413028) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 7748461263454904713252) (lf 1335429)) (node (lf 15101075617) (lf 1008911876090232867) (lf 15101075617) (lf 15101075617)) (node (lf 47834058006599) (lf 7379517383576880857140) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820872) (lf 909824986230284338) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624369291) (lf 3539287) (lf 8560280139982768406578) (lf 13624369291)) (node (lf 837765199679471754) (lf 1116971880478507024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174932169) (lf 9298276005921082507318) (lf 16174932169) (lf 16174932169)) (node (lf 16577896691) (lf 6567707497755597504520) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422773267) (lf 864780748316999696) (lf 3422773267) (lf 3422773267)) (node (lf 64324987412501) (lf 9150404801462079504412) (lf 64324987412501) (lf 64324987412501)) (node (lf 104575551798932480008470554) (lf 1080983764853276756) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130745) (lf 7453151215494289850380) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698127515) (lf 837765199141748782) (lf 14698127515) (lf 14698127515)) (node (lf 12953526453) (lf 1008908577555300396) (lf 12953526453) (lf 12953526453)) (node (lf 1843421) (lf 860277698713649172) (lf 1843421) (lf 1843421)) (node (lf 9445859000902036996286) (lf 7453223277486374420500) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 990882085223497764) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 1135017070347386952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528713) (lf 8043645206227906461748) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 1004418177973239864) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798154) (lf 3195235) (lf 1044936275868319800) (lf 85771571798154)) (node (lf 1433647) (lf 8264979093723850162192) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 9150566947541339553850) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582258228) (lf 8117306057544056471560) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10182981059645553156114) (lf 878300893853155356) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 134702322573461) (lf 7896107269240841109532) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029609626) (lf 122606552866852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 6272640659568023879692) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 837768497676632116) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998013082) (lf 981894675969933356) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 105013293449236) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 7305712375291212873748) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 828753598149492774) (lf 4765048839)) (node (lf 127005338427527) (lf 1080981571400237142) (lf 127005338427527) (lf 127005338427527)) (node (lf 7181393995) (lf 1080962874132299828) (lf 7181393995) (lf 7181393995)) (node (lf 7584211051) (lf 111063493083210) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 3539313) (lf 990902975944425546) (lf 11745222791)) (node (lf 16107552912) (lf 9150666003643397701648) (lf 16107552912) (lf 16107552912)) (node (lf 64327672045651) (lf 1116998268757901376) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982748852) (lf 7453286321284087955464) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1237139) (lf 1135014318951071772) (lf 1237139) (lf 1237139)) (node (lf 93696104730989123407855638) (lf 9150666010240467468316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 1004413776705437704) (lf 8389402717) (lf 8389402717)) (node (lf 8389566557) (lf 8560090967907697573900) (lf 8389566557) (lf 8389566557))) (node (node (lf 221199) (lf 900827140072210486) (lf 221199) (lf 221199)) (node (lf 8389140525) (lf 1135024762163740716) (lf 8389140525) (lf 8389140525)) (node (lf 893029) (lf 990896932388569124) (lf 893029) (lf 893029)) (node (lf 3260681) (lf 909808495837659156) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13490004103) (lf 3342667) (lf 909820590465564714) (lf 13490004103)) (node (lf 1333122668064718856) (lf 6862891436130552741904) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 893021) (lf 9150422830154240180278) (lf 893021) (lf 893021)) (node (lf 1657386792662171752) (lf 5460866824533992112136) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956873) (lf 3391869) (lf 9731956873) (lf 9731956873)) (node (lf 102816619585683) (lf 6862972507520915324956) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430134423) (lf 1008916274136907848) (lf 14430134423) (lf 14430134423)) (node (lf 9150697582724241866934) (lf 909801898767892488) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416458901) (lf 13086916652) (lf 12416458901) (lf 12416458901)) (node (lf 35737953558581) (lf 1008905279020367916) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553499295900) (lf 801717703714160652) (lf 138553499295900) (lf 138553499295900)) (node (lf 974959) (lf 909804097791148044) (lf 974959) (lf 974959))) (node (node (lf 1318945) (lf 107214866645050) (lf 1318945) (lf 1318945)) (node (lf 1564855) (lf 819750795330633774) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 1099000915765919782) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 8117315080136474017828) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 9002839860469435924516) (lf 1597575)) (node (lf 352291) (lf 1080971125838446656) (lf 352291) (lf 352291)) (node (lf 12027736550504451858438) (lf 9150404814656219037748) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9150666052579048063176) (lf 990896933328093234) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 24740152582149) (lf 3473755) (lf 9003056040948131495986) (lf 24740152582149)) (node (lf 8633913991695749628042) (lf 6715425569931664982032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174932113) (lf 8265006138411358617658) (lf 16174932113) (lf 16174932113)) (node (lf 16577880275) (lf 7748299118475156291592) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 107212048072720) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 8264979100320919928860) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139091) (lf 1117015860944044116) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712114409) (lf 666609717912698892) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111115) (lf 900827139535339566) (lf 14698111115) (lf 14698111115)) (node (lf 1116998273120780468) (lf 900825483422728236) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843361) (lf 1004396185324437524) (lf 1843361) (lf 1843361)) (node (lf 8658067553) (lf 6272640663966070390804) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 172037) (lf 3359035) (lf 1098968476817391652) (lf 172037)) (node (lf 125355399856260) (lf 1008919579315667022) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646791) (lf 9298023803242437673012) (lf 1646791) (lf 1646791)) (node (lf 15772246187) (lf 122607895412792) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973579) (lf 3211625) (lf 8117477228414757322822) (lf 1140973579)) (node (lf 11745452175) (lf 864770298930003984) (lf 11745452175) (lf 11745452175)) (node (lf 63227623530515) (lf 9298276008120105762874) (lf 63227623530515) (lf 63227623530515)) (node (lf 139104933028083) (lf 6272640657369000624136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312403) (lf 878304192388087836) (lf 10537312403) (lf 10537312403)) (node (lf 828761849185206420) (lf 9150485866255372320796) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510321755) (lf 1004384089891045384) (lf 6510321755) (lf 6510321755)) (node (lf 16980598971) (lf 747674511205515276) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 900827139937992756) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362559517) (lf 1135017065582231596) (lf 4362559517) (lf 4362559517)) (node (lf 1990891) (lf 1099000914557960212) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 9002812830075578630164) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 9002956955159259398182) (lf 13355786375)) (node (lf 1035927981061849222) (lf 1080983770423492698) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 9150548929844295155764) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 1044950575089516626) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3277173) (lf 1098989367538319434) (lf 1187857)) (node (lf 32439284441139) (lf 819740897712635932) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852499029) (lf 9150566950839874437184) (lf 7852499029) (lf 7852499029)) (node (lf 7986896951) (lf 9002812823478508863496) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159251) (lf 107214463729708) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669491) (lf 864786790262095916) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820701) (lf 1044940126038065160) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719069) (lf 7453313345080875483148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319063) (lf 981891933365026870) (lf 1319063) (lf 1319063)) (node (lf 8389042205) (lf 1080987063388209196) (lf 8389042205) (lf 8389042205)) (node (lf 827429) (lf 1098983323445657636) (lf 827429) (lf 827429)) (node (lf 3293453) (lf 945837292856688660) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900799099506311300) (lf 3408207) (lf 9003056036550084984874) (lf 900799099506311300)) (node (lf 25841543503883) (lf 8264843985735028801552) (lf 25841543503883) (lf 25841543503883)) (node (lf 1695823) (lf 8265006136212335362102) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 6567671468958578475016) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 3408255) (lf 9731940489) (lf 9731940489)) (node (lf 8929043885775664726162) (lf 7379508363183486566428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101255881) (lf 8855419050058031251528) (lf 15101255881) (lf 15101255881)) (node (lf 66528306077753) (lf 945830695786921992) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1515669) (lf 123156241842220) (lf 1515669) (lf 1515669)) (node (lf 66524816023607) (lf 837769590141796396) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 1004403881369075724) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 9002956940865608237068) (lf 2105583) (lf 2105583))) (node (node (lf 4362346513) (lf 1080966176089964602) (lf 4362346513) (lf 4362346513)) (node (lf 12953526433) (lf 864786791604420654) (lf 12953526433) (lf 12953526433)) (node (lf 16577781927) (lf 909832139498405930) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 6789167521225479897124) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335443) (lf 3506479) (lf 9002902910864219226148) (lf 1335443)) (node (lf 1400995) (lf 1135014321366990912) (lf 1400995) (lf 1400995)) (node (lf 118211393151111) (lf 8264979113515059462196) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465800) (lf 122607492759602) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3020005381) (lf 3375457) (lf 8117477220718175928376) (lf 3020005381)) (node (lf 3020251149) (lf 8264952072126085890064) (lf 3020251149) (lf 3020251149)) (node (lf 16175079569) (lf 7600959380553625829434) (lf 16175079569) (lf 16175079569)) (node (lf 16309182643) (lf 9002677715489687502856) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 1080971122617221136) (lf 14161207443) (lf 14161207443)) (node (lf 7852171301) (lf 7379562406379015110684) (lf 7852171301) (lf 7852171301)) (node (lf 138003542139035) (lf 1135043453861691476) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956185273) (lf 6789140486433576091660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378261) (lf 981891932828155950) (lf 1946378261) (lf 1946378261)) (node (lf 94905178124557991190806554) (lf 981890277923356716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942183) (lf 1004403881905946644) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 8560036929110215540756) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074084997) (lf 3326269) (lf 7453286337776762372134) (lf 11074084997)) (node (lf 3691372583) (lf 119859854393428) (lf 3691372583) (lf 3691372583)) (node (lf 13490512009) (lf 9150485879449511854132) (lf 13490512009) (lf 13490512009)) (node (lf 7315742765) (lf 1004423676470984774) (lf 7315742765) (lf 7315742765))) (node (node (lf 3154239499) (lf 3309933) (lf 9003002008747719229510) (lf 3154239499)) (node (lf 131403384938639) (lf 9298023783451228373008) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512453668838203410) (lf 8265042170506912530496) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 139104933028021) (lf 7748380183268449107976) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147990677) (lf 927848736091652124) (lf 12147990677) (lf 12147990677)) (node (lf 1098977826827436180) (lf 1080949679992766492) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725718605909) (lf 860280996443275272) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 7748398199865981878284) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489084564) (lf 1008913530995081268) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389091381) (lf 117653516222508) (lf 8389091381) (lf 8389091381)) (node (lf 1990819) (lf 1004400584444756004) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 8560117993903508357140) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 9003056034351061729318) (lf 13355901063)) (node (lf 7046750245) (lf 1117015865977405536) (lf 7046750245) (lf 7046750245)) (node (lf 981897982089117834) (lf 9150593965840568942644) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 1099000918718709842) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035172900632860393480) (lf 3375481) (lf 1044950569519480914) (lf 10035172900632860393480)) (node (lf 92484965266054652776169490) (lf 927827290380140572) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1761367) (lf 9298167925027583557696) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 8117396129536604045320) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 107214866432044) (lf 14429905047) (lf 14429905047)) (node (lf 135801968418983) (lf 819754091852234796) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 1099000913752653832) (lf 123709890977949) (lf 123709890977949)) (node (lf 140754468946140) (lf 828739304498331660) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1269911) (lf 1080971125167358006) (lf 1269911) (lf 1269911)) (node (lf 11658900732827557789724) (lf 1135039055815114796) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 134155989721252) (lf 1004400584578973734) (lf 134155989721252) (lf 134155989721252)) (node (lf 3457297) (lf 9003001981259928535060) (lf 3457297) (lf 3457297)))) (node (node (node (lf 80396297311661228071944203) (lf 3539279) (lf 9002902918560800620594) (lf 80396297311661228071944203)) (node (lf 90067113590792198824411146) (lf 810727101253910544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 9150485880549023481910) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 7748263089678137262088) (lf 2105585) (lf 2105585))) (node (node (lf 1187977) (lf 107212047745040) (lf 1187977) (lf 1187977)) (node (lf 3825639475) (lf 8855247889082935050268) (lf 3825639475) (lf 3825639475)) (node (lf 1761481) (lf 9298167929425630068808) (lf 1761481) (lf 1761481)) (node (lf 13872496543863466164280) (lf 9003001974662858768392) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1515657) (lf 136347495268387) (lf 1515657) (lf 1515657)) (node (lf 8120639541) (lf 1008906378532012076) (lf 8120639541) (lf 8120639541)) (node (lf 1827031) (lf 1004418175020449804) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 1044912086612508684) (lf 2056431) (lf 2056431))) (node (node (lf 10805813393) (lf 1135009371618508858) (lf 10805813393) (lf 10805813393)) (node (lf 1630403) (lf 963865983540953134) (lf 1630403) (lf 1630403)) (node (lf 7584161895) (lf 1044940128319766570) (lf 7584161895) (lf 7584161895)) (node (lf 3309861) (lf 8560054952304818077732) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p33219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc1b544c38806130a1d8c3ed07610eae1f683aa87530fb41d44257843a095a129c21d04a5096610e8258852b087c14a42f384420bca17bc22105ed132e20184ca898b100c2624251843a0942213c3ff084d13d62bf84f486c70fbc1b1436787de0d9a17dc22105f50bd611082f485f3088417c4297843e0a5a214c3ff085110961ff842488430ffc210442387fe108a230c40108c1118e20084628993100c26445318afa14c2296c57d0a5914ae2be852a8a5f15f429750f7880243da8fcc3ff23f147be1c691eea35f100c8d75197843e465a8b6c5dd22d944ee110913aa24f0fbc89342558bf20952906c0370815482e8e38132a41316c4363480591c62012446c8a9111920be471882ea40f06340dd423984a2094c00485a50471481635892038816480642b88d8a0af04248e44f9b9f36415a8ffc2b701120a4a8fec7ed11b147ee2fb85ef0e490afe3c782bf03d947e603085f9085147de11087370e620bea8fac0cf0196008a8f9c0110b5608da8f8c5b3002e45728f7c3ef0dc6054c1b351ed8ae61e942c444c78806131a7cdc4d109b63e6a8f5c197018607b28f4c79d0aee479c2578891112623d4478889f111216240e484e6a3cf061c39784af0a21479603a91e3840a06028f0c737075516362b9858ca3bf15fc2bd8508a3bb17bc30e51db8cb619642e051d987de054c1b151d78ae61e742c486f923ab228c470c8e311c1474e2b981f50a9a16228e8ce8303463a6a74cce99034e06a47374e999d32068c74051cf8bde18628e6c2bd0cee0b327b8c46908e63dc28e5cfdf09a643728e4c0370262471e8c4840a898f1a7c26351c5a3522c9c58d83b515d5415e7d184d320ad470e6db84d31cbd131e09284c68a1f0614257850ea35346a45d283b717250eb61f683aca38307540ef8180902b210440a51bf9d16068c73951bd83ba07ac0c051bba35646e60fe81df037d46de08d84c8a36b46b48d851b385f6008c1448195075d46c602a8256a35f15f42bf84c2a35b17dc2f9878e85c3086417051ab83fa06028d4c3c1079a326a8d3c4030236131a8d2c737075944fe3d4913e87fb1eb41fe51a38806131a3e8c89d0fa146860a98368a33f08742f7825290d30fac10383fc903321a440c519d81760aca1d7c3ed075d466e1f68737075d46660c681c0a32f18dc0488294a32b158c25551938cca198c2e0518fa31e464c2348f7aa327119c8c7519188661724205518f9ede11bc7b5518d87da1a4434a83aaa317085c03e828490af227442b47eb8fd604c23f6c89d0fd908ce02182328477010c11d518990b21fbe42087ee9de73bcc2688efea30f11bc2388e84a30b16bc2d88742a307169c2d487428f9717e43e551818f061dfc12782c0a2ff0fac3db820f07f945f63d6875ea2f719541f480bb056145e632a86450ce1162e2b987a10b1545b610d833522d900c62e88627042e01ec0188283101a1fe28bbc8230fcd45d605987a70f1d1c7e1ff85810afe10a2386c70d0e3e1e3a8b9c2c10116034c230517180fa0a0a411c8eb104545be10d833122db011411c516b824a132a1a7c3e7069d450e1f1914284ab087403082bd04a945a6043845ea2cf063c0c5845ea2cb15fc0ac8023031207b28b1c84322c323d440c515f8ae6162c0d588a10fe323c43f840b38e661cc42e040af815e002c059515d843a09528adc08708c11f2e10e87caa2b30fac1fe51578bb21c6430c51558e6a15843af5153830a144a8a8c6550ce5453e32a823f056545360438462a2972124453c8a9114d45262ed9147808608da8a2c3e706ea450e0fd83f4a2830fb439f913f8cb21e3a89ec57d07da1d043c7513b8d3e049417b41c58d1e170436f86ca8387070c0ea81c4a2730c3c26d9137821204ca89ac03b01ee02aa899c0fd015944c60ce850b0e8a15b2897c7370f1d44b63d487588063084c01882a9045d44ae01d80f7015922ee46e88baa2531d3435947c38f86235c35951278dda057c1b3512581fe01da891c013001601da890c69d0e820be288fc4d5021604ca2eac5d5064608ba3fec1330fd71ff4388c8c10fd51c1638287110f1d44762ed8234a237021405451198e161c743c75117880218dc0488460822f021415a8292822b045c08a81eca22b1604333848a8ec70a847fe47618ec21dcc3b150fb84420cbc87d511382a60e140c0485f913a217a888c7710ce623cc434c8f51185216e47588688f7b1ef442d480d91d62032887c15503d922de2f184148f7f1efc45b48278f86209a42ec7bf10b9443610d83310465442e2ed823690db19f430d4825843608ca3e3c7c710d908de10d8236901f209446e880ea213086c11d510782360512882c0e7220722943efc8cb0fbd05660ac815d0045056e0ad8157004544060a8814f004543fe39a818f0a591f36324809d08e91f2e030825688db19543d08575017607e42c5889f114a1f343e588910fbe232428980e308da19c2367c32702320bda364c6cf0b521b2264ac37b06fe0dc463c4b8d992a0f1c1d98b8d171e14d45c54c95a1fe32541dd8b9f0a6a2e8264acc970a6a325287fcb9b21fb0eec64950fb82321a5417b50f988e211ac84f50f78316063c23150f588d611cc85050f383b207840e050f1a15a0c7c80850efa1de0c5417f8311201543be8778309063e4012877d017060a41ea876c0410289) (ReplayFast.packedGroup 6 0x182c034866f22be039a947c1ed06ba0b02946c7df0fa948d64498876a3d3488c5518c5f03f248d433f8b73013a4a249468beb058a30d43d29211220a229403487df187e038c24791e8a51b07e405d80e30fb21f7c8b088a524221da43cb82b118ce09cc13a8c23251706348cd52898a9e14dc633915518b548d662f84a709560b3c069866716e6318c91a8647154602743d081f90b16228c45088a5111621c43ef88c108ea038c338844903a21dbc245840d083213a462b52738caa02ec44f88a522c21f7c460917b24e6038a236c1870e5e11b2943c7750efa1d7a942c1fd23314a0e299855f0ac6316c633844b0f994a063d5927f8e6e1d7a93ecc2318ce158c8cc527b8dca1e3a93cc44b24ef195c23d46998d321e3a93ac657056149ce1518670a4e30114884526fa1ee122a934c73f075d46868d081c0a4472a8c5809269244619fc33c8499092630fc624926f17d60b14935526f83e2026c05e80e30fb221d48b0865711520ac4921c47d08f6103c2258c572486316a936c7350aba1d7a921cb73047e09d460b8c230dda44f2911cc6324da319c9348aa31602026c0f88b730c8e0f04611926f187e12349118c490fb2194c05e8875248549be0f892198c1601a4337915f243149b658083d916e549a65518b010136317c2a8926918c619fc33c926b03e20fac1628beb16e602ec07187d90fbe458445288fb2422319c3b482b1115209cc13a823f1846305c39b919b075607540f283fd06ae1e3a934d26924d730d41e68b72a4d307c404d85510b1622943ef80e303a22304451882f22f21e845b9864707b219c43378c67040e1dbc132826d07fa0d441c48c16a4cf02ec07152658f0a0b02931c8a511821f7c44f9161017619548a888a904ca0392887c57f221d218e43188a4a4c304f409b8022a4bf222c27452258936125461f9225189148869108670a4871cdc23d84490896316c2ae9242a4bb200442c525ba206163292cd1610fb1495e0f38180a4ab1cbc2258512a4a7030423e5251a2be038a927c7410a61493636d924b829a13a2924c15306cd48b6329922ca48f16a417b5245808202aa921c1990a5d490602a915ca47f17bc8ae523d831e14ba91dc65308f548e62fc84268ceb02f432980e504d619ca337c6750ed219ba628c40518a148de3f08848a46b152462852339092229c2c65231807e4422917c153072d48b605e847aa457176430e5229918219ca913c08701614896329840f08f9488e24691e901c5233e42588cea443485c2c6521f881e10d290ed19d00ed486e0c28729095e144290cc09b01cd485e45388cca42b21d43ec52138cae0aca8f5d10301c947a605e8c48a3cf229c90851b5902a1fca8d9c0450bb644228d0c18f18b544160fc809d220a48428cec05100a607b23e2c7c50fc946460938180a2f344142c5517383a622ba8b8c0e30ce2457e3f188cea2a7174c90251458e52226289fc0bd01c944e601f882491f71e5c2a9921091f3049434f82f891ef002400a814491eb08848d942bf87e20afa236c53708d923ce36991e891e30fbc8d048ef843a46d2475c1f522bd238e20091728a1f15d428745898f3a162246ec79522f1235e2be91ea91a315d48f348cb805a4642464c733227d22a61f4919c80630aa4018489d8c5a45c244cc57522a5175601a85d4909b1e948a243f5806e44e208bc21f022d0b7e10c82de87cf0f8c1fa42b187d20ac2140c21705010a1610b8284850f085c1434283842e0a0a1a8c3e706a10ace1f482b2869b0f9c1a6434b87ce0d2a13fc21704fd08be109822e85c7086417145138aea144a23dc57908f5044e4268112909721344254835909a20d2410c84d1041202e426880a8fc721343f141d39152074a43ec8a910f9219645488988fc322a43f0484191522192003c841000d20fe420883e9003210440047d390821f4a415c84110551f1644e87c48faf22743eb4883913a220a03fc8cb00fd230646588c890f7232c43d48639196218a40ec8cb1039201e46588068d1b238c346488591c62212445c8e3111522d647888ee912723c4449487191e221c240bc8f1102d22b647a88ac8f9323d43e4489191ea2242443c8f5110d21d647a8874906f23d441b482d91ea20b2459c8c111ad20ee46e883a8feb23ac3fa47bb91d61eea440c8eb11011dc647c8770916323dc3b848af91f61dc2456c8f30ee11a36468868c8b4722c42d147f7915e168a3fac8ad0b451fce45a85a28fcb22cc2d141d38fee074a3eac7f503a51f263f981d282271f94089407f8faa01fa003c7c9000d1f163e280068f831f0400347bb8f76001a1cfc3e5073d14462ba851089c715dc27144e78aee139a272c57709c913a62bb84e888fb15e423e52118ae616222c2c5730b09161e2b98586a3ff087c8ff51ed83f647b28f0c3ed23c10ff61f583fca36308748d851a587da46928dbc403236d483e1c788688477086c11d4233843608ca2c5c1f90b15450e3d29142a31718b48c55181819e46028b3c40122cd45a62009168a2d71a7c8b5514d88024532890c2212241447610d911ca2b710048ad50ff8ac243fa886c04522190b061f882c0846b086c11a448b8b02122a147c21f051d0a4e10f82928523087c14845298afa14a2232c40108c9117e200845e88bb100422e46cf84421b3a1b2c3ef06c90da61f7836886d7)) (q (ReplayFast.packedGroup 6 0x6e405540499ad24c9c024533190be1f92997c5dd066a4422993c3ef07e24c9c1f783f104a24cb60048236a6570fb41f783f126370a4498d828e809301242e485d71ba101260248d68a61b0fc41f582ca9c870fb41f78e4182320bea6aac1771b8132161ba8c849a931454261486189b6415a42ec50704191fde2db86c680931fdc98f8e410d0a21846a48dc504d64c7c72184690092217431393291be935264308d551ba609ac6a44d5590c210b42f1868504320fb41f783f1261a4b5c69c804d04a2094c00985af052e36ec31384690fca372442f8d5508c14c3634283ed07de0fc4135825104a64b5c02480130b5e189c14b8d3e9c8339046c18e1a9c8339046c1c3ed07de0fc499582508fef0fb41f783f10fee360c720930d2657005417d85b104a54c361f783f104a139061f783f11b7a094402a826b1a81360e1f683ef1ba239a47328e1b00724c0c34a82f505f60cbc72b82fd020636ac26982a726191fde3fb88619ba2399496b8d5710c211cc6c1486190c211a47254dff810a0a5a430d31f1c8210bc0268039265237fc14e931f1c820fbc1f88253265621844008305045d4cae2d785e122b6355623b84149a9b163c25547f7a6561fdc6a4d2d71ab11fde234885d26521fdc313932c8fef11a442e80490d161fda42ed2d71a991fde1f783f104a2094c96b80130b5e3544231851508de3552024c469265e08643fb885d263e0fbc1f8825104a64b5c02480130b5e35246a68461085a11dc45b532fa63e0fbc1f885e10bc6096402a8d48a65b4b5c69f532b84324c7c1f683ef07e209ac12882531b8a374c02480130b5e16c42f08433052e36ec31384691b92118423b88b710ba1fdc3458dcb07de0fc423784731b9e359428a80870992118c00a85af04b14ca61f683f10c6e024414b53278b4a094a992c6270fe94c8e3f68132a64316bc230531f87de0fc42fc806104b14c761f783f1233d4c6e2d7801304b14c6600980aa90db17644365317827e159a98ac47f222d10462f18410a62714548a6531180ae109a987c3b707a232b2986c7eb045d4c2e28a8564a613163c2b75307878a2e1a982c03502614c0e1f683ef2603049434f82faa5ff14542b652fd8bba08da97dc0f505954be61f683f125dd4bde148828f1bd7169c00582369ad34bdc6b484731bd54bde1f883eb01fa0b2a974c68502124ba41bc92f5826247f435852f38d2a0bd2876c1b921d94bc657a8af307722c0a977c085051d4bb621885e3009a105a975c5ed084d4ba6170882925cf1fb409852e587da0fbc971c2f505e64b862d4800d22114b7e34991b6a5bb1c6c1cb52db807e4b662ee9108a5af0fbc1f892d580aa0942969c6550ce14b461f2872b11594b3e9678c270772306a967c3bf07963242966c403140e282c5068a09259712bc225853d21891a6634e8698a593163c25152c78fce04c293bc0c124ed4b160cc87410a59030e06180c500454b0e0c5818900e201b40115237a46e0f9a960c1f916014afe0fc858ca57b1b6c0a68350a577228c45288e111821c043b7866ca573056c01182e706cd4ade3298670a56b1b4c95788e7114e22342c681c909cd4ace9598bd50a762bb2959c5390aa62b92958c15f09e94abe36986fca55b06240dd52aba31e11ac23990ce823f048c08f81eca553191c3218be0a54f153c2a88537168d4a9624584a0a54707048cc818b05294a86222861ea53f153c2a8854916814a761c78180a5370fb40c681eca53306341d75225829a4892938c32b24e14a5e17e925f21dd4a560c691a4a51b0dbc55546218d2a1b2a30fc61f0b4a1882944d10301c54a0e94680e2a4fb00ec05448fb83ea23ea890c77d22420d9a935c87b1149497e08c82f2a4bb100c200852aa48706340df52258db60d3a8f3c79503e2191404c917090f3497c43c51a18f061d7a633c18f0abe0702631c5a70b6e1b2a62fc5dd0469316e41282350016315e2d3829298a3222c4514c498e660a5261fc273075d30d62ec86ca9847440c9334c1783fa07025f5c89311412dce1c4917e960302f40714873a4ba102a158c15509e90836439820d093e317c16382c9186a07ec5b98873041a127c62f83cd16020f3c63383b5184606348cd82730f521e9424b8c4917d6195c06082b1103e4a248f3420d90e603f460b8c3518a208345b983cd079e0ed493e8b00982f21cc62884951892126c61f820d0af6318c1f582c301e22fac5b983e90182182c323866f119a230c43e9161244a49e48a7927518ae316c60b827502be308c0cc81ec98a3318c62f87a110e631440f781f503f62c0461a80fd058646845f58b730caa191c911c671119a229c2c24c5198c6317c3d0887318a22c040ff80fd2342484445288c116e6191c338866f0ca631242489294a3d306240c5802298a349ac3d088730416314458080fd05862fac5b986550c8e19c446688a7242246862998537234131463d085512422229446082c317d62dcc32a8aa38c8e19c2439caa3244647a4628867f0cf212642498c3f189202f443981f7186a490c5b987d900d202740704873817a21cc5b9809d01c61f649218c35079e319c3af8737076a308a921c87522c20b145f5865724ea490c1594873817a2dcc04e928301c61f8c43948678fc6219a94ac60b187d31468f49295091a314461f5295a3d24a4e28184a4a523) (ReplayFast.packedGroup 6 0xb6c12382450fea1eec3118451017e37fc03f8d310fa92c1602483ed07de0fc45824b0b80920fb41f783f1161520ee02483ed07de0fc441d8d9516170e6c582cc6b047e2fca3f4c3ed0fd22c146cc8305183a0e6c41e4b058bae00e41f683eb063a307461583b5076e08bc3ff87ed02691fa61f783eb0fd2366426d8e21160a4b747034b0584b6012245ece1d08d238423f4c0490fd220f426984db09b2096c45e48bf8ffe1fb409548bd917e11a445e4aef87722d8a45ece6b1c6a396470086930e3622f46ff48bf917e4ca46ff8e531c52169c2db88d58e361b2a45fce051bf237cc6fd8df70d264c4c38d88bd8b4e1b2a42fc71b0d9120f66ca883ba652368c2348dae8fd30c1402483ed07de0fc441d4349909623a2120c4391b7a359412083490fd2363c183804907da0fbc1f888bf1b7620ee1cd8be3047e302a3f4c439048235521a4c3491aaa363a3c1c8b311790d2617e8dc11b7a076c0f18127021200dc19f8349033a06fc1c9812b0fd220f441d87451ba61e0c6dd839b05420f7a41ecd571ba6173c0848049042a0e6c313883d0d8a169c2ec8dd10bca20ac3458dcb26262c2a415c2e310561fca41ec03702121a0434982e31b9620a426993228fd7217c41e43498d42370438d88d500920fb41f783f107360d24577823f16090d261cd804907da0fbc1f883eb03421fac5f68bf117ea0d245bbc79f0dfa23a442583e68fd7370402483ed07de0fac3588c6918de1e7c0bf83e71a72211413288e10e051ac611f80488bab1e7c1f3452f87a22e52120cd650baa09046de8049068a0fb41f783eb25f236ec1cd8c6918e20f3c5bb4241848236f4024834506da0fb41f783eb0d620cdc19c852f0d7e372c6378c79099a0edc6e781b9161d1ac617f8049068a0fb41f783eb181630341da8b5e8a5f36f419b852f067109066de82ff0de21fac0208dbd00920d141b686b11ba614bc6e5868b02220b8441382409aaf36ec6ff8c118b4e16dc36242418b9e012410a83ed07de0fc43c18dbb0c4e0e6c2d1824117d91e0e9948b0a8a5f374c3c1877b03c6046c34984c91822373c29793291b761d7c1f683ef0ea20e6c6384c118d26046c2648dd30a2a2c2e2348dc88fd736f4024834506da0fb41f78d8f09a6136c6e58dd70d260cdc60586cb0736169c6ff8dba8d63375c26884d71b96373c0dc8339220d17566de85d505fe363c024834507da0fbc1f58c1118ea31ac09f83b7161517566de8049068a0db41f7812706020cdc60844bd80fe1f5221cc3ed07de4c0c2ea8d57097a35946e586b105fa10e46eb832f0d2a363c17d87eb09a6003400a8d8f006e374c234846f1b92373c098871110aa102c21580fd1aba01dc69c4d5d885610bc6e2847f259123661e28c9291ab36ec45fd32911a910e62ea84bd1ba6175498184bd1b96355c6b286b105fa10e47218d8f07da0fbc17d800d0206006445f912891ab37242348dd2917f00dc26888d90fda04cc441c19d016110e66e985b71bfe36ec2d485b12606372c268868305fa012410a8627110600043a682a10d6610e446988d510ae1fd445d840b0bce192c234842b1b8a19ac6e480fd08fe1292441c5b71bfe36ec31385a90b624c0c6e584d10d061d34150888308711ac698183ed07de0bcc92f82f5001a040c00c86950d6110e60248215117e23643f2864b0d56179c2f2866b0de237146e884390c2d220e44184bf0a1611a48a68dc88d63375c6e58d8f09a600dc34083211aba1ac46e94d5d8e8a1acc46c80b10fda067488f44bd897a4b92358c4db006e0fb41f583210e9a44a46128c3711b20edc99144bd8d624c346ab93030092085417e83251aba35f46ce8e2d1aea00dc26d868302164be48948df311a6236431388810fea215c25e85e10bce102c26f8e2508d210ac210847f1c5135f66ae86b1261a355c98182fd009208546be8da71ac21a0c26892f90e9a3654359862711a61fd48a485e51b5535f617e8db51afa042c26d803722524b9c46c4d7d9cae45246be4db584c601226aec2fd1cca4c346ab930307e20fac6da8d8b1cba1fac26991491cd246a497d8d5c8d6339943588e6a9ccb0fb41f78695065a0bd2358d30d1aae4c0c1f6877b0f120fac3508daf1b0e396401b84db02161a0c9998e350636452439286b11cc94cce19292e4a61b0fb41f7832b24bd46a621991c88d631bdc8d486b123fa04ca6abc5d30baa17246ab8dd71b1645247344d578b9e0fb41f7869505ea0cb46e945d58bae17549864d45802602b269ac5b10b5218722eac04904b617523f5c103266517569a0933d009209742ea8d6101ea34d22eac04900724c0c10a8d451afa35d46a88d571b160c8c3f585d49aaf0fb41f78d569aa30a9c6c34d45809209746a283231aa1351607a8d449aaf1a5419482f49a8b0fbc1f58d451aba355c38c8329072d3546024825d00724c0c6ac822f01ea1fac6a84d59a5f2012412e80f51a7e0a746ac47eb89aa042c3f5512989aa1a0c894534182ea4d026ffc3ed07e237fa9a0c3ef07da497c1939340a68719f425553418092096c12e8d44a67f190c8b8533d84be012299dc0f70b1e110c255533981ee01da99bc0fd01554c7633580fd07e20fac1684d7b905e1f726b6cd6d265235ea6b4c693234501266b4931d00914cd62db8296a667042c1f683ef26060bec34a8e5ca64f))) (q (q (ReplayFast.packedGroup 6 0xdc085859902621c4442a8603081536ce2ee832d2461352e6a581eb0f0e0d9c2f185e50bc246f46da91b11bc5352e2f285e31b5217f40938d1f04d2358a69ec57f0b02352c8fc8d3c9b5315fc2c08e2723f237826b5c57f0b0235aa6d2c25f04d634f26b1c57f0b023892622c08505252f5618883051c11113e5ea8db2889b15f42c0844f089a31125eac0331ac611a45ea4d258afa1604043846497ab38046d2434597aa390c6fb83449a3f0d145ea8cd98372375a5eac3450066358c6fb8e031aee2f546c24c8f83f245e25eac26d02ea34ca267c2170b8a4c921a2c7810ef21d7c5ea8345008a4cbc2678e6d0ea2398a267c74f0e9a39821a2cbd5008a00cc6c287790f0e4cbc8868725099e36047308e631c621bdc5f08345228e169c08b82a11bf90d1671881eb0f0e0da46f48c8f068a3864286c1190656491c93844cf8ef21e1c022932f221a1c946c2857b1b52336408d8d25099e38b469585351a3d133e2868d85099e380472a44cf8dee133c68f4d259c5e38042868e2a99b30774886877922b20114997857d1a4a336408d8e2d070238e42678d129b5315ec0ee81e50afa36346bb81c10dee34ac692853b16a5365e08c832b05f216a48844bd59b5236cc72c8db70e961e043bc87590066358c0218da91b6600cc6b181dd03ca06fc5ea82a11b2e397607e911a97ab15ec2be8bd515d939660198d631c87010c97e4e3f82221a2c4154e1f808a08da019c4730065380e2ee916e9b931a9c68e40339cae36146d98dd50066171c72c40339b0a390c6d98e571baa046c72d8df31c06372471f857d0b02117431185a70066387c427840b09a239668b68e6c9c3f085c3fa868b24e2387a72bcd8508e6395c6d94e3f8afe16042f285e31c7d395e13582691ab605cc71b4dc988563724722843102ea356a5eacbdb0a762f52729c11105c539360ce85669c8f17fc3fa4e4388e611ac7284e3f9c8a47e46f64e3582ee370a716ce5f0dee38ba714c0ff094538962f285e31b4336e48fc8dc69b2707ec3d283e7229647b225dc7bb09761fd206dc57f0b0217942f18d9323f2368206cc0d901b645ca6dac57f0b0236d2710c0bd03f2387692d80e49c2f15fc2c08def23f2391a709c11905f138462bf85810bca178c6f491f91c7d382e3d08587242e19c2703c69502320cbc17c4e058bae10e2700c57d0b0245a26ffc6831b7a447a6fdd1d50e0136166c28e4d08d2399a6fcc5a705291c7e02b871e9bef1e043bc857b0afa1d6c2b247c38f8621526bec57b03ba07942be8d7c9beb0e248ac4df38afa1604048863708c937c634a82f89baf15ec2be85669ba715ec2be85649b9f177411d4dcb8afe15f46bc4dc98afe15f42c08421084616bc00984649b8b04c46ded1fd0d6536ee06092749b6b10fc6ba4dab83ea36749084da7a31204b26c2c57d0b0245a46c284731ccd36666cc83e69b471e842c58d9da42e19ca6ccd229108d046e2bf857d0235363e26d84d31b1a35fc6c3c693235d35f60dd85668237046c2624d79880645aa6b5cd7923f235aa6bac057084535c65a08539167535b63a08199075d359603092389ac315cc2a586a30b1235768ea86fc9ab31ea48974d5782121a1418781311aab45dc1714d51823e468a69fc399052934e624984609a630a6c7664c7998f20c341878e8898f33a3c1918ea498e317b421247fd854a1ff2637c7350a511ff618e81a30ffa08ba635c29318d316bc8ae4c0b8c6e118a5fac58f09412fce018907697e305f40b581ec97db15940c7856e97c715942b78b0b831e14c2582c1fd037522f62f18431009a105245bc35304ad215e39b875a907b163c874483b86a60bda3fdc58f0ac91fa63be87750fab1b0c3ad46b18dda4ac2310c5a70b4a11fc21284518026118221cc039045d0916088830505c6091411743e1865e18821a3c2e307ea0f1435942df803202b2122c8230ff1090607e80ae817f044434584be80ff090421c807f1ae2358401c85d7060a354411787f91b0e208c40680bf08d235b20d0c109025501fe120843900fd02fe08480490736189c12282de80ff012401c85d70fd20bf419b833f017e1fe43ff87fb0f7a215c45d807f1b320d1c0d083e109a613647098e170d261c6c22886c50e8a3874313864b080a11a43358e1126764c4c28a8d410b5e45a4123804b08ee11fc70d88b71c1511462d3931311790f862058e1d0e36189c2348e11010e0f8422886c50e8a4c7432544518b4e17642308e1b08fe10b470543e18092085434085b70fea11842f3847f1c150d1e14c81a1a5f237c203fc0390bae0bf405f87f91046203403f81a1068e0a6441e4347907a0e6c1a3828104fe1684002c00505c50d1e1cd8daf0c4e1ac4142800505bd068601c85d705fa02fc3fc8823101a012408481a105320e6c16f82e30b42091611f8280834300e42eb82fd017e1fec45d87f90f7a068497c8244848f110430e424589b2134c2eb80491bf237ec349871b048a1b143a28e01048e192c20284690cd637dc99d85151a7e45a4261804b08ee11fc26f84131be9091e3118625262637da122c5a7262638042348df683430a9c97c8e00817f0fc41f580be80ff0bf42eb803907e20fac41d8b0b00fe02fe1178d59059501fe08482fd009208541f083ef07e20fac3fc87ff0fda04cc0d0819f160a0edc63a8bf7068e) (ReplayFast.packedGroup 6 0x38ca688c1e503c6342e34c82f89003160406481ec8ffb08741ff85f90165172e29d92108b4702ec944858a8ae302f4329847c89c31a5436244cb811e147423144bd810a0a52254c5370b15114e1009158889b194c6d144398f3a4aba170c68505c10c5e2bd858101fa12a2096c57b0b0238a206dcd71167902fe26585fd0b9210b405f843901b609a40968d67006600bc0d1844d02160c4c905412d84da132c21685c90bfa0d1422680370216102c42c87ef025a0c5c96d8db305fa114c6b943179a660c4c229412d82160c048e440db8bfa12f40bb844f006e132c21685c9089a102c42c87ef0872042c05f8317025a036c135817f0ffa34ca06dc10b006e12e46b380db08a512f621c80bf099610b42e485fd1aee00cc017844d0216102c42c87ef097a370c2ee81a30266133e17e8234897b17f405f8d77006600bc2e4844d0872042c3fe4453834604ca21cc0bf099610b42e48d870bfa35fc019802f089a102c42c880108a638bc2fe80330b92361c25c8dcd063a0a9421c44b98bba3492229c5fd006600bc265842d0b92113420588590fde09a41368dcd1aa64b6c6d982fd1c2a068c89b40bf9b0e02fc2298e4304d23732229c0bf1b0e114c721826b1b99114e717817f1aa502fe2fe80bf1c86114c72180bf099610b42e485fd089a00dc20588590fde375413582690b9638da229c44f02ee37541348e36882f17746a540bf8bfa12e40bb844f006e132c21685c9089a102c42c87ef012a390c05f85ca825b0ca42d140db860e0c746df40bf8996036c01b842d0b921134205884f0f7a013420b84e1117a21643e987ef1102042c18b8571239204b4035826b05fa07c405e8d2f0b4636fc10c868b017e1eec3fa84cf08a6061425e45a38f02079434a835305ee0bd400a85a28b9705fc7218177089e042c69d831d260912e618b85cb04d209b472184b91a75172e18b8e431b8609ac6a384b98076015407a8d3e862f17f418b844f068a36e40bb82691bc10c5e265844d1a7a17242168d791bde172c34091c905fa12e437886cb0bba36e418b8de102fe369225ccd3d0b921134265842d2392172c6bc8def1ac6379c2bf857d1ad6342c25c8d109ad707ac3c3871b1bc20da41b8850718f5172e22684cb085a17f42e585c90816213c6b58de508d237b26bcc44d099610b42e48d3d064247226b5c0db1be6376c2678dec9ac7358c215857f0afa100c8b58ddf1a7a11342e48d871bde0c3c8e44d63889a132c2fe85c90b9610b42bf857d080645ac6ef857b0a12361c8d786f11bde1a0418792049a7b15fc2be810b0212379c6bc8dde8b9700dc01c83451b71168e12882b5075d11362268d3d0b46361c269826b1aa5168e2268d871a7a134c0bf82691c5d113669e85cb0446084c09380db0afe15f42c084db238637bc201916b098a46bc7118103003200542d886810b6e0c2c2328e55089a0b841a18256889b209c2d1833f089934f669e8d6309b637626b1c1270afe15f46b184db238637bc26291af001a00542d885a91bee44226b1c12703d615fc3c3857d09b6470c6f7840322d646bc8de83670b6246c269ec4d31b0e37342ee91471cb611cc6c74d25866608d246ac5dd06662352301c5dd0d5518063ad8568899717242fe86031a4a0d146f486011a7a232c42c87ef086617f43018d25068a132c01491c9025a0bf46b183211c2d358e2fe86031a4a0d142ee91090086068c6b54d4b86664422692c57f0b023682301c60104d634f2265c10b0212132c301869f1a9522fe1a983968c0336d430085af1ac6371c45f8d6b1a4a38ec2348e449ac736d46f18055007e03fc69fc44300ed22fe30085b10bfa172c72b84cb063a00d415281a30e3f22fc11744cb8afe15f4081810b0996180a355c03f046d18062fe871f0c02352c6e586ab0c0636a469f8dc7068a36cc70b831b0dee1a0c08585c9006e134c97a4d3f8c02352c35582691b51180638f8de300aa07ac3c382d502fe0d9c12b45e1904608643fa82e30c4634fa2ccc03b2671036e2fe85e10bca178c06d85991a7a1c7c30083451ac637f41828d4a9bfb17842f285e30b3234f438f86010d56380c6d446ab8e3e3802300c5e50bc6166469e80db05fa17846f186ab1ac648c496d85a91c2e0c6c1878da90c02352a355c30b062e352c6fe8da88c03378c2cfc35305ee005445b459981b6178c2f285fd1c1a385c2cc8345063e358a2ccc5e30bca383470b8433005a036c2cc859f0af615f426d830f0816213c42c885511021fbc4598d4b1b96180c085812d097e067430086ab0e8a151c2b58e109a9715fc2c08d4a9c1b036c17e826b18be358a701c0db0bfa0d141888d629bef0e1412b40db8bc6179470c80db1bd3136c2698df71c2d036e70c85e30bca16642bf85811c4a036c8fc90571bbe372c6f4860281b7386401b859901b6178c2f28e031c2e3894205884f1046167c2f08de31c56415c706869506520bdc00a82569c570d0c1a98e0d02120b82712c5e30bca389406d4e038bc6179406d8e031c4b10cc0bf8d3c9c07386401b85990b3e380a70cc0db0bfa05dc2274e038c024812700cde31bfb015445b4df79b0e180a6f4c10b2391375e0dc85669a9738348fc8dde8c0715fc2c08de723f238f206dc5e50bc636a406d826d1a7904c609391bc81b7352c6e585e31b6a38f40ba80db09a6)) (q (ReplayFast.packedGroup 6 0x1d7a9dbcc9707822e829dad3b5079a0edc5c453b595ba0ed458953b18302055428453978f424ec23c6c79f272e0f9a3c5c78d0f164ece08f84c4a7474e8c57483b516314ec63239220a75f181c3394fd389a23f4a9d6c7a307cd4eae36a834ca75346a490bd2170cdd48ce91991429ec710bc7b153a1a7422c5c1da8ae6a74f1ddc3c293a58d7e1c929d1c3cd076e2e429d0c3cd076e2e3a9a0d1e1268246929cfc77f0eee1d6c3ea86bb23254e769ce83b907a22c6a9cecb53076e32da734c79d1cd110e63ce8e2508714e6e17b85bd2201024e0ef81e7012644029ccc62f090211728c7d18f08e24aaa9cbc3490dfd4e5655f83d715314e4e47c86b0a7231aec19f5379877a0efc59448318f3e4de240ec81d10614c9629e932494df0ee41e88a6ea71f0d24957538d83f616329c5c8b50ea5037e06f9210a51b1e743698dfaa1af04942644a97952e435c55e4a97a51a0df41bb8a96a51b4a34106538980b613d29c3c13f23554e1609f8340a6af0b949ab83ac9af31e5c6bc538383f23f1a9c0d38107960f44535538194fa0f24552537f883e018a20dc41b00c5394e3428e52a6fb04ec0dd537b885a352a9bcc79319bd4dde23384711ed9423e1de8c9086173f6c816830b211d4dd685784731eb9218e4318434a6e70ee458953718efe1ddc46a875aa6df30b460c8c2f11a230aa9b6c69505ed0316062806299131b4c36a8c888c6318c414b536b8be21082334c5a50cd14da6183907a99c7338c59283c519314d9e1d983c907962c729b2c37d18fd19a62d38668a6c718bc23050bb885e42ea9b0c083010207b202dc05b08494d7e3188292a6bb0b5c912535b811a07b29a5d1012696008a9acc2e5234a4d5e0ef8366a6ab004c2124e179c2e1bfa9a9c551014223aa9a8c04322354d3e2a888ea85db0bb470c534d92ce25942e04e458be23912935c40f0b1a49ac929534b8272060280dc38520354d262d885b70cd14c962bc8de10e5e4c929a3c3e106cd25c620183ff0d6225c29a2d34515aa0edc5b0534587920ecc56c5341832a0a4a71fc2191c7d4cf60c682e507594ce610e822106c94cce3188c44a65f475437f53298efe1ddc3ad5325912622c2991c5e90c314c7657483d117bd4c663c986a30df94c36008801d01614c161eb8adaa6071a9c094809b1e314bee199875aa0ff41fc46f52e98442100c34f85c0a5cf26044c185c092f325dc4bc85c0a5cb06c405852dd86ee38aa80dc2e924911d9e1c387248e0710bc80d46ff8e061d9c37f52db8da61c0296bc18f09914ac63bb87850d820e4c39252718f2e49c294ec18f037949e606a81eca4eb07d45384d5d8f3a1a9c2a48d5ca4e3153c2c2525ba34614c291acde1246a378a23ec0c1029a11f292ad255180e1aa6354820ca4ab1a943518be688fb103c36d847ca48f0f445734d5d9aba161291ec561247948e63ce858ca463026c56e52298032005406a521b85ca449a0afc15f06d53e362a685869dd705342734d3d9a7a3e3490d903498f331e4775521b861e0c8c80448798f2e152c908447d90f211f2907c2e5234948160ef836aa3fb0b546bf51b18f4216328d7c53d19a946a63d085849f1b34f47c94d4b9a963e328bccad707a22e128bbc54f178d45ce87a8f5f08d23d5a856c7510e9a42b28b5c199032213228a7c15f06d144de7bf842d1ec944be7bf8e8508623d92860cf01085e430206fd10301bd44a64168350a20f434c2358f7e9cb31c8c72c50ff8e46187a63cc22318f23a7c1858ed68fab1dfc3bb87d4a1af2a9c1b98a98a0ff20b495e507780ba095a82bd03308663aca80fd0af08663b8a803c3950c3d3e3680f8f8d061e401a828cf2b08d6409280cc05309e93f1e3ce8dfa876306641d84e299c524094233902e9f5f01848ae4e5580ba3952775cc791d6939b61a487009cd31a946ae858c9b931a946e44e678daa3582732ceeb085a3c0a731c05f09e6109a72dcd631fc5396638d85de9caf002498c4e379c6e2e0c1b78ba49cab0d6412b4e45890a01842124e3d88d24062431c8630b1938ee26d8d569c6f0dcc1be8b789c67190c5ba4e3182320bda716cb69178e1a945e24dfb9bf61632715c6d50e0138a6234846f204138968ea858c9c3306341d64e1791c2231a70ace1507960ecc5ca4e15970e0efc5d34e1188e611a479147d7810a02b2051c7d70145383635486a717c1380e86b846b1f05380608e82f69bff00ec0564dfd83fe06ea6fbc057084937ce342810905c537be08482e09bdb004c1494de989aa37fa122c68b048935466c38d509bcf0c6c9744d618f263582477d2d711dd238e1f888e29a23048468845cb83ea172a2d1c1f90b4535661f68d589bcb081c94e4de3818249e26f0c18724a9377e0fb92669bb7150490d4239843608e2287c5410a1d16262b985889bab0fa48a74da9854636a2633c20318cd227610b889c9b7300fc8854d1f824e347a6dac7ad241d36ce2be90fe9b5301ec141c6270505369608a81449b47176438b844723b936862f485eb0f1d363e34a83290d9535fe36a834e9af34844935847c81f7006400680fb036e02aa6bbc5b30b56185a6b9c05f084535c62f884249ad7016c0f64d6389ae136c7ed4d4b9a960c341858fc69a973ebc191907e9a7b34f484b83231f6534f6186830b1fc534be219842f20a13496024825f04b6) (q (ReplayFast.packedGroup 6 0x21ca39c041015951c627584c2a8df06e4922546d89b60c8c00044118af215dc208546b8ca615346d54c51a3623144274464b8e9a1734325412f818204ba44ec217113951a601f805500ed519e1f786e30f1d302e0488c0aa8c30184a3054658c2618442e054638dc21c9216fc00d05bd48c6007801b01593aa604e92308e073aa42198702a8c317e42124ea99d6210b4754545f8b5e169c30e545d8d320bd2a2dd45b1492299c35389c6a8b71aa452386a5137151667ee84671f9d1aa635186a88d2f1a6c34b878e8dcb1b943c7869b09e9409e2689026a8af17bc12b468f8d221a3c3c7538f83ee1e7c9c783e6a427030490948a98cae08fc45452338f4a48caa2ac6df0dba1702a29c7b10722114aa26c1f7289951461c9861ea89f0e34478544da46e0392a25c045104951263d092bea88f1e9c3ac48198c121e6c05d915110323752a22c43b2841510e3cd92bf1146229447088c10df251063b78672a87f006c23144c1898214c26dec5d307ea1a146de543d972e0e045da543b88424daca1cc5f50f1d49de9679276a1c3133426b90e0a86f04f409b83f123ea07b40c59260a86b08741605433a32e0b02932d26506d550c61df83cb19254ebe09f81c2a4ef33141d98ca885671e6c9d7412f8cae49dc09782b2a85f48dc071542d82a6060287ed0fd285a2da41d98b8aa85b0f1c1da8c1ca1fb2e6c87e8c2aa857181c380542992ce309c1e78c4092cf0f1c1ea8cc492cb25944b38022a84f1a5417d542585423ffa9cdc221029e054c9cd542383c206fa577cb6115de2dd2a10c05700ed39b673683e6a83f18cc22e541d871e114aa0dc20707f948ce0fd923290fb184c30880b2826b36ec93b812f90fa207a05fc0bf1b09000609a8001025d401e80382d29b571e846d5466d8896194c3ca86430a861ca433688cd10ca21f428981cf08f5506626c84d31ee5505e5f68dfd0add5056240911696a30ee45a8541389b621caa08c205027e4b0c0dd48f38a6a23ca9eac5d727a920c63ce8830a4a7195c929501b8dce406a176c73b05d948f639a923ca29f1bb48a74faf8bf23eba415c21910554b3620092cca51f0fc4947540f9eba10b47aa501980ae4062a06c6670cba0b3263fcc7f06f20e046394c7f98fe0dd46614d71890a35c2a05c2a91fed3fbe13182691fdd412e82590a904be4042a04cb7d047e2d6aa03ca4f14ae12bc52254058c5e11729dfd033277e3dfaa00c2ab05420a9c78e4d578736355a9fcc16703d94fde02a93d2a5f715142a88d0c9ff7023c291819a9e7f03fc97d4f259e7e3fec14f8f2509a23cb279fc2a505323cfc2688f469fcf3c6c14f8fe6a7e70a9414c900304be3d0a9f3d0e109a63f8a9e6d3e7279a3e529f3c4d109b63e429edc6092389480e2e9803709b6480c35a52fb8cf24bea9d3d3a727ad4f1e74c93c7035209ac9ee53c7a3a24f940d18f9304ba3e7a9e0d3f306ea0e0464553b78332159a911c7a1244546d69f393db04d6097482c45f38be6094a44ec62d236a22722f4c5e90bb6186a9d3d3c327824fe49e25323972e364c5d852fb9b6a4bec166866726454e7e1528f44a6472fd49dc52fb81fa4bec9cf93b7278e4fdc9d39323280211cc73954039d96098c75b4e739d06098c739540184da09842398f34a7ef4bec9e393b7273e03f49d3932327ee4ffe2398e78a7ef11cc79982651eb94e7e9fb821b23e64bec9f1939f05993b169ff8f0104c63b129ffc26d04c24172991c5db26454e9e22093a6a7fb4ffc80a93fd1d654ffe9ff93fd04b63b129ffcee304ba413a9fec26704c23fca9fdd0151ebe0a6c83353c185524f0297dd3b70efe1ddc97d53b788824fdc9db82b9055e03f417e93c727f64ff42398e70a7fb4f7c01893caa7f74f149fd847327b94fee12e826b00623cd29fcc2a327b94fde22093c727ad4f0e9fb93c2a78309749e053f785460aa475153d7a7ae4174819825d1e014f5e9eb8eb304be3b129ebc26b27ad4ede6da82cca7434e849db53f5886639e29f9ccdd06f231da9f8c66717e939ee73d842d1d05430e219842f21854fbe306860b1a354fb65cd8d9317814fae9d18ba2a7d32e6c57083b71715400e15282991e5d3fee80184d11ff53be626b84cd1df14f9e7608eaf04be3bea9f2cf2904ba3cd29f1c20b07f94f869f08e71053e3a8a9f0d3df05364f2a9efce7304be3a0a9eecf2904ca3c6a9edd02d04ca3fba9e3c5f3278e0af410582cca7b344048f148739c0a175c01c88729fdb408c1328feca7af3fcc13290329f773f0c2688fbaa2a70e041bc8b78a09b042c26991c89fe30d041a9833e9fd713448a94ebb9fd63aec7588ea104c63a9a75dcebb04d2096c7614ebb9d763b827f5cfeb04da09841338ff09fd741347f5826520254136135825d20994f562e785c9206540a62699028a7a717cc8ae4ebb84be3aea853c02d22a501f626d84d3214d013e027821500fa1f129e8c10902163b429e7d3cf1d2e134474f53cf89b6134c77c53cd89a640aa9e5cecb04be3ada9e4c6830d650ac615885088fab1dfc3bb875b0faa1aec8ed53c7857a0b34129838307f94f169e2826504d63f9a9e2cfff04ba40ea9e1ce75053a39c29e0c29d1e5d4efe14d90749a633a146988eb2a1af1a7c86b53b7a76e2c8a9dec3771b254eee36185dea76b4ed458f8b97078232429dcc77f0eee) (ReplayFast.packedGroup 6 0x27a43b4951d143e1e5c3959211114222d42268a1b14121a8c2348752889b544c2c1844d08f218542514479889a1da4a898a070af211e43b7951f0a6624440fc951d143e1e5c90888a1116a228c445840308025484506924f13d2160c2518767139a492c27e8a0a8ecf1b8c3b34579aa3e14cc4889513140e07e4a8e8a1f0f2e484445088b5113e100c2009521141a493c4f4844d017a15e46bc92d10da2548c50d95251416103c36d8a03139a18543b3c7af0ece19244b147678e561d4c1df86a10ece26d2a92d5230a02286aa91c3ff08061b5436989cd0d62282aa8ec40308025484506924f13d236cc49d83c112c51da6a8f8533122207e4a898a07017a54743b4847b10ea227c2c3551d9222544c503951f0a6607e4a91951d2421548e488809d12c55486a898a070896244400e80110802258c05691f3013a38441538f6eaa3f007400880ad2a05547645287df258142f61ff842f2179546e15592c0a59b10145044d3f8abe4972226d513140e244469f844d259a285c50f87950802190c77792b708d6546646687e101c14b3648880691406140c647d513094d1136a8984010806113450687350a521574253444d942e2444a898a07191e01a450185031426141c5048a1b0a6a18242264c8f8a16285ca898a07017a323c509844b247621fc3f180e503e224ec2b184fb259934fe00b80111a7d323e6478a0d03f203943ef88a50b1614d45044c8f8802100c91e8735127614a4299855d1426026c64755178c8619c2a89c6672a2554569278a0caa270ffc20080d30915516e1ff84010cba122a838d5130b7a16ac36283ff08061ac401081fd20e2070c8e581bf28b6063417d9147067d41c62de85ab0d8a0ffc2018175027e3bcca2d842f217d1d8e8388763205d41c614c82a720e1544e92e95118a9214f452a550f8efa0ac2a80d5012a15543620084031442289c29e844b218a12bc27d8a24a4bb063c92e550b8802527aa84c5550a7a296aa83d2592a0554161ff84010c9a194c2458a30aa0710048c75259803a00448994dbba58249646dd54fd87fe100405d80bd29f94a1694294ff1371540600e8011093e02b288ac0d3222953fe0fe813f037d529617294a4a9fb28c488a899aa50b4a1452483d512dd4a1617e85bd0b564a143658760a50b0bf42de8021250a0bdc94a89ef26ce0ecc504528585fa16f4010801723de0be439b9299250a039ca2754fb831204ec0df54f98c86382a828c1fd253538467089050a53b07f494e54f5a9ea53de18f8fb6a9eb53d47ca83091f1153d61838321201514863c78521299d53ce7df84d3214553c62b5918ea62317d43769310a9df0e248ec4dfb8daa37eaa76c389229d49e630688629c9f159c8c74b3b8a6e15442a48b3a99c711cc2358e4e996b4d8493c4b519ada15aa53ec3cd14f92c666718b5116320f4465a4b51876e2d423fbc5a70fed53ae34984c8a9d31adc35e85c0a9cf0fc4065808f03d953963d6885689c33e4c1839008850b138419b419f8d0a0b8a083c19f020e04ca002c39b000a0a12a71cf29034a3e4aa70c5ef29b9537e1bc8c0ca47307e491c54dd82a641da8e3d1c70001057e376815ea9b7081ca1654d986660cb489354d3823e14549d9948909de16dca69516f8bb645ba754cea9150d535e23f8d72a9ab1c1c28454d3899607b228dc6330a36118aa68c47f28c1533e34b84c8a99b022c241845e8c2f16c42d48616a997146ca0f54c98a3a06bc2b354c78cfa187aa62c00900164c8421254c38d26522628a84c89f6f0c741828fb6a89f1b8ca27542b8a9a364a9c9c2e523dd4de6369942aa6cf1ec4a4452f1a726449a366c5a70b6e1b32170d2f126ce4de458842498206132210ac823042a1a1408487f50f760924170533f8b6e132293dc57f24f5225e34c82fa90f71e5499f451388961cbc0c38de10a26225c0e5887b08f54bd6341810b25e931a615d915c81cf0ad4634811681c303840e580e6908f1e6c422884711c22304a208700a983077c1d654bf8a6e112c289d21117d6144aa5ec437091552ee39b917c84171ec41059158a97316942d886cc9bdb094c12885af1bd952de3d88452a96b485c2c55475831e48f42b081bf28ea07029adc28f01124d6a7ddc381228536763d08d9d289101f603e8fbaa967435c35853f78f0a4fdc1b44f459e560a647a254b1a90a0ce2a57c2ab1e3d52b62e785c90ba643aa954c6470c923472696d2a917ba192469654ab8b5e169c30c54a98b6616ac30c54a78b6a16b430c5435843e50d2a52c6e306cd528e1738362a94347a40dd549f8b1e463a193c3ed07de0c9c1794e6182a60fbc3c78e6111e144a60a983ef0dda453c3c78e6186d60e14688c3a51a2111f632b847c9bf71e743068379047e38ac6fd88df039244a2724c087225536066c0857d0b0245a472484691cc136066c084731cc1527608584d5097f1a0c25f549b858a12928a5d44922964eb2a4cc18f0406157c0df54978a7e2342444c893111119961f886650f1d52562f68420a903065ca40549381161182a48c32d0759523e1c1917ea917066492784c7291552360cc948b8e820eb2a44c39510d1521e1a486faa90b16b42df86c4a907176436254818326008aa1fd43f0b8151fe0f384f4a8fb0784298547b8e6a14c2927c199249d51e639c873d0b8151de15a8faea8eb))))) (q (q (q (ReplayFast.packedGroup 6 0x224c15988d1145213fc52649cd8e5e15d4a898a1b07ca072c29b8585114e27344578655133612ac47984ff1339273636986d5131a11b448449a5947e29544cf891b0a9219540fc85a308e6382a4a5c477094d144e1f189231296144c32986571345144e50d8513147e295452b8549235222944608aa312e9260e1ff84030da61b54525494b889a0f8c4918a1b1296144c52a8a5703f64e5c4ba4513930614dc289498387ca072c48c93251481252e3b6865314ba295c0fd8187297d248e50d83e5039628c451b8a39146a15cc47985350e5e4b342c286d5114e22bc32a8999277a11321f1c3ff0806124482987850561072e0e583e313f9072e4d28a510802100c92781cb0aca4b2a0e5c4030802493c52c8a5114be26945318a470a9246a444f8875139a252c49187651476112c91d81cb272e260a3b2c58120a6032479f876487c7294452f89a514c6291c2a491a9113e22444e68a1b1296248c1f1857307fe10042018a2d14ce48f452c8de10e5e28ec45684910da20ac2516ca5114be26945318a470a9246a445288c1139a286ca8b49a59246127452883ff1296100c4d28a590802543c58549a594a2297c49184971476291c2a482c9018247b444f88751bc651fa4a5c923148e252c202849d1459252e4a589a514b20614a608dbb14a2297c52385490b7a16ac2dc85b3143623ac094820d1b6a03041e692e6934b252c2de85ab0b7216cc2008403134953064a585bd0b5616e42d980a125cd36ee5288a5f129607d44918a470a9216f42d585b90b6610042018a670ade21e4965889f092e224451d8dbb14b2269692789fd07824b9a491c9232982294452f8a470a9207e42c388a50fbe027493389a52a264b0451d54c18b7a16ac2dc85b325cd52a620084030a622fb4294526383f2498a1f1c3e307d211344d24a51948e294424c840514594b2e2de85ab2981294652385bd0b5652a42468a3b0b1e13dc52892cb14b215e4a60c6c529814b2e2008403259553065318a470806299c2aa864321b7436c26890e89dcf3b9c2168efaa95328b42028a46a8ff0b1c4d253838c1a0de49c144fd87fe1004201877d0efe13f2a3dc0b501c536ae32a8daaa0a70ffc2009052a7fb113449547c987fe100c36987c8a7370b9419b526b8cae49aa9c5c38105920302993c7b508a524661ff84030da61b5448c52d388024c34a4f52cd87fe100c4e886b1146524261ff840312111f2636a87c8931b0ffc201898d0d6226723b3c3ff08061b4c36a8766a5130ea41d581d50ee64562525ca4b0d62275a8a2d38b114142f639b875c94171a2c50550538192122a776c6530caa28dca8989a09bb73da423990c89b77112c8a24a1f83e202ec04d928294270f344a34a0d83ca1e3a1b2c6e306c9282e088880f87360b8c407918a941306341d44a07800e21bc22a4a03803a004499349e985ca0d941b1877d2981273632a86531476544c4d249b58ade463a4cad3670181258e16982cf07e6113249dd16d038522663be875a90ef027407047c993ca1ac452940c1a59a03023b2c1ff003a004494a939b253511ee29b923488f300742dc82932515030623c8a030922030209ac5350b1103064b18a130ae611e45048a1f089a26541f484010806281c32b80c1026a28349278db30af224444f4893b0a66060c0ea81f50b0e227c45088750f921fc423d83bd136a13fc505814d139a01d4889812708d606aa09ac963140e284c5048a1f089a265429b844b1bc648d443b887513d2224c44f876512764a2c13981348ecb22643b285ca92c711e4966849b140513f6a3f848a88f3113416884fd140e123c23c49118802100ca3d44fd89fa284c48881f9089a2654200840312c602749338dbb0fb209d443a89e91bc6545250bc1f901c52826a838a090e8a285c285856497d707e49449210942f10042018a0d249e27a41e189629413163c27e8a170c86540c04a8eed127634fc5068543089a265420090cf0896281c2498495091a285c4888a030f2a4b4c85e95188cdb154c0fa87971bb62fac908444d889a19b450482c3143e24ec776c3d912c5282622682c30cda24eca898a07089a28246478a0d089615142c783ff0802540c85b80f709363bb42178a02991f15742bc4a098cda24eca898a07089a284c0fa89630aa2282424e8a170ca6191c7054a09aa26113416384a08cdb1134163844d0586258c8298a1f142e544c50381ff0802100c8f993fd249e06345068c8f0c8a16cc200844b0cda39448128269056a282407e93faa7fb258c50f83c313d1414e22682c3080248f450689632a26281c1638a1723e6414c15a86470896409483780fd05363dba829c401247a283407f86470896414c812825d1ddd323e8f98a1712c6287c32280ff27ae4ff439194a8889b1134a8382c50b1e323a499c9330375548e3ef88a5242154861ad8256aa3f07e4705551d840e0e241fe53e5858a129a9eec401080627ac9278a26a5a30e3c8bf524ba7ba09ac9f2491993b61ac4526490992121ac448c4d7983aa4562637c79d0b09286e50d8a5f0f42298a50dc79b0f3a2972504c3f1057639540f64943a7ae1d448da4933831a0bea3b4c20107f91d9e49986b1128518561c488688af310042018c6e889b541c226858f142513f624c847994121014501444d9222100420181f92a3e14cca908a0d249e) (ReplayFast.packedGroup 6 0x784911864d0ca6122c4f64657aa0e09640e585bd0b56100420186c50cae1a8c321851321c6134c7f2872781fa280a32bd507009e10042018a01249e1fea316d4ff05ed16463b38555112a253a2bbd0f91eb513f62008403218a11ac7b944798efa1d72159c40321b509660e582b3148a1e6c12c8a49009e27bc23c928b2a0e158c52084fd1336113415b81fb12de54149cb44fdaa0e158c52085330b0a227c43a84030802493c51f8de324c628c43b2891688f3100c200804f13de493c23c8567261a463a23cc25914921eac02789ef0e6e163c3af42b392de072c15982591492013c4f783cd1282063494285330ac6248c52042b384b229243d4804f13de1cdc0e585ab0b721134060899b0592245c9a0896f134a29048bf82979b1e1d6a13ac44d08f109660c3804f13de1d142018401249e1594a8341878b1e541a027c2b3009e0f0c4b740df8a9e11a48a29270809f0acc2de85ab01be1b141cc81cb0042005c00e85b90b660ffc20084030d4615540c382fb0772113414b8259009e072c159818709fa0ee42268399004216f417d86a30b56037c362856f04ea16ac2008513228e06e419f427581be061c15981cb0d4616f42d586c5080209d4289cf711c0513f60e580df0566061c1cc80210b7a0bec2aa86a30b561b1400b801d0b7216cc1ff840108060ee4226829704b2163c027d0d121ba42fc849907320b61a2c08884070812179c316804e84eb005c2d982590042100c8768f9b077e09d20c3c51309fa49740c344fd8b1e144c15980df004215bca5484fd0772030227ec77309f9144e159855503961a8c2de85ab01be1b14200851321a211a4874451387fe100c35882b303961a8c3c985bd0b56037c362856d0aca16441dc83bf0182114c1c189bb137a15543958401080612bca4b90cb112211a44768752830f061c15983c3124d13f60a9941d07124482159c0df07fe100c15986b114a6072c52484fd14b623cc2898a6089fb037c5248187129e22541ff840305661ac452985770e4e072c3e483e51a7e13f45308a3d0f3a195a44ac53324ba5422159c18701be253c52482b314c234fca8480df030e253c1598a611a7e296c0e583e514921c9c4f2889b147a1f246f08895111623f244dc5750f92544c24989a914ca23fc3cd88ae8567037c0c3894f0e4e072c3e48a4907ca15cc2c1879d1202296c29a88f314a631bc44f88ad0c9a226c51e90530aca0acc838848f145d226e29a8c6f1136227a480c1cb0f3a15cc06f8187129e1c9c3e483e524ba13f42998a3d0caf161444f88ab115a212c32b89a91f76113227ec0df030e253c92e81cb1a7e29843ce85730a6610042018b0b0e4e1f241f2951309fa26a42c2889f0a1222b4247865514c923fe32b8655147a124c53248af915e223447ec77109f6294a44dc8911bc11c9e20084030e4e1cbc5858a5a8a2729242818405145d061e28981868ecf156c2ab8a488a270674969418781be06742b7930d2a05037e0c38c8f01be144c3b383e30782072c2de85ab0b7216cc4b7897912fa25ac304946a8ecf0b2447f451381be061c2bc8533080636cc64781cb128e1e743b385851146229447088c10a26252424e893d0c1a4e2c38045138ece1824380915107024ff206fc1870af214cc2018db3191e072c06f8947128223f43ce81f9242222ac42587670a2624bc1bf8d5c8a2736d47dd80c081bf23fc06f801d030e00442018db30156072c2de80210b5636d436581450a260ef448245139b6a4c0c1e0895684eb262c11f89ac81bf061c2bc8533122207840ef8183191e072c520891729fa1e740fa809b01be0edc1de88eb00ca03044dc81271bc9061e13a889b030e144c00e8011033a02aca8545138936125451084051461061e0c385131136151413a847708964a4c24d8d772526126c1ff84010b1e42dc866842d2a1a288a0c3c01d0732008444d819d0336144c2a281870aea09d42bd83e5002e124c24f88ff07d60b1410780d503da051c48092350782254a480c915143e266247fc3b70181226e44d85332a0d226e289872f0aea09d41f281cb1202226c22688ff0ece24ac91a893f092612344a4893d0f36181c32a91109203250447fc5632a0d226e289827511fe158c44d87e31201226e13a851311363784468890909f610145124909891a13dc51949018802100c27d8503080a54345129513092a12bc4cb8913218a11ac6ef48ff84ea140c202893c9163100420190c509a63f2a289c275147e140c2028a2684eb072c289827514aa25d4458891b134a267c1da844c91630b241da80c084eb144c458894b01820b2445881cb0a261e7429b894b089a030413a88f3003a061c3978011015a47cc480879d0042005c00e801112a623fc4b881f912b652fc6fd896b091e2592480d1f1003a0e642dc8297121226744c689010daa4e0c27f899692132694484823f139b400c7f349a583f248e404e8c2284eb00741cc85b9052e00444cd896f04ea0b2448b80ad23e647c4882809d1e3a0974797494b8a6e072c491d1ed123322ac4258fba9163144c45885bd0b5616e42d983b512f122c6520844d134214f491a8a37091e224e2028a288ee312bc77545138a260ace0e582b3148a297452b88f3149e13fc25542b39296248ca898a1b07ca072c4d285750e5e273448c8a411dda1dc4458853d1182)) (q (ReplayFast.packedGroup 6 0x4fda2c4c6df0bf515e601b810b1b4e102a2a0c1d9284514ae61d8d93184d13f61328f9a89bb004439d873f28c911362a085590a9a348a204c1f503e607c455d44078192034c1ca82ca880714c429587350add100620083cb07922d02200cc5307a22be214bc7a31b3109d62e9840a803b0e543b44011803a14140088a41052e224a008c01104e90ffe9bd8d3c8023004491943e38a92364a0c3ced9085a3b82060c42f0866426a027c6db0ee1005e1d782fa8023013c1f183ff04ea0304215836d003a005c008818706f60dd44df89db289e054c8f882c700ee4e1c50943e3803a16f42d585b90b6614144bc404fa3e609d41b6801d07c6013c1bd837512ae256c35f86e306824d6409f895f076e249a027c275079a0f1c1da837507c647cc20383e30e6e100c200924f0b060ffc8f9836d003a10244d6892f289e013c94544098f5e1afc3ae93170681101e00e89b1139624dc35f944f027e3fc21f1c27506da007420383e306f60dd44e389e5076a054ca528a00880f09d41b6801d130e0dec1ba895712b6054ca5283b912bd0ffe13a80c108560db400e85ab0b66186c1ff837b06ea255c4ad86e302a65294139895f0772261a1ffc9630b5616cc060842b0c3647cc07f80c107fe1c0c15282a701fa44ba1f1c3cf04eb265400e40c18182007400b8011052e01dc4ca801d06da0dec1ba89b7139e47bc0a982e5270e27ac1db893c81830a5c13a836d003a273c102837501821ec48ac427584ea0074371836d0b5616cc14b91ef289e0dec8f889b705ca27ac163861b04e60ee451742978a0e007213ac36d003a082c06042738f4e4e9212cc1d722b1091605e8e1c83974f0c69841858efe1d7206fc43320d1013e15a91f08043152c6c9401d84b2061406f8259004216ac2de801d0d96013a00ec02104b20074027c04f0802100c0e590cb09b63f243938dda8397100426884d31fa21c9c289404f8802100c86284d121a100760108259009e16ac00e80110802100c0e590c51162101c20483e1066a420c8108245054a44cc7b541cb8042100420181cb219211cc92c8f6883970964010840109a6072c7e7847324b23c3a0e5c2590812101c010804f0b5610041f083350396421c8128245054a1c9c7b741cb8042100423981cb0e4e0a9c79141cb88e600840e584010e4e3d220e5c47304b21024202840705fa008402783ff08020444345824505c638f47918829140603dc3e880d71d5601340354185aa020612010c18704b2008406fc5332a2215e42c84021830a096402781cb0802100c010850b249e27d43ce8585114a1f7c13989ed080a11ac9ee849d25822432010c18501be123c12c8893030a037ca2d81e1016a123c1ff8497009e072c00e801108061e742c288a50fbe09d42b282b10a121df43588297012a02ac0108a17121900862de80210c5a0eb214bc401255509d60c2945b03c2544c00e85b904e60a4c8cd4273830a125ca89804f039624344c889a512bd037e0c2804f039616f42d582730f3a161445188e1052e27b451a80df0ace159413a873705661a84365933d13a20d3e36a83770df90ace3d4885681bf072c3ce8259056628f4351872901bd0ace02789ed030a16f42d587370f520acc365875c856736d4060896b079a24fc0c694fe852f072c3ce8585114623840c2804f0b7a16ac225898313e20d3c4eb83e30566251414b87370f521d7435086cb0dfa36d41bb80c0852f061452d83d101820b2414b42b3809e27c412c85bd0b5625d422686c514b61924159444d831a16f4010862d25290f8e4eb804f13e2072c2b38565277a09d21a7c44b069e0a5e0e5879d0b0a22943ef891b052e25d21a7c3ff08061ac40c2849d0a110a5e04e92c084e729542258a36830b096413984030802013c4fc924f030a0a5ca03418584e606145278259052f101427f8a2a830b09cc14b8a5d1436061412c84030802013c4fc924f14ae14f40e586d3069e161495a88a306da222c44284e709ba051c20281272356110c515434f8da6100c200924f14ae1a8c3538a6513861cdc94a933d05aa277c0a68771111e221c41a889f069e47b42c4836d018207bc1fe429784e60a5c1f18a38852f09cc2018401009e27e49278a5704b2112c226940709ee0a5a226c25904e6100c200804f13f2493c52b853d0b1e43120c2c2730806100402789f9249e295c1ff818514ba113451c844b09f6501c52790b5081e140c515444d84e6061452e83e384b2123414bc4051455061613984030802013c4fc924f14ae25240c282590a7a072c00e80110b061e748e98567113e21d414b89a31bc628e41f180ab123e13f404d84d311d50a5e22683cd12f909ce02784010806541c299865724b2527c1398567249e1934323895e84e7100492c949f2a0e14cc02782730ce2544c14b89f507c6264448684730b450a5e32b86712a2616ac3b282d1252a1cdc3d682970ed119c6139864708024964a4f86572a0e14cc0e5879b009e16f42d5801d0b7216cc253897912be161494588ab0526212c22682c3228603041c081ca84e7100432b923d24b2527ca838533039609cc5fa84410e56100451b8a550896182486942738802527c0e5879b009e544c3b392230ce227d44d088c325161d948b0827322f624723b3c401293e072c776872b8c124ea2326c3ff0802100c927891113ea) (ReplayFast.packedGroup 6 0x1b549c142d78f364de213ec1fb229509ee3d2938c845b0e24a6d415782ae528a0c9c193098108ae08c832684230044157824523e9074e3498d5082e7155c97d414b83124df200fc0d10835006e3cf92dc801f007c2dd85ad0442087c00791e112ba0f9400d81ff048a16fc2da8173029614cc2b0896d12e648d44b48491080a4d320b9c0fd0035007e00f801b0436191c07e857305320a7c795401f803603f41f2801b03fe003c2df801f0b7603fc0a585610992074c2b1817283a70f94110821f001e478410d85b5112625ec5218769110e455c79241738022086c2df85b50b5a16ec00783e5003607fc0a58561287e384407f821d043e0b2433e93f31d7625844bb896d06da0f8a0a5c1c121ee463a00dc01b07ca003c0a587a903a6091410d821d043e4d9c108823f02e6091411f85bf0442086c2d6821d283a255416b8fe9063e1b2c82442118d120eeca0e86871355074e0e9801b803609120e9c00f0442087c8f0824504360874343895d139208fc0b9d2311399052e3b3814b048a088410f800f23c2242c4fb8687139220649b389fa8297003c1f287670f5a507400783e50ece1da4447814b02e61a1c4ee4173848a088410d821d0b6a0b5c11f8fe9063e0c748248f9922ae411413581731d71052e3b3800f07ca1da444782450442086c10e85b502961a1c48382d7047e3fa418f904922ae1b1c822414b848a19541f2800f0ece0804a3a888f07d2052c0e9879b0d0e275430485750e5e11b488889d90da613ec4e941d382964d9c34389e08297091405d800f07ca1da41b682d706960b5c12283e90442086c108821d043e08fc6ea8ddd20723fa440d881f04fa09ec1ce822d045620bc0e9834d0296052436c86d70f890d2e12280bb001e0f943b4836d039208fc6ea881d0695223e122890313821d9c34389ab10321fee9b3820c8fa31eac9364767848a0abc16846c78c124d9c49046898d0e256233ac73522f90f9633a83e50442087c00791e1115e25821f2c221043e003c8f083e50cea22bc4f346758442087c00791e10ce90f96110821f001e47841f283c1127219d66da88b08ae7086c10f939f20010f96110821f001e4784457401b855e0b2a007c3e50036003c110821f079e0f6444a8a0912710f9600d800f0442087c50e83b5079a15cc4ff401b8036003c4b0898507722572123c15306d5006e4c28221043e0ea40c68925001e0f444b0400f8442087c007824707561dcc1f2400f848a19d400782c9047e087c10d821d139a03d49b3801b294e4f5c15093c48ceb088410f867514121a2449889e307b2256233ac6870cea2562344c221043a087c1d583a90efa4812007c245055e0b3c3da800f07c91a1e110821d29dd003e0078247848e22b233ac9e30786272200dc21b043a087c75082991d6d003e12282210436006c10e821f001e28241d583a901521df40ef89cd06d619d411f89e28ceb09141ec823f126115ce504894c87cb09142df8221043616b410e8985040e4d9c480915913021b1c4aa83890d4a256411f9049060a3fd2123d3671201091612287fb0ece223c4f9824714220ed44bb42478ece0b0c34342458ece091406394350586223c123896113ce22541dd8f3f1365091e12383b5079e0f1c4ff8f3f135d091e4ae83b90766261479f8954848b09149b38767048a088410e82470f4a4e34455884b22860db41bd889d06ca1a22123c767111e09142b987d1121e28144f381f9017a0f941238a150f425124329889f114a488443a87df1182546c33a42478ece223c4f382210436006c33e8961112a0eec4d986bf06720cfc3b0817328de221a122c7670fa2086c10e821f0d0e091c482890f140a28640fc879d247222943ef8961048a23fc96049058d0e1d9c0fd87a50b1a22ac425914307020dec44e820c848f16b42da8246910f086c10e821f110d2406110821b071e36d4a584887910e4f8447fc29f278922c645888ff12ba0f4c49a48ff87760ef449248b192aa26bc1e0892c915b22b44aa89af07862712456c8ad077e0f544ae48ad930a0eec4ff489d8442086c1b68337027e22c2344c37513551a1e3b387d10ff64f9233ac0e50442086c10e821f0ca64adc91d86750ce617f42e285ff04ca4f147f4889d0d0e1a2445648fd817a5132476d04f215e097c80a48eb9e860a7479448b1911e22bc4b089390782279a457c8af124a0edc4ae48af876a0f3449a4729817a1ca244dc1f7275922564b08a1d0786279a449c97b142a0ed44fb42978702182414b488f8442087c1d483ab03c21dfca1a47fb8ece1f443fd92310b76006c444c461293d221e10d821d110b492c9ef8e70906b3c7c12e8e788ff716ec3e8801b08c203f4a4f47d181a6199ca1a4771911223423b3c9510ee2264c1da83cf131e1d9c4d347c98e6a1d723d1c7b522b11dc63b8898f0f4626241dd89508f470e3c3b8898f0442086c3d18989067236d44d383c51252514ca4247a38ee2263c1de83bf12521da44d347718442087c3b883a903aa0eac3b9838f22b11dc6110821f141224a44c491e107ae269a3b3c221043e47823b2c66305811cfe1ca838f0d911ca63cf944c8e4f1df43ba8d79075919c63ce8e2a8caf004407a94108c9b13ac6b2462d806e174c6f345bd875a0ea42dcc635188916ce15a82cc8b571c1c389878e8b474c4447845918cbe))) (q (q (ReplayFast.packedGroup 6 0x340a02fc46108be18cc296402b8056017a443c02b110d247e015891e8b5700ac2d5493f8056517249cc02b29cd24d60158cb48a4300ac29049318056533a497c02b20a1249e015911891df00ac5f848d580564d6a44bc02b112d232601594d28ccb00ac3324861805639823c7c02b27651b9601586e48f0f00ac685472f80561cba3c0c02b26c11a5e01586968d1f00ac3474779805650ea386c02b24391c1601594668d3300ac6d2468b8056368230cc02b1ab1160601586988afb00ac94d411f8056047a2bdc02b251d15e6015919c857f00ac15f457580562322227c02b235910f601588ee868b00ac3864317805615d20f6c02b0e0907ae0159140822b00ac08a41dd80561e3a098c02b03d904be0c78561182d04b6015805f0849046e33e9450817f08fc097402b8056110c096802a806716c42d4861a805700ac019802b08e6356a019c44f1a6500ae015826700560db40f581dd2322046c37880bf1a760d146c885790066361421e87171b8e376449f84d1085e429a08dc0bf0af61e1c18b8d85087a04c46c8811b12a104c6015836d02610c5e015836d03d607740c08033817e17f409380330d16359a015c317017e15f46b38d3b00560d142c086f10e461c6c6c280331bb210cc49f84db214d160605f857d1a7600ac2c089311b0916060bb86191b2115f6015857d0b0224c439185808afb0c5c2be8127129515f601581771a6d0c5e18b844f924e36043458d37089e02fc69d83450af615f42b3819d0ef21ffc70282a71ab51de61a287ed0001113e26d84d31abe361c6a94317862e113a345c92719b23602227cd85005602fc0bb844f04d618661a285c9086641346e68d871b96376420b8dbe862f110418b42e38d160b8a2bfc5a90c3115e66e6811b1b210c5e33e8316805707ac0ee9191017e370c6a3857b0afe00ac284826b0af100ae6cf811b1c5e00ac1a286f10b021c5c21e8e391c4e1a0c2178fea8b0309ac6c244178ba621820f2c5d3239102fe05f81e52366347a05fc0bf03d607740c089271b0215ec2be931683cb46f405fc7810ef202fc0218417127102fe4a280bf1a6611ac6a781e50afa160420b88d5001616dc23240bf926a361405f892e9297249c6be8d8092731d6c4938dd31b0124d68a4911d066624be4a281e4921f110430f41e583ba07940dd89271b021e043bc857b0afa180238cc5b10d9515e62208d84868b24d40bf8579068a24d449c82fd124e360438c8d3b1a860c7434a8d37023243b4699890f00651c6638c8d85017e15e238cc579068a24d449c87190bb224bc6c78dbe925f15e42ec89350e3224e46c7831d02ee366a2bcc3450af2376418e8db702ee24d22bcc345063e0c8449743459272253c1a28d871b96388a1a2c94f05fa252c6c2834518be253417e8d8d0af244e46af4579834624d44a28e5f238617242198578817f099405f494f92960c841a2494d85fa08ca4a5c2fd223924d64a582fd126a38e418f83211b86367c8d983449293006414a4935929624e470481eb0f0e24d405f823d06d243ec4a4894b1272382434a82fd0f0e07ac49a80bf047a0da417b800d25b124d649a85d9129624e44a68e089273252c1848307060a253c4a989391b3d253e6db8dd9129e347a4a9c9530e3224c24a9c9271b0215ec2be8345089e00cc6eb8d6692a31104158494f9c7245bc6ec492f925e252e17e894b223a252c1898344929b1c5c1f0494b929a253c1b681eb0f0e02fc2ec8717126a4d1c4a5494f86da25241b6878703d608f41b4894b129b0c4418a8dd8828b00f40a2494b86da43ec5ea82ff1b7d218618788608a8f151c2a9853915f525264a4831d0622367a4a4cdc3062636424a3c5ef0c3525168b78d1e928300dc8e3443d8afe160421e9494927f1a0c3428dcd1b9636fa49ec30f1b7924864908b38927345b46e149378702321249ac1eb03ba1c5c8ef8447030124c622091de925f38d46c8492d81ea24ae01d8d4500ed249e233892708de3942494c0091a89249e2be858122d211bc2388d88924b1324349875d8e621d721f2cd2507c924869b98b1e8e4f1b6c775425987061c9c9ab83670ee6096248fc08d02f24fe235cc6c10d7211b248ec6850b9a1d3431386b311a620344118004923735b417d491783321d046b683ad1212245689d924e9227153c2a18c588a8f2bf42a38c5892230c8c7d6490f8e3230d202fc05f1ad524360cc8741258a131c1d6490b903206f2484c0910c6e0a4a483c4630c661d7a482c1fd037d240e0fe91c103752406249849505a523fe068802291eb063c2b094fe916307f40ef81bb115f029405384c0882b4cc420a48ad83ca44a244ec7350eb5225641088e891271e143bb8724911f153ca7c48878be250e23b8c771009d004600894e890fb0044a3c481f8022520240ec0112941206600891e88fab004443e476780225152397c011286d1b6600894648daf00449ec46c780221f52049c01101251a26008934a8d0f004496140c38022030a2e0c011257116fe00892608b7700448c945b58022476a2d6c01111e915d600891748ae700448b241c580220712059c0110165056e008815a89830044880415980220562011c011004511b600885c086cb088410e838706c9106e304884687d34f149e58ea287cb01246e882631b810e76799825f1eb90d2e0f18a0c864f) (ReplayFast.packedGroup 6 0x44341cb832506660bf48c78513282e1d143ad87350ace067463c89fd139a0a7c4eb49cd939a3b3263cc2ab054231cc2198e7498e70aac1508f429847108421185a52659298e07f80fd184608d441285a50b4e0024005842508c2305c5314c23820203fc07e8c23276245b409f8bf10ec231644df817898b30aac14f9066984731fc60b8c2323c605546b94c23808a2fc411b8621231d305e51080df0546272a5f8d16d027e2f562b3889d0add2c9611a88250b4e2c76005846095f711746f5845e8a4b04b4080867f01e203fc16380fd093e127424b911725ee0fb462d852506660cc490388ef074e06643ad94f08dcb288415589ca8a4b4bdc1f693b1008a270411b808d18ad04b6080867f0cf203c424e8497025a0fbc4b6852528c222b457d88608a4b127424f80f10cf219fc080812d12da14240a983ef0dda1ac437281dd0246149257dc77d0ef12a8e1f7901b0a121bb48a781dd28c21492096c1010cfe19f407f82c701fa127c24e8497025a4e9c11e946104a609442fb80490b62113c00a805d0a1214960ef84f50a4a132253ec20d0702537a475ca7d278611cc21988ea94fb34c421993be85534fec15482a328150aa678f829d1e7504b6080867f0cf219f407880ff058e03f409682a914cf4cac53242a98552299c2d78293032a23ba533c25314cb4f5c15382ab249639c2154c2910b5e18d453281dc825b125c24e80fd058e03fc078867d059219e433f8101222e0aa452b83ed025a16bc4438293074e004c530d10f084504b61f68421025a0e9c278834a87cb3aec1f28a6126360e9c5184a65852223542db81550ddd0aa61548a6294c33aec1f28a6094c731fc8b942a98e06272c1548a2094c3113c1294a5f840a1a248f14a5d876a0f3c58e4a5b879a0f641e08c9c94b3018c40c4a5785220a3c2d7935494a7294c66283c3192129563d4875a94a70f3c1da8ca894a3030c2be4a4f8d1e160419f4a4d878e0f4c1ea8b2894971a7419c4a4993d649220edc1db03d20602523c08d0529291649884f494871a2c8ab4a418f361c02506c0870915279e6a5842f18f11a260a086888d0f0fb40ee81eb141903ce3be8a4081d303a4079803b0d0e02944f34a418c7227aa51fc11d13150ec63a083b0947b50647894a3b8d2e468a51cc17d02ee06f251bcd65254928d6015842694671a3c36585a50ddd28c602e825083ff07fc0de4a2f80be463a516c4ff0ddd28ae0ec8965222528a64f581dc944f0e1c35c8724944b016412b4a23a02e40141878f8a944339ec2198f62943f1e9c38249b9904a08d400489b8943b05440314a1b870a492250cc44f04ad28561ad81dc9427332429b8cca929b13644a64a11929a136c8e54a0d8e7611b2374d27b0dd211b24c9c99319b9281636a83731cd1280e2db82949403010c3eb49ff8022224a4f0c5af13c127f67f084331d3927ee605918e93f3134c26d8f7693ef1a5c4fac11f234527ce78c84d11e2127c62358fce93df3c5c2348f0e93db27b474d842f1f8927b6219842d1d2527ae37586e708d9279e260813093cb0a542db82fa93c718cc0ee49e18b6e1bba4efc5a709791c56384871503b9277637781dc8d9f160436749db8e1e1c840ee49d9988a169c8a349d79d0a10cc7bf49d598e60dcc66149d383b2079c4b2818085db198c2dd82ed0529274659283c11931273e23f9166939b10142198dbd20c5272e8608433085a3ba206fc9cb01be3b224e5c42d085e3b2a4e4c42d2139271e3d786b9138b1d9c39249c38142027453949c182ca05c409849bfa7ea3d724decaad07862afa4ddd0df09a243aa4d8c9b10efa09ca2dec0850b7a0a3a054c083015126e62d28256934317dca90499d934226724dbc08325c926ce201856693631afc4d7c7a70eb526b612b881902b604c24d5c77d0ee61c920bcc9a902f22c7a4d4c3cf079a2ce24d3c1b7036204c24d1c619227a15924cfc99f079e0f345a049a1879e29f24cfccd107b22c824ceca7107b22afa4cdc1fd221d2666347846c82f30f64662416782f2059c3c0499782f2059c098499582d205ec098476b8f0202b2272c087015903e640c813081d703e4075813089c7228c44f888b1122138c272876b039a1442232c87d08c9264e1b98c76932338dc5af8b6306ee08324c7ca8515020ddc547498d811e04c24c5c58105ed2626478944f0bd618724bdc52708c90a6e4bd89891eca0a6c8354989853a0aa479e44658c6611924c3c525069525c64b88a7e930b0e9c14a42e183520b824c1c735033513761f684dd03b926065ba8ad507a22d8a4bec195004525ee790901d05463fe24bccffd1e4e0a8c8174977832a25d60c8802292bf2d9461383b5183505b6020816102da1e044af80ab035a15e24b9c08f08c525c65b78b5f064e2d924b7c1d924ad25b61f78153026125ae6b690d692d31e740fc806924f1259609c81410421031e10280c70261258e22b873d28fa122a4b0c385270d0966172825892bf003c3c080410b7e02aa3a3c7930ed61d1c37d495d84220b024adc2b51211193621b864c80bb017402c813092b3111433e80ff200d255e38d85a50d9525562e9920c92a70c3c6f7495189b60fd48c48274929f1a640d68130929b253426684d71fb125367e98fde9297023409849458402481a296c52d1766190c5db43238646504a296c6470c92)) (q (ReplayFast.packedGroup 6 0x3c077806d00e2195c4bb930715b501d65d2879d040a01d427f8b9d17361a8c41083ef02a60e14a168961028204e456d80c3078a19b40988b8703322e7a410cba50da634fc5bc86fd047e41fa2bec02b00420b2424e8b97058e2d5c2808b9d1ab611f42078b7924a6513c43f823d1042484a177c68f18690086177802b004235146a582ef00423514102802b172a48cc0a98b6f076615f45c74021893a008417782c900563cfc421889517624e845738bd90c3207cc1c0879f0c1a1b4473648959086127417782c900561424919836d1a7e0e0490d91c49087127417782050056003c16482c7092e04fc32b91131a7e29449198b5d17b22dfc5dd860d047e006c44a921280430bbc164802b0042050c6a889810056356465a838103f60f9c42191611092229c6c982c71a8e125c1c28bb880430bbc0158d43004235161bd83810419350e17782050056003c16482c70cae04fc45891131a7e48cc5ae8bdb1a8a0ee45c7818d01d6481a65acaeb07a22f82297c3b70a5d0bbe33e802b058e0bbc65a849d1a86359c3d281fb0a02357c1bd8b6516aa2dac24b926b16cd357e0158cb505de350c6a5d2331acd350e1c989b0996b1ebc102800f196a35e45ca838d23de1b8ca168725026e03f433c8d4b1be12e5624b82c700562e54919837b06ea2d7a5cacb6f07662e3c48b868894a32ec45ac8b7b1752450c11f8d4285df00ac00782c905de050c6a8850114a20dd45ca8b7507a22b525cacd5f15da2e141db91ef05ca2e526afc3d107722b649c98ad694a307ec6af42ef840a32d46bc802106da0dec1ba8b7516be0ee48f7942d02a62d84177813d14a135e61c9813f11624e1a010c0211aef2f6c1f18bc680430f2c5b7802116d132d610280f519691e363af87610e6e1a843c691c49ad71cd40ee4d4fa4662f626a5c9a32331351e16482c70056353c24b8bb92436352a5dccd471771359e5b783c915cd357e3d291431b2621244538d4e9ab7125c5cc4143a48e2f6a09dc13b0286008a6acc79f0f322f826a9cbb707a22b726a8c3cb07922bb26a7c533256624346a5d3e91a8f474c43c8aec9a8b0fbc024823f16fd2ee65ad8bb92812484a6a1d163242534fe8a98ba506ea2e0a4bbc3ed12ed34f632c865b0d72224a69dd2c5098e0ec2227c049089d34de5b7923316c507ae2d785b70dde07aa5e8d23316f22e5c5d28dfb16ad15f6078857c8d132d745bf8bbb0d122f42699c54922ed324e64983c1164125de4bb89949a630a9414c8f409a4b293457a83cf1605347e1e08af49a230e9409082fa9a170ed41e68af299b30ebc0c8898b07551d0e3a0925a832f065c0ca874282b70fbc0ad8023026204841b54973903e25ca664c4c90d6132d6007806d00e205d440e493392660cfa64cc5531659325676f90a904d64042647c2e51435321634786c4873b0e7478f4c5787da04c253ecc9514f9004600780110eb52fc62028000968f0a9ca124aa395463aca594c535168d2a8e14c8ecc94cf086c8f18a5f2895298e004801318ae08da530c2a705423a8a52ec179031a294a52dcfed1d5527367a2829f054a40024ddc2a11e75257e2d285b10d8924ee14c906690c318d414843e594b6297458883c316510e1e7d59065082e41e21a4c63503b904b68a183490ce1027e1528f5e805703f41f2867d013e04b437187af093a125c07f80f1059219e4080870500560e1c11a85dd071a1c921c3c38713560cb48f7402b8f5e1c14430802b28521cdc4af83bb078e3242015c7af0e0a21840e586e307de50049df84310536518401581df1a220daa430c1cb070e149415443e5813e04b43d782c70cf21c1431a8291074647ba096c0fd059204b41f282350b4a20940048257058e316c2d4800d05ee125c00585a708c201142ee867d01fe027c24f85012346463ca0b91e121fa4f3c7cd89d704ca26ea344c44b017d04b604f8393025a0f9433e80ff013e1ebc24f849d092e0b2416380f102022734344916d0d7e505c49d81788d1326aca31872518461e2436e86df04a61a240c091c10676047400b4689843605944e0886100c6023c3444a5799420ed465d49cda22e26c44309417231d21865f8918e825b0f9433e80ff013e1ebc24e8497058e03c433c8101025a305c2808c22825b04b43724779811a008a1f2c49707ca0b1c07f867d03964e9c12982510b5e004c2308e1104d61886a0093be8a4b09b413393bf1e520a8c7ff43e5813e1ebc16380ff0cfa19e408083e50e1e149453381dc8a4b18d4532829300260942096ca5707da00ac1d387790b56276ca31402b8056298204fc49f093a125c07e82c701fe03c433e82c90cf219fc080812d0a4a188411a882518b616942d385dd0012002c022842522ba118460b896d285a21843be83570756027a310c10101e203fc889910d07de0454551896c8a4b04b433f82c90cfa03fc07e849f093a125c2928a63072e0c9419989cd15f60ec43108c17113a294a310c621298a08da4e6c497093a127c07e80ff0cfa0b2433c867f020204b42928a63221a0e5c1928333139a463c04f8d6d23c2481c2b5409f8a264ed4529819d1bfa063c956875b03c624c43be82b128c2275c04f8c799efe3a141328f36813f027c14f89f112a241924ebc2ab054231cc73a82651e5d273624b849d093e03f407f867d059219fc096852514c6) (q (ReplayFast.packedGroup 6 0x4dfa4bbd381272a29c2166c2cd12ed0d2697c834909792f465e88e789e4f2a149198a8a9e4b500c136826120753c8e791847108e642aa791cf5f08de3d6a790c4731f813c7656d809b15093c3e03e93ec95634a646b6941e937b26f41e78ab0957f0c241908fac95632afc1da8ab09a873c3c2378d429e231df42fd4f0fa156119c8504e2f9402010c4ae4cb7878232da58dc3d907862c6a357ce2f0d5d3bb60f080629dd73b8c8278265215d3ba63c080aa9dc31a5c2614e41867239041a04ed9833a250271ac0151c693b2e3058bdc9d930be4a7a4a758142027453a42c7889e0b1a75cc11d05ed3ade1e68c929d5727ac12688f09d4728cc0ee47a3840e1e8a457c00f115d3a8663f82a8946b17b451a4e939a8a330c1bf8c269ce739cc73c43ff9a8a0ffc5b14b7d96fa0dd45cd4e7b851a0b02739cf5d04d63c7a734c37f06e22e0a730c667222a034ca194e5f817647aa72dd37513762f442398265209d394644a81309c73199c71c4e3d804202ba71cc0d3058138de04e89bb9376356e739826d04c23cd2148c2b51bda0b2c12c82911ab60a3a292c5250551246e48d83369bdb0ad46f64e358026066c02e4e33805a01aa717c2a1054e3fda62cc5c90b9e42ba4ddcf5d1cf20994799493b98b226ec7af46af9276405204fc6af013e4052713c11d05f5388e1d0819a9a8f0b4c6a382ca9c0735b494c85669a8f03c416046b5a24e1f2a357c2a7295d166e35a859b0d5d33963b482d29937485ca2445258a4a072a5cec3eb07e20b2a3d8c7b10f5e0b4a594c11d05f1082e10594b7015d2c9e33e82d296333c6c0d18f8492eb0eac1d6828912e90dae58c836b0c122c9a226c44d0a962ca2593cb2719360f1467244018802351c61542cd9c4633141eb8b1e85970b2c01082cc887310e45ce4dd78dc616ec6eb4b159986182466048d99c062c5446c8cd09c470f2c1e48b389bbf377c2134e0b99de364c65d4e09992e0efc66f4e05a59e49dc6204cf98a6a152c67c436b963218249ce415b86d6056a701d30f162905ce0b98b3c9bef207c1644cd398ee33546698771192d2736a0089cc9bdf131c4a64dd79bae0c5a1b5c01906d604c22d6c11d0b5937ae4cf8de3978e2e6c1e88ae0964f4e745934ddfa30a221a3bcc7790261342e0ef8d0a9bbb207c2984ddb863a3812079c78501e532a62d29208942300dc905411d823a32a24e8d3a313a24faa4a6c94d142115de87c857708ce3d5a6eccbb50c122eca4f7c9ef13e311cc4f84dd7849a16221b5c36b032a37c26eac62f08b9374e61d9233184d261e47c86b0912b261c44a4dd1a6da1a5462bc121023a315c17a4dcd841a18343048c3c9b9718bc2314dc78f4e1c926b5c7ad1ad5278e9a4868e8c5f18bc4f14dc3989a364c61546658c5e18cc4ed42bf8cca395415f4dc18e0a28626dfc3d9079a30da6decf3108e6411a6ddc635130936de306860b19c1358e72d8d6309b2439a6d3c47108de44da6d2cd53172d368623f93211bed28a61f78a289b3f207c2b34d9b87424cd417d46eb8dd6490230dc5af0b4e186a6ccc54d0a962ce25a0c609178915fe2d8857e96430f446484b15962a2d041dc8b209b2f0c741828fb29a17075c0dd44dd8f5e137248ec30912392076007881c8e5f07f43974bb98c8e38ca526c551177128fe51f93448caf293432b4a3f878e342a0f4c1e9147d254601b8950869f1e7c1a7491b8d2a246a458c00f116118b626d862c927b136c49e4963808a365a330c66112c5031e1f880c692c3054c4b04d918f5a42f2688c79d23a51ce634e8d1083271ce40c9444f847a113a6c6c79b2575362626a92f48b834ce42e046c7801e1b1a6c3c5551699361694f8bb916793606893824d25d135f618e831f1f85354606a813098eb1f844044937926e31d41bc8cce923f022448f4d4b9a9635441e583d115f935e6418879719c9359e00785bf1609357e3dd884f0815356e2d78d59802645726a8cc3107ae2c8a6a5cb4d19be0f246304d4799a20f5c59048f98d3e45ac47c49d593aa0dbc9b24d4388d2427a654c1210261030e00780c2960f2c9c1bc8b0697a311cc7714bb98aae156c68c4b9f8ec222742b34b95876e32a2577c89d033529463ea8a54948b291473e84691d092916239846b1ddd25de57b8c2707a2310244ac11f1261210e5da8b9706ee2dea015c02b172d1ba637481dc90433854577481b8f521cdc52a875f06524edc8d246579aa24c145d3457d8f521d7a0a1c1431741127e020813f01611276022832b1049125e381831d13d911ee5d89233172d0ffe1bf8d4517490b26047845e858f01748ae40759a662f02038cb6907fe2eaa036c23f16bd008624f802080572b741e48b64804301c401582c9004215f45d08ba500da2d8c1bf807515b612745cb860d01de2e6a03ac2c700560b245ab849700ea2e640c7818d173e11ec5c3407180560b1c16480210afa2e845d2879d00da2d8c1bf8b5716f208fc32b881b00e1195e36a882f11c20d3418486fc81df1e74353932f23a501d610280f112d901c69098d5a80db00ac01082c900da2e9c79f87a90afa2e945d082c716ae12745cb8dfb16f20fbc0a983850a121bb4893914f03ba0b9c7d78735148901b6164802b004215f41638ba116ae003c03a806d00e2054c1c2896115b614241e2921b170d01c669f8bd080db) (ReplayFast.packedGroup 6 0x1fac1ef4f4584ba3e6a34ec69d25313d062a491ae874b04c41d28b289d333a642198fdb03463de2668c53d0ee113362668cd09de70c1418f8ed704d6425a704cef319a209ac6254cc5a78e46d234bc697234d2e565ca8cc499a3409c8184c4ba1ce134486c453998a614e46254cada86233441d98cac996738241e583b31965233e46793ac82e72cec0b94f3d8a7233b234dcd6d21ae0eac1d4869b22d53cee304866e88d73de423590cc9e5f14f42ab8b448a7f2d3429f8b449c5f18249464d839b0638ba760cfaf04a628c42f985f703be078444a84f49227244c2a48c609ccb4a7c5268afc9cb7110487f4e2f84a628c439c844e9bdf048c7fd44d79d6a40d41328ff4899b135c266902a9bcf3ad41848ea49b13026c070487b8ca621ea467c8cf0cdd34be7c98321206932d665a82f5269224fa65ac3af19b207849a48eb88dd31df43c287890dd1315e62b82f6981f38e43e5911492d725ac9804b7d9ce209b47944b0f88d611cc8694a6f8496054c39791aa94db18cc8ad4a578b7e46aa4fdc1b30ed5260e0db81b112690a8e129844f0e6e08f4024825304a228c42278013002a260a145c26704da40b20abc15705160a8c9b3867d1d7608d4412944b0b4e002c4b782951fcd271e9f384db09a23f52151c67d02ae0a2c15193670a02513c75d8ec50466317ca2589bb135629b24a4d0c31cc91de60468984874718d41d18949112d1d9e6f7833a8dbb098c1368ec08517055c33e85070a022e7475d802105fa0a8c3d7944f0de23b142e789c70e4a1b7436f87a305963f6415b8a0113760a2c0fe9387027e481c4fa814f1cc63d0417d8b7d0ef2295a145c67d0f463f6416582b7173a3aec14587671c3e27042d38a468ecf055c33e850100423aec3d18fd90516271c50089bb05461d9c76249b1801a00646fc82368ef327b4697802f1cca36246f38ed08ecf0cec15593e9098e3cf2145c67d00423aec0ab800f1a7a1ebc3d18fd914020b2c4e387250a0a141c2808b9d05120a2c3b38231098229bc0b889b113f61de2537c0210cfa055c3d18fd91d76271c50089bb13560a8c7628501289e29b68e083ad098e0aac7a08b7c938f19f40ab800f1a7a14142838501173a3aec2ee86bf066a390c2d5896f12064d9c7f38635138e16244fdce37184527e643e8530854719f41518e5a936326c462f8f2e85470a8c01087a314023f6411942a38cfa3aea0abc157054604fc33e89f3a8963aea151c2a32376055a4dfca3b12991d0e4fc89f285470a8c3d1815705962e744818137027a06bc10889c08547055c0dc91ab029e1e8c33e8021059619e47178eba82af26fc3d182a30f5238f40ab92870ebe23c439a8a7d13f63f620abc67d05461e8c4df8157085638f42c78743139628841558fac8e8710ac01092c90cba2e742c7840d1fa61df439b88f114da1d0a4dfc67d02ae030471e89bf004210ac79192c908fe43d2536d3a112d247120abce3d14de1e8c0ab82a314da453c478877d14aa303ca6a4a6d82ae1e8c63f8a6e8e8747144c78feb06ee0f3453641578cfa0a8c3d4848f0f4629bc71e81570ebe1cd43998f3a82af1ea424c8567113a055c62f8eba82af1ea424c8567113a123c7ec911702ae34fc4ce80a11375055e8ec8157065e47047e442eb833252341758742960f45b48e0949094df19f471e8e5a933b2c1c1c08375161d050e7ff8142854738f4151899d0cfa13ec249842b1e8926761518ff91c7a19f4010899d0f463dbc78e865714de32d404d91d915da2b541dc82e515b13ff6545809b15cd3dbe2158a21094638de23f89b49c2711a47b6499d8f4638f433e80211c6e2672151ce3d1ff20a8c3d18c0f89320b2c749949f0cbe303c480911685470a8c3d18ff91c7a19f41658d3f23b223c43738ffd0cbe123c2b7918f222e0b0460788e303c225bc9348e1285473fe471e867d1ffa123c2b78ff91c7a19f48c79117054532d665a837722f129be7b78a85152229bc4f493809fff3ffc66f83d916453ffe1e783cd16993ff676289bb0f460aaca1e4ff99c7a4c247914ff78042128a7f6cb9d13813fae55683c114e13f9e165867905813f661658679181d3f4e3d48a5503ba13c4a6a4fc9893213fc2b785670f52227439a8d690a61017e0988a3b0116017a52cca5903810dbe1b7820d18620ddc6094e258f3a38943ce86f89f5b3d8c69f4f7197422f641bb8b7e88af115c2b34c8b841250b24c9c0b30eb50dbe4c9836f06fa322a7b7c99d131d3dae260806293d727ac4784f69827e240a4eac4c1235525964ea8964929702244a5496592ca0832607c9d3058125966078377184d1de64b281390282018c3bc82c09ecb39a4106837916bd3d8e8a785089eaf05943c092449e8b527c5298ea9939611cc5104a538842108c228c5af08a1061e5298b9717120ee45db417982f23692060c0c1030d270e4e18ea88a4313b42904a59a1e629627a0c07d1e7b4f3c1308f9a9e4b15bc51742a39d8a26ec1518f249e7711748c7429d9396037c14e870293ff27fc30c4f31890604c24ffc00f0cb2196c4ff4f2f935629523e6c7cd08924452697c2611a5d35de6bb8ba69e5742b4859874f215539064cf8ae09547407c15589be94c3298455144dd8f5e003c26e878682bb18bc8a640d182ba0342525ca4b1c8128360408a0c9cf311a476d40d181a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d275cd2870ef61f446ea918e92cb047475c42a980420b2c88a8bf483970aa40e58964a153288438180df0062272a853c31d10e5423e8478b1ea1430e8475f477b8ef646824c0c657130134966928add07922e5a692c3c707a62c7a4c0cd2513013b2e6ec8ecb0a5a40d47bf4ecba06a288275cceb92692262a14dd173162226420e5c1cb085e0a6a6eccdd90c1a3b2a84fc0c108623d9284dc0c10e060c644a444e19b2e1382849cad315ba2b9c5758dfb15ad41fe28e82c88ad7539448b856a970f2e1c1de8adaa0d3092c06250679aca0b0471c936a9e874454250441794423c547c084171e9d1f0e2e987c29aaf355c2398f431f0224747a74d57a0ea3dfc7f090eb212a00bc6ab4f79a06a3dfc2378f78a06b11cc23890e49c273f8419090ea9953441c5878e1296d7094c1518ca896232c4468f447d96ca2d9c5b58b5f08fa2d52816c0f314351cf61f7896d023a1cf27fad069209510c631081cb08620a6a0f1c92f037e078c0c48b29070a0bea5f9cbf3206932d6102802107120b0c1fc8cb49c4730cc6c98c5c9b6f40b418f90e68e7b02347114529a58a465c14a873d0a51366e5aa8b5f16de37ec5b24ce196423fd426b4b1599c248cc58a48478c0e211a65acd9b0e7232d258acdb71629338683f906719c141fe306860919f541ce1558f28a0e327346f68a6497e73e045f990ea9b3704c408e8d9aa0d340b412d9058a0cf182c67e415b87de056a831c6091146229447088c128821bea4f0c18b21ee27846e54eed8a623bb46ee4cb793de0c842894b53a27a0d5ca464b1b963632dc5a94fe98f2e163279ccf39053e0aac4a890649e73254479c82a11ea13c469eb82a107d1264e3ad8f11132531e64eb8fe9053e31e27f4d075207a09947664b1d8b4a16bc58e8236971f2b9c5ed83c5171d3f2ea5691c894b711a452d4fa19f4211cc7834dbf88de11a47e54d33815e06dc3b54d259b7e34924c5cfe91315346618483211f312f8e2b28bed17c613ac92d4d0d9a6615545ed45439a32150c68649fb815e01044fd501d8b6a0b3a7eccb631b262dba5e3ca991b262a7a5c5cbc716d20efc5c54ac78102035255bcab724662b1a7a0c09916a513f69e784fd138d352e09f856e8a8f46d44428d4b0a8e06a45814af3a36a22146a581a915e62b541e18b0287630ec41ab913c9d5f197c9e94e7b8a0e1b223a9c7930ea5151680e8c3081b7151406d4e5b83ee48dc06e45fb83ba17ec43e4e1582ee3f640e14c4ba1c2312a142c285068136861458efb04d23aba691d0f1062a0c4481849139b4234c487783ed0b0114e648985389a2714dc2a78d129427152429e85551a450d961b28a1285db087c1764da1a52e35f22a2c5510a892ac688b8ab09b3702346cd443b8876368248ec2a11239327664e8e149b0319f472d4d6b87d635aa6a9c0cb1cf525ee047897a946714cc8c7478d87e61e324d6c21d135908561878214944f1dd45194a138dc6289a176c2ed26bd253e020894e920f021c48349a99b02453a008c7a7002114fe4d48d52889b3d0450940db81b6113429f505fa9ba0602829caf9079a30aa29cc539189938c605e92829a6335f471890ee80fb01f44e382631f3525e66988978a0a306a40d38f0ca08f20640e04b1187a628fc1dd8b10993b0f1c1dd83d5193940ee6da82d284fb2b6c5738ae904fa29a281ccb7924662dfa817c2df015e4a2c17d43a38746077268bcccf2466345a815c9c7279a09ac9e7502796d22d8c5b7942b15a93d169e68f45279d40965b48f8f16e10bd621b911482430bdc17a81212335347e51f8c191a3e2d8a3e4c7ab0aba1f22668c09d14d52d865b08b6b16d22db46688b5ea04313449e44d2780de2072670cd27246633826becd7d06220c541898f949afb35f480b83211f151ba63ba86e8a03b07e454c4e0982ea23dc8ae8eba899b33b42668d8499db3824676828b1929404664a84711ce540260fc9274a00f39fc2688e86a0070e041bc8aa6a003011434c4ebf823a0bca2adc25f1d7d15162ad854499a707c404d9170916f334c66545f38f9644542f9483b801a20ec2d888b68f7316543dc4e5189de13b47284fff9ada118a7f4c3ed05e53e46678860919e515162a28d22922b245417a4f6b9ed6008a7c7c609138d3e1e100881c9e7b07d42c64ced90e63aba37ec79d0df92cb679e8ced0a8a2cb279ec53d0aae2cc213fc39b04fd282e7c48f911f0e282c7c74f2f8aae15245994ef99e7a33d2702c2fd1c09359e5f68d670add306e60d8c27076e2bda0b9cb3b1e5e05ca763c0c917e9354602e83591aa113368708ef904d613325cac69b12990e96a5e84a683b307840ec81ba86ab0d541ab83a5069604c2590cec71fd124864908b9516420e641e289209ff7330468183d116693fd61908f929fd30c7c779cf0304ba417a763c31f1bcf09ac12f8ec69a973fd477983091bce3fa413290089267097c74545f39f5e09442f9805909150b868da82e11a9635b495342e1a36a0b84442414b829624ca47fc0cd11fd3fe61d98b129a4337bc24541858eee0612646c11d112d11e63ba8478848f091c1cb4c899912323436d8d209feb3bcc26b4f3189963cc27f5c50509553f662b78bed1fa705dc582419383260bca752d0091fd209947524fc9836a06bc0984fad996233741db8b4a9edf1f2c12a8a288fd7) (ReplayFast.packedGroup 6 0x11f20afcb9d018e05dc28184fb0a0a008487f80f10b2a163c1659067055e23bc1b6815f05fa061419989cd215237645cb8add02f207cc3c641858596419c0108761069a0c940c28dd9206a105a1a6c76105fa0b2c83382af0699057e24a89810fa20b24a4f415b904a08d400585a71111031e1028b9d02b60e141c780f102d60b2c063815f0a3a091c6f682af048a36041c9817706da00841f48547066615ac8388dd9161e22122b5c437008e03146cf45478a66151c2b593ec8a8f151c2b5c5670a3213f22a3c567291a4e849198c928a3b023408e83a113c90fa60b5815b071e0b2c063815f231e091e8cb81991815057e0ad8247064a0ccc0af853302d60e3c16580c71b020e4c0bb836d00420fa49f694170ace478428c89c727b64faa1f4c15b048e0c94199815f02d60e3c16580c702ee0fa4215849120fe505c2b391e10a3214743a1829f05560e1a28ec51313de3adc79c43e982b6091c192815f071e36041c283e90ad235b41f243e980423cfc8f08d470f96305c9da424782be14cc0b5815b071e0b2c0638d8101e20e141c982fd173a05dc1b68021139a4fb4123832906d613fca0b8f3f27221d5c3aa8d47089e27721b5c9cd0a664fb415785092646376485487cb09d61d941f4888527ae132c01890291415091e19f896b2055057e0ad838f1b020e4c0bb802102be0ccc3b082471bc625346b1869b06d5091e3b083e5172a267a0c2cc1714b9057e0b5815b071e0b2c0638d8101e20e141c982fd173a05dc1b68021139a057c3508329030a1f2c15e8247092214744af87b9190a095c2d3801308f114764e691e1231e25ec3af879127424fac9f491c50a92418c2c24247939a0b2c15780211bb2091c1a6d0a902f1091e4e6928723c20ac46f7846b27d24e84919854d15b506161608f3f128635da0afc9cd20720b2c15782fd173a0cfc3b082d50e721ee46bb8943047a0af4227858103ba1bbc36884ff069a37644198bf302861d24453874f0b09056e5ce816b040a056c1c482c302be091c62f81850a8e27320c2cb9d02b60fe4010824702be0e54364875514860814161838916d6317c299800f02ee0db4078818511de15ac24885090ace011c06885190a3a37722b5c6c90eaa317c4f186cb0cd2077451384f109fe125c6ec9093176a2eac0778bb0848f057c0ad82c307122e740b58205048e151e46a89170acd091e0af815b07f22e740bb80f111de091c412800b001a505ca728aee848f03c40af815b02ee14cc161839507122e741028021139a0614a7a856b1d7d06161068ad516e22d545b786091b55057e0ad83f905860e540c286c90ebe1cdc430818502b60e5436483f9173a0b0c3af86910efe0bbc1c48177024203c447786c9040a2dac62f80210ebe27340af849112f6463a0afc15f1bb2424c6cb94e3236906160ad83f905860e541c48b9d02ee08140108185233e08e46f6825304a2360c76085b1002a53d48d189cd204a08320c2c15b05860e245ce816b040a061446a89171b22316c0788d8111de42842a3418582b60e541c48177030a209411a911d001600342d385a905ee091c248847988c2463a123c02118f237646b18d56830b2e7407888ef1b02056c00782c3072a0e240b5817700421d840c28491086e011c65a80c5103e151a0c2c9cd212637640af93c71b6d057e6cd820c82b705ac16580c702b6209411a8c5f001216942d381850a02141c213815f09960aa20c2c15b046a169c412800b18be05ac16580c7040a03c45ce8021030a11e42d982e1052a091c0cc83a70eea180223cc15b046a169c0b582cb018e08140c284cb072e16a462f80f1173a05dc1b68479117e505c8f08b11196e409a23cc2c124ca4dc45a88b28830b056c62f815f8ec226020adc16b0596031c6c081770042056c0af838d0a0e4fc438d8b9d06da276c39c94f520e2409a0afc15b05960abc122816b018e08140788b9d02ee0e5c0af86c90eae1d5418581850572023417088ad0d1e142436584370b4e011c062897505290c2e15e8a14830b0814932811d1c0637c20afc39702b614cc0b582cb018e08146c080f1173a05dc1b68021030a16cc17094f502be091c106902720a6388c373860913ea271a170c08d0742280c5944185872e03c4165836d030a22fca7a89cd204d0616157824500421d941608e3924ca132c3bf88f917ea10dc0238eed0acd056e0b582cb018e08140788021030a1c6c364839702b616cc1709287048d056e0c2871b072e0b2c157824502d6031c10280f102ee0c2c2488437008e056c1258df7231d056e1578245058203143c2815a8617061438d83970d920b2c157824502d6031c6c0817706da00840238479117e092c8f0881f139a37648138b8d061511e671c84a0830b05ac16580c7173a061423c82b9011a36ec4ed4479830a0e34390870f02d60b2c063820501e22e740bb836d21560af44ed88950e722534a7a9053204d06160b582cb018e08146c080f100420e5c0c282b90b660b84123877508f2151c5a98af285c3023439e88f90a5106160bb8021040a0db46c0816b0596031c1cb8047055e09140788b9d215a13fc0c288bf049653d440f902720a61e3c81541858582061417050ad85960db485588bf29ea37348138d6320a542ae160818513012eb6a68918e8ee32e245d58b7b175a1dc45d746e98dd2)) (q (ReplayFast.packedGroup 6 0xa5417594f0822b028c06389ab26ce141c28089af0ade05e44c0814306764a7c2638e99129a3902051cb9d002e03c40638205032a04548b680a2822b06545ce801701e2031c0108115056a065c0b289c1011a299c06284370a12034425042619bb234fc85190b109a24fb20e9c2ab1d89065e00b811505720b0c0ca8b9d018e0814010942d030247049d8814f02aa124488b81970f721b9c2b789be832f1d842b387350a62496c26385a9067608d208ac195173a005c07880c7040a0b2c62d8a63052236d40cb80450229065e10281810676055426382610ade2532051c18123824ec40aa849103a6445c0514195802e031c0ca82b51d75065600b8909018e19a44da411582ca087c08a89c112fa2352015c5010a0e224c51b40178042005c28185050c3e005c2c78495018e13ec0788205032a2e740e9802b22da4bf48e0800b145d00ae281858f0a0a125427d80210056065c2928bab15ba155c0c241cb811e11820cac0170b1e14142818495018e13ec010819518461d840cb917f02f1065e5108c1703950656010876105d200ae529918e802f008400b802b0882024e38b861e8057005c5ce80f1018e081401584910a0e13fc0e9809322da317c97e942d0302470400581951e4a08141fe86dd1a7e537458e9172832b45b48e08205030231e4a6e8b1d0147100c7274093973a005c078802b0a0e1244063809313822734051856f030a05cc94f8199171d028e75d800f040a0ff416581971a7e0ffc1258141065e4eec6fb902c81270814a168181008e053c00780931d7653742d7856b12361172015c017173a03c4063802b22da270429280a3032a15bc03ac1851a1a01d20cad16d018e08147548bab1e5e06143ab94c922b20aa2051d16d014638dca308eba814745b405185011aca3aea051d16d0a123aec3e59127032a381a015c017018e081401080d7285a06048e093b100560a6c62f92fd065a4d9c35f802507520b2c15783e51b4a27b44e58a2101be01ec6d481a30146204a14dc0c7040a0604023800f0dae024c39e845902e6159c0c2cda1192900ae0aa87cb1ae612143484017973a03c4063801702ca270401584910882141c0c28bed0536011411b85a707d211e214dcb9d01e2005c4e0802b018e059421584910882141c27f818517da0084102852505360b0c17882fd0672131c26642f193822fb434c8e09001616bc23c429b9d762e7416587b90cae050c15e8697253e33b20c2c1850306049c102829b008a08dc24e944b07fa1d843f494c90ace286c8b9889d2782267469f879126a50a6e10e8b9d040a14941fe8761059653242b3847d11ae45cc52f824b1a7d065e79194c922e5061636e89f280572e7407880171382008414d802b0c3e00cc30d85011aca06149b382cb239a249c0cb873d222a0a2e2938462830b008430f85011aca2e7407889c1040a04540b280c727c60b2c8e689270e6a1cdc0cd89391e8500ae14d8b9d01e2005c4e080c7004200ac5f6828b008a08dc24e85a50b52061428089ab26ce469c1d5817907ca4fac46c860b1895061628486b503090a2e01082f10a0235942928ea90a5a2edc5d590110aaa0a2c77e42f180422eb4174c5251d9506160108509224e094c16181851bb21d241a64185982e31fc49d402b85362e7407880171382031c102873d0056011411b849d28960ff43b087e9059653249248c0e8057087401587a713561a6a015c5df0a1200ac8938185082e1ac479f921b1a41061610e8faf29a239142fc87fd058618e423682e905e20612015c0210f9600ac2f988eb144253240e5cdd9206900ae0158db508620d32015c8f704a20b0c0e5802a886310c4750429b80420a6c30f873d1c721d969b382ca8e7b0084250429b818e0a6c5ce80f1002e270401084a117da3aec10d8045046e512c2d3873d0a1203444b9918e8e9334fc80f90b10e9a35da39ed2b10d211c668a7944f0a110a6e063941b05351a6e44985df0eb2532431c89c48537005c36e944b018e00846a3877f135e0a6a28cc37b06e22de214dc61f1d75005e5ce80c7040a50b40c091c1029e055400b84410a0e1a6ca6e8a310b620b0c8d1829b0ade2534373429b840a16c428c91c1285a0a6a34dc2050302055434d86dd0ade1d9c13046e78ade24dc79146dd804236d479f8d468d3708140c08155173a03c434d856f04c225344fa85a9046a3aea130c56f1b0a0984791469b81e219a499482c08cd3506c16546018cd22eaa130c6dd1df6098482c40178c02031c10293b103020544a168021002e515c34d85e90d211a6e06383410c01005e10293b10302053c8e0942d13561a6ca6e85b1002e0cea34dc021040a4ec44498691a6ce351a334cca1078633d2300c0c7040a4ec4010936703020544a168601135e2602300c77f1356515c6a3456b8b4a1c622a3c5271b9506566b6919b23c206542b383e10b4e118c8c74519840a4794a1691c10676053c8cd82fa85371d848cd85330ace0a6c28a8b1113223c3a23ed4c90ace061428c924e882f261c89343e9840a04c446b808f29e10d36421847a830b45cc70883111a3d057e2b792c482b71b244f186cb0eaa169433489dc818f2e7406380f111de056c123949e82b7031c2c7859501e212545ce82050042057c1c783890586259428284fb02ee140c0ad8eb90d91056e0ad89cd29ea) (ReplayFast.packedGroup 6 0x287c39b873515c22b64572853511a2140457144ef95b62bb44c083b9191e2b62266c7950c864ada260c4c10cf2005c2528667002e19e416744c18982140c57344c18982141c57544c195c2152424d892315b5126e00b820714d207e424d8ae90f6a1304576915906da0e2456b8e6715c1126e00b849b15da13066da8ad506fe506c1c48ad70daa3574570449b94d2153c3cb81f92422229446086431e764d9c575406d80da2d52248c3c318a511f688180e086af07741ab893e88f3087c260846b852a0a4c108892e8853163c7fb8bf4883f03f4255436b8cfa243a187c30f1be50bae15a829118b501de006801500ed0b0e02880d485530d6c12942618f9617cc29084f4835707c404d81aa849f01744d04205948a09ac708419585260a3c31a8e1882b73afc62b818d0e7606541d74143884a13dc21440f19a9e2e92076d31d174503a62c7894c81a328fc5888b871a3d03165b28bb7077e2e22061c4ef13e9029e9838ba6814b39dc2398ed480d74ca44c9402b8b1e2f5200bcb9d002e081406180a7005604fc035402b8056005c06180a5014e003c07486d6805700ac062802121fd030e07f80f1004200ac062861f26ce005c39185010a0a1c2c38e89031382062c0c782cb0286419c06140c9989e190c62940c5888200aa051c57f186900ae07f802a80d704dc062402b81fa005c076813d026e01ac078802b02ee27040c580a322da3aea061cdcb1e8501ae015801701da04dc09e813f00d60814010817702ca030c8b680f1138224bc0c5818f001e2964064800f031e1b243b482cb0b6629bc84f8a7d01a213ec1a68dd3171a25e2068c18f0a1216544f0949e81931c4c3838dcb231d030e0618fc8805703b40b28177002e04fc03582050042093c015850109f612840648801125e062c0c7800f14ae107c06892f10be643dc60585af0b6e1d84a258253236e34c429c852505860982015c01700d603b40b2824f01e2270401589cf231d00ae00b80ed027a081409f80f1001e05944e0806b049e05dc52c802b0a0a12548bf916702b500ae00b806b01da05941278205027a04fc078800f14b2512c4e0892f02ee0084284802b135652dc1238525288e2082127c0211d8e3f22015c02b0a1107fe6208643187903b6076806b002e008448181c3160a4d9c165818d031e062c390870f071a141470a8bf51b96503460789db0e66291a076c06b002e081407691c12762163c0ff40ed802e03b41c782cb00d600840e18bf50b1e14240ec8b0512c20bf41b68205049e0ca4199836b008e0a44068881c849f0084035836d01da0e3c00b81c30b1e2c5429981d9160a08149038961049e0c94980851d138e27349f6424f802e03b41c782cb0386163c70a874500d600845fa836d162a142429981d9160a258417e819d040a093c148824701a20aa440e84eb004a271c88393ed295a0aac28989ef1bd23dd2127cc0f11920baa076c06b002e070c2c78509040a00845fa8e1501da0e2416183f91d82034440e824f002e2c140c5802100d6070c3ad851b195232dc6e640ed802e070c2c7806b00421424582836d072e03b458a8ca8849f317c02340ed831e062487b89cf0b6e3322035c50700d5031645780ec80d7005c102806b027e093c45780c4849f124403580f1002e08140b281311f92459c8c7415b859629bc53e857680d701ac00b820511620602076c0c3129d0316076894e80d705dc07e815b071e126c00b84ff00d60b2c1578245008e03c4248836d040a008421b816b11de063c8b388190f1e03142d982bd049e070c70a8533139a4eec9f680b3205618e435d846c82b701ac02380f1002e13fc2488205004211ac1c4894505860fe475f81c3160a063c0ad94f520e22d82235c0f1002e08141658397055e054c4b6824503160624011843720d101ae00b84ff092210ac0ce820501e201ac1c78389128a0b0c62f8c5b1d7e070c582907f031e32dc28989ef1e722d82035c0f1002e124424d842b033a081401080d708d60ccc0e18b0520fe0bf428989ef00d6000c26d8fca88d713fc1b68c5f046a23bc2d4916713ea070c299846a80d7144c4f78a45005201ac3e7871109b60002235ccb7041a370c7c78e2288bb144c26d89ee88b30abc12285891aa61ae21b1c3630dd64922218ca470581105e44384268807306c84783c91ff10fa630b8c348757475452043a9a6ee11aa1a5c4810517023c145834a874f382c63d837519750e8e390870f0916276c047854685e3463c28f856685d7271c6ab42e99f3e134c82a429ba7de3e4200bc0ff002d076ea599126832f1aa47068b74802f03f400b4195988a16f42db8c56818f031c1a541158eae1d541a540c7874e0d22051c21d00c2008a00bc0210146110400b85050c3d005e0518441002e03c401080c7022a1c2c38e936702872e74165861b13820ae4046898503b90456010861e818f028c2208017043e03c40638205004250b40c091c103b64ec40aa8a350e2e1c2c38e81150942011c36b809126ce503424541158bd244741d1833a8147005c0518495222e527a051cb9d002e087c06382050042028c2808507032a4d9c16585b3022a0ae48b685dd0e26317c97e85ab03021a3c35f800b0c6a11b414a85890e82535ca784115802e028c0ca8501173a03c406389ab022a387ca2589c1135e169c2d4808d048e))) (q (q (ReplayFast.packedGroup 6 0x136c190874d128224746f4842b210a431c21481250d3e23fc46b49098cf212aa47cc1b90082392c3a448d7836e030c4d347898f0a235a367cb9d129d08ae11586ce8e532e743944631843e18c2277c50709dd093e3c4824e91d71524689416d973a05b202cc05918d1198e3318d528b5b07ec00b900887e30fc42d643ef87de375a46cc21d1edd0fb61f68cd891af1e2451341e586360792149c94b0525234600781fd208d22fe8288f5b03463ef21c5c38b059522c60e18dea915f16c44ab484390861e743cf8cbe908733f43d28cc2823f08341bc8c1281f74c4c28a85b7299a132407d811e90273f94409847308d211bc78c8fd11fbe4cec74f88431fc61104456c0171a99210e44a8842915310dc44cc47f08512256021889381fa1392430c5011ac9210e1358f94902721844218e9f04d63e547f2847310263c62444c03b2889221e01d9420908720847f188431f2a09a40bf8fc290c319f47f1484d888624aa423c2c507124b52421c443108620847f180ff05a644e4a34838f1f46098c7e14843807e3f94010847308d23c642728fd09043111433e84ef2541207e07e844328d1204e02180fd09ca3f442348fe49003010c8994193a276245492781928fd73c7404d83b7150506968738f81034a3f8a3f4cb9d0e5204fc11947cfa50e4ee418b47b9802e0b422bbc7ab08a64c9c3bb85768f573f9c169478d802e12923bdc4bd148e06ea3b8cc9d0ee230dc5ba83b518491dc63a2882107860f3c60c46df831a0fb4386803b240d128e15b82ca819b141400b8507001e033409b818d07da270409e88ff094503362828507031a0fb425080cd080e23ba066c3ed031a141c28284a10dbe2654066912b16091b7e2838505002e12ac0ab91ab02a2141428384a1002e12ac32e81fd285a095c3d786df1346490a1aec5d30d650d562c08354823b087408e835d131a008a3b3c2570b62389a154c77d0eea113c15444e38f460b3a257c4af0a6a138c8f647638f3e0e0473645b98f3a01a470e4117856a045c1488ded0b724ccc3668a1f18c51d7600c800b051225723a4c01702e20594774474189b6255239dc1a304f91c4630f91dd02ad1bae33e84ef0c3d1b7602a85988daf1cec84b86d70dba256476b46dd8e761c4484b46d78dae3b5c36e900b04ce41ea36bc6eb1ea61b5c84c472982e21ca239ec43729a11cee36e900b0e7609ac76b473b82fe1b74805826920f51ca600b8f568e231b7480582671b0241ea36ec6dd04661c42390c03f22491b7684c872101fa02bc36e813f06751b7638886dd04651c862398f528dbb1b74388cf530dd711cc84c46e78a2a302a36ec0fd228e16948a4909702fe3b5c1c28265209224a412b46d788d244ac0439088811f023c4ca46b99e8e3a1c7c08f531ece0e6c3f588bc8d6b3d4449e8f168d370fac10088c8838b07742d58c6303891a46253857508c119a655f93691f850e961d284aa8ccf3e2c269900e8caf092c17d46318b7618c231cc1fd0f1d185e3ba88988c2b07f40398d268bd3005c2554563a01a11a480a453d9aa228c2298c4430e19125628285630ec214c429e85e9092a08b41654495892a126401085310ac624ac0e145e98a62158c0e18495092614c42b185970042186c27d8d691b6614b429e86170f564bbc72185bd1c52167c18e8b61283a0b2a29ec4950cbe1264010849307e2185c00785310b2e1eac2b1819d0bd2186c30a82fd0d8652640e191b9037e1d7c9438907016624943b581e1018e009402182c10cfa518412693d509ea16f4714859f045e1ffc3f68bf100021dc429e8bae8c2b125401084990c7217a46e7865f0926526c29885970f56158ca4c81bf250e241c06385bd1c52167c18e86148c7314c42b181c28c37003c006801505be242a30bc7ab0ac649fa30ac3ff16ce083453f8b630a4a1ca224ac5310ac612540e145558ad617744cc44958ac64ee42aa853129321eac4838597037e07842459287018e123424a84fb20cd12562aa8495059d17a62b187608aab140c2aa45bd9b7e51622d9c4691f61167e714876305320a9c233906e8aab1554252457792ba0b3a2aac5310ac603f40e145318a62165c2b18555092a459c07e81c08aab14c42cb87ab0ac651d43bd875f250e057439990f70381151e96f875d236d0ea66e683a88a63158c3bd801702ca27eca4f452da2d20b240de452594fe01a45b24521a0963fbc7fa451f802e0b3a218c1e1031a10c20b0c1610e5d0d561aa8c5689ef16a42d2859e89df005c7f542c396520be400c82c289433fdc25044c1802e0b4a13ecae104fa2b9c202850315b9126e423889a86e3112c916427d802e29a40fc827d15d20dc45768fe9113e22948b087df0936130400b8a6915a602ec56b88a901ca2b7c034848f15b9130613e8ae909820b1456d44c189362b5c00b8a6903f20dc45768fe91156212c426449b86e2126c2608aeb0dc613ba260c49b15b6005c53481f906e22bb448c8fe8893709f457482070f6a37d21b8c27d15d21ea41b8849b0c2a2b6a24dc37104f648cc44f838111221304575437195ae0dc46da8adb06ea48ca1b8cad715aa0dc49198adb26ce126c575427d84fa2bac00b8a6903f246c4455884b1f76126c56d427d802e29a40fc91b1113e2244335858309ee2b5c9b38adb06ea09f227bc6e309824d9c27744c18982) (ReplayFast.packedGroup 6 0x2047359149228e43aca5685a90866284426984d921c6235c87441a981fa0ccc09280431cd602ac041808111dd04960d48895064a06a40b3801700060124084817f06660bf41248d81295a04942c788a908e6362c7a38f811ece0e6c31385e3105638fc3408f770a2a3524a4485670aca13b400c819d0e8a1a4423b86b884930a841558f468353005c19981a9024a010c05680af010653fa0d4c0170352010c5ce816b1a6506a61998512824b11bc2398f7c821f22a40004107886e03f4043847f01561284a4c845e820711fc8ad40378206000c024817f066600dc2348ef108e62254743403785fa17343a6803709b6145a081c04902fe000c1998f05020e3b34081893d07ea1d3c3f38efd10462204187839901d6291460586e70a16527477b4107866605fc782800309b6012434282fd073600bc1878e851052208c02187ed11a60fd41ae819d07b204949138eee820706740d180a51d09001601b84db000902960218e5c80933604192833302fe000c17e827f0092425476a86d70b8e136c465884f110221643f788551166029484687bd086600a42c781a92392040c8d18681000a1d1476c856e814b00a408584bf223e44c49e44049864a0ccc13f817f00060bf40248ed30052005c05284731e9d029670d86d70e9a17340218001010e02ac0ce80fb1bd2422a024c325066609fc0bf800305fa012405280fd008600dc6a086d70e9a17342348ecf010e02ac0ce80fb1bd23b42082c19d0481012613f80170b1e0c9419986d70006136c17e85cd0e9a0924341827f020a099482084691b7a40fc02480fa820b0c9419986d70006136c01482fd0866173420588590fde041c3a6824910a622ec42787bd24061a0c2d0827f0a661824325847308d20a841d3864d021e0d1c1ed841102090f6e70788951add0e9e84088951e95041619283330dae000c26d84330052102c42c87d3109e1ef417e8437068e013445e838f239225047198409020a38c21a3c2eb20c109fe19283330dae09fc3a7874d212109fe192800306661b5c198827f2122069c23884670d6a2254843427f88de11cc7a68469112a420a13ac4db128106a626f84eb25da41f20cfc823061d009e26d802682b30e6407541338f06166a087c38f070a0e9a086c1f70daa1d8a06cc069279d02c60c48523267e43da017c1a3005e0424342839b1aaa04ca013c5d302121a141a340058f8609d2001c003008608dc2d28331016236bc00b84e5000a28040f38e55071e1eaa002cd330b79000e05883311e2e0c9400b800302ce27c2001c33102fe360405889fd1d3a0ccc7f0832505fa204c0138daf000609d423884d113e23f742c78fd70a2a159ca6681fd1191000e40985c71f5601ec14f8fb5073636c46d6884f10b221444068823000a1f4c3df827f033e16743158629055e000c086810f02b20b44335860f1c661bd437980d882b33ed47d5839b1026213c4118e531fae0a7c406918b1f9e216441f83f307b60f740ce81a90e8a4bfc7ee40eb93be451a058c47306620c940588f0b02b20ccc409874d01d60bf42b08f090c4e24741cd800508de1d0c41c8f1307be163c28a8e4c8ac30c940ac8167981652348cb415981620cc44f740b1a292225402183330662204c3a680eb0b9a0c9417e80010b6608643428159010a28048a380b10042169c0ce84bd07324a541ef8bdf107218f472341598d0a1d342e682fd08d23e9431380051172234c32586090d59001640688230d0a0012075c56105d62e7415583330662204c19280eb0d0a0562075c56105d62e7419882ab064a03ac0accf0b1f3245248a38fb30b4e12f448a811184ca3a3a075c56105d60ccc19888130e9a0aac2e6832505fa04442378167049203ac1328f0681d70bac5ce821b13b2010c8a38085056e169c2d48265097a3e74a468f9b22d6130c46b815901d6446a124c6b32402232a0b3c3330662204c17e846f0ac20bac3a685cd064a059c8a491471f3e3f6c2d385a9097a0e64a4682490bce3f142f286b311a6208c72984691faa4c4c7e645e5a8e2271a124c4bd0732204c2e6863f138e4c4c12486251f99059e19882ab1b023c52088c2ab0ac20cc408881671b7245247374167973a0cc474d8f1502ce451c48a8df8822315841758b9d06660cc4409874d05560bf40888e6f1e0e1aac2f285a70b52247c8ff8b9d052a18fc3a1916b132d18fe10c85cd0d66234c31f87f4822315841758b9d06660cc4409874d0b9a0c9417e9147010a169c2d482950732523448a8e8b0bca04441248625112a3a52124c2491055044640993cf1d2e1acc08885e111a524564ec82b701ea4d440c689968ac30a8419889151b2a1584746890b82ce44aa2b0c331122a451c2d29149121611bc7d380fd1b2a09947cb8e5500b2158248ac2a105563c22485c2a11f5123e61538f9286b30d64518480f808602c23fcc55104f91a7e36a8b808d2739c41558eb28b9f022c47f84608ac3269c057451782121a146e2400188d20002209c56121ad049619081090d0a203a000c001161e3db2000c46f219a23e47e680370b1e09040ce812520460a9c6ed831d0ff21ffc3de87ed28da000409590d5080a134c0018103218e53ac3498d69247a145c5f184df09fe42e420984770851049600b800f0086280483681251c864352092c19d11f23f3401b85cf1c96)) (q (ReplayFast.packedGroup 6 0x427214dc69b01ea00fc0bf80ff08861c841779445224605d40bd80510d72169c2d485dd0d76098c7d082ff231e118c87b84610a46149c9628f9b0c5a1414249829a8c5b12ac38c912d0d2e3614821862d20b50bfe2c7842909960bfa35dc5a71ef2132c65446b98d561a6a216c42d20991ad635c86b48d3705fc34d80f581ea213235cc25b04d24172359c6b304b609a479a46ad8102020c298469b8d5a1a6c35984730d6b40cc1318ff28d673ca41318f1a8d5b23b4239839c8d37096c1348f3508e6417234cc6ef03b90d665ce835881f72e7407d4697973a389a348cb9d0ecd04765ce811c8d1f2e743e7468b973a1d22047cb9d011d1a165ce894a8aab2e742aa41c5973a071231ccb9d0c7114f65ce853c85872e741614357973a0d5a20bcb9d082d0d565ce835484c32e74130415b973a056a1d1cb9d07451a0e5ce8ea28a3b2e7428e42e1973a0b82061cb9d018519965ce900086172e74185464d973a3afa31fcb9d1a6518f65ce89e08bf72e742fd462f973a3942315cb9d1dd118a65ce86968c4b2e747604613973a3f22307cb9d1919179e5ce8f3089bb2e7426e45e5973a3b820aecb9d02b9017e5ce805e8bc72e744c145cd973a269a2e3cb9d0ed50b1e5ce82c68b7f2e746ef45b3973a28ea2d5cb9d165116865ce8e348b3b2e746e5459b973a19922c0cb9d0c5d15e65ce8dd48aeb2e746e04573973a32122b0cb9d149d14c65ce89948a5f2e7450c4517973a1c5228acb9d13b5142e5ce8a3080bb2e7402e44f7973a26b2276cb9d0b5513ae5ce893e89cb2e7449a44df973a24c226ccb9d11dd13465ce88d4897f2e7444b449f973a2322238cb9d0f1d11b65ce878688cf2e743c0442f973a1a3a208cb9d0e190fd65ce869887df2e7488743eb973a1a2a1f2cb9d0b010f7e5ce857887bb2e742ba4345973a0d1218bcb9d062d0f6e5ce857283db2e740f641dd973a0772098cb9d02610e9e5ce89f687331ff446c42ed973a1ea439a868a850b34d4a41421f802e02bc10f86c90d9a033425e421f810a005c057821f019a1c4c38386c105da0d2210fc085043e304414a421f802e0214056803b1252087c05785bf03fa50b44af825702ae490c6a68017010a02b4039849f14020e642ec828487330a4475d4365a896000c8ac433f83ce4e22090c12123c1029e053838d0dc60cfc6e386bd23de1a540078507289e14046b283ef0ec9029e1b280a726ce1dc219fd367067d0d960539367019a2602053d367173a1b8c80d8505289e47bc1c68017001e13043d78507014e0d94a34832d12c2470439291fb0a02184c36c9149098e15d431789f929e10d96a278365049a0b2a1b2cb9d0a021b8c2608507289e35940538ff10e2e1ebc007901b0d8216d428283650c5e016424584a0814f2e74371838d09821ebc8f78c8f2036003c703813f0e4a1b642ba83e5014d0e2e6b687d118ce029e13e852f014d0d761a386d706423a3c2198fb2868f0c1c184881286872e74493433f802e2c9a19dc6bb0d8611b207ccb9d03fa03e2199c20922250cc635094e4864b2da45b7854d0a6a09f46d98b6c861f11fc52942ff9212122a177cb9d002e05ec298429383fa207213fc00309ee4422124c33f00060cea10ccb9d05dd067e2c7867d088212aa0accb9d1215049600b89c2822b34945b28c27079a2bda087c10f054a0aac81b410f9e5a0a9c7c14107849241e414f8f82820b2e7414940eb86220bfc1898f8880ff18343b14079800240ca026c0030465012e00b8507095501262c78437115210a42428487009653542848d6500921c6c277815702ea015c4ca872119c601fa025c58f115213ac21b8429090a13c402489b3090e005c28084ab03fa266c4b683eb263e012c0ab81771fa6025403f8333072d012e00b8175110e2c12024c11517d900de3aa8757089d00be1c582508053000c88e40278f5a0fdc15a82a2800b44e4001cd810006041417e803700921a14013874d04fe0414013874d005e010c024868502fe000c19882fd09b6001449e891d033a0004052810701bd009e0178043020a01240018333295a009c03c8029061e20a43f6888307e900a60178049020a1a1401b800305fa0e641cd80eb20ea10cc13f83c512a1009e082800309b600dc01480490212086417e804d004e012c087882312a60c3c1a1839b02b241ac3e5903c821f136c01492c6804f042410c87bb0f821f9c4698827004d0136026842f1abd00be0248105000600dc0bf833305fa52b408781250346042426d8a11005e272c2198b0f262a41d2092c685005204247bf84db08662844205827f109e0f140cf410f820a1d34024817f00060cc417e8325024a1d34342800508de24f474c810f14410c96082874d00921a1401b800305fa09fe2198004824b068c49e4105800600dc024810906660bf4092810504fe36048758f83034652b42898433142211c426990e921c6145441e856684ff36040928333020a0cc40e180031f06068c01b804902120c9417e90eb295a10cc50884d321c609fc28986e7016241e45048dfd07360a7c541427f824a0ccc0828f83013a0ccc0928037020a3e0c19881c30a6620f406b800305fa43ac21981a300920424a568a1109a6438c0ec836d0a26145457d869b08f606a624782d2820b0ccc09280fd035204140218003006e012408482fd015a) (q (ReplayFast.packedGroup 6 0x1b0c11082f90312381c16f8b048443063494580150d86169c0fe91ff12da374200ac16305ce0f840ec8d0b125e058c34a84210f520b9c1b086cb044216d43aa81dd1b1e0f84242801505f60a3451445c188861c62146c76903b2125416582c1051a1704011815700de1c622e0cd0b270e01cc38c4015801a0054149448586be17dc12b8015097d0d8693f8e0703850b9e2428695044210842da87a902c61d540db8d8f0d9607742e0836105ce0d7c2e6846702ae014401d80228b8306dc0d887a90a4e055c01d87d7205d16ee8819448890b058c34a86cb0d2a0ca42e0442182c6363c6724367890a108218bc0172075091600785b4838b0abc12285ba82c703343d386b70d7a1afc0b18769062e186c0e18d0b0eaa0764007801703fa2c1448185ab03161c1c0e283670c6210f43d5461b862e058c00786b70d7a1e9c3838017027a186c3aa81dd0b76407230dc1fd0ed2003c3d3875f0d1e23440e08733148e4604165416182c20b2a18bc1630ed203f402982d282c700740fe8709001e1adc35e87a70c3613bc16585b507ba077418b875503864a8c8c081628c3f0aec788461b80a613ba2e0c13f03fa4a1c8dc8541248646ec23386970076170402a83688c03042c33a416382c61cba28cd27f06910c965c6832488f307f43428478898b38a418e85bc8987131497084c287ff0ffc30080a70a31183e02e82568c032d8c1ff8375014e2d7a2f2d42d02a600ec31f45cf82a603e22bbc487026115d64d5857488d711ac67f8b330ab233ba235cd99193233d2029c71b08d61d5439b87330042003c35e80b30efa1ebc35b85b50692173c01d81750d5a49f42a080a70a6206242bb805325a9173e00786bd08d602cc35b85b502ae17e43aa8e3d092a141c01084a1141a51cc8dd45bf8d5e11ea235c6bd001e1adc2da84ec80a7141c01d8599224601dc029918108d6395a2afc35529e914b6020889281ef03dc444450b8e2e0daa272c06311ed0fae28286c884070fac30e41bd813a09f20b7c55f031e080c0de40ab8156058c0b78466892301040dc868a880303fca34408f8b1e142426c89aa8117022c04740d9859a25dc06c840089130c9c5d044458536005c2228063268503a65dc8b710c923192038c4732029018e0388493002e07f427d85030b2a173c244858f09ca018c28284950c36142c30f86c901d217942df852d24860bcc5c5860109224aa411d85db139514b60b4852c8b7f054c116852d88ce44aa285c90100e3005c0fe84fb0a0616542e784890b1e018c2828495094a14b42df8071058a197c28585e5125624a431e816b072e24bc001860f0ac20924362895f23061a6231ec15704ae257c07489371a851796031858f0385142e00b800f0b7e054c0388503094a197c28582c1049603e40fe896d031624bc162858f0b9e018c29685950a0a12542f281dd230615cca4f80431fe21dc22f2c35b191644ac8c7450b8b7e054c49780170a06129433e8071058a125415a829b12c21dc2038c0630b1e01c40e1415b995a30ac60e83b918a501c6281850b031606340ef85bf0b1e173c03181fd0a5a005c27d85950912139424a85c722560a3c02191bb059608b439f861f1b02056c074859f00e1142e2df81fd002e140c252853109b225b428581568b7f163c0318540891311c42f28489094a197c2df45cf80c65262248c6c90c02279c2488c1c8b7f1e2c91484c489cb163c03181fd037e140c2ca84fb092a06340c785bf00c6070c168c0171251018e28184fb09ca018c0d681af061e463a031c4e5035a06bc8c7816509ca063c00b850509f605d40bb917f0b2a04f4007881903c2018c31e916714de124c16844e58b1e07f427d85030b9e04f409b8fed0422005c00788ff02ee05d40b284a50b2a055c32c805d00be13922e7c017001e04dc09e8fed0b9e084447f850302ee05d40b281fd094a055c02e84e589ca463a34dceff04d640c233ac0350e3d18b60fb942e8c3f1edca0e4345868a517a2dcc03b0362104224dc4950d91069e0d385051806126c5fb923306ea029c5f7449ba6ce069e00b8a95034e126c2dc81f90c3d16e62dc8bf70936069c6038017152a12646018b5b0f3a123c5fe809d25821f7c45292110a6614dc2a78c010cea30222dcc49b034e16e430fc499180516e6919836d093616e43d18bf68937126c3dc45b98702301a24dc1a70a06300c6038c050c12005c54a81f9034e126c5f3837f251a13fc5ff449b980a36d4604854f180e182400b8a950c8652d20d3c017152a069c5fe80bd17f6301c24d8c03002e2a540fc85b8893713ec5ff8bfb002e2a540d38bfd180e2d6c034860d013a487c43380e080ff07dc03f41a7834e300c00b8a95180e1e7495f88a50fbe005c54a8bfb00d221dc5ad41a7834e124c60241a789362fdc9688bfb002e2a5424d8bf700d219ac30f8c070c0e45fc0d3849518121b2492a817f1e05069e5fd8017152a01a4578817f02ee163c74d81a71df5126e00b8a9517f6301c1c0849a8af3077439a85788a4f017429745238d4a42c2216c5ad23ad028e05187a904310c365118fb7061a24421cec27d03e607c454242ff8d660e7214dc17f0d3600fc07a829b1e4645cc9ba80ff08861c84177944502ea05ec02884cb093e169c88482fd18b20bfc7908f0c85ff0bfc2398f55085a3d6217fd0a5085a) (ReplayFast.packedGroup 6 0x7f40ce8685052a1784a2f87e7025606ba167c09d00d506ce1c9838f00c6005c1678abd00d206cc43b8abc8367018c66e8017157a07ec3ef88a5257e161c22388f5036614d466742cf86da48cc1da8cb082930b640a48d7e8543183407841af82fe028c4fe89ed0856018c0d784a108fe11a47e641af885610cc2348e9508fe12820d6c6950d2d04fe09f881306123eca09fc30706421b5a09ec7ad22a904de00b84a6814704dc09e816502ee028c49782110541028e0b281fd026e04f40518131042205dc15040a382ee04f40fe800f10320b8c27191590eea028c12588f08147028c09f82e326ce1b240bb9327031e06b40d78165289604dc09e806324be43bc1068539059e273404f810f08f21bdca5585d921c90b3e7b282ce85c7028c09f8770814705dc0b2813f289604dc09e806303fa005c007876905960b4c108872f0cbe19643d481310d9e184c009818f0ec2151c943816301461a3c3d589cd00aa0c940c242a189c60b2a0fdc1fb03f22af2140c0630bd1023e00182fd090a055c14882e3011e4bf4196916d001a09b414082af1b6a0b2a047c2e30f52000c0ab829105fa12143358a55113a1cc41368e851d0e39d437b86270542023c80384db236e39ba171c2e300061e8a171c00302ae0a4417e848505960abc2fe92fd065a45b4006826d05033a1473a8e771cde189c150839b021211bc23482811d0239f440894c3104e0b8c73f45fd890a000c16581570cbe0a4417e85fd0cd618bc37b826d1d0a39d43a686270542023c5f0900709b61ebca3186291cdd18be1368e868be30aac39d44858042010c05680811c7a24a43eb823300064c9c8a382cb0f56169440f821d04ad111e3d28d78878f0f241e3827c857f176c0148710849f093c15f43678eea12121acc1df06b10c4e1898668851716041454093888e024a0c4c5f106cd022604481888607176c8e742e183c20c0a0f3c1e105c1030e0f380c28c37008430d455f8882157a0f1c5cd03c5155600789928a3b06743f5421b843615521d1c1e107450afe15f82c6874f1ad4476434b8b020d2a1b1c15306c50c6e31783a6843b0874537430383aa1472170c1d505c1030e0eb80c284c70c0c18d8f8884b703f412d826904c63e1212dcf9304b63e7a352c1f125210c0640986d706020c3234cc69704910d0e34c83428d3b06f454780a114f51a660de80a114fd1a4e90a92c08d1f0ae414a873303b91a2e62f87608d0f1eb4a728c490eb5198662f93288cb34a54010801505651926010881b0566005494a43e187c20a943494519a50e150428c87aa8c7f0b4c3d692872772070c2a08519058118f61068cc307922cda31bca4d1b0e36120f9c1f303ee29aa07fc0ff00ed18c632f865b0cba35649b1461b8cbe197491446119746008454245eda4e2190c6c64197832e38b2271c01709c5066e88b86370bcd024e0cd80928bd7005c8bf87a30955176615390728b6b23e47f0436180ae0d822d0c03712bd166e0a98e00837b026c0de45778cde457c6c44575802e46521a1ccd104f90c562d6840916450c4e18a83131025080e1a18202867f1c74385833e8abf0d0c30e44f9801e37745858e568247048c96b44f385e61a7417b44dd85fa157c6be4459863a0c7c409419fa006067a211c5a104ad067e55e8375155503f67e084591d2203f47df826b1f16067c2398f0d010e11a47dc419f88e6200478640fd884611cc78680fd033d116623980f51e19108e7de846f1f8110861009242875b0eb430b8dc6875b003c528434982c61d82130c7550eae07720d9ccd7076a32ba099c7730759040e4d5870481ef506c169406b88fa48e2029d02b1b8500be03180ae8057008405780630a0e040c1198053004200ac72c870f0e461c6c05789290f5e003c2508909141a02b402080f7222a122c01785410bf601ac2b240f78e1e1ebc2cd828b09061362029c02101ea24a40ab8eaf0cfa03dc02981032972008407a81571252029c12b41038cfa008405780630a0e008400783931a7a03dc383802b015e514c165810305221b0472187af05be24a42508a0d222a04ec19f859d049a246a081c00f1a7a055c22c912a81ef008449487af0aea03d40ab40d98942448c031927c811f1d34099864a80eb1e7c316402b886e0084015816d00ea06cc0d6817702ae3594a3084f30aed01d6394802b80420b7c03a87af0bb210dc6b880f702061084130871b03ba03640158429036206dc243808f09e604c206cc261072a01d42ec84371ae21ebc01080f704c21c6c3b08501084616cc243816b0b6a0362130c43701ee21840ab41038f5e10843088c710e4613749758e6302ae449c13040758cfa10dc07b87af0bb210840818d71001e0e4c0ab82730e4a35942fc8e4300921b0427c86870692167c03a45d9804224a22dac5cd0a0a46ac06684370e36140448487610b66056e4a6815a89eb19e40ee41038b02040a210c77d0dc2105a1f0ce85054e39c21b0c05109150cfe0ee887d0b390bb641887008157010405542e783fa4ec2167cf2b16e90ac627a8487067d0a1625086610acd066e6d1844702fe008438b85d902ea21b469a912300ee0a1432d85eb0bda15ac176898902f61864a7582fb05620cdc031803f03361042147ca7f16de2d540fc8e5f24710a3673082ce8443113c8ae4189856e0a3a00ac695002a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ecc03588a5012a1f7c07280b5125e2e441df832701ae2e02095c12b224d04b6051924282570b941e28b9081db2e8c1e38b7113a203b413e812b025a06645e9853b0a0e248c5ee412b84fa04ac5d1812da41e0dd45c0412b97461e945d981e103322f4c29d85cb1b26228c44f836d111622440958bcb178612bc287804f081a11245c093590f0a103c2458bbc82570db490d8b8106ee048e2808bdc81af035c5b8812317ae523c169412396e22f0c68581d903fa406c053896d125e2f740c7812317222f4c4798bcb09fe1ac45d9840d12d1046e5ef85830ade2fb408d936717b9046e05181f901ae080408d8b71071e2c142f28b8106f2399a08dc0a3040228141df8b8117220e242f28944822f09b41328350821b0c34180831904c5037694f8636818f3bcc26b40b18702182414b83e70ede521a055c18f0127028c482407d8402063c05181be80230f7439b86190cb60042037c017015500ce0318ba100de33740198095002e2aec03e8cbf0c1a01a407087dd100a024c1b580b104e20a9c85740b1802e018c0378cdd00fa00cc169867f0cf2024c1b58485014607f41bf93c1186225842dc86dd0a421ad428c875119bd024e00b8063157600cc04a807d197e01a407087dd100a01bc66e860d17420db400d8271044a30c203ec0170352005c169807d00c6332c019801705a60b7c242867f0cfa19e41658ba100de028c07a84ff0b6640ac0fe8063012613644b681572782045c35740938946187a03ec03300c612146638ba1031e06c48b38cd51c52112c153844d219d01be00b80630a0e12ac015803380c602c4618803300de0ca406e801b197d01be0518d0b23561854031806f19ba028c5828d0b016230c48d580330126063c0fe92ad29d6332c65f85090c1a53cc9e0871929b2076ca3b8621174101be0518b0500c6063c0e1853303fa481c28080a7116d00ce0318ccb0146342c0ec80b118622c140c781fd240e092486b80c723560d0401f829300de015438c807d0d2e1ce401986770cf6176c10140c781462c1403180b11862031c66f8ccb038614cc0fe920700060e141c9814b19ba16c42d486a302fe018c66e818f002e2aec45b84ff197e1874034860d1e05031e0318ccb014602c461881c3002e2aec08682490826031c3a1410d80c6332c00b801501ba101465f40dd8146076403180b118622c140c5818f038614cc0fe920709fe22dc1c2896114364764039806f0bee13da058c063002e2aec05880c7813a2e82058c0a3160a07f40318017240e32cc665818b031e4ab406380b129d61172063c2fd0e8600540b180c718c6118a063c9ef060e3d442348f4880ff461c03f40979c72147a044c437090e129203fce8108e63bf201cc95f04ad006e1c28393071e0db4031801700360a8401c807f15162a3c0968a8080ff48cc5ec810d16fd00e65428b7909122e9200dc38507260e3c1b680a300c607f400b8039248614cc00d807f15762a9c55e860d0ce2239c4538c6e80ff006c05181fd0072490c2999207012a005c1c28393071e018c03f808918ee1b54034860d06da03843ee88e114820bb43248cda811301a4035407f99ba01a40fd847d0b0d006e05181fd0072490c2999207012a06341c28393071e0db403180171b26006c03f8069011202d472d87991a56128c94540898072063426c407f83ee028c0fe92430a66364c9038095031a018c2ea88490fc20224034807f01ba1b4c05a83ef190d02260fb85d5108a2384417879f069e1a8412482d51afe0744316401b95962aa43cf860d0036237c474882d10960f3c1f38acd039247f48d24039870a0db40318017036600e40448097108a23849198aa90c1a006a04bd143076a2aba044c03903660e141b6806301121b5403f4089a4660ed4636403983660e141c7836d002e00e40448069154d022600b80630daa01a455d860d1bf61e747e38e2b1526072447388df114e20b42c283510a6608f44de80a3002e18fc3d486c729fe4a1c2a081c3018e1eaa01cc1b3070a000c1c7836d0146018c0fe801700722aec63b860d0daa022413788091006201c3f0882d11ca03849d586ff05da025416a86a12722052a044c1b3071e018c1c2803918ee183464b801715760db405181fd047a022416c814904521eac11f82268113018c01c838f070a31dc5078017157606bc0e380890856046c121836d0366183404b81cd00060bf4051819d059e188c3f987ef025616d2167ca4709b1089e2158226847f1a5c2db877a838f018c01c838f070a31dc11f8bf90366183464b8017157610ac1b680a303fa1a0416d81c70d2e089e08d817f1da5071e06981c7198d025e04b822701c231d4138422990661f8416741cd8c1a08a4138880711ca174c37f41c785b61cb40e381cd059f038404a81d8839b1f743ec8805106e09c414c839e838f07340e38d7f1af644fa0d7c063071e00e41c28c77002e08f43d581e10366183436a8abb00060db405181fd035e290471586ff05da336c3c886a10d8e06ec2b08249054b0b7c17d41af91ce23a43f0880b01c20a94138403983660e141c7836d002e1e741678aad154e183436a8dfb1c563f1c54988e711be23a40e488a7108220b44058d7f06a231bc21a814904e20b6c11e82430a66175c01c840d1cc22ad42078ab902aa06bc3d580a30a8106be215839305fa) (ReplayFast.packedGroup 6 0xf4c0568d1c803b00745e140ad9b6a313a00ec0ad092a34543d691551a1e14dc00b8ac9092a34540fc876906da00741c48d1b19061e741939211220a33c445184ff105e34249468265257902b60568c4f07aa3472056cdb51a3a02b41e18cab01462512056c201002e08643f48043228e000c2e380ad0b52114c8bf91b90186021c3b984f90ac9086600b8201044e4aa468e94531a3608641e18cab04b20e3c64183792029089e6ff816908cd086600b89292552347410c80631a290866a298d1b0f26005c564854f220a099c12e826b071e25848279457215d085605191aa83f7028c481406f814601ba02bc057082d07ae01282ca834f034439b8980834b04148ca8348820b058c082876082ab29144f78513064214ac0348bc6820b07f433e81630f4e215c24a84a1020a055433c802b034a17e41d18fd2834b16bc2c48487003a028c3bd87aa82ab055400e82ca82ab1e9c24a815502c6215c1ee81fd094219e40d280a70be641dc2f341a581a639842188e63026105560b18616820b058c1d6406d804a45fa017c1e124dd00960bb800d804a00bc00682c5071e0e54103816b00da318c082406d904a081c00b85c713990096017802500c609f41c7800d104a069416287b507120e54103801702fe05ac27d885f0ad61e24151922b0b8e33143aa855d0926527ca0281dc804b00bc1c783950d920e540d28509002e0034103815502fe171c00b839507120e3c0d2802f001a209416287b5040e0db431286790ad648ac01287b500da07743aa81c3032b331413e406d8da213c424b81ea805f06540368207071e1ed41c4800d104a005c1ca81a5005e0094a7a81bf240e09f41628d8302fe531c0d3419582d606940bf806d071e00344128389072a0b1410389cd1bda0414a2f8a6480db0034103801702d6171a017c01700c602bc0bf802f032a0e3c0068825071241c2017c063071e003441281a5058a1ed41c48395040e005c13e802f00da53d46c18195034f22146708b2103462c641328e88832b06941ca94c680db08345b2806d0a4a18348df919f23a100be031838f001a20940d282c50f6a0e241ca8207002e211c20881e1298e19e426e820d16ca01b41a1860d1e6900360bf800c804b25c4106400d858a0e240048251001a06943da838f072a005c01781a7057e08d425c910d18b616a417b819503f6041c106800d046a16a417b8c5b221a12e40048251004a275c1018215070e183483a4215853e0e6c71d8f168407419414f8f5083f7443425c82bf03f612e4886834718b6275c1908fb4832b003411a85a905ee0afc0048251032a07ec0cb8347113a132410184fd1789080e3538bab2812183482241fb868e1b5a0cac1950419069e0bb802f008d06565b2806d0a4a1834761402f805e010427d8485058a0e240048251001a06943da838f072a0db400b94c70cf2262c0ca94f50e7e318c62281a70eaa01240ee84970da23c440f5cbb1175635745da41a7890a15f4943873502ba13120cad4c70012094400581a71e220654120402f802e00bc0d283950a11069e1068525051d069624c82c50f6a0e3c1c48395002e05fc0d28485015e24a416f80a309fe09440f586770432262c2d994f5041a3d140d38b69153a269462641eb802e0e541c7817f034a121405780a309fe0b141c4892904a21ed4103848f158e05ac26c85e303d624bc8b3818f1e2213145b041a582ee05fc21582c50f6a0e3c1c4867d0cf2069411a8825097208e42d4800d09fe468c4c581fb104a009411a85c318b608e425c84fd034e041c4eb838708160a7c13c8277109e3d4479b82151e2d07ee27e8b6928120d1c6de41a5891e19e433e817f09320b143da838f07120e54103836d002e13fc0b581eb139a06940df81fb0e7e15ac341873504a61d5434481c3167646d20fdd4f5041a2d845b48a7f16be2dbc44e81f91cce2dd20d2d20707da245c39b827d0ada036c36481970d3606920f5c4d103d604120edcb9b07022f120e6c32910bd072615393d6838f0fdc1aa4145814605120dfc4eb05e6186c32641b38c6a1de20d7c36325a906a614a895c825713fc263411b96fa09a41338e8281db000c13f80091075035e00b82d301da09f406b8bcb26ce2f743698017151a018c5eb81f901462f0c0958bdf023635848dc809303860db48d5818b1bfd03b65e18017151a035c5e581af17ae03b40d48bdf023619b41e28bd3121a2e420d7cbc30a0610145d941a9802e2a340f88bc301ae2f5c2a685871146238407682071b6a2dc4a8e83fd26ce32241b681a917b903b65eb819d174603b4a15414980ca01aa091d5231b11035e06b84fb17ad035e06b8bc3029209f42a681af02462e8c6c9836d0a022f749de837d076e2e045b893591721048e09180d7002e2a3427f951d17660c9c5c041af8a9a035c36886ed0dc22e045ee8d11114623849de8ba31b6a2dc41b981a98d4e1bf20a4cbc301ae1304095cdb5003a1da45b88bdd06da0e2434f8d5c81af2f7c06b854b1785035e5ef80d702920db406b827d07a22e8c1eb8b7102564d9c5c0837917b9052613e8bdf07a22e8c5e18149071e0f5c5b84149802e2a340fc850117ba0f5c7338b7102562e0206bc017151a07e406b836d1b262e8c1ca838917ba2e047338bc281af028c00b8a8d03f205548d58bc30a0213fc032887917ba)) (q (ReplayFast.packedGroup 6 0x33ea09ac1af166a30f41b6801d002e018c0fe8ac119f607e411093670712340463e86a71cce1b5468186fd11ce51d4453813519ed08860d78b3500c633ec1b681db803a0f8c66041af987a0f4c06b41a786da068e05191ba8317069c4c0416199f23be2073c05d01cd00fe0fe80a3007e06341ef84430b32481a01fc7a3007e19f414d403f8116110c250802100e61b7479185330802197403b80d5014600fc33f846d01d63f62039c0f900e6110c0fe80a300421b7a039c1fd007e00842228073035e49042d882f90586123c03b4073888a015401f800f058a29f40b0807305ed0586162803f01aa0ffa01fc16101f200fc993808b0316110c0d187191ee1068e04580f9264e00fc0b0818b08862f645d0879f00422a2c0328301289a05a405a80bb109a24bc5ae91731e462264730418b8042058407c818b0cd64c9c308803f011648cc2e0898e8317058407c93270886062c69f80f9011600fc7b1418b811603e40b081f9007e4c9c03280f12466062c3ce92390b4627a471088a517321f7c73080e501762d5a0c5c34d01e248cc1938b7882c3110c06a40f98886036201fc00f00aa4c9c16582bb02d203e401f803b0a62058404581c30316008419b8341002a359a0bdc1a3281d05b60ba817b080200fc010860322724494208805103b61e8c0b641db8042076c3d187aa83b70b8412440d58442022c38c80d482db1c843559139002601442d389e9052a1eaa06ac67d01aa05b4152803f139a1e8c16582b7007a076c1428530854b05d433e80d502da0a944e687a303b60a1417742a582ea180c3d1822100421c8489c805104921eac17082ee82db05b4110808b0e3105b6010816d224649f20b6c7a306121214010816d012a076c0458065054a0ac4075802b06de2a5c035820c8563008416f84f2854b0c24242802102da0cdc1a0869505621df494c82a4856300ac010816d090a0d0419b83090116008400a81fd0076003c4af896b02d21ab4284901905620f6a184c03b00421f5a142ca7d05c20cda110c0550b320084110826980aa0ad48918c6a844310044e641db925a24ec04f803f104a180c0109123046e169c14a817505de0e8412440d98cfa03563d1808b0f5e00ac0108909094205d40b4817b01aa120c29880d906360d2c3be8707129a1d6445840d98942120c23f849f0bce0a140d28bec81ab00ac1b08ca922e61c841348e10811745fc3d98021092612642c7850509f635d4184808b0cbe16cc06c9123145e3c8ca4f81e10306445c230830d28be00fc6d38979080a076a045c4930042088402880d5158e022ca4f422189261ecc8bf80210a620c34004803b293e445c4bd82210f550c36298849302d2018c2cb917f0042003c315949f222e37dc02a87aa8613008403b430197422a2c47e8bba85ef0aec2e7423f85fa065a10dc23f18c6086a07bc01707e603dc61e83c9166a03340d28e0481ef005c07b8b35019a069465283b91a0503de1c9801707e6067407b8ffa85e70f3406b42e781362c0216dc39522fd08e61c283cb187507960c184c08357483c9da418398fe0db47498153030606ac8a786ed243608e44b0859108021b741c08e9303ca0db41dc93af270a09846824239830631fc749836d0356486c1c08238835706ac28441e58702329a0d5c18318fe3a4c031849303ca06ac1998729085201fca63826d1ef107961c08b3683570084173809b06da124c06c81530b2201dc89187b30b6610a40ba949f222e117c69d81ab0aae0e0467941ab9ee63c4c1db84d31941060e63f81531d2600841b68ab303ca018c24987b3163e026c27d805f00ee164406c817500c62c7c65d85b30852155c51e405f80422acc0318b1f0136124c65c82db16021f6c3f884fb0f6608240a98333024e04e43948cbb02ae10a4a4f85570c6206ac0c1805e83cb00845598cbf03f2210c66182f30b1a22943ef88a10fe2228c4458cbd18fe3a4c0858b1f12c20194035809d172d042e36981f9013615446c480e304da073c0e88e250356139c08584d503c90bce63f8e9306da486c6488cbf108600845598cbb0a920bcc58f896100ca44145cb42f387822e5a176cd65084e17d447842e787022b0a171c0a325390b6e0f881f7163d0b6677384332175077603180a305cd015e21f81dd09e2015a075c0eb01fa0c741839004834f069c4d741cb8696072a101c2ab04050b3e4c0818d0ee108161028ca8857f0cd436442a186a60fdc1fc8d82852f3ccc239904e820304042c984aa852719f4456411b823639ca147d367121d057e0af856884ff09fc409831f1d1109fe18e83211d6909e60dc833684ef01c478f42718c86153ca5a426f8f3a1bec8ea921084c707e4121c439174908fe3ab86c8844f194c113423da74210b48e242399986329c1db8b3684534a1c1ee42278f3619ca0f6c5cd0ec1030e1c18698815b003c3ea81ec803b030c00e8b3f015a035a061c01d01862cfa10cc0691b11030e66683cd1785007600e8ccd018634741e78bc28187030c00b8495034a34541138d1b24660df418b8c4e8187005c0fe80a300c6345410c8d1d003a3334919836d0186141c65589372516481c0a9942d0d0a37fa10cc2270432141c68d4219802e2b240318d1503f2086429987971232484210cc219044f00746664219814607f49218cab01870ed45e140ad87b2) (q (ReplayFast.packedGroup 6 0x18c250812d014600342e680d3059504b605181c3006e04b20c3c67f09e904b6051800d059e006c0fe812d030d0b3e051800d059e024a090d18d024107d60fa81f104410a6e2dd8a1682b30a6c2d68159062907160e287b883ef36d401b84c082b307dc0ac430b861614ba174c26b04ba0ba200bc017156d055600b8154834b005c0d24089802e0222007c00f06750c960078f6a83e7005c0f9431f802e1a7218ac01706290c6e007833e8633005c1a1428d802e0a3200ac01700290c5e00b8ffc861b005c3d84309801e275209dc00f02750c0600b87aa85f3005c29e42f7802e0e92179c00f1dd90bbe00b854485cb003c2fd42e3801e23fa16fc0171e390b4e00b8976859b005c79342c3802e29d2159c017224503ce00780f28563003c23242a5801e2922054c01701510a6e00b84088523005ca4d4285802e0b7a139c0171cad09a600b8a9c84c7005c552425b802e2a62126c0171535090e00b8a9e8047003c011423d802e2a2211cc017152108a600b8a7e8443005c54541db802e2a120dcc017151d06be00b8a808357005c565419f802e2a1a0bdc017154105e600b8a6a82db005c5684169802e29e20acc01714ed050e00b8ace822b005c56640f1a3f2518420e8142812302442948c0a8167284c475854280ef05fc0b6817f00ed02be17e8c5e8143005c05180ae80ef005c255917f05a5015e1308579231d008601080570f521d8401b858f1ed22e7a02bc1750682110c0b640218d8e049c01b87a900421b0c28582cb014202cc01f808b088605d4284816901aa01dc19b827d01e21d5413080570dda10f469f834d02f6096a078c7a9001e15f411491f713d60e644d486e88167028401b80b3139a0a440ab40b3824e003c36182cb01e234fc08a857d04523aac0594115806e049c0788f6904fa34fc05086c70a160084130815702360a441af91e10a3903c605086c7006e04547b480f0822b00dc79140f1824e00841ce850b0d4200dc130858f0da203c408d8b771e3902863d4850b024e00dc8b6860325fa055c00480a10a5e1d540e1811504fa34fc45f411582ae0a440938037004224ec0cf899d0132023a050c32d0042003c285860302ae0a448f0916d024e0b2c3508037049a536419d83dd04521b44299858f20be240c0f781151276023c050869c811f023c6398f7e814306f4050838114e10456093811501e22ddc1218ba0822b049c13e80210a3a023c11e41098f52123c2bc40379c7a00dc053c159007d00de01b8025006e029c0d8810909461362084c0a70362121401080370596197c01580e70cfa1ea41b68495012a1eac71c80b5094210dc08486a109fe3c4479380f100ea098c01941098bbe1552073c2bb09b100de053802105be24a424287a922aa12540d881b9036e196429987690596197c0ab84df01ce19f4015810902c2417c2978a7d006e292a084c0fd0d5e4fb426994f30cce09ac76e40a78afa08a439a914d014e38f401f81a71a85029e01080af004a4ee43b0867d02b215f439b8229097a008416f80a3002a1254026836d0e6a45343d484df014e167c2628d36814f4f540ce82fd0b3e38a42de86010cea4f44084826b211501ce012839680bf01cc053806d022a0e14045805e822b01b40318114814f01cc0bc8b97014e05841c28c2703560eec64841ab984e2e5c32c896682f3029c0128160814f029c093c0250f45029e0398017197e2c7c18a80a70fbe22940398f8d1975029e0398b1f002e06bc0328cbf1566026c50b81cf014e210c9a7812702f20e1408a4179a38205e40d58114835f005c6c48ab2802300442014073844206bc00b838500e629cc1e48a9a80e701cc24981af070a0e3411083f3047213ec0ed879f0c7908e60d7838504420fcc1664073835e01cc1c28c3b00e608841e48b32844306bc039838500c630ec1108cff0cb20ecc651422180c608e20d7c161035e1bc4039822116660f345d84221892608820d7c16100e60fcc0538183035e33f20b0c15302c108861f98183094206be0458c8b0e5204162c78f2280e748cc03983f3002e0db40c181050cfa1b8c13989ff080501ce039815324660db40b0c03f042901ce039858307e6060c2358d9280e7058401580170f4a06bc1e883f300e608841bd91ef15ee0b94490407386da028c039890284430dd458441618056160c6c98533044205846c941af835e2b12110c2e308d5076e03181f707e6060c1f388490fc2076c1108ce705ce2cba110c1f707ce21249c786a10f920acc59688650fc208845958b311bc22c4a110c1f705ce0edc64f41db966e0b9c67441af83b60fcc0d7836d06f60dd406c8c4119024e4c4b08920835f07dc1f388490fc206bc249806319d60b9c59c41db8a7e0fcc0c18063035f48cc67f413598c6295207bc13526ce04d407b8cc0826b06bc59a813505e6330209acd01035e2cd409a81db187a36d468183c5194a096413441db9a020dfc09ac13503b6506c68141db826a45fc680801d035e2cd467d81f51ac20f5c1e28e670da230f46528c8f18f906be6808135003a005c03180a303fa2b0467d93b103f208840ed8769035e340c7338c7c83b7076c67d42219a020884134c37918f9088609a80a303fa018c9d881af80c604d438c8401002e2ecc13486dd139904d609a836d071e33040d782f3166906be00e806307c6) (ReplayFast.packedGroup 6 0x1e40f08437091e013433c867f0946177c07982e505760be20f1c063125e2ac42a0948b0ac901e601b802b0d9101860158241264e055c12082cb043a0184168848f02ae19e433f8241090a00dc12b852f0b4a29b403c8a7d014615cc1a04079830a19f4242856304d601e2030c1570cfa19fc120848503c645fc249858f00c20b2c16882b503da060c02f852f14da350a0f6c0c1053a08620f1c241264e055c33e8241090a0b2c15a81ed030608640f1829c8433058469f41e382ae0b2c0f1824083db055c16582b50cfa090424285bf0182078e10e87ca83af00bc99b41638412058a0e5c5170fed01e6000807904ce42ba02dd46100b60b02080d173039620d414b84410201072e03281be820b503c17f91731e3e3d74082805f0cfe09ac79181850566146c21e4105915a3c8a080d4e10cfa251c2d38f5f08de3d6c0808104838b272485741bf904206120d2c51f024e0b2a0c4c44300ed061677181bf17a212449ff81851d4e0a9c5e880fd031206940dfc46f1dbd069675381a51dca0c8c234842b1db6534414980c0834b3a9c28584691db603ec76e84d30e7a030485341899d4e06942858ee502ae03f40c48322834b061475d418988de10ac4568ede830b225473c416382a601b40c0414980fe09b4791410b81ba15bc0c2405d80ba04ea082c4cb0bce0226a49813080db05dc019c505014200cc044806d020902260ba84fb0066055c6b2810b09ca0824a4f8ea928be17bc91f94dd127234e2019c10b0a0a0284019858f1e4645fc74940338142141408581750066058c0a440338112042c27285950a0a13ec104806305da00ca0a4c089021614140ba820900c645fc3c68149008a243c84d414987ea034c3dc40898b1e028408584e50a0a13ec0a4808882c70fa47544149a5d60c3c1d44089814214140ba94c71d5100ce2138189011215ac3328032828f097414b94e1025f09ac9ba410b8b1e1414a63812f0a0a042c96881e480db01b40c1412f814205d475480a109f60c3ca4f410b81423c8a07cc2c70a4e28ac4b640ad82fe022a04ac64f2a3d015e04a805708ee02b409b40959856025457a80ad186603e40858c370d92156435486431079042e02b8477015a1f440a340f980ae11dc05680f9186e00443e4814681f3096c04a8af503e2015c0568c33013604ba02bcc290216052424680ad186630c417780f917ca1954447805681f303e404a8af481f3012c61880ad1866096c61b88fb0aa622844388643013611d422480f92229052612d809515ea07c4613804b186e02b461986432431042e0b181491852042c27f8c2c8217025457a820d091a10ac0568c3304b630c4a2488a50fbe22843f888a31116042a0b9c60903490526614825b012a2bd40f88163041a02b46198173029206966ce91b10ede0eaa0b9c0ad0c1230ca04ac063012902b60d2809515ea30c40568c370f2e05cc61381bf11f502b60d28c31012a2bd40e28c27015a05ca0e2cc3104b6012c1069239037f22943ef821904b5069624c816282e7160c04a8af504b6123c614809b0aa202f45f54163984e10146154149891a30c20a3c25b186630bc614837110ea230c0a384cd186d051e12d8c2f186630a41b88875113e12a4618887f0fc612540df8af4825f02f443d40959862058c61382ef04b6141c27f820d185a30ac3ce86d30b1a228c44f88a511c222443ef814706da05ac98c92af186e1a8404a812f029214d46174095812a51ec0f64149814607f4097920726dd051e0b18c27028e110c0fd4147812a058c6138507041a30c412d81491862058c6138507041a1e74177858d114a1f7c45088711146222c6158549012a13fc61686d3014607f412d8181285a051c60684e709d2013c256840d16c630bc93392c11b662f9461487cd186d058e12d8069186202b4177825b0b1a22943ef80e104b602745b140f984b6026c07c8c27081a30c4619825b05de05cc6148419185a058c42e41738d2615c20b1c6d318a2074414d40f99866182c618825b186610343d082ef00d2218a056c79d0f2e083402bcc370097141c00887a70a0a06945cf40118a0a012c35b86bd048a00dc3d387070022124c02b40118d6e1af412284ed01f21c6c05686bf02c6049c28381570ffa1cd438381c502e60b6400840f98e3603e427741c5a6ce1adc35e81cb048a07120e5c75509d906fe0f882e6829716040e540f18ba64082030c06101e104d63508346825b1e141b340cd83ae0d6205ac0a31609014e82f815680670bf4489402f81460c2200bc38503fa028c2608249002e196401b87a90d8e4ab425f401780a6005c01780a3049204ac001902a802f13040b580a304920e4c1c2800306da018c0fe867f0cf2345c00b83e51062052c0f18095016a150403a853317d600ca029c441001a43fa017c281001b04b429980a3001a0db403181fd005e0e3406687af072606940df802b160a07640c7867d02fe1c6c2808471009219e428a918304690126a7a8052805f018c09680a3001a00bc0d884a10596034c26c402f805e006c051806300060e140968533001a0db433e932302fe41c2017c0a3001a48bc01780630942012409684870b9901260bf80a3005e018c250812d0a6600341b6804908fe0552017c0a3001a0e5c03184a10cba04b405182cf160a0764017848b0c6604d45f642cf82a6)))) (q (q (ReplayFast.packedGroup 6 0xfc028833706b628b2028d4c9036a017201fc0050006114c260403d806e1d5c3aa844f001e163c0028457026d00de3ab80110eaa318c26580332836081c1274033800a1302018c00509024e642ae813680530f1c13e8ba5077a0f5c5c994e517c100965f08f4102d90086a7287ad071213aa00cc0050bd1005e0028136801b135c6f380c6800b00340128019221a000c002801713de19f48c78679043652b428980210856163c33f8bd50642067413a40258cfa005c002801902fe0812010c005002e00640bf867d040a00640128017000a463c2c7801902fe00340018679043628cc1b6817702a9003628380190e1e141400280170942061c006840705e2136200cc005002e45cc00c826d000a005c33e8ca88033018400280171489001633e80190042123c01b8005005200f401989cb002e288406081570cd60b2c4ad83ff055e037c17e862700f60a0c018880d0e0622e4325894922da27b40fd85f0807b049c00c848f0926001423d8019091e124c0108037002e060c0fd804b0ade0142019c0210032123c2f5402988fe0062010c0190926123c00280291762008400687f880530064247867d08fe00dc00b8a210032123c249800506da00a2010c36d004100a6012800d037a0b32010c02526450066014803d000a005c00c8499004a008401985330aa209f48b38a3880430e4c1b6822117762f645d080bd004201d2019c39306da364c5cc81db174a02f43ce8beb004306f48b380b48033001400c80211751006600c81eb0051006601b8029222e005c32f801908c216bc319805b068a3aa200cc65f006e445c00b800b0032257433e94611d51008625087b3222e0014224805f16f602fc5ac8291004200cca0f845f002614ba019c0170715008625091170cfa0a4432f8037007a008400b830111c6198c44294cd019e049409d816e805300cc02980210cfa055c3188499007a445c028867f299641fc07c802902e200fc0854053888600ca01fc337233604b408440338942141401b815728c212848bf87b30cfa005c0b18209006647042938ea903ca014a01ec06b007e12848bf800507fe00fc0358021007900fe221803f000a049c1ff403f8a0e0084002806b007e19f403886d1030a126400b827d03ea046c18b831f0f3a163445188e10e0209ac13b407180d6005c0c38053a9963c8a01fc67d00d6014c01f815680a70014010806b007e005c08d8053058a0ffc0c28071028e0852029c06b02c2014a035c02503d6197c88b806b11c618cc0c387750582032c22f81e100ee01e403983b101a101e688b802503d6197c03588e30c660b040f080770a2e062a03bc017016901ae318806b0f6a0fdc16282a9019a1604145808880d701ac164819922ce0342035c0e70595008601080031649014e129845104a100860108db92216176c0ab800b0c6217bc158855e80432bec88b8005002e0084250917f07150086030802100a3005c024c1491ef10086030867f09322c94a6580290ade012c010402982ae113c05181fd00a5001600b8049139a00a43d7800500c2055c02886311372447462f810280a3001401481570c620154024801700a224ea02ac5ef2216176c005831a805301240028029002e24ec33e805500c3110c01b4055802e01444e640298092005c002893b024e273411a9139223a20940ab85a700161cf42308c17091e060a002c049002e27340938049002e00140018029046a20942d3800b08c2123c23f8483182e017c4dc830080a3005c047829f05563b3413690748093445c247919718160664241895b09b200dc0ab403d806e005c0c282770cfa04ba01bc01700ca0acc03b817f006e45cc79181bf0876146c0828473038a017c1d3867f087900de093817f0116036406a8049006e2e840328ba503b60b7c0354037809205fc06a80d9006e0e043d2808b02b2019413e81b90aa2048a01bc17f01b2022c0248037007a01dc9e0837b070208349cd8fac807702e40724037824e449405684a1006e014401d82470a6100ee892805100aa0c0201bc65d06c1005e00b803b006e0acc99b80a7002d0126006803e806f110c00b40358ac2030a00bc67d002d00ae18582c08003296c000826b04be02ca00bc0610092018401583850726000c0128037091e126401a807917da15bc26c801712be3044512915b27ae296c135800080f3126401b80ab00f100d624c806100de00ac00182fd004a00dc0798f011d363ac415385d1006a08bc3ff87ed02b6068406e8efa83430184012802b01e601bc74d80031d6200d478085d105fa0a9c11787ff0fda056c24c80370add056e0018eb1006a0bf40ce801703420ca476940f38932123c030802b070a0e4c0018025006e03cc12f80ab00f22fb42b784d9002e257c6088a2522b64f5c059c4691d7901e6030802b000601e48da40ab8a66037405580b281e7018401580031d661714030802b000601bc744842b05fa13fc8268ead025609241428d6880f3018401583850726009401b824105a200e400b4049801a0902015c24100c205ac0bb8079004a00dc006848f09fe078c01584d90b9a063c31c815a805700dc030817702d60034247802509fe078c031817d08ce01e41b685410a6600ac985936322b629b42d3823b0cfe0d5c024402b80c20034031803702ee15042b2816b004a00ac1cb817d08ce) (ReplayFast.packedGroup 6 0xfe4067835b221a0a2c0dd40418082015a02ec51b00f9015e4ad89cc8083015c043913300820b44120803f2372150401983f907ee26840a5813080af021c8998041048206c428d81b7007e00cc1fc824e80a71da405094b70466014a01bc0a1005f00dc8a380430466169412c802f04e6029440780a904ae0ebc040877f05820692017c0370466013412c91470b4a010c0c48201031a114c3078777034a1d740174037848210842c780370482063402b84d8806f09040c68037007e114c3b9821f075d015e0d280d3002d014e364803f9afa0d0400340378e6e1eb43ad8241002a4a52016c259000f00b400e800700ba1234029805705b6083401b8793005a00fc06a808b188602f43298cd300c62be202ec00700a6015c16d820d005a30e4303803f01aa01a40318af9011615da01bc065005b001c2818037000e014c02b82db005a1aa406a86c9298e01cc05390ea806f00b4003805300ae0b6c10680370c0e1aa406a86c9007e01a4a638f030b1e03fc0a28d62805b00b40038037007e03540658b0303e20c6404b9290806f001c031800700a6015c16d80d5006e1aa436480610ab20174281800700a6015c16d836b00e6439a02ec00700a6015c8bf800700c2035401b805300ae083c3db8389078a01742b68d6d291a064c0cd941503d1019600380d518a5014e00380d507e6018c4c0403f800e00fc16d80d500c60b4a01fc065041a014c00380d504c6019c02b80dd00ae351410680530c12019400380d504c600fc3a588ce80cf18248bf836d0ea21d3c70b8f3a80cb0834029860900ca0834029800701aa098c321917f06da19bc46388c511c222d43a387530d4609a2032c057041a001c06a8263005a07cc13486a9007f015c029800701aa098c3ca80b0805b018c003c02d000e2da2016c02d000e00fc03382290b1622ac425806500ae0ffc44d4065800e00fc11481f9005a4d9c10686092886019406f819680cf152401f403b80ce00ea032c02d000e00fc0b9822880bf1b541bc8609148100b6055800780661fec0038053013a00fc0fc879d005a01841ec8551006e48445f591052836228c0e8836d071220bc02f83c10daa045c02e833104dd00b63ce805303f2028c91c88a3114a20bc47087df01c2038c03281d1045a017c36a8379022e1c02003c647000e14cc0168e650126063c29c402d813619bc46688a7118e238400385330ec21a84025820d005a00fc3d094430dfe3cf422181a702f1026e0258609041900b60038533007e00b402587610d42026c039824d0d420834a21803e8137012c10686070cde231c46688e1114e1bfc8d8827b06da07bc1fe8056805b026c01f82630196022410686071935001e01f809b000e098c025872b0419001e3d081f90b16547ca5a809d220a228c44f88a1115649cc3b7876d0ca619443278beb1122205c43881cf03a202dc05c802d08ea10cc2e480e701ca144422a8a0710de1f1c05d87e505ba001c34640e581ca1154503885b0f8e213c3f284b70815039e10982170559039625d884f081612d425987c4800f172421980e5017609ac15682170736001c073845510d6216c459884f01e21d0408940e78a2212ec46980f081cb21bc46d845501e2144205dc815050e09ac156409b807e191493888a511820f3c02b8f3b0ff500fe019803f17d24d9c073403f81ca31845b7809b06da00fc1218655017623741e191e71186307c57e916108a606348bd8773187d039e5b780e518c2026c1b6811f040e054c8ac877511e20aec1e18c1f125e0f6457e40e58136037e1b6941a81372dbc019803f0c8e026c1ca820d007e1e6c304838918263cec46388e11c55026e06f80e5013603f40c2803f048601a461d822d0a0e13fc609820d18aa31343cd860925b6239c44684d30e4d037e0728185007e090c02b889b00d2106c42e8c3a8137090c01f809b00ae226c06f841b0419026e01f80df041a1e6c0518afd01ce090c10384ff18aa1b4c30481650e022394460822722a2311c5f480d30d9e19949ba809b0201039e12180e5030a01a461d40e58886006206fc0df0096318206fc0a315fa4d9c1e8805681bb018c0f940d98d46043a06bd367298d03562c780d525a200ca06ad28100661254120804b06d6165c8bf817702fe1a2c3b087d10ad608b42119071032901460948050807b182429140318062026401e40d19cf602d601980b5001e035205ac7ad0c2e4ca4068828b0169035694393b9027a1eb4100890705160702068c7ad027a185c0ae40cf800626e2066c0cb0c8a0012065c0330193032462080c319fe018c59c83d3176d032606192d119fd031e3db84528187160c00c40c1871e17aa05fd41b0065001600280f681670014147401d800a0072056c0051a5902ae00280d6814f00140ff4097800a03a2047c0050605022e00280c881130014277407b800a0bda03cc005083d01de00292a880eb00146ec4073800a3732038c0050afd01ae0028dc880c3001457f405f800a305202ec0051841016e0028b4880a700140bd4051800a05a201fc00518b900f60028142806f00146324031800a2d3a008c0051a51003e2c780050982001409b848308fe003c018875728360fdc008835502ce025a008c00506520a340b391e0801f00143ab8755089e00dc0078031085e0984008803d002a15d424a813708b6)) (q (ReplayFast.packedGroup 6 0xc6283801109fe00c43d694e50e6e54743308682806300940088037000613fc0048e7b0b064a7c2b7890d09863c8c0bb894d00ee0b0c7bd402580220db4103800b088645640128035008205940219289003604cc342804503c2064401840438082002400185830022506c27f890d01b6002c10391590eea23c401b81190a1a273469183a1000e3fb40a082e3002d0106008820722b21ddc3b980030b06110c00991c112de04ac1d7809100f500d61b6941b00124c22012c011006e110c2858024806310dc192402b87f2071a008c1a50062000c2c18016800700d41ec8011006a140c0d2844300060f049b38cb08007010c04c80370056000c020402b806e002c1f089cd24960a2428593670d0e34aa001c00b000600aa021c1ab00960452008c01107b200d2015c0b31375004601a8503005600446da80408057182401a8503034a0f4c0038db5022a02640f880431a0e00ac0274043871e002c2218e390882010a027c2271a0d00d628184ff0012002c2218b430a0e2d2c59e803506da0dfc1bc8007161a36d4116825923b22d34050832f12c6036201ac00900b618243cd92db11ce237c446882d009e00d4a0d8b4c806b191435180350a1642ca027c38f0712001c586935d244a013c58b82d5291a2d12015c0bd24a1009600581d31ab5002603c8009004a110c1c781fa804b002403e8079004a27340d282b70572028c73d80830055009600480070402317c11a944b0b4e16a404181d90ef616ac0338106801301740408007034a009401b80a1040201f40298009056e0ae4042829509ba18d40e5400980ba001c0d28009088600dc01280a100160a14788850b26ce01c4764405d834a00242218025071e028402e803e81030fe4029407d80f202d406a807280f300240d24073834a015e17a8016806300240058e39232e0bd2012c009112a0bd4026803322fe005a004c0330062002437894c70c1a17ac0bf802500ae000c02684b9221a001c6398e12806300c403980cc80ab0e3c003403180121bc4a6380050062001c02a8609044a42bc81984b9221a384a039c0d50031015600486f1298e002c35a81891d8900c600486f10066531c00580251c724b442504025804a00c41b68043801600d475d82ab1376010c04281d6804b0024378800b00660094a768b730a1100960198031056e009426c838f02ee02340f3800700aa53d4039801880ab001c0198c5f0d0e0d741ea80ca804b00cc01882b7283601e403e8055004a2a8a03ec207013e028401b8061035a00fa03cc0332836081c01882b700f2027c05080370c9a018203cc05504662a8a020c3d3000d009615c9147010a00dc4d8802480630adc0ba853103be07540bf81890016018417083690eea456401940258016169c11881a880270c4c009400980664d9c004803280370ce48778006801300940bf802507f20fdc375807d003644340268003097208d441281a50dca001c2d2800906ba10946b880d306a9006e00d86eb0016020415582411109006e01880250dd601f400d83890146001c041804109724b8c1ae4041804a018c1c480310dd601e4838403182fe009600581a5004a1da401880a3010607740c482b301fe128471c8e61052a168c2db82fb18220102018c0c7004b45fc0d294c70016506c01880351d76128471c80a5004a26ea018d4c70016062415983a7226a0bfc012c0310c8a0092041c037128901f6041801900660b6c03e80d5019a531c01a4083803201f401982db01aa03340058189298e0e9a03ec01901aa032c019838f00f9020600580d727ad01f61ea800680ab0624066803580163b14775400b801600d402a89cc80e703541f5400b801600cc10787b706ca0bac01a917f097203b40018107000e019e09a8203026a0c8478540658576374202ac2b50349002e02a85f900b20954005807a80ab002c00b9115034900d601a8033071e00d40d282bb00aa00cc15e800b00ca0e5403382730ad6095a033c06300f5019601a83890065018619b80eb000d00d60198055006a03d402ec2410402028401b896f034608b402981ad04f1015e5308433168e41d414c905680ab00d401981a5014200dc15e82bb0055010619e810d000d00ae01f83f907ee00aa01ac033040e069415d8033006e451c2d485a51c8608cc02187e9008200d404180a929f6092432b84f6806b1fa411981a505760af48a385a51c860bac01a860e8083069415d82bd228e1694721823300861fa417582d1136e095c01ac57b049100ae26e8035000d004e12480068017002c4ad8033034a0af415d801309720fe44e6808704820b444d0802b00ba1672009c013034a0aec019800b12b6010462f85dd25fa0cb4004941b12be30441528256808327347248241014200dc0298201066e25840d64013802600cc005895b0e36082c4e6401380660c34005916d00c1002e02081a5057a002c02a808e801701040058825000600cc43480410066002c4128003112a256c49d8107046e169c2d28057034a0aec3ba83fb0026092c08e9248802700cc3d6830d07f622544ad82570c1e004c26584631ada3de437b8b1a801701040d282bb006606244ad80090016011403283fb00ce26e412b82490b5e3ffc3484067845a00ca032c041008a00cc030c189045a081c067915880af01040c481fb006608040d282bd009a) (q (ReplayFast.packedGroup 6 0x4001807900030004002850300110016019917f0003001c019800b044202ac002800104721da413e800d03720dfc30480ef047900360058001009608e2005c0070066022400c800b01560014013844309fe08b47348021001a512445188e1001e1da413e81290039003e00b80aa801b00cc5ed8bc10ed204a413e40098dd60022005c007000300cc0008443000a009c04487450016081c00d8181099e004c2d4801e800302240558005007e531c03a8bb500120dfc01e80af0001002e0198005004e110c00d822d047e39a400640058066015400240079b020022002c03322fe014c002808906d500160198011001e02ac00a8089000a08e40dc8609000e06bc1bc85ec800b00d4055944911462384003800509fe002c00bcbe100be2e12005c0ab04e202aca2488a5118200940fc87df0076228c417888b0f4218242ff800b12fe2e0c5e6854b029a1c9c92686db022e12c471084150c76025200ac00f002a3aec0858033042a005c02880a3029e008a00ac4430185003e019801101562f6c3ca800f011200d45ec8bb10c1213fc5e08bc90d461b4c37c88e7111a001c5bf83790e4e42c425682bf29e5001e01982070312001c116877506c9003e01980ab011200d45ec8bb10c12110c000837916fe00b400a8b8e800f0624116800f000d009e17e802880430bf4027401f85fa166a00dc2fd1cf5005e10e81a4800f286c003401592c2001a008cdb5000d003e195800680030004809400d8002405a004c00900b600ca004c033001200c4007804d001a0044025807905fa028c1c4894525c6317c03a813e801f00240198031001a004403c804b0146003c03a801509c100460068009006600c417e80c907aa0144062400f85fa4ca401094f4801b00340048018801b00cc004803101aa032403c83d704f9002e5a080aa8013110c00584b9001a002401882fd005200cc005804d03b2251417e802907ee0e24326802e801b00c417e80330056002e01882fd00520024007800d10be0054005400d85fa00a4006400f80620bf4014800f0066002401394f5115e016472a85cd00020344714400f80620bf4014803307ee0024685800f00361c6c24d8017003e004200dc1d9128a0bf4a7a83890c99003e17e80290386009ca7a871b10be126c00780728013090401b84b906da00c400484ff0a06141c17e8029003600bc09584fd003b007413e8bc5177e2f040fa8e2e806f00cc01882fd0052011c01882fd0052006c0b58389007204ac00681cd25e652ec21b803680730bf4014800a806f0354007875505e6159a017c13f068e1b5c19081111a310036000804104fe003413283211f09002e00084e11d4a0c1c005401b80620bf400d80290066009c017802b29e900be1fc817d0e361b243aa83890e360a8c27f8042803700cc01882fd003600ae1c489b8803700c417e80290066009ca7a871b00620bf40148033004e53d427f801a804f0a8415d82bd0055006e1c483f70f121cfc457802702424ee46b584228023011c7c3400b9d1209947c240018016000401782230a16006a005c037000200bc1118060800300cc0248007072201241b5800b007e0004019800707060fdc01780370492004416881f70071004602b8223040a004400785a11822132c3074037806e0284008400180ba015c11193d710e60004237852d236a011407d84d305d2156c77a405d80ae088c02e93d680930bf401480488023015c00840318062001a024c02f29ee0124285826b1b2d01260178057063a0c14747402f805e1bac220802e8017002c02b8223039100be0d28057005e0124003803307ee0fe4031806521f608ac15e8b2080cb001c18e845900ca0112031c049000e0c74017805704460d4c9eb804500de01762398884808b015c1118044809300c4017c05d006601241978695034a015c11189d31bca081c116814f02a245640118773005e011c1f840498446015c1a080a1006e012202ec02900b90116022826b126501760038311063a03f202dc395007d015e019817f088617aa029c00900f101460518082809f00a407e40459f263e7c12e8e9a806f00dc2818029028204e46a58db5059608447f694c900ad00de051858f006e00fc025856e806f00cc2c780291b6a4d9c002c0cb000a01e45da8075033e2eac01b8bb0805300a40368018805305dc05f802880870af434140298a0e00240508177014639ec0cb800700860dfc01440439ec211cc859403f807e00d4031831f007e00d403180d5085601e402181b904fa02b43524043885601e4055403f806a018c06a842b298e1834019803f25a2001c1bf806b003a1b24858817f02ee3c0c409806900a100fe01a8063085601e413e804500d200d42158079007e001c1bf804309f603545e782d711ce1f846c4403f807e00ca022c033006a10ac03c92d101aa08e4021c3d7000d010622c8d2e807f10ac06040378d46510a011c023007d00d6215801880630e3c01940258c0a19043374023a84e0182008cf7904d601fa004c033000713fc0088037040e141c0128003139a027c1fc81a5071e05dc1c482b70572001c26c84dd03661a0a001c025040e004401b800b088600c41c7893b22b2000c0b2849d008a04e434281330046078421b8a1c80070044018838f0886081c8ac8773160e36d400185830012004c020812b02bd) (ReplayFast.packedGroup 0 0x66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33219 : (runProg 6 (evenMask 217) (s33219,get4 s33219 0) p33219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6417 := (m.poolC false [24, 36] [30] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h34 h38 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33219 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R Z7200 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z4512,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2656 20),(R Z6342 u118 118),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3697,Z7606,(R u65 Z221 65)⟩,⟨Z1045,(R Z4786 u86 86),Z1045,Z1045⟩,⟨(R u104 Z2006 104),Z5616,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,Z6727,Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3992,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1291,Z5113,Z1291,Z1291⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5786,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3096 u44 44),(R Z6881 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4306 u86 86),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u20 Z1412 20),(R Z5349 u86 86),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6088,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),Z7035,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,Z7268,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4560,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1812,Z5529,Z1812,Z1812⟩,⟨(R Z2699 u84 84),Z6446,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u38 Z267 38),Z3759,(R Z7665 u118 118),(R u38 Z267 38)⟩,⟨(R u30 Z1085 30),Z4823,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5665 u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2965,Z6748,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),Z4042,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1307 30),(R Z5141 u106 106),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2338,Z5860,Z2338,Z2338⟩,⟨(R u108 Z3116 108),Z6908,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u30 Z683 30),Z4356,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1490,(R Z5369 u86 86),Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6136,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z7066 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,Z7326,(R u65 Z66 65)⟩,⟨(R u20 Z924 20),(R Z4660 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5550,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2764,Z6590,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z320 15),Z3823,(R Z7794 u118 118),(R u15 Z320 15)⟩,⟨Z1181,Z4865,Z1181,Z1181⟩,⟨Z2128,Z5714,Z2128,Z2128⟩,⟨Z3006,Z6775,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z499 76),(R Z4164 u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1340 u94 94),(R Z5177 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2355,Z5978,Z2355,Z2355⟩,⟨(R u127 Z3166 127),Z6942,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4410,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1508 30),(R (R Z5399 u86 86) u106 106),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2540 113),Z6186,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R Z7116 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,Z7414,(R u65 Z130 65)⟩,⟨(R u20 Z978 20),Z4720,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1920 u102 102),Z5583,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6696 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3860,Z7841,(R (R Z376 u24 24) u40 40)⟩,⟨Z1259,(R (R Z5081 u86 86) u106 106),Z1259,Z1259⟩,⟨Z2204,Z5750,Z2204,Z2204⟩,⟨(R u127 Z3050 127),Z6826,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4270 u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1383,(R Z5328 u86 86),Z1383,Z1383⟩,⟨Z2384,Z6030,Z2384,Z2384⟩,⟨(R (R Z3228 u94 94) u118 118),Z6981,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z748 79),Z4462,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1553,(R Z5417 u86 86),Z1553,Z1553⟩,⟨Z2594,Z6248,Z2594,Z2594⟩,⟨Z3397,(R Z7170 u118 118),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3514,Z7224,(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4528 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 (R u34 Z1730 34) 38),(R Z5493 u106 106),(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨(R u20 Z2665 20),Z6404,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,Z7611,(R u65 Z232 65)⟩,⟨Z1063,(R (R Z4792 u86 86) u106 106),Z1063,Z1063⟩,⟨(R u104 Z2013 104),Z5640,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2930 49),Z6731,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4000,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1295 30),Z5117,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5840 u106 106),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3101,Z6886,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z645 79),Z4314,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u76 Z1426 76),(R Z5353 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2477 u44 44),(R Z6096 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3259 127),Z7040,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,Z7280,(R u1 Z37 1)⟩,⟨(R u20 Z877 20),Z4576,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1817,Z5534,Z1817,Z1817⟩,⟨(R u49 Z2713 49),Z6462,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3763,Z7682,(R Z294 u86 86)⟩,⟨Z1095,Z4834,Z1095,Z1095⟩,⟨(R u104 Z2081 104),Z5671,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2984,Z6755,Z2984,Z2984⟩⟩,⟨⟨Z478,Z4130,Z478,Z478⟩,⟨Z1318,Z5147,Z1318,Z1318⟩,⟨Z2342,Z5870,Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z6914,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u30 Z691 30),Z4368,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1494 u94 94),(R Z5374 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),Z6156,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z7079,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z7331,Z88⟩,⟨Z937,(R Z4672 u106 106),Z937,Z937⟩,⟨Z1871,Z5564,Z1871,Z1871⟩,⟨(R u38 Z2773 38),Z6616,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3829,(R Z7806 u118 118),(R u79 Z335 79)⟩,⟨(R u88 Z1228 88),(R Z4886 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2134 u106 106),(R Z5733 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3014 u106 106),Z6784,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4180,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1356,Z5187,Z1356,Z1356⟩,⟨(R u38 Z2359 38),Z5994,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u30 Z3190 30),Z6963,(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R u15 Z727 15),Z4422,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u30 Z1512 30),(R Z5404 u86 86),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6202,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3327,Z7146,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3661,Z7458,(R u20 Z160 20)⟩,⟨(R u20 Z985 20),(R Z4752 u86 86),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5587,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨Z2855,Z6706,Z2855,Z2855⟩⟩,⟨⟨Z380,Z3864,(R Z7851 u118 118),Z380⟩,⟨Z1265,(R Z5085 u86 86),Z1265,Z1265⟩,⟨(R Z2214 u44 44),Z5766,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6854 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4282 u86 86),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1392,(R (R Z5333 u86 86) u106 106),Z1392,Z1392⟩,⟨(R Z2397 u106 106),Z6038,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3234 63),Z7010,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4472,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5427,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),Z6280,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3415,Z7175,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,Z7234,(R u65 Z23 65)⟩,⟨Z811,Z4538,Z811,Z811⟩,⟨(R Z1786 u33 33),(R Z5514 u106 106),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2678,Z6418,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R Z7628 u118 118),(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),(R Z4798 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2063 104),Z5653,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2943 113),Z6736,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4008,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 Z1299 30),Z5127,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2318,(R Z5845 u106 106),Z2318,Z2318⟩,⟨Z3108,Z6895,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),Z4324,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1433,(R Z5360 u86 86),Z1433,Z1433⟩,⟨(R u108 Z2492 108),Z6104,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3264,Z7047,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3577,Z7289,(R u1 Z41 1)⟩,⟨Z910,(R Z4624 u106 106),Z910,Z910⟩,⟨Z1828,Z5538,Z1828,Z1828⟩,⟨(R u113 Z2739 113),Z6480,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3771,Z7686,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),Z4848,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2086,Z5703,Z2086,Z2086⟩,⟨Z2989,Z6761,Z2989,Z2989⟩⟩,⟨⟨(R Z483 u12 12),Z4138,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1328,Z5152,Z1328,Z1328⟩,⟨Z2347,Z5895,Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z6919,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z706,Z4376,Z706,Z706⟩,⟨Z1499,(R Z5378 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6163 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),Z7099,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,Z7367,(R u65 Z115 65)⟩,⟨(R Z964 u84 84),Z4688,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1881 38),(R Z5570 u106 106),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u63 Z2811 63),(R Z6624 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3837,Z7814,(R u79 Z344 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4903,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u34 Z2144 34),(R Z5737 u106 106),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3018,Z6812,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4254 u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1366,Z5191,Z1366,Z1366⟩,⟨(R u38 Z2363 38),Z6006,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u30 Z3197 30),(R Z6969 u118 118),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z735 15),Z4440,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u30 Z1516 30),(R Z5408 u86 86),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2548 49),Z6222,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,Z7151,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3672,(R Z7484 u118 118),(R u76 Z178 76)⟩,⟨(R (R u20 Z996 20) u24 24),Z4757,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z5597,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6714,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3875,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1274,(R Z5095 u106 106),Z1274,Z1274⟩,⟨(R u108 Z2223 108),(R Z5771 u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3071,Z6862,Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4292 u86 86),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u20 Z1396 20),(R Z5337 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2401,Z6050,Z2401,Z2401⟩,⟨(R u63 Z3247 63),Z7015,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4496,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5443,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6298,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z7185,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,Z7257,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4546,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1796,Z5521,Z1796,Z1796⟩,⟨(R Z2695 u84 84),Z6436,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z261,Z3739,(R Z7632 u118 118),Z261⟩,⟨(R u30 Z1081 30),Z4815,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u104 Z2073 104),Z5660,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2953 113),Z6744,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4028,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1303,Z5135,Z1303,Z1303⟩,⟨Z2328,(R Z5849 u106 106),Z2328,Z2328⟩,⟨Z3112,Z6900,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z660 79),Z4340,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1447,(R Z5365 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6118,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7055,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3598,Z7294,(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z914 u84 84),Z4640,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1850 104),(R Z5544 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2750 u118 118),Z6492,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3810,Z7773,(R u15 Z305 15)⟩,⟨(R u88 Z1159 88),Z4853,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2095,Z5709,Z2095,Z2095⟩,⟨Z2995,Z6766,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z488 76),Z4146,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1336 u94 94),Z5156,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2351,Z5962,Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z6933,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z715,(R Z4396 u106 106),Z715,Z715⟩,⟨(R u30 Z1504 30),(R (R Z5390 u86 86) u106 106),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2535 113),Z6172,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3316,Z7110,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z7392,(R u65 Z126 65)⟩,⟨Z969,Z4704,Z969,Z969⟩,⟨Z1912,Z5577,Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R Z6666 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z354,Z3848,Z7837,Z354⟩,⟨Z1247,(R Z5076 u86 86),Z1247,Z1247⟩,⟨(R u34 Z2154 34),Z5746,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u63 Z3036 63),Z6820,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4262 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1375,(R Z5317 u86 86),Z1375,Z1375⟩,⟨Z2367,(R Z6022 u118 118),Z2367,Z2367⟩,⟨(R Z3224 u118 118),Z6976,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),Z4454,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u30 Z1520 30),(R Z5413 u86 86),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2569 113),Z6232,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,Z7162,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z194,Z3683,(R Z7488 u118 118),Z194⟩,⟨Z1027,Z4765,Z1027,Z1027⟩,⟨Z1989,Z5606,Z1989,Z1989⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6719,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),Z3884,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1286,(R Z5108 u106 106),Z1286,Z1286⟩,⟨(R u108 Z2274 108),Z5782,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3092 u44 44),Z6873,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4300 u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u20 Z1403 20),(R Z5341 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6068,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),Z7031,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4504,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u88 Z1650 88),Z5460,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2636 113),Z6326,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,Z7193,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3508,Z7201,(R u1 Z9 1)⟩,⟨(R u79 Z788 79),Z4516,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5490 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u20 Z2657 20),(R Z6344 u118 118),(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3704,Z7608,(R u65 Z225 65)⟩,⟨Z1046,(R Z4787 u86 86),Z1046,Z1046⟩,⟨(R u104 Z2007 104),(R Z5635 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),Z6728,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z3994,Z406,Z406⟩,⟨Z1292,Z5114,Z1292,Z1292⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5787,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R Z3097 u44 44),Z6882,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z618,(R Z4308 u86 86),Z618,Z618⟩,⟨Z1421,(R Z5350 u86 86),Z1421,Z1421⟩,⟨Z2454,Z6090,Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R Z7036 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,Z7269,(R u65 Z34 65)⟩,⟨Z864,(R Z4564 u106 106),Z864,Z864⟩,⟨Z1813,Z5530,Z1813,Z1813⟩,⟨Z2700,Z6448,Z2700,Z2700⟩⟩,⟨⟨Z268,Z3760,Z7675,Z268⟩,⟨Z1086,Z4824,Z1086,Z1086⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5668,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2977,Z6749,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1308,Z5144,Z1308,Z1308⟩,⟨Z2339,Z5865,Z2339,Z2339⟩,⟨(R u108 Z3117 108),Z6909,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u30 Z688 30),Z4360,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1491,(R Z5370 u86 86),Z1491,Z1491⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6138,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3273 63),Z7067,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,Z7328,(R u65 Z67 65)⟩,⟨(R u20 Z926 20),(R Z4662 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5559 u106 106),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u38 Z2767 38),(R Z6594 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3826,Z7795,(R u79 Z328 79)⟩,⟨(R u88 Z1216 88),Z4866,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2130 u106 106),Z5715,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3009,Z6776,Z3009,Z3009⟩⟩,⟨⟨Z502,Z4168,Z502,Z502⟩,⟨Z1341,Z5179,Z1341,Z1341⟩,⟨(R u38 Z2356 38),Z5980,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3175,Z6943,Z3175,Z3175⟩⟩,⟨⟨(R Z722 u94 94),Z4412,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1509 30),(R (R Z5400 u86 86) u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2541,Z6188,Z2541,Z2541⟩,⟨Z3324,Z7117,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3656,Z7420,Z139⟩,⟨(R u20 Z979 20),Z4724,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1922 u102 102),Z5584,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z6700,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3861,(R Z7842 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1260,(R Z5082 u86 86),Z1260,Z1260⟩,⟨(R Z2210 u44 44),Z5751,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6827 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4272 u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1388,(R Z5329 u86 86),Z1388,Z1388⟩,⟨Z2390,Z6032,Z2390,Z2390⟩,⟨(R (R Z3229 u94 94) u118 118),Z7006,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z749 79),Z4466,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5419,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),Z6260,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,Z7171,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3515,Z7226,(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z4532,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5509,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u20 Z2666 20),Z6414,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,Z7620,(R u65 Z233 65)⟩,⟨Z1064,(R Z4795 u86 86),Z1064,Z1064⟩,⟨Z2029,Z5648,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6732,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4002,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1296,(R Z5120 u106 106),Z1296,Z1296⟩,⟨Z2295,(R Z5841 u106 106),Z2295,Z2295⟩,⟨(R u108 Z3105 108),Z6888,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4316,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1427,(R (R Z5356 u86 86) u106 106),Z1427,Z1427⟩,⟨(R Z2478 u40 40),Z6098,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3260 127),Z7041,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,Z7282,(R u1 Z38 1)⟩,⟨(R u20 Z878 20),Z4580,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1818,(R Z5535 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2718 49),Z6464,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3764,(R Z7683 u118 118),(R Z295 u102 102)⟩,⟨(R u30 Z1096 30),Z4836,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5690 u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2986,Z6756,Z2986,Z2986⟩⟩,⟨⟨(R Z480 u12 12),Z4132,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1322,Z5149,Z1322,Z1322⟩,⟨Z2343,Z5871,Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R Z6915 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z693,Z4370,Z693,Z693⟩,⟨(R Z1495 u94 94),(R (R Z5375 u86 86) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),Z6158,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),(R Z7080 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z7339,(R u1 Z91 1)⟩,⟨Z960,Z4676,Z960,Z960⟩,⟨(R u38 Z1873 38),(R Z5567 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2775,Z6618,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z340 79),Z3830,Z7807,(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4899,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2135,(R Z5734 u106 106),Z2135,Z2135⟩,⟨(R Z3015 u106 106),Z6790,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z529 15),Z4184,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1362,Z5188,Z1362,Z1362⟩,⟨Z2360,Z5996,Z2360,Z2360⟩,⟨Z3194,Z6965,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),Z4424,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u30 Z1513 30),(R Z5405 u86 86),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2545 49),Z6210,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3335,Z7148,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3666,(R Z7459 u118 118),(R Z163 u12 12)⟩,⟨(R u20 Z986 20),Z4754,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z5591 u106 106),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2859,(R Z6710 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z382 88),Z3866,(R Z7852 u118 118),(R u88 Z382 88)⟩,⟨Z1267,(R Z5086 u86 86),Z1267,Z1267⟩,⟨(R u108 Z2217 108),Z5767,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3062 127),Z6855,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4284 u86 86),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1393,(R Z5334 u86 86),Z1393,Z1393⟩,⟨(R Z2398 u102 102),Z6040,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3237 63),Z7012,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4476,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5429,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6286 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,Z7176,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,Z7235,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4540,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1787 u33 33),Z5517,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2684,Z6426,Z2684,Z2684⟩⟩,⟨⟨Z244,Z3735,Z7629,Z244⟩,⟨(R Z1072 u86 86),Z4802,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2064 104),(R Z5656 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2946 113),Z6739,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z429,Z4012,Z429,Z429⟩,⟨(R u30 Z1300 30),Z5128,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2319,(R Z5846 u106 106),Z2319,Z2319⟩,⟨(R u108 Z3109 108),Z6897,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4326,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u76 Z1436 76),(R Z5361 u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u104 Z2495 104),Z6108,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3265 63),Z7050,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3578,(R Z7290 u118 118),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z911 u84 84) u86 86),Z4628,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u34 Z1834 34),Z5539,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2743 113),Z6482,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3773,(R Z7687 u118 118),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),Z4849,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2089,Z5704,Z2089,Z2089⟩,⟨Z2990,(R Z6762 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z484,Z4140,Z484,Z484⟩,⟨Z1329,Z5153,Z1329,Z1329⟩,⟨Z2348,Z5956,Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z6920,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z708,Z4378,Z708,Z708⟩,⟨(R u30 Z1501 30),(R Z5379 u86 86),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2532 113),(R Z6164 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),Z7104,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R Z7375 u118 118),(R u65 Z116 65)⟩,⟨(R Z965 u84 84),Z4692,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1885,(R Z5571 u106 106),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6626,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R Z7815 u118 118),(R u79 Z346 79)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5073 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u34 Z2145 34),Z5739,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u63 Z3024 63),Z6815,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4256 u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1369,Z5192,Z1369,Z1369⟩,⟨Z2364,Z6008,Z2364,Z2364⟩,⟨Z3198,Z6970,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z741 15),Z4446,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u30 Z1517 30),(R Z5409 u86 86),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6226 u118 118),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3359,Z7159,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3679,Z7485,(R u76 Z182 76)⟩,⟨Z1023,Z4758,Z1023,Z1023⟩,⟨(R u38 (R u34 Z1943 34) 38),Z5598,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6715,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z390,Z3880,Z390,Z390⟩,⟨Z1282,Z5103,Z1282,Z1282⟩,⟨(R u108 Z2224 108),(R Z5772 u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3073,Z6870,Z3073,Z3073⟩⟩,⟨⟨(R u76 Z605 76),(R Z4294 u86 86),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1398,(R Z5338 u86 86),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6052,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),Z7023,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4498,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1606,(R Z5447 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z6302,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z7186 u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3539,Z7262,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4548,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1798,Z5522,Z1798,Z1798⟩,⟨(R Z2696 u84 84),Z6438,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u38 Z262 38),Z3741,Z7657,(R u38 Z262 38)⟩,⟨Z1082,Z4816,Z1082,Z1082⟩,⟨(R u104 Z2074 104),Z5661,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2955 113),Z6745,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4032,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z5136,Z1304,Z1304⟩,⟨Z2329,(R Z5850 u106 106),Z2329,Z2329⟩,⟨(R u108 Z3113 108),Z6901,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z669,(R Z4344 u106 106),Z669,Z669⟩,⟨(R u30 Z1452 30),(R (R Z5366 u86 86) u106 106),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2511 49),Z6120,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7062,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3601,Z7304,(R u65 Z62 65)⟩,⟨(R Z915 u86 86),Z4644,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 Z1851 104),Z5547,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2755,Z6572,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z308 15),Z3813,Z7791,(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),Z4855,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2102,(R Z5710 u106 106),Z2102,Z2102⟩,⟨Z2998,Z6767,Z2998,Z2998⟩⟩,⟨⟨Z491,Z4148,Z491,Z491⟩,⟨(R Z1337 u94 94),(R Z5173 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2352,Z5964,Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z6934,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4400,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1505 30),(R Z5393 u86 86),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 Z2536 113),Z6174,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z7112,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,Z7394,(R u65 Z127 65)⟩,⟨(R u20 Z972 20),Z4708,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1913,Z5579,Z1913,Z1913⟩,⟨(R u127 Z2837 127),(R Z6668 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z364,Z3849,(R Z7838 u118 118),Z364⟩,⟨Z1248,(R Z5077 u86 86),Z1248,Z1248⟩,⟨(R u34 Z2156 34),Z5747,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u63 Z3037 63),Z6821,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4264 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1376,(R (R Z5320 u86 86) u106 106),Z1376,Z1376⟩,⟨(R u38 Z2368 38),(R Z6024 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6978,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4456,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u30 Z1521 30),(R Z5414 u86 86),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u113 Z2571 113),Z6236,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3393,Z7167,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3684,Z7577,(R u1 Z200 1)⟩,⟨Z1037,Z4766,Z1037,Z1037⟩,⟨(R Z2001 u40 40),(R Z5610 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2903 88),Z6722,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 Z394 104),Z3885,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1287,Z5110,Z1287,Z1287⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5783,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3093,Z6878,Z3093,Z3093⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4302 u86 86),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u20 Z1405 20),(R Z5342 u86 86),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6070,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7032 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4506,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u88 Z1652 88),(R Z5466 u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2645,Z6334,Z2645,Z2645⟩,⟨Z3491,Z7196,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3510,Z7215,(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4522,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5491 u106 106),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u20 Z2660 20),Z6346,(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3710,Z7609,(R u65 Z226 65)⟩,⟨Z1048,(R Z4788 u86 86),Z1048,Z1048⟩,⟨(R u104 Z2009 104),(R Z5636 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),(R Z6729 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3996,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1293 30),Z5115,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5788,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3099,(R Z6883 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),(R Z4310 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u76 Z1423 76),(R Z5351 u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6092,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),Z7037,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3557,(R Z7270 u118 118),Z35⟩,⟨(R u20 Z875 20),Z4568,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6458,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z275,Z3761,(R Z7676 u118 118),Z275⟩,⟨(R u30 Z1093 30),Z4825,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5669,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2978,Z6751,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),(R Z4126 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1316,Z5145,Z1316,Z1316⟩,⟨Z2340,Z5868,Z2340,Z2340⟩,⟨Z3119,Z6911,Z3119,Z3119⟩⟩,⟨⟨Z689,Z4364,Z689,Z689⟩,⟨Z1492,(R Z5371 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6140,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),Z7074,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,Z7329,(R u65 Z69 65)⟩,⟨Z934,(R Z4664 u106 106),Z934,Z934⟩,⟨(R u104 Z1863 104),Z5561,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2768,(R Z6596 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z331 79),Z3827,Z7804,(R u79 Z331 79)⟩,⟨(R u88 Z1217 88),Z4867,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2131 u106 106),Z5716,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6777 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),Z4172,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1343,Z5183,Z1343,Z1343⟩,⟨(R u38 Z2357 38),Z5982,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3177,(R Z6944 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z723 u94 94),Z4418,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1510 30),(R (R Z5401 u86 86) u106 106),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2542 49),Z6198,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7142,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3658,(R Z7421 u118 118),Z141⟩,⟨(R u20 Z980 20),Z4728,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1923,Z5585,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6702 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3862,(R Z7849 u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1262,(R Z5083 u86 86),Z1262,Z1262⟩,⟨(R Z2211 u44 44),Z5752,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3056 127),Z6828,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4274 u86 86),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1389,(R Z5330 u86 86),Z1389,Z1389⟩,⟨(R (R Z2395 u102 102) u106 106),Z6034,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3232 63),(R Z7007 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4468,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5420,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z6264,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3410,(R Z7172 u118 118),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,Z7230,(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4536,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1765,Z5510,Z1765,Z1765⟩,⟨(R u20 Z2667 20),Z6416,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,(R Z7621 u118 118),(R u65 Z237 65)⟩,⟨Z1065,(R Z4796 u86 86),Z1065,Z1065⟩,⟨(R u104 Z2061 104),Z5650,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2935,Z6733,Z2935,Z2935⟩⟩,⟨⟨(R u1 Z420 1),Z4004,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1297,Z5123,Z1297,Z1297⟩,⟨Z2300,(R Z5843 u106 106),Z2300,Z2300⟩,⟨Z3106,Z6889,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z647 79),Z4320,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u76 Z1430 76),(R Z5358 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6100,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3261 127),Z7044,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3572,Z7287,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u20 Z879 20),Z4584,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u34 Z1821 34),Z5536,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2719 49),Z6470,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3765,Z7684,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1099 u24 24),Z4838,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2083,(R Z5692 u106 106),Z2083,Z2083⟩,⟨Z2987,Z6758,Z2987,Z2987⟩⟩,⟨⟨(R Z481 u12 12),Z4134,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1323,(R Z5150 u106 106),Z1323,Z1323⟩,⟨Z2344,Z5872,Z2344,Z2344⟩,⟨(R u63 Z3137 63),Z6916,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,Z4372,Z702,Z702⟩,⟨(R Z1496 u94 94),(R Z5376 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6161 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),Z7095,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7340,(R u1 Z92 1)⟩,⟨Z961,Z4680,Z961,Z961⟩,⟨(R u38 Z1874 38),(R Z5568 u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2806,Z6620,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3831,Z7812,(R u79 Z341 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4900,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u34 Z2141 34),(R Z5735 u106 106),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z3016 u106 106),(R Z6791 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4186,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1363,Z5189,Z1363,Z1363⟩,⟨Z2361,Z5998,Z2361,Z2361⟩,⟨(R u30 Z3195 30),Z6967,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z731 15),Z4428,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u30 Z1514 30),(R Z5406 u86 86),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u49 Z2546 49),Z6212,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3341,Z7149,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3668,Z7465,(R u76 Z172 76)⟩,⟨(R u20 Z990 20),Z4755,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u38 Z1934 38),Z5594,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2880 u40 40),(R Z6712 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 Z383 104),Z3873,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1268,(R Z5087 u86 86),Z1268,Z1268⟩,⟨(R u108 Z2218 108),(R Z5769 u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3063 127),Z6859,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4286 u86 86) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1394,(R Z5335 u86 86),Z1394,Z1394⟩,⟨(R (R Z2399 u102 102) u106 106),Z6042,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3238 63),Z7013,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4484,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5431,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6288 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,Z7180,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R Z7236 u118 118),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4542,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1788 u33 33),Z5518,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2690,Z6428,Z2690,Z2690⟩⟩,⟨⟨Z247,Z3737,(R Z7630 u118 118),Z247⟩,⟨(R Z1074 u86 86),(R Z4806 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2065 104),Z5658,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2947 113),Z6740,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4020,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1301 30),(R Z5131 u106 106),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2326,(R Z5847 u106 106),Z2326,Z2326⟩,⟨Z3110,Z6898,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z658 79),Z4328,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u76 Z1439 76),(R Z5362 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6110,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3266 63),Z7052,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,Z7291,(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4632,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5540,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2744 113),(R Z6486 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3774,Z7770,Z300⟩,⟨(R u88 Z1156 88),Z4851,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2090,Z5706,Z2090,Z2090⟩,⟨Z2991,Z6763,Z2991,Z2991⟩⟩,⟨⟨(R Z485 u12 12),Z4142,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1334,Z5154,Z1334,Z1334⟩,⟨Z2349,Z5958,Z2349,Z2349⟩,⟨(R u127 Z3153 127),Z6929,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,Z4380,Z710,Z710⟩,⟨(R u30 Z1502 30),(R Z5380 u86 86),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u113 Z2533 113),Z6166,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R Z7105 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,Z7385,(R u65 Z117 65)⟩,⟨(R Z966 u84 84),Z4696,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u33 33),Z5573,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2815 63),Z6628,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3845,Z7816,Z349⟩,⟨Z1235,(R Z5074 u86 86),Z1235,Z1235⟩,⟨Z2146,Z5743,Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z6816 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4258 u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1370,(R Z5313 u86 86),Z1370,Z1370⟩,⟨(R u38 Z2365 38),Z6014,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3209,Z6973,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z742 79),Z4450,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u30 Z1518 30),(R Z5411 u86 86),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u49 Z2550 49),(R Z6228 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3366,Z7160,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3680,(R Z7486 u118 118),(R u76 Z185 76)⟩,⟨Z1025,(R Z4761 u106 106),Z1025,Z1025⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5601 u106 106),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6716,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z391 88),Z3881,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1283,Z5104,Z1283,Z1283⟩,⟨Z2241,(R Z5773 u106 106),Z2241,Z2241⟩,⟨Z3082,Z6871,Z3082,Z3082⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4296 u86 86),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u20 Z1399 20),(R Z5339 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6054,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z7024,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4500,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1631 u24 24),Z5452,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z6314,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,Z7187,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,(R Z7263 u118 118),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4550,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1799,(R Z5525 u106 106),Z1799,Z1799⟩,⟨(R Z2697 u84 84),(R Z6442 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u38 Z263 38),Z3756,(R Z7658 u118 118),(R u38 Z263 38)⟩,⟨Z1083,(R Z4819 u106 106),Z1083,Z1083⟩,⟨(R u104 Z2075 104),Z5662,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2956 113),(R Z6746 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4036,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1305 30),Z5137,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2330,(R Z5851 u106 106),Z2330,Z2330⟩,⟨(R u108 Z3114 108),Z6902,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z671,Z4348,Z671,Z671⟩,⟨(R u30 Z1455 30),(R Z5367 u86 86),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u49 Z2514 49),Z6122,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z7064,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3603,(R Z7305 u118 118),(R u65 Z63 65)⟩,⟨Z917,Z4648,Z917,Z917⟩,⟨(R u108 Z1852 108),Z5548,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u38 Z2756 38),Z6580,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3814,(R Z7792 u118 118),(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),Z4857,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2107 u33 33),Z5711,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z3002,Z6771,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z496 76),Z4152,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1338,(R Z5174 u106 106),Z1338,Z1338⟩,⟨(R u38 Z2353 38),Z5968,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3164 127),Z6937,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,Z4404,Z719,Z719⟩,⟨(R u30 Z1506 30),(R Z5394 u86 86),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2537 113),Z6182,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z7114,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R Z7395 u118 118),(R u65 Z128 65)⟩,⟨(R u20 Z973 20),Z4712,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1918 u102 102),Z5581,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),Z6670,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3854,Z7839,(R Z374 u24 24)⟩,⟨Z1254,(R Z5078 u86 86),Z1254,Z1254⟩,⟨(R Z2159 u44 44),Z5748,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3045 127),Z6823,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4266 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1381,(R Z5323 u86 86),Z1381,Z1381⟩,⟨Z2377,Z6026,Z2377,Z2377⟩,⟨(R Z3226 u94 94),Z6979,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),Z4458,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u30 Z1522 30),(R Z5415 u86 86),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u113 Z2576 113),Z6243,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3394,(R Z7168 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3686,(R Z7603 u118 118),(R u1 Z213 1)⟩,⟨Z1038,Z4767,Z1038,Z1038⟩,⟨(R Z2002 u40 40),Z5614,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6723,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3980,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1288,Z5111,Z1288,Z1288⟩,⟨(R u108 Z2276 108),Z5784,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3094 u44 44),(R Z6879 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4304 u86 86),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1407,(R (R Z5345 u86 86) u106 106),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6078,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),Z7033,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4508,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1655 u94 94),(R Z5481 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2647,Z6336,Z2647,Z2647⟩,⟨Z3493,Z7198,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3512,Z7218,(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4524,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z5492 u106 106),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2664,Z6402,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R Z7610 u118 118),(R u65 Z227 65)⟩,⟨Z1049,(R Z4789 u86 86),Z1049,Z1049⟩,⟨(R u104 Z2010 104),Z5639,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2927 49),Z6730,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3998,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1294 30),Z5116,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5834,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u108 Z3100 108),Z6885,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4312 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1424,(R Z5352 u86 86),Z1424,Z1424⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6094 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),Z7038,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,Z7279,(R u1 Z36 1)⟩,⟨(R u20 Z876 20),Z4572,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1815,Z5532,Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6460,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z284,Z3762,Z7677,Z284⟩,⟨(R u30 Z1094 30),Z4827,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5670,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2981,Z6752,Z2981,Z2981⟩⟩,⟨⟨Z459,(R Z4128 u86 86),Z459,Z459⟩,⟨Z1317,Z5146,Z1317,Z1317⟩,⟨Z2341,Z5869,Z2341,Z2341⟩,⟨Z3124,Z6913,Z3124,Z3124⟩⟩,⟨⟨(R u30 Z690 30),Z4366,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1493,(R Z5372 u86 86),Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6146,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z7078,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3617,(R Z7330 u118 118),(R Z87 u98 98)⟩,⟨Z935,(R Z4668 u106 106),Z935,Z935⟩,⟨(R u108 Z1864 108),Z5562,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u38 Z2769 38),Z6600,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3828,Z7805,(R u79 Z334 79)⟩,⟨(R u88 Z1218 88),(R Z4885 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2133 u106 106),Z5728,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3013,Z6778,Z3013,Z3013⟩⟩,⟨⟨Z512,Z4176,Z512,Z512⟩,⟨Z1355,Z5186,Z1355,Z1355⟩,⟨Z2358,Z5984,Z2358,Z2358⟩,⟨(R u30 Z3184 30),Z6945,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u15 Z726 15),Z4420,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u30 Z1511 30),(R (R Z5402 u86 86) u106 106),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u49 Z2543 49),Z6200,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7144,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3660,(R Z7432 u118 118),(R u20 Z147 20)⟩,⟨(R u20 Z984 20),Z4732,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5586,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u127 Z2852 127),(R Z6704 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3863,Z7850,(R (R Z379 u24 24) u40 40)⟩,⟨Z1264,(R Z5084 u86 86),Z1264,Z1264⟩,⟨(R Z2212 u44 44),Z5762,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),Z6852,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4276 u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1390,(R Z5332 u86 86),Z1390,Z1390⟩,⟨(R (R Z2396 u102 102) u106 106),Z6036,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3233 63),Z7008,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4470,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5424 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6272,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,Z7173,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z7232,(R u65 Z22 65)⟩,⟨(R u79 Z794 79),Z4537,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1770,Z5511,Z1770,Z1770⟩,⟨Z2668,Z6417,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z238 65),Z3724,Z7627,(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),(R Z4797 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2062 104),Z5652,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2940 113),Z6735,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4006,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1298,Z5125,Z1298,Z1298⟩,⟨Z2317,(R Z5844 u106 106),Z2317,Z2317⟩,⟨(R u108 Z3107 108),Z6893,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4322,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u76 Z1432 76),(R Z5359 u86 86),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6102,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3263 127),Z7045,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R Z7288 u118 118),(R u1 Z40 1)⟩,⟨Z889,Z4588,Z889,Z889⟩,⟨(R u34 Z1822 34),Z5537,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2738 113),Z6472,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3767,(R Z7685 u118 118),(R (R Z297 u86 86) u102 102)⟩,⟨Z1129,Z4845,Z1129,Z1129⟩,⟨Z2084,Z5700,Z2084,Z2084⟩,⟨Z2988,Z6760,Z2988,Z2988⟩⟩,⟨⟨(R Z482 u12 12),Z4136,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1324,Z5151,Z1324,Z1324⟩,⟨Z2345,Z5886,Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z6917,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,Z4374,Z704,Z704⟩,⟨(R Z1497 u94 94),(R Z5377 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6162 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),Z7098,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R Z7341 u118 118),(R u1 Z104 1)⟩,⟨Z962,Z4684,Z962,Z962⟩,⟨(R u38 Z1879 38),(R Z5569 u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2808 63),(R Z6622 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3832,(R Z7813 u118 118),(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4901,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2142,(R Z5736 u106 106),Z2142,Z2142⟩,⟨(R Z3017 u106 106),Z6810,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4188,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1364,Z5190,Z1364,Z1364⟩,⟨(R u38 Z2362 38),Z6000,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u30 Z3196 30),Z6968,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z732 15),Z4432,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u30 Z1515 30),(R Z5407 u86 86),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6218,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3355,(R Z7150 u118 118),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3670,(R Z7466 u118 118),(R u76 Z176 76)⟩,⟨(R (R u20 Z995 20) u24 24),Z4756,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z5596,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6713,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z385 88),Z3874,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1273,Z5090,Z1273,Z1273⟩,⟨(R u108 Z2219 108),(R Z5770 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3068,(R Z6861 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4288 u86 86) u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1395,(R Z5336 u86 86),Z1395,Z1395⟩,⟨(R (R Z2400 u102 102) u106 106),Z6049,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3241 63),(R Z7014 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z758,(R Z4488 u106 106),Z758,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5436 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),Z6292,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,Z7184,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,Z7237,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4544,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1789 u33 33),Z5519,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2694,Z6434,Z2694,Z2694⟩⟩,⟨⟨Z259,Z3738,Z7631,Z259⟩,⟨Z1075,Z4813,Z1075,Z1075⟩,⟨(R u104 Z2066 104),Z5659,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2952 113),Z6742,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4024 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,Z5134,Z1302,Z1302⟩,⟨Z2327,(R Z5848 u106 106),Z2327,Z2327⟩,⟨(R u108 Z3111 108),(R Z6899 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4332,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1442 u84 84),(R Z5363 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6112,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3267 63),Z7053,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3589,(R Z7292 u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z913 u84 84) u86 86),Z4636,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5541,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2745 113),(R Z6488 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3794,Z7772,(R u15 Z302 15)⟩,⟨(R u88 Z1158 88),(R Z4852 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2093,Z5707,Z2093,Z2093⟩,⟨Z2992,Z6764,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z486 76),Z4144,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1335 u94 94),Z5155,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u38 Z2350 38),Z5960,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3154 127),(R Z6930 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z712,Z4384,Z712,Z712⟩,⟨(R u30 Z1503 30),(R Z5381 u86 86),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2534 113),Z6168,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),Z7106,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,Z7387,(R u65 Z118 65)⟩,⟨(R Z967 u84 84),Z4700,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,Z5575,Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6662,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3847,(R Z7817 u118 118),Z353⟩,⟨Z1236,(R Z5075 u86 86),Z1236,Z1236⟩,⟨(R u34 Z2153 34),Z5745,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u63 Z3031 63),Z6817,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4260 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1371,(R Z5316 u86 86),Z1371,Z1371⟩,⟨(R u38 Z2366 38),Z6018,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3215,Z6974,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z743 79),Z4452,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u30 Z1519 30),(R Z5412 u86 86),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6230,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3378,(R Z7161 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3682,Z7487,(R Z190 u84 84)⟩,⟨Z1026,Z4764,Z1026,Z1026⟩,⟨Z1977,Z5604,Z1977,Z1977⟩,⟨(R u88 Z2892 88),Z6718,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 Z392 104),Z3882,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1285,Z5105,Z1285,Z1285⟩,⟨(R u108 Z2273 108),Z5780,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3086,(R Z6872 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4298 u86 86),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1401,(R Z5340 u86 86),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6056,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7026,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4502,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u88 Z1649 88),(R Z5457 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2635 113),Z6318,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7190,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3542,Z7264,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4552,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1809,Z5528,Z1809,Z1809⟩,⟨(R Z2698 u84 84),(R Z6444 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u38 Z266 38),Z3758,Z7663,(R u38 Z266 38)⟩,⟨(R u30 Z1084 30),Z4822,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u104 Z2076 104),Z5664,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2958 113),Z6747,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4040,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1306 30),Z5138,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2331,(R Z5852 u106 106),Z2331,Z2331⟩,⟨Z3115,Z6905,Z3115,Z3115⟩⟩,⟨⟨(R u30 Z677 30),Z4352,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1473,(R Z5368 u86 86),Z1473,Z1473⟩,⟨(R u49 Z2515 49),Z6124,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z7065,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3604,Z7324,(R u65 Z64 65)⟩,⟨(R u20 Z922 20),(R Z4656 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u108 Z1853 108),Z5549,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u38 Z2763 38),Z6588,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3816,Z7793,(R u15 Z314 15)⟩,⟨Z1174,Z4858,Z1174,Z1174⟩,⟨(R Z2108 u33 33),Z5713,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z3004,Z6773,Z3004,Z3004⟩⟩,⟨⟨(R u76 Z497 76),Z4160,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1339 u94 94),(R Z5175 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2354,Z5970,Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z6940,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4408,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1507 30),(R (R Z5397 u86 86) u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2538 113),Z6184,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z7115,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,Z7396,(R u65 Z129 65)⟩,⟨(R u20 Z974 20),Z4716,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1919 u102 102),Z5582,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),Z6672,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3858,(R Z7840 u118 118),(R Z375 u40 40)⟩,⟨Z1256,(R Z5080 u86 86),Z1256,Z1256⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z6825,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4268 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1382,(R Z5327 u86 86),Z1382,Z1382⟩,⟨Z2378,Z6028,Z2378,Z2378⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6980 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4460,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u30 Z1525 30),(R Z5416 u86 86),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R (R Z2593 u98 98) u118 118),Z6244,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3395,Z7169,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z218,Z3688,Z7604,Z218⟩,⟨Z1044,(R Z4785 u86 86),Z1044,Z1044⟩,⟨(R u104 Z2004 104),Z5615,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6725,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z3988 u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u30 Z1289 30),Z5112,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5785,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R Z3095 u44 44),Z6880,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4305 u86 86),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u20 Z1409 20),(R Z5348 u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6080,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7034 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4510,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5488 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2654 20),Z6338,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3495,Z7199,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33219 ok33219)
