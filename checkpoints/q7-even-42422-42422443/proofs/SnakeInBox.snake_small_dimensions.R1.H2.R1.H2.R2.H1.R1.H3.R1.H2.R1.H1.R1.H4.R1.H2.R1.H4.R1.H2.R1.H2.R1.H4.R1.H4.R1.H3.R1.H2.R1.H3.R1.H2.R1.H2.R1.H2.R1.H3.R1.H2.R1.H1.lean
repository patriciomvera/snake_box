import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s35133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 9002956940865608237068) (lf 57349)) (node (lf 2214830097) (lf 927848737836482614) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854519879) (lf 131956428636256) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136905372803301) (lf 945860936114782244) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13490004101) (lf 3342661) (lf 9002956945263654748180) (lf 13490004101)) (node (lf 8633913991695749628042) (lf 7379400270195359711248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174932113) (lf 9298023799943902789678) (lf 16174932113) (lf 16174932113)) (node (lf 8255332403) (lf 108864469516348) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940489) (lf 3424627) (lf 828753594928267302) (lf 9731940489)) (node (lf 64324987412501) (lf 85767544471580) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 1116998268757901376) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164280) (lf 7453151213295266594824) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 828750302433935496) (lf 11678277678) (lf 8560235107285029503032) (lf 828750302433935496)) (node (lf 33539064487979) (lf 102266661453876) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 860268902083624972) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 666609714691473420) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335435) (lf 3227941) (lf 6272640663966070390804) (lf 1335435)) (node (lf 319523) (lf 927847087293972544) (lf 319523) (lf 319523)) (node (lf 1646791) (lf 1135006070465789996) (lf 1646791) (lf 1646791)) (node (lf 16846250187) (lf 1004423674323501094) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3440975) (lf 8560054952304818077732) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 837748699420786704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033483997203) (lf 900818887158333492) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727597867109) (lf 1004413780866187334) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161191059) (lf 3391869) (lf 1098971775351881770) (lf 14161191059)) (node (lf 134702322573461) (lf 7084387479601361141788) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057755) (lf 9150593976835685220424) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 9002749773083725561864) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 15033983072) (lf 1098989367538040892) (lf 1286173)) (node (lf 33539064504365) (lf 123157516910646) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925283) (lf 945860934504169484) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 738667311950757900) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 801722101559345172) (lf 10000343173)) (node (lf 125355399856260) (lf 1080973874818842696) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314800843) (lf 1135009369000722476) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 122606955888682) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571798154) (lf 3490139) (lf 9002839860469435924516) (lf 85771571798154)) (node (lf 16107552912) (lf 9298023783451228373008) (lf 16107552912) (lf 16107552912)) (node (lf 7852499029) (lf 9150422830154240180278) (lf 7852499029) (lf 7852499029)) (node (lf 136905641205941) (lf 115461539594322) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339626131) (lf 878297594512916496) (lf 97863783120946) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 7896107269240841109532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718556701) (lf 105012756471820) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 7453313342881852227592) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 113262784528428) (lf 8560280150977884684358) (lf 88521223348365)) (node (lf 95507501207548606221221916) (lf 119859653066816) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15638241445) (lf 860288693830090772) (lf 15638241445) (lf 15638241445)) (node (lf 17249050817) (lf 801717703512834060) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3244349) (lf 909808493555843092) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495254456089526284) (lf 1008919572671741996) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1657386792662171752) (lf 105015306715186) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 3178857) (lf 9002920925262728740900) (lf 11745222791)) (node (lf 133603213631667) (lf 102265050841116) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101255881) (lf 8265006138411358617658) (lf 15101255881) (lf 15101255881)) (node (lf 16712130791) (lf 6789032397843495747592) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 878297595318222876) (lf 1044932977333436466) (lf 14429905047)) (node (lf 66524279136309) (lf 12885426220) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 860288693024784392) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 909801898767892488) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 188431) (lf 927848737299611694) (lf 990907373990936658) (lf 188431)) (node (lf 11806492703664705601568) (lf 136353267253326) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 81371108990996) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 945832893065166860) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286727) (lf 3326229) (lf 1044912086612508684) (lf 286727)) (node (lf 6509830161) (lf 1008913531129298998) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 138554572243056) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 1044940127917113380) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2885787659) (lf 3342663) (lf 1044916484659019796) (lf 2885787659)) (node (lf 33538124898317) (lf 9664036880) (lf 33538124898317) (lf 33538124898317)) (node (lf 16175079569) (lf 7379517383576880857140) (lf 16175079569) (lf 16175079569)) (node (lf 16846332147) (lf 111057050353724) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187977) (lf 3277173) (lf 9002956955159259398182) (lf 1187977)) (node (lf 31339638464533) (lf 1134992876326191132) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 9298167925027583557696) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130805) (lf 666607518889443336) (lf 16712130805) (lf 16712130805))) (node (node (lf 3959644179) (lf 12215148598) (lf 9003002001051137835064) (lf 3959644179)) (node (lf 138001260109995) (lf 12080283700) (lf 138001260109995) (lf 138001260109995)) (node (lf 13060808272824844976162) (lf 860278797688422412) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105591) (lf 8559955859918876213260) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1089541) (lf 3162407) (lf 7748380189865518874644) (lf 1089541)) (node (lf 1368227) (lf 981890282822516800) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 100061195714604) (lf 13490512009) (lf 13490512009)) (node (lf 7584194667) (lf 860285396771553322) (lf 7584194667) (lf 7584194667))) (node (node (lf 1946263563) (lf 3277139) (lf 7305712384087305895972) (lf 1946263563)) (node (lf 16040452267) (lf 1134986279256424464) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668838203410) (lf 8043708256622689763380) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 68727329169461) (lf 108864469827654) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 3539325) (lf 909820590465564714) (lf 14161240211)) (node (lf 828761849185206420) (lf 8264979100320919928860) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51133398294557) (lf 1008926169741606996) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 8560054936911655288840) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 16644595832) (lf 1098993765584617532) (lf 51129237020685)) (node (lf 68723570860077) (lf 105565599039546) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 1044957718492545036) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 7305658327697637818380) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 8560090972305744085012) (lf 11074183301)) (node (lf 30239724199943) (lf 981897981551394894) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 963875879145439276) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 105015306321970) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973579) (lf 3408225) (lf 90167201726500) (lf 1140973579)) (node (lf 1466419) (lf 9150485859658302554128) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 8265006136212335362102) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135043461982863540) (lf 120959097733212) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 99516339626117) (lf 900827137522073616) (lf 9002902918560800620594) (lf 99516339626117)) (node (lf 101717107859607) (lf 9298059818845317169180) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 105014769737770) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 828737105475076104) (lf 2072701) (lf 2072701))) (node (node (lf 720662262378037388) (lf 119857706909740) (lf 9003056051943247773766) (lf 720662262378037388)) (node (lf 532543) (lf 138551351017536) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 81370236289044) (lf 7449944167) (lf 7449944167)) (node (lf 17248952513) (lf 8560090967907697573900) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 81371108704276) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 1080983770423492698) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 1135026961187029036) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 105015708975160) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 3178861) (lf 9002956954059747770404) (lf 1187857)) (node (lf 8929061900174174208146) (lf 117658213859356) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2040023) (lf 900822185693216826) (lf 2040023) (lf 2040023)) (node (lf 16577880247) (lf 7748263089678137262088) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416376969) (lf 878307490923020316) (lf 909828284765143096) (lf 12416376969)) (node (lf 106115288719541) (lf 14362001452) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827023) (lf 891817738707189768) (lf 1827023) (lf 1827023)) (node (lf 139105067245789) (lf 9002956938666584981512) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 1008913530592428078) (lf 1098993765584830546) (lf 1319055)) (node (lf 17248559265) (lf 16107044948) (lf 17248559265) (lf 17248559265)) (node (lf 9076870068535266164902) (lf 1004393987374891044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260681) (lf 1098955282677465100) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 6789140490831622602772) (lf 1138821)) (node (lf 12953329821) (lf 900827140340645946) (lf 12953329821) (lf 12953329821)) (node (lf 8486430125394151096454) (lf 837768490630152236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1099000915631702052) (lf 1925227) (lf 1925227))) (node (node (lf 80396297311661228071944203) (lf 3342667) (lf 747687702123823140) (lf 80396297311661228071944203)) (node (lf 59927477723173) (lf 109960827043856) (lf 59927477723173) (lf 59927477723173)) (node (lf 131956429406352) (lf 7379535397975390371892) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880243) (lf 120959097602108) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 3375481) (lf 8560090984400371990570) (lf 5570207763)) (node (lf 64325524299813) (lf 7379508363183486566428) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675210) (lf 981894675970031688) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130745) (lf 6789140484234552836104) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550643867) (lf 13087801408) (lf 909835981346619452) (lf 12550643867)) (node (lf 1126004372998078634) (lf 131953475846196) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 1004400582834143244) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 6272631652368769122316) (lf 2056439) (lf 2056439)))) (node (node (node (lf 73733) (lf 3244331) (lf 6567806583544469602324) (lf 73733)) (node (lf 10773132750418740527108) (lf 1080971125838446656) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15638012041) (lf 864793387331960876) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930605) (lf 122606955495466) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3020005381) (lf 3408215) (lf 8560090981101837107236) (lf 3020005381)) (node (lf 131403384938639) (lf 9297969740255699828752) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771729391762) (lf 1080962874132299828) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434528969722038816768052) (lf 1044946177043005514) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182836931262867980292) (lf 3441023) (lf 1098971775352274986) (lf 10182836931262867980292)) (node (lf 1098979476296204436) (lf 7379562406379015110684) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510321749) (lf 1135043453861691476) (lf 6510321749) (lf 6510321749)) (node (lf 8255266907) (lf 7453286321284087955464) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127537679366701088780) (lf 98966985670700) (lf 127550597431356) (lf 85837127537679366701088780)) (node (lf 68723839311925) (lf 123157785346106) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258149) (lf 1099000914021089292) (lf 7047258149) (lf 7047258149)) (node (lf 8658034785) (lf 6789167508031340363788) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 7305739396888977145876) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 1135020368882270286) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 761931) (lf 1135012667535654956) (lf 761931) (lf 761931)) (node (lf 16040943791) (lf 891810589130145842) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239499) (lf 3514795) (lf 8117459195324550135844) (lf 3154239499)) (node (lf 92484965266054652776169490) (lf 8265105194513416765456) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104422856248573974) (lf 1116992771199762486) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023543) (lf 127558314983528) (lf 2023543) (lf 2023543))) (node (node (lf 1237139) (lf 981891930814890000) (lf 9002920932959310135346) (lf 1237139)) (node (lf 135801968418967) (lf 1134992876326518812) (lf 135801968418967) (lf 135801968418967)) (node (lf 1135030266232520860) (lf 860268901815189512) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889558125) (lf 945830694041911304) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 990878240020267148) (lf 131952334995500) (lf 945866979670638666) (lf 990878240020267148)) (node (lf 1581247) (lf 119860189937736) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 1004413777510744084) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 7305739392490930634764) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205138888510980100) (lf 3473729) (lf 7748542319452104507412) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 1117015865977405536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893165199) (lf 1117024657037197356) (lf 13893165199) (lf 13893165199)) (node (lf 2105585) (lf 909832140437930040) (lf 2105585) (lf 2105585))) (node (node (lf 1224996691971784716) (lf 3285391) (lf 1044925280752042020) (lf 1224996691971784716)) (node (lf 31339638579237) (lf 136349911810076) (lf 31339638579237) (lf 31339638579237)) (node (lf 136354475983048) (lf 1135009369000935482) (lf 136354475983048) (lf 136354475983048)) (node (lf 9150697582724241866934) (lf 9002641686692668473352) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416458901) (lf 963877533110681628) (lf 101162318004280) (lf 12416458901)) (node (lf 136902151184567) (lf 16643981356) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695200) (lf 945860934235734024) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975708) (lf 1044909887589253128) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269903) (lf 878307492533633076) (lf 1099005860212736104) (lf 1269903)) (node (lf 1728707) (lf 123159664394326) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820872) (lf 860288694903832612) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293453) (lf 7748542315054057996300) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 8117306064141126238228) (lf 1138823)) (node (lf 1843361) (lf 1080971125435793466) (lf 1843361) (lf 1843361)) (node (lf 7047028807) (lf 98961684070444) (lf 7047028807) (lf 7047028807)) (node (lf 8255266859) (lf 122606687060006) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624254603) (lf 3490125) (lf 6789167521225479897124) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 131951059927056) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 50033618231379) (lf 7379562419573154644020) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 14966161468) (lf 2007157) (lf 2007157))) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 945849385739583530) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 8855247889082935050268) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 1135017065582329928) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114409) (lf 7748371176069194350600) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550627467) (lf 1597524) (lf 945866977925742652) (lf 12550627467)) (node (lf 35738222026805) (lf 105565330604086) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 122604942229516) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 7453223273088327909388) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 8560054943508725055508) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 109964249694280) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7181393995) (lf 981886979388424236) (lf 7181393995) (lf 7181393995)) (node (lf 110016824881924623630630956) (lf 990896932791222314) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86321394720901) (lf 3539287) (lf 7453313358275015016484) (lf 86321394720901)) (node (lf 16174669969) (lf 7379562399781945344016) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045651) (lf 9298167918430513791028) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320629) (lf 1098989372571549770) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83418980840616371454885892) (lf 107214597963811) (lf 909824986230259762) (lf 83418980840616371454885892)) (node (lf 65424633258023) (lf 9150449837458353291292) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 9298276029010826690656) (lf 6510321693) (lf 6510321693)) (node (lf 16980599003) (lf 801715507710803976) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736230924) (lf 107215269134380) (lf 8117477228414757322822) (lf 85837127663781805736230924)) (node (lf 33538661785629) (lf 109964048269376) (lf 33538661785629) (lf 33538661785629)) (node (lf 958565) (lf 860280997248581652) (lf 958565) (lf 958565)) (node (lf 8657838145) (lf 8117333081340843999244) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 8560117993903508357140) (lf 9597689991)) (node (lf 819750800901554310) (lf 131954482479188) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 893021) (lf 1008916274136809516) (lf 893021) (lf 893021)) (node (lf 8855513644349823500462) (lf 1004418177570586674) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3228003) (lf 7748542328248197529636) (lf 11745239183)) (node (lf 100617462112403) (lf 9298167898639304491024) (lf 100617462112403) (lf 100617462112403)) (node (lf 16577650887) (lf 7379562422871689527354) (lf 16577650887) (lf 16577650887)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 10940022812) (lf 9002956961756329164850) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 11677319212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1004393985495842824) (lf 1826911) (lf 1826911)) (node (lf 68727329235005) (lf 1098953083654209544) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270351) (lf 878301994572759086) (lf 9003002010946742485066) (lf 270351)) (node (lf 1581121) (lf 138551887888456) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1004423673115541524) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 8560117989505461846028) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188989885118226436) (lf 3178821) (lf 9002920916466635718676) (lf 1188989885118226436)) (node (lf 837765199679471754) (lf 85771570872336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174932169) (lf 9297978763947629002798) (lf 16174932169) (lf 16174932169)) (node (lf 7852679251) (lf 1004423675531460664) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956877) (lf 3457393) (lf 7305676356389798494246) (lf 9731956877)) (node (lf 33538661834773) (lf 837755296490553372) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 8265042170506912530496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 6567707497755597504520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416458889) (lf 1116999920441557020) (lf 891813888537444408) (lf 12416458889)) (node (lf 16711622837) (lf 11677630510) (lf 16711622837) (lf 16711622837)) (node (lf 17248821469) (lf 105012488142856) (lf 17248821469) (lf 17248821469)) (node (lf 1056891) (lf 6124985642184786214924) (lf 1056891) (lf 1056891))) (node (node (lf 1564823) (lf 981891933230809140) (lf 1564823) (lf 1564823)) (node (lf 1459221260487163908) (lf 123159932829786) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 13282196226605860044872) (lf 891817740586237988) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3457297) (lf 9002920912068589207564) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90117) (lf 3227925) (lf 8560280119092047478796) (lf 90117)) (node (lf 4362346525) (lf 107214598209590) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512367419398) (lf 136354475212896) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 132506789388489) (lf 1004418176631062564) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13490069641) (lf 3162439) (lf 8560280123490093989908) (lf 13490069641)) (node (lf 33538124898341) (lf 702640712344371216) (lf 33538124898341) (lf 33538124898341)) (node (lf 16175079625) (lf 900815588623450158) (lf 16175079625) (lf 16175079625)) (node (lf 7718199347) (lf 108858027065404) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 3178869) (lf 891803990382575654) (lf 10805715085)) (node (lf 33538930286629) (lf 1008892084880769052) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139083) (lf 1135012667535818816) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 7748299118475156291592) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1269787) (lf 13087653934) (lf 9002956965054864048184) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 105565196386356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 1004384090159480844) (lf 876647) (lf 876647)) (node (lf 974959) (lf 7453151215494289850380) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3260709) (lf 6567788569145960087572) (lf 1597579)) (node (lf 352291) (lf 927848738507571264) (lf 352291) (lf 352291)) (node (lf 15638012103) (lf 837769590141796396) (lf 15638012103) (lf 15638012103)) (node (lf 16846250155) (lf 105014501408806) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3457359) (lf 765702103854563364) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 864770297587662864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227623530515) (lf 8265042163909842763828) (lf 63227623530515) (lf 63227623530515)) (node (lf 68727597867093) (lf 1004418178912763974) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 3416479) (lf 8560181056392919564330) (lf 12013723795)) (node (lf 101716973625493) (lf 7379535384781250838556) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555816989) (lf 9298167929425630068808) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018041) (lf 7305658325498614562824) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537051025429) (lf 16107462768) (lf 990907372917112892) (lf 33537051025429)) (node (lf 33539064504349) (lf 131953610063926) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 1004418175020449804) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 9002749775282748817420) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 7305712375291212873748) (lf 11074084997)) (node (lf 1026919682161262724) (lf 1117002671837872200) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120410416439435) (lf 900825483422728236) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 1098983323848310826) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771370446980) (lf 3539291) (lf 909817289648865316) (lf 85771370446980)) (node (lf 131954281660560) (lf 900799095949033488) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241820693) (lf 9297996782744185028662) (lf 6241820693) (lf 6241820693)) (node (lf 139104664461493) (lf 122609640243282) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312389) (lf 878301992559493136) (lf 1098976173398392882) (lf 10537312389)) (node (lf 101717107957927) (lf 8043681221830785957916) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 105013293342740) (lf 8389369885) (lf 8389369885)) (node (lf 16846250171) (lf 7748461248061741924360) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 10939433004) (lf 990900776921169990) (lf 121506840682645)) (node (lf 95509714830349899919687724) (lf 123158187999296) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16443547813) (lf 1004403881905946644) (lf 16443547813) (lf 16443547813)) (node (lf 17249018097) (lf 7453286323483111211020) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355835527) (lf 3277117) (lf 945837291111677972) (lf 13355835527)) (node (lf 1400875) (lf 1080981571400237142) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 123151745450028) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 122607492759602) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 3211625) (lf 8117513238520078680100) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 105563585773596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711950551) (lf 9150449853951027707962) (lf 16711950551) (lf 16711950551)) (node (lf 16712130775) (lf 630578718649188360) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659209) (lf 810737553593761820) (lf 9003056040948131495986) (lf 10134659209)) (node (lf 66524816023607) (lf 13422362668) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 1004403881100640264) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672121417788) (lf 9002920909869565952008) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 107214061338670) (lf 9003002015344788996178) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 14362001492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 122605479493652) (lf 16577781959) (lf 16577781959)) (node (lf 3383707) (lf 990868890009960460) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 9003056020057410568204) (lf 155659)) (node (lf 6510092321) (lf 1080971125167358006) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151111) (lf 138555109113976) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425608) (lf 105014367191076) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5033271307) (lf 3162443) (lf 9003056024455457079316) (lf 5033271307)) (node (lf 59927477723179) (lf 98965710602256) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429406408) (lf 819754093865517108) (lf 131956429406408) (lf 131956429406408)) (node (lf 16443662547) (lf 122609103093820) (lf 16443662547) (lf 16443662547))) (node (node (lf 1319057) (lf 3309941) (lf 9003001991155533185062) (lf 1319057)) (node (lf 64325255864357) (lf 6715425576528734748700) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 7896134315027861192776) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554745) (lf 9002677715489687502856) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107389979) (lf 13087719478) (lf 1044936275868319800) (lf 6107389979)) (node (lf 138001260109979) (lf 117659824472116) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 1004393985764278284) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 666609717912698892) (lf 2105583) (lf 2105583)))) (node (node (node (lf 872488965) (lf 3309863) (lf 8117315071340380995604) (lf 872488965)) (node (lf 1400995) (lf 981891934036115520) (lf 1400995) (lf 1400995)) (node (lf 1908937) (lf 1008906378532012076) (lf 1908937) (lf 1908937)) (node (lf 8389501035) (lf 860288695306485802) (lf 8389501035) (lf 8389501035))) (node (node (lf 24740957921293) (lf 3293523) (lf 7453286336677250744356) (lf 24740957921293)) (node (lf 11745419407) (lf 6715425569931664982032) (lf 11745419407) (lf 11745419407)) (node (lf 133605361344659) (lf 8855364995867386429492) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676557187077582389332) (lf 122608834936902) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161436819) (lf 3359103) (lf 990885383758381098) (lf 14161436819)) (node (lf 1098979476296319140) (lf 8855274910680699322396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389369947) (lf 1117015860944044116) (lf 8389369947) (lf 8389369947)) (node (lf 8389615707) (lf 765686710691774472) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 16912769148) (lf 1044956066809086012) (lf 51131384569877)) (node (lf 68723570860061) (lf 109963645616186) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 105012756578316) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 8560036924712169029644) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 738671712145571973) (lf 3326259) (lf 801722104780570644) (lf 738671712145571973)) (node (lf 56628540203047) (lf 1008919579315667022) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 981890277923356716) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 122607492366386) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973575) (lf 3440993) (lf 1098968476816998436) (lf 1140973575)) (node (lf 32439284441139) (lf 981863889644453904) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 9150449851752004452406) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498612) (lf 122610311331932) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 810733704834072708) (lf 927848735286345744) (lf 8117477217419641045042) (lf 810733704834072708)) (node (lf 135802102669479) (lf 981870486714220572) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 122608834625599) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732084845) (lf 9002839845076273135624) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117288054694580748428) (lf 119859854393388) (lf 1098987168515063878) (lf 8117288054694580748428)) (node (lf 516155) (lf 113263120072776) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 122605479100436) (lf 7986815079) (lf 7986815079)) (node (lf 17248821441) (lf 801717706734059532) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 1098959680723976212) (lf 7305658333200028598407)) (node (lf 90068884532267570048622626) (lf 1117012567442522202) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16040714443) (lf 1080987063388209196) (lf 16040714443) (lf 16040714443)) (node (lf 1974511) (lf 122607895019576) (lf 1974511) (lf 1974511))) (node (node (lf 9346855575561) (lf 3244397) (lf 8560280132286187012132) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 119857237147676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843401) (lf 8265042167208377647162) (lf 1843401) (lf 1843401)) (node (lf 16577781975) (lf 8117197971152999383048) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237129) (lf 900827138327379996) (lf 945857082320977976) (lf 1237129)) (node (lf 12416639157) (lf 14630469676) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 1004411577682149384) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 8560280116893024223240) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564833) (lf 1080971124630487086) (lf 1044956067077619804) (lf 1564833)) (node (lf 1153027620231119008) (lf 16643981396) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 860280998322323492) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 8560181039900245147660) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 738671706776043540) (lf 1204357)) (node (lf 15100813469) (lf 927848738104918074) (lf 15100813469) (lf 15100813469)) (node (lf 8486466154191170060422) (lf 864790088797028396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 1004396186532397094) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3391821) (lf 7305658340891777351716) (lf 9597722763)) (node (lf 59926403915789) (lf 9664364560) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080987069697294480) (lf 837768492375031860) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16846315731) (lf 122610311200828) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422740499) (lf 3424633) (lf 801734199408476202) (lf 3422740499)) (node (lf 64325524299797) (lf 7600869292068403839004) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191345281055680184474) (lf 1008916274136907848) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 738665109706276872) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 13825761358) (lf 990900775847247932) (lf 14698127515)) (node (lf 1126004372998078618) (lf 136351522422836) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 860288693293219852) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 6789140486433576091660) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 765693304540315668) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 1116999922857476160) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1663051) (lf 900822184887795756) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 891817740988891178) (lf 7584194605) (lf 7584194605))) (node (node (lf 3020136461) (lf 3424599) (lf 801730900873592868) (lf 3020136461)) (node (lf 8781505959233624260750) (lf 7084369458605781860368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 1135006070466052148) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676543674628493180980) (lf 1044957722653294666) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981046450943836164) (lf 3473791) (lf 828760191998033970) (lf 10182981046450943836164)) (node (lf 1499191) (lf 7600923335263932383260) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 9298276025712291807322) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 7748434226463977652232) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 107214597963820) (lf 1099005860212703292) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 131953878499386) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852630117) (lf 860277698713649172) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 765688906493804556) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 7453313349478921994260) (lf 2617319431)) (node (lf 100617059360903) (lf 117660831105108) (lf 100617059360903) (lf 100617059360903)) (node (lf 893003) (lf 109956800512044) (lf 893003) (lf 893003)) (node (lf 16040911055) (lf 1004411580500721714) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3539297) (lf 8560181053094384680996) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 8265123208911926280208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134471) (lf 8265105215404137693238) (lf 14430134471) (lf 14430134471)) (node (lf 8121147507) (lf 1099005865245966440) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237127) (lf 1008913528579162128) (lf 8117513246216660074546) (lf 1237127)) (node (lf 7010591510958326464662) (lf 8265123215508996046876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520860) (lf 1004384089891045384) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889558077) (lf 990866690986704904) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 990879889489035404) (lf 131954482479148) (lf 9002956974950468698186) (lf 990879889489035404)) (node (lf 1564859) (lf 123158724870216) (lf 1564859) (lf 1564859)) (node (lf 7449927719) (lf 945860935041040404) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 7453313345080875483148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 3506497) (lf 8117477200926966628372) (lf 9740205138888510980100)) (node (lf 102816082649227) (lf 1117024662070427760) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714383) (lf 1135043453861691436) (lf 16040714383) (lf 16040714383)) (node (lf 1990771) (lf 1004413779926663224) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971768328) (lf 3375473) (lf 9003056033251550101540) (lf 1224996691971768328)) (node (lf 31339638579221) (lf 138548935098396) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 9298276008120105762874) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 6051198663690790535176) (lf 2039929) (lf 2039929))) (node (node (lf 1319061) (lf 981891931620196380) (lf 1098979471933276216) (lf 1319061)) (node (lf 16711622839) (lf 16912449580) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 1004418174752014344) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 140754468946140) (lf 9003056017858387312648) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1564827) (lf 107214463991860) (lf 1564827) (lf 1564827)) (node (lf 696393) (lf 131955757547606) (lf 696393) (lf 696393)) (node (lf 13282196226605860044900) (lf 1004403882979688484) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375377) (lf 8117477196528920117260) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 8560027921910960783380) (lf 1204359)) (node (lf 12953329809) (lf 1116999922454822970) (lf 12953329809) (lf 12953329809)) (node (lf 4899528713) (lf 963869282075574316) (lf 4899528713) (lf 4899528713)) (node (lf 7181262891) (lf 1004411579695415334) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3539277) (lf 765702100633337892) (lf 11476787339)) (node (lf 1433647) (lf 136349106503696) (lf 1433647) (lf 1433647)) (node (lf 63227757764691) (lf 864790090139303988) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867123) (lf 134153237332028) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 3187075) (lf 990885382684377130) (lf 10134659219)) (node (lf 134702591025331) (lf 9297969746852769595420) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 8265123239698251857992) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 8117306057544056471560) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111115) (lf 14362001443) (lf 990902974870536252) (lf 14698111115)) (node (lf 35738222026797) (lf 109963377180726) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 891817738975625228) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 7748371178268217606156) (lf 2023647) (lf 2023647)))) (node (node (node (lf 172037) (lf 3522861) (lf 765693307761541140) (lf 172037)) (node (lf 125906229436549) (lf 963880284506996808) (lf 125906229436549) (lf 125906229436549)) (node (lf 6107521035) (lf 1008908577555300396) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 1004423674591936554) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3359067) (lf 7748461263454904713252) (lf 702640716170477700)) (node (lf 16174817425) (lf 864770298930003984) (lf 16174817425) (lf 16174817425)) (node (lf 7852433491) (lf 9298239976024551850036) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576181) (lf 1099000918181838922) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981059645553156100) (lf 13086916643) (lf 945853783786094642) (lf 10182981059645553156100)) (node (lf 93696104730989123407855654) (lf 9298023790048298139676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 9298276037806919712880) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 9002812823478508863496) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 109962102112300) (lf 8560199086184591867974) (lf 86322065875085)) (node (lf 68723570810925) (lf 113262583201856) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564517) (lf 1004396185324437524) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 8560054939110678544396) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 828743702544842772) (lf 10134560903)) (node (lf 1035927981531652258) (lf 136352529055828) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 761869) (lf 1080973869248479276) (lf 761869) (lf 761869)) (node (lf 1974385) (lf 990896933328093234) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3260771) (lf 8117477209723059650596) (lf 13892722831)) (node (lf 133602945179827) (lf 10469343260) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430036119) (lf 7600923351756606799930) (lf 14430036119) (lf 14430036119)) (node (lf 7986798647) (lf 6051162634893771505672) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 13087506460) (lf 8560280139982768406578) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 12080021548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 860280996443275272) (lf 794719) (lf 794719)) (node (lf 68726792364093) (lf 8117459179931387346952) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 516129) (lf 878304193596047406) (lf 1044946171472969802) (lf 516129)) (node (lf 11806208975238779568160) (lf 13825114190) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 1044940126843371540) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 828739304498331660) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907719) (lf 3195205) (lf 8117513229723985657876) (lf 9731907719)) (node (lf 1053944579064422562) (lf 6641530507245635469328) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893181585) (lf 7084387489496965791790) (lf 13893181585) (lf 13893181585)) (node (lf 7852679219) (lf 105015709368376) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187983) (lf 3482023) (lf 765703203366191142) (lf 1187983)) (node (lf 64325524299827) (lf 864776894657429532) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825607806998102042) (lf 9150485886046581620800) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 70926621024313) (lf 6789068426640514777096) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1319049) (lf 1135014318951071772) (lf 8117477220718175928376) (lf 1319049)) (node (lf 16711688377) (lf 117659421818926) (lf 16711688377) (lf 16711688377)) (node (lf 2105569) (lf 122604674187272) (lf 2105569) (lf 2105569)) (node (lf 1056887) (lf 6272559594774731063308) (lf 1056887) (lf 1056887))) (node (node (lf 1826967) (lf 1080971125033140276) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 131956025983066) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028488) (lf 1004411579561197604) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490065) (lf 8117513225325939146764) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 990868891083964428) (lf 155653)) (node (lf 6509830173) (lf 963877534855512118) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106405347334) (lf 138553498501216) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9150666052579048063176) (lf 990896932388569124) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 900799099506311300) (lf 3211591) (lf 990873289130475540) (lf 900799099506311300)) (node (lf 24741897609229) (lf 8264843985735028801552) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101141137) (lf 6863008549512073887796) (lf 15101141137) (lf 15101141137)) (node (lf 111830139851395719213236274) (lf 122608834625596) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10805715085) (lf 3195253) (lf 91266713354278) (lf 10805715085)) (node (lf 33538930286613) (lf 1080949679992438812) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 8855446067257749012544) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710125199416) (lf 8117233999950018412552) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959660571) (lf 12080930868) (lf 8560280143281303289912) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 109963242962996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 860277698176778252) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 7748299120674179547148) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597587) (lf 3309861) (lf 747678906030800916) (lf 1597587)) (node (lf 417827) (lf 107215269298240) (lf 417827) (lf 417827)) (node (lf 13490512009) (lf 864791188308672556) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 122606687453222) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 6789203550022498926628) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 1008885487811002384) (lf 11745452199) (lf 11745452199)) (node (lf 63228026183699) (lf 8855337974269622157364) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867061) (lf 1004423676470984774) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 3441021) (lf 891806191956049962) (lf 14161207443)) (node (lf 134702591025317) (lf 7600896313666168111132) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869909) (lf 9298239987019668127816) (lf 6241869909) (lf 6241869909)) (node (lf 16712016057) (lf 765686707470549000) (lf 16712016057) (lf 16712016057))) (node (node (lf 33537319477269) (lf 16643981347) (lf 1044950569250865212) (lf 33537319477269)) (node (lf 68723570860085) (lf 136351656640566) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 1004423672578670604) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 6789149493632830849036) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3227955) (lf 7453286327881157722132) (lf 10000375941)) (node (lf 1026919682161262724) (lf 113262784577614) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129206509461643) (lf 927847081589604396) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449731119) (lf 860288695843356722) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771571798148) (lf 3318163) (lf 990882084149493796) (lf 85771571798148)) (node (lf 131954281660560) (lf 7896107262643771342864) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045589) (lf 7379562420672666271798) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 1098993770618060882) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12147990677) (lf 878304191582781456) (lf 8117459203021131530290) (lf 12147990677)) (node (lf 101717107957911) (lf 8265042150715703230492) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 105014367084580) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 8117396129536604045320) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682637) (lf 13086916652) (lf 9003002008747719229510) (lf 121506840682637)) (node (lf 95509714816837451367415836) (lf 131954281152576) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 134155989721252) (lf 81368088805396) (lf 134155989721252) (lf 134155989721252)) (node (lf 17249018049) (lf 7748434228663000907788) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208417415) (lf 3309885) (lf 990873288056471572) (lf 11208417415)) (node (lf 32438747504683) (lf 1117010368419266646) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339945998) (lf 136347495596076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723048) (lf 1098983324385181746) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 3309929) (lf 8560235096289913225252) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 109961632350236) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843415) (lf 9298023806540972556346) (lf 1843415) (lf 1843415)) (node (lf 16712130743) (lf 7305541231908302716936) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 878301993364799516) (lf 1098976173398786098) (lf 12416376981)) (node (lf 66524816023605) (lf 13825065004) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 105012487749640) (lf 1827035) (lf 1827035)) (node (lf 114852565098911132447113276) (lf 8560235080896750436360) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319067) (lf 963877534318641198) (lf 1044950569519480914) (lf 1319067)) (node (lf 12953526433) (lf 14630469716) (lf 12953526433) (lf 12953526433)) (node (lf 16577781927) (lf 1098983322371915796) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 1044912086343712780) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 9518673074317735018500) (lf 3391773) (lf 1098955282677858316) (lf 9518673074317735018500)) (node (lf 1319069) (lf 864793393975787578) (lf 1319069) (lf 1319069)) (node (lf 8486466157489772093634) (lf 810743593928343596) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621465800) (lf 122606553235492) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 2885902347) (lf 3260747) (lf 1098959680724369428) (lf 2885902347)) (node (lf 59926403964941) (lf 100065222246416) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159128375440) (lf 8264961099116549947444) (lf 123159128375440) (lf 123159128375440)) (node (lf 16443662515) (lf 115461539381308) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 3342709) (lf 1098969576329019430) (lf 1204243)) (node (lf 64325255864341) (lf 6862999529118679597084) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855771) (lf 8265069196502723313736) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130793) (lf 6272631650169745866760) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361555) (lf 12483584058) (lf 9003056044246666379320) (lf 10537361555)) (node (lf 138001260044443) (lf 119858847760436) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 860280996711710732) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 9002677717688710758412) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 8560036929110215540756) (lf 1409359877)) (node (lf 1466531) (lf 1008911880586788928) (lf 1466531) (lf 1466531)) (node (lf 1646729) (lf 1116992771199516716) (lf 1646729) (lf 1646729)) (node (lf 7315742765) (lf 105014769451050) (lf 7315742765) (lf 7315742765))) (node (node (lf 1946296333) (lf 3424597) (lf 7748434241857140441124) (lf 1946296333)) (node (lf 16040452263) (lf 7084360451406527102992) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113218) (lf 981883680853753908) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389300) (lf 1099000917913403462) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1220629) (lf 3383707) (lf 9003001993354556440618) (lf 1220629)) (node (lf 1098979476296319124) (lf 9150422815860589019164) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6241869853) (lf 1135030259721961556) (lf 6241869853) (lf 6241869853)) (node (lf 8389615675) (lf 9002776794681489833992) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 16913031292) (lf 120953527566396) (lf 51131384569869)) (node (lf 35738221977645) (lf 12482936890) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852597349) (lf 122604942622732) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 747674511205515276) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1105927) (lf 3359031) (lf 9002812830075578630164) (lf 1105927)) (node (lf 56628003266567) (lf 1080977173353726030) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053962173196812426) (lf 1008911876090232876) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 891810587452366898) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 3473761) (lf 7453376408669798318116) (lf 3154255887)) (node (lf 63225878470707) (lf 1008885487811330064) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426781003847) (lf 9150485880549023481910) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513980596) (lf 1099000919389798492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 107212048072720) (lf 8560199075189475590194) (lf 1237015)) (node (lf 100617327796375) (lf 1008892084881096732) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553499295962) (lf 12818677855) (lf 138553499295962) (lf 138553499295962)) (node (lf 68727732084797) (lf 891787497708158984) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 990879889489084564) (lf 123156241842220) (lf 8117513259410799607882) (lf 990879889489084564)) (node (lf 516151) (lf 13422461000) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567)) (node (lf 9482761497348356702400) (lf 9002812825677532119052) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1122313) (lf 3408193) (lf 8560181044298291658772) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1135026965952036954) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197967) (lf 1117015860944044076) (lf 13893197967) (lf 13893197967)) (node (lf 17248952553) (lf 891817741928415288) (lf 17248952553) (lf 17248952553))) (node (node (lf 18143082815497) (lf 3260781) (lf 990882085223497764) (lf 18143082815497)) (node (lf 1482805) (lf 123155772080156) (lf 1482805) (lf 1482805)) (node (lf 2040033) (lf 9298059835337991585850) (lf 2040033) (lf 2040033)) (node (lf 16577781943) (lf 8559919828922833928200) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515671) (lf 927848736091652124) (lf 990893079265771576) (lf 1515671)) (node (lf 136901614297269) (lf 15033172012) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585337444088922204) (lf 909832137216704520) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1153060609606975708) (lf 990866692060708872) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826977) (lf 1116999921649516590) (lf 9003056064037875679324) (lf 1826977)) (node (lf 1630403) (lf 16912449620) (lf 1630403) (lf 1630403)) (node (lf 66527500755017) (lf 860285396368900132) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326217) (lf 891789699281633292) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 7305649324896429572116) (lf 1335429)) (node (lf 1319057) (lf 981891933633462330) (lf 1319057) (lf 1319057)) (node (lf 8486466157489704943750) (lf 900818886352863276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1004400584578973734) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3440973) (lf 7748380198661611896868) (lf 10403029131)) (node (lf 59927477723149) (lf 117657408552976) (lf 59927477723149) (lf 59927477723149)) (node (lf 131956429357200) (lf 8855274923874838855732) (lf 131956429357200) (lf 131956429357200)) (node (lf 16846315699) (lf 127556167467068) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422773267) (lf 3449251) (lf 828755793951522858) (lf 3422773267)) (node (lf 64324987297813) (lf 810733700471226396) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 1080973869248577608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018101) (lf 7305649318299359805448) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627475) (lf 13826023502) (lf 1044943972181000252) (lf 12550627475)) (node (lf 1126004372998013082) (lf 138550545711156) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 1004403881369075724) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 738667308729532428) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 7453250299084138692628) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1135014321366990912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6107553867) (lf 927843783054671916) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 909832139498405930) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 3473751) (lf 9002812838871671652388) (lf 80999653353768227677749252)) (node (lf 12953444497) (lf 8264961079325340647440) (lf 12953444497) (lf 12953444497)) (node (lf 8929206034056095482002) (lf 8043744285419708792884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187076642734132) (lf 111063493083210) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10182981059645553156114) (lf 3506559) (lf 9002839868166017318962) (lf 10182981059645553156114)) (node (lf 31339772796967) (lf 864776895999770652) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 9150666047623862812768) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599027) (lf 8117369107938839773192) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 102265520603180) (lf 134148204101692) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 136351925076026) (lf 68723839311917) (lf 68723839311917)) (node (lf 893029) (lf 1004392886789505044) (lf 893029) (lf 893029)) (node (lf 8657969249) (lf 7305676342096147333132) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 7748461254658811691028) (lf 4764803079)) (node (lf 127005875364007) (lf 119859854393428) (lf 127005875364007) (lf 127005875364007)) (node (lf 614413) (lf 963880277192015916) (lf 614413) (lf 614413)) (node (lf 16040911023) (lf 909832140035276850) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3162467) (lf 891802893421166628) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 9298140877041540218896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16577650899) (lf 9150593966940080570422) (lf 16577650899) (lf 16577650899)) (node (lf 8121147495) (lf 134153237332076) (lf 8121147495) (lf 8121147495))) (node (node (lf 1499287) (lf 1080971122617221136) (lf 8560235103986494619698) (lf 1499287)) (node (lf 9076653869361651925158) (lf 9298167905236374257692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 860277697908342792) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727329366109) (lf 1044909887320457224) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270363) (lf 136350381572140) (lf 8560280153176907939914) (lf 270363)) (node (lf 1564855) (lf 131954818023496) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1004418175557320724) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 7748461250260765179916) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188989884648439812) (lf 3522881) (lf 8560199058696801173524) (lf 1188989884648439812)) (node (lf 129205167055019) (lf 1135039060579942512) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 7084360467899201519662) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986913395) (lf 945860937456959544) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724190736521) (lf 3408241) (lf 1098968476817391652) (lf 79724190736521)) (node (lf 64325255864371) (lf 810733698323677212) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278219) (lf 7600959383852160712768) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393833) (lf 6124985639985762959368) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220745) (lf 1008913529384468508) (lf 7453376419664914595896) (lf 1220745)) (node (lf 12953526453) (lf 98967723868206) (lf 12953526453) (lf 12953526453)) (node (lf 1585337444088922144) (lf 990896930509520904) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139105000128732) (lf 1098953083654602760) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1826971) (lf 963877534721294388) (lf 1826971) (lf 1826971)) (node (lf 827477) (lf 136353804124246) (lf 827477) (lf 827477)) (node (lf 13282160193960349040712) (lf 105014366797860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408145) (lf 8560199054298754662412) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 738671709997269012) (lf 1597575)) (node (lf 15101075617) (lf 1135014320964337722) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 981883680853491756) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1004413778718703654) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3359055) (lf 7305676355290286866468) (lf 13624270987)) (node (lf 25841409253391) (lf 138548129792016) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834460741651) (lf 8265006135112823734324) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306159701) (lf 134155384815676) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403094675) (lf 3219847) (lf 1044928579018129450) (lf 10403094675)) (node (lf 99517816152213) (lf 819740899725983772) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332555817045) (lf 9298140907827865796680) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114361) (lf 8560027915313891016712) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698373275) (lf 14631067738) (lf 1044946171204288572) (lf 14698373275)) (node (lf 35738222026781) (lf 12214501430) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 1004411577950584844) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 8117306059743079727116) (lf 2023615) (lf 2023615)))) (node (node (node (lf 303109) (lf 3359023) (lf 9002776801278559600660) (lf 303109)) (node (lf 98967120789636) (lf 981894683016511560) (lf 98967120789636) (lf 98967120789636)) (node (lf 7181262859) (lf 1080966172666970156) (lf 7181262859) (lf 7181262859)) (node (lf 7584211051) (lf 1044940128319766570) (lf 7584211051) (lf 7584211051))) (node (node (lf 702640716170477700) (lf 3391835) (lf 8117396144929766834212) (lf 702640716170477700)) (node (lf 12886327440) (lf 8265006115321614434320) (lf 12886327440) (lf 12886327440)) (node (lf 5704933397) (lf 7084387493895012302902) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028069) (lf 990907379560972370) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312403) (lf 10939924496) (lf 990889780730888242) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 7600959364060951412764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 122604673818632) (lf 8389369941) (lf 8389369941)) (node (lf 16846315739) (lf 828737102253850632) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 109964249595948) (lf 909835983628353606) (lf 121506572230805)) (node (lf 68723570810909) (lf 12885590080) (lf 68723570810909) (lf 68723570810909)) (node (lf 827429) (lf 860285395295158292) (lf 827429) (lf 827429)) (node (lf 17249050865) (lf 765688909715030028) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 9002839851673342902292) (lf 11208302727)) (node (lf 1035923583015338118) (lf 138551552344148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 892941) (lf 1117002666804314156) (lf 892941) (lf 892941)) (node (lf 62129856946281) (lf 1004423675128807474) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 3309923) (lf 8560199067492894195748) (lf 11745222795)) (node (lf 102816485367955) (lf 98966515908636) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116066455) (lf 864793388674187322) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 6272523563778688778248) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 89620667007004) (lf 990889781804892210) (lf 12282159239)) (node (lf 1515577) (lf 12214255660) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 860285394489851912) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419804) (lf 891787500258377736) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221207) (lf 878307492130979886) (lf 9003056054142271029322) (lf 221207)) (node (lf 11806492703664705601592) (lf 117661569302606) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 81371108728852) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 891789696731414540) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13490004103) (lf 3260741) (lf 8560235087493820203028) (lf 13490004103)) (node (lf 1053937981793255562) (lf 6862891436130552741904) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16175079631) (lf 9150422825756193669166) (lf 16175079631) (lf 16175079631)) (node (lf 7986896947) (lf 122607895412792) (lf 7986896947) (lf 7986896947))) (node (node (lf 88520417976457) (lf 3506545) (lf 801731997163995174) (lf 88520417976457)) (node (lf 29140480991253) (lf 900805692213264412) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 9298059838636526469184) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 666607515668217864) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1515681) (lf 1335340) (lf 8560199078488010473528) (lf 1515681)) (node (lf 1116998273120780468) (lf 136351119769646) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843361) (lf 1098983321566609416) (lf 1843361) (lf 1843361)) (node (lf 1056879) (lf 6567707499954620760076) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 1135014320561684532) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834058006599) (lf 136354072559706) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803303) (lf 909832139095752740) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522833) (lf 8560235083095773691916) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 9003001976861882023948) (lf 155655)) (node (lf 4362346513) (lf 981891933365026870) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504451858438) (lf 136355548954736) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1117024664621465828) (lf 1004423674189283364) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1138699) (lf 3293511) (lf 9003001981259928535060) (lf 1138699)) (node (lf 59926403964965) (lf 9297861653864642740240) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174882961) (lf 7084369478396991160372) (lf 16174882961) (lf 16174882961)) (node (lf 16577896691) (lf 111063492804668) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187981) (lf 3228021) (lf 891803992932794406) (lf 1187981)) (node (lf 64325524332597) (lf 1116978477548273692) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139035) (lf 9150593972437638709312) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 8559955857719852957704) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 13087703092) (lf 990893080339775544) (lf 6107144219)) (node (lf 102816351084699) (lf 113261777895476) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 1004392886252634124) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 8117234002149041668108) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 7305658332095684329492) (lf 7158066364012550996100)) (node (lf 1351843) (lf 963877535526600768) (lf 1351843) (lf 1351843)) (node (lf 15638012103) (lf 900819985864507436) (lf 15638012103) (lf 15638012103)) (node (lf 1126030764498567338) (lf 1099000915765919782) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1155085) (lf 3162451) (lf 801730897652367396) (lf 1155085)) (node (lf 11745452175) (lf 1116971880478507024) (lf 11745452175) (lf 11745452175)) (node (lf 12470512451469814947858) (lf 9298059832039456702516) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 66528305913909) (lf 1044943978019749958) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013756563) (lf 3506557) (lf 8560199070791429079082) (lf 12013756563)) (node (lf 134702322458773) (lf 837755298235498524) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725718605909) (lf 9298276015816687157320) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 7305676339897124077576) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537050976269) (lf 16644333688) (lf 115455969345596) (lf 33537050976269)) (node (lf 33539064438813) (lf 138550679928886) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 1044940126306500620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 747674507984289804) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074117765) (lf 3277107) (lf 7748434233061047418900) (lf 11074117765)) (node (lf 1368103) (lf 963883583041880142) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 105558753935404) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 1004403883919212594) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3375457) (lf 1044925280483246116) (lf 1171471)) (node (lf 16107700368) (lf 8265042144118633463824) (lf 16107700368) (lf 16107700368)) (node (lf 7852433429) (lf 864791189650931766) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040563618513076) (lf 1099000918718709842) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147925125) (lf 878307490117713936) (lf 891810590002561074) (lf 12147925125)) (node (lf 135802102669491) (lf 9150485866255372320796) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 122606687084582) (lf 123709890977949) (lf 123709890977949)) (node (lf 9298289549712696230074) (lf 8560117987306438590472) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572181645) (lf 117660831105068) (lf 1044943972449714246) (lf 121506572181645)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 105013293056020) (lf 1892455) (lf 1892455)) (node (lf 17248952545) (lf 8117369110137863028748) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355901063) (lf 3326269) (lf 1044916484390223892) (lf 13355901063)) (node (lf 58827831894059) (lf 1008926176385433690) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339913230) (lf 138546787287084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200706664) (lf 1099000916571226162) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7600842263877932630150) (lf 3342697) (lf 945846088949710884) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 10469670940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761481) (lf 7600959380553625829434) (lf 1761481) (lf 1761481)) (node (lf 16577880279) (lf 7453115184498247565320) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237141) (lf 837759151358033948) (lf 891813885987225656) (lf 1237141)) (node (lf 1405189058262908980) (lf 688172) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1827031) (lf 122604673794056) (lf 1827031) (lf 1827031)) (node (lf 114852675792886373586534460) (lf 945830695786921992) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 981891932828155950) (lf 9003056058540317540434) (lf 1319063)) (node (lf 17248559289) (lf 15033172052) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 1099000914557960212) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 76973062193164) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 6567779561946705330196) (lf 1106053)) (node (lf 10805813393) (lf 878307492936286266) (lf 10805813393) (lf 10805813393)) (node (lf 7896134315035445444742) (lf 819754091852234796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664621449416) (lf 1098983323445657636) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5033517067) (lf 3293515) (lf 6272640672762163413028) (lf 5033517067)) (node (lf 33538124849165) (lf 105562780467216) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955221397648) (lf 7084387492795500675124) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880275) (lf 122609640030268) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 3252619) (lf 801734196187250730) (lf 3422724115)) (node (lf 33538661720085) (lf 7084360458003596869660) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407790235) (lf 9150512912042392404040) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775456441) (lf 6567779555349635563528) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 12886237248) (lf 1098979471933669432) (lf 10537361547)) (node (lf 855786745484361882) (lf 123157382692916) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 860285394758287372) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 6125057699778824273932) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 9002758786880050085908) (lf 2483101701)) (node (lf 1351717) (lf 1008913531800387648) (lf 1351717) (lf 1351717)) (node (lf 15638012041) (lf 1135007169977434156) (lf 15638012041) (lf 15638012041)) (node (lf 8389533805) (lf 93464864194602) (lf 8389533805) (lf 8389533805))) (node (node (lf 3020038157) (lf 3359063) (lf 8117369123332002562084) (lf 3020038157)) (node (lf 131403384971431) (lf 7379508356586416799760) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 1008905279020630068) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582258228) (lf 1004423676739420234) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 46732801187861) (lf 3408255) (lf 1044928579286925354) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 9297996768450533867548) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725718605853) (lf 1135039055815114836) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332411) (lf 801715504489578504) (lf 8255332411) (lf 8255332411))) (node (node (lf 85835946946058649289785356) (lf 107214061027372) (lf 1098999263142838332) (lf 85835946946058649289785356)) (node (lf 35738221977629) (lf 117660227125306) (lf 35738221977629) (lf 35738221977629)) (node (lf 860261) (lf 1098983321835044876) (lf 860261) (lf 860261)) (node (lf 8658034801) (lf 6567806579146423091212) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 828743699323617300) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 1117005970372755534) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 1116998268757737516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 891817741525762098) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3490145) (lf 7748524313849688014884) (lf 5301739535)) (node (lf 63225878437907) (lf 1134986279256752144) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248672278) (lf 1008906378532257846) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135043461982748852) (lf 127556167499880) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 909824988512075826) (lf 5838921751)) (node (lf 135801968418983) (lf 1116978477548601372) (lf 135801968418983) (lf 135801968418983)) (node (lf 123160135155868) (lf 1004379691844468744) (lf 123160135155868) (lf 123160135155868)) (node (lf 68727732019261) (lf 909801896486076424) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 990879889489084556) (lf 123158389325868) (lf 8560235117180634153034) (lf 990879889489084556)) (node (lf 516143) (lf 117661166649416) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 909832138022010900) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 828739301277106188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188959098322862084) (lf 3440961) (lf 9002902902068126203924) (lf 1188959098322862084)) (node (lf 90068884532266470469812234) (lf 1080987068958376032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 1135030259721961516) (lf 16040714439) (lf 16040714439)) (node (lf 1974505) (lf 1004411580903374904) (lf 1974505) (lf 1974505))) (node (node (lf 1224988445433233416) (lf 3309933) (lf 9003001990056021557284) (lf 1224988445433233416)) (node (lf 33538930286643) (lf 131951865233436) (lf 33538930286643) (lf 33538930286643)) (node (lf 2040009) (lf 1116994970223018042) (lf 2040009) (lf 2040009)) (node (lf 16577650871) (lf 630578721870413832) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805747849) (lf 107212853379100) (lf 1044936275599523896) (lf 10805747849)) (node (lf 12953526455) (lf 16107044908) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457348640) (lf 1004413776705437704) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 140754468946164) (lf 9003001974662858768392) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1269911) (lf 837768497676632116) (lf 1098999263142969436) (lf 1269911)) (node (lf 1663171) (lf 119861129461846) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 1004400584444756004) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457291) (lf 9002902897670079692812) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 7748371182666264117268) (lf 1597573)) (node (lf 1581217) (lf 1008913531397734458) (lf 1581217) (lf 1581217)) (node (lf 1646665) (lf 927840484519739436) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 1004403883113906214) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 3457357) (lf 747687705345048612) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 123154966773776) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 9297996781644673400884) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 12818677820) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 3506553) (lf 828755797172748330) (lf 5570453523)) (node (lf 101716973740197) (lf 8264952078723155656732) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029609626) (lf 1117002666804412488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283577) (lf 7453223270889304653832) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111123) (lf 688163) (lf 108858899480636) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 102266795671606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 105012756185100) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 7305649320498383061004) (lf 2056383) (lf 2056383)))) (node (node (node (lf 106501) (lf 3326251) (lf 8117333085738890510356) (lf 106501)) (node (lf 10773348927598900822020) (lf 927851487487967304) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7181295691) (lf 102260219002924) (lf 7181295691) (lf 7181295691)) (node (lf 8389500973) (lf 945860936517435434) (lf 8389500973) (lf 8389500973))) (node (node (lf 86321394720907) (lf 3490135) (lf 828752495416639524) (lf 86321394720907)) (node (lf 16174817455) (lf 9150404794865009737744) (lf 16174817455) (lf 16174817455)) (node (lf 6241820755) (lf 8265123228703135580212) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028083) (lf 122609103372362) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981059645083369476) (lf 3539327) (lf 891810587452342322) (lf 10182981059645083369476)) (node (lf 30239992635415) (lf 8265006121918684200988) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402717) (lf 9298240000213807661152) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 8560090965708674318344) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 107214866432044) (lf 7748542346939895201862) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 138550948364346) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 1004393986301149204) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 7748398199865981878284) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3326265) (lf 8117396136133673811988) (lf 4765048839)) (node (lf 127005338427527) (lf 123158389325908) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315480589) (lf 981894675969933356) (lf 7315480589) (lf 7315480589)) (node (lf 16040714415) (lf 945860937054306354) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3195235) (lf 9002902910864219226148) (lf 9731956871)) (node (lf 102816619602099) (lf 9150593946049359642640) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134423) (lf 9298276005921082507318) (lf 14430134423) (lf 14430134423)) (node (lf 8121147479) (lf 134155384815724) (lf 8121147479) (lf 8121147479))) (node (node (lf 1761431) (lf 1116999919636250640) (lf 945853785531105330) (lf 1761431)) (node (lf 9076653869361651925142) (lf 9298275991627431346204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295900) (lf 1004392885984198664) (lf 138553499295900) (lf 138553499295900)) (node (lf 68727329366077) (lf 74774038937608) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270359) (lf 136352529055788) (lf 990902975944425546) (lf 270359)) (node (lf 1564847) (lf 136352864600136) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 990896931314827284) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 8117396131735627300876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188989885118226438) (lf 3547567) (lf 909808495837659156) (lf 1188989885118226438)) (node (lf 129204361715851) (lf 1135043458626453624) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101190345) (lf 6863008546213539004462) (lf 15101190345) (lf 15101190345)) (node (lf 8255348851) (lf 1004418177973239864) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956877) (lf 3441009) (lf 765703200144965670) (lf 9731956877)) (node (lf 33538661834789) (lf 819740897712635932) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961242) (lf 900825484228100160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122665) (lf 6272559592575707807752) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1515669) (lf 1080971123422527516) (lf 8560181064089500958776) (lf 1515669)) (node (lf 136902151184565) (lf 109962840309806) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843421) (lf 1044940126038065160) (lf 1843421) (lf 1843421)) (node (lf 140754468896988) (lf 6051198665889813790732) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1237135) (lf 981883680853491747) (lf 1237135) (lf 1237135)) (node (lf 696325) (lf 138552827412566) (lf 696325) (lf 696325)) (node (lf 13282196222757368004680) (lf 122606552842276) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440913) (lf 909804097791148044) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 9002749779680795328532) (lf 1204363)) (node (lf 303139) (lf 900827140743299136) (lf 303139) (lf 303139)) (node (lf 7047028745) (lf 1008905279020367916) (lf 7047028745) (lf 7047028745)) (node (lf 16040943787) (lf 1004418176765280294) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3408207) (lf 8117333094534983532580) (lf 11476885643)) (node (lf 61026049810471) (lf 819734300642869264) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026200147) (lf 9298023803242437673012) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727329415253) (lf 909835989198389318) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 3375485) (lf 93465736609834) (lf 12013707411)) (node (lf 134702322573477) (lf 9150404801462079504412) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321755) (lf 8855446071655795523656) (lf 6510321755) (lf 6510321755)) (node (lf 17249018089) (lf 738665112927502344) (lf 17249018089) (lf 17249018089))) (node (node (lf 8043618171440365453450) (lf 15033720928) (lf 111057922768956) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 117659958689846) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 909832137485139980) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 8560027917512914272268) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 6789203541226405904404) (lf 9463472261)) (node (lf 125356406513826) (lf 1008916280780783688) (lf 125356406513826) (lf 125356406513826)) (node (lf 12175328519692063694858) (lf 1116994970222805036) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584211047) (lf 105014769844266) (lf 7584211047) (lf 7584211047))) (node (node (lf 79174300680324) (lf 3473755) (lf 828752498637864996) (lf 79174300680324)) (node (lf 16107700398) (lf 9150449830861283524624) (lf 16107700398) (lf 16107700398)) (node (lf 64327135158293) (lf 837769591886659638) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 1044950575089516626) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147925139) (lf 13087408144) (lf 1044932977064640562) (lf 12147925139)) (node (lf 93696104730989123407757334) (lf 900805693018800156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820701) (lf 105012488036360) (lf 6241820701) (lf 6241820701)) (node (lf 16846315707) (lf 7305739390291907379208) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230797) (lf 113260637044780) (lf 9002956972751445442630) (lf 121506572230797)) (node (lf 68723570745373) (lf 117660629778496) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 1004400583371014164) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 9002776796880513089548) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 891794094777925652) (lf 13355786375)) (node (lf 1035927981061849222) (lf 981902379597906006) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315628045) (lf 1135017065582231596) (lf 7315628045) (lf 7315628045)) (node (lf 13577380161132323242088) (lf 1044940128856637490) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 3342691) (lf 909817291930681380) (lf 13892706443)) (node (lf 133603213615283) (lf 100066027552796) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798001593970114710) (lf 8043645209526441345082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 6567671468958578475016) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 107212853051420) (lf 9003001997752602951730) (lf 14429642887)) (node (lf 35737953558581) (lf 12482723884) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 1004400582565707784) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 9002902895471056437256) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221199) (lf 900827139535339566) (lf 1098989367538319434) (lf 221199)) (node (lf 96718788228421268288241696) (lf 119860592590926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 105013293449236) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 909804095509331980) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907717) (lf 3293509) (lf 945837292856688660) (lf 9731907717)) (node (lf 1053944578863022218) (lf 7084252365015470014480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190289) (lf 864786791604420654) (lf 15101190289) (lf 15101190289)) (node (lf 8255332435) (lf 1099000916973879352) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731940489) (lf 3539313) (lf 9002812839971183280166) (lf 9731940489)) (node (lf 64324987412517) (lf 927827290380140572) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139091) (lf 1008911876090396736) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515448) (lf 7305577260705321746440) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1515657) (lf 1597484) (lf 909828287046959160) (lf 1515657)) (node (lf 1531963) (lf 100067638165556) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1099000913752653832) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 6789068428839538032652) (lf 1007735) (lf 1007735))) (node (node (lf 1318945) (lf 878307492667850806) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 138553095848026) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404873) (lf 1004413778584485924) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522835) (lf 945832894810177548) (lf 3522835) (lf 3522835)))))))
set_option maxRecDepth 524288 in
private def p35133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40a625d84c720514cce1d993318a6a4c0a997c203073a06140d9532d833603540fe532b8f62157c9928499117622f44968923118e22c42b881d7099d4ca63d8853526264c9e10288d30366204e43b8812a607082c981532583161ccc24c84f6a647020c990c21503014c7e39d83908aeb156c2ba531d8ace158c278531b8bba182a98cc6490c8e169a98bc3d502aa0d4a37ec55b0f6215c437e93159196244e48a8912a627156c10285350ae14c3e5de8bbf09322f02782d30f1e0a06ac0d68ed89e0b3c140d38eeaa6231774303530f9dfa3b8c0d48f528cd30ab433482be9ff3114c22e8ff8a61b421c25e91e2a61700ec09b9309a5760fe2258c69709612ce661f8b39165a0e6c5835109a05e12f488453079bce12f476351a9a0d612f48d444b1825612c2982cfe1097a3e02981c55b0f7215c493c83e0a60328cc1ce8a1a99c70fbc31285a6987f338c627839d187d0e4e1e98392a5ff07940f78180906f21a441b52fd83da07ec0c052fba5d64be610681ef03994bde09084b2a5eb4bb497852f385d6009c139819907294bc602e825ea5df15942b384aca5db17942f087a285a7089416952eb841a0602671c3a70766338a677cb4f19de0e7468052e987e2048425852e78e760e4a972d2e5202e12dc80c52e5898612f4871526d8f7a49b21f5c7c107d54b8e1f884b0a5c3173402a85f725bf01d496ec8e50fd723143f552db82aa0d6296cc2290bba096a96bc3d1042e0faa1cac3d307294b561e9873b07294b4e0c881cea5a31894051827ea59f152c24a52cd8f4e1a943b04245844e170c18f8244a59716bc2fb52c98caa19442d352c78446022413752c3a5864b1c2299004a58f114496152c5883e16bc1fc52c39fee11647f952c18446023c137487f918a21fa95fc805026d201e4628806847b011c11e52bd808e091295dc881101321a440452b98b2a165c3a352b78b1a163c3a347e38bce1f8a95ac12f03654ace3cb879304ae0aca958c3d10f9608741f552af8f821dca956c643079e033415052ab8c8618c433152a98f5a0f7a2b9c55b0f6a15ca94dc227064e4a6a953c5b70c2a088c044924f04da20bc40e52a590862002951c0c50f761e8a390c3ed0ad2159c20a470f8e1e1c843d152a185660274072844a9087246c421529f8c6618bc637529d844e0c8c94dc04904854a6609584b4867b0f3419e52978fce21ea939c3c924e509761148069055a097294ac09908914a4e0c9818f08914a462b3815b004e06340fe528f90d620f6496883ca51b156c2b981b125172324406c9231019031639b87350b4d0306060801101894a26114825ca50f026422547e384521f8a942c3d107d54a0e2df871b0c0d4a060ef80f0a4ff1ce42a48772a4fb061c27c527b8132113293cc873119f234446752778b8249d60238240a4e7082c1f152718e66062c1c1526f87a61d0c936c6470f4549ae2b283d30e8a1e8a934c69702560b9a0e9c6870b4e1b8436541d183a207940e952678602131c932c10f0271498e2d88236a4c3175402b8406a4bf01cc48ec81f0fcf24743f3525d820202f292dc05500e9496608380bea4af068427987490aa9495610f881d10f2238411b83f90d4e17da929c73b0f4549460268074898b1d5426286b2a49f087c01a82930471493601f8101017d23ae48788eaa497196c16052498eae1aca3ebc7d712121aca923c6ef02c20d5a922c1090109490e00c80110109490634a874505d148fe25f8111027148f609c880590461c4e47888048e0f1c1c38987a2a47721344968910a4731ce428a52378b8208fa91ac097017548ce386871f0f4548c61f786250146112a915c5830be9047604b82a504f9046e08e811b03f920a69158828a45f15a432b84748eef0a2c84f47758eea1e1c3bb520d845a0c84906482d82aa0dac0c047df8fbe20b2916c82b110f2314443488b8f0a1994495892d11e5220e48d888a8fa31f44441522b9236238244bc8fb112d20be48d882ea453055c0fe48578fbe215a454c7d71151238e2e684048fa71f4c47148478fae211a442c7d31109489e1138323047948962e08240a447108c30452218cde182290fc2270479223e08f814a8fb71f6c447521d8f5e1bfa120c2270481486e48d8828908b2114418c90f106148661138244a42f04840a5521581e6484e46687f991f61fe20adc15b02be009a0aec15d02b2009a908c15302a2009a907c73903261452670c637015e11823f1c06904bd1f8642c892d123d0f861e483e08d9f190c3da855d019a08242b988c7119a1f8c3f088bb0ff223e427c80f108ae198a364c6cf0b1e1b2266fccdf06ca0d7c5d24cdf978e0d845cc4c4b98960eb41cc8c391876147461b4c4ba41e337c1d08c4b0a3a313266fcce10a3a337a907cc4707423372906c11f0d1a0b9a905c1e703de073a904c45b08aa45ea903c18f03261132902c45508ba45fa901c1e903e2073a8fed189062242f28fdd1fb1fce116c8d651fb88ba11647f14235843e08d28fcd1fb23fa47e2900cfc11f2a0bfc7f451fda3fa432c1789142a3f747ec18382ef060642d28ffc78f0f0e06441c951fd85ea0c2c85351f9a3f247ee8fd82fb062242928fdd0c105ee44d28fcd0b722660bfc8b951f7808a052a8fad1f523ee00ac0178f76a3ef47d477980351db147d6016803300723b6a8f9c20b07bd) (ReplayFast.packedGroup 6 0x48a62b39228a783081c05793a0a77f050c09e8026a77b09941c253bb916613429b3d3670cc54ee60ef93a0a76f209c44053b5907a1fca9d9c1f703014ec6399843509f14ebe3a28518a6eb081405592c126ea23340ef87f901e14eb61fe93ab8dba053c26853a9830a14ec10288c9101a02b40da53a782aa0d5a9d2c58f05cd4e8e02280bca7430f849c080f0a70f18bc3d48543030e1cac21a8763270e13e29cfc8bb10154e763b18929902624a29cdc1b5101f203c0785399831613e29cbc05d25114e56992935aa727177494453918f5a0f829c7c1930a2d4e363208464a717179c209538790d2249a9bac20526e94d963d493872581248e39689230c860994479883d10b24d941504667833a1d1428b46618cce1df4330538984064e129c3c8c9119a240447c9382a70b1edc1f053838ec61e0433153818ff621ca9bfc20b26fb1ee41f0937b90e6233c2ba53798f720f829bbc04324314dd6960928b03694dce0aa837ca6e316fc305536f830a06d29b6c09901854dae0da928b26b54da632083fd08cd23fe43a88fea6cf4d142ba536583be0e129b1d2e101094d860c3872b093213da9afd35b268b233c47e532d8c8a0a8a995c6dd029e106c268480f8ff2203a992c76325eb240446452f38092170490c5215841202bc90a935aa5c3016402d81fca5b71f6440a483b907624a2940d28103694b160968180a557485496052a983c6236a953c0f10cc61ff447f52a18b724d3a946c72b11a149f6021921ea4db1eac29d935aa4cf04ac34b82e8a4c7003c00d814aa4ab08b497951f38b724952158c3d705611b3e28f86ce926f1b5c995493587aa4b6a499c41d25c124c611492f4925f0814946492d87de4a82495c229268915c63d8857092471ea495544c58b661312490c5652659246e2ae9324922b00c4962490f8e6e49b2484c3c9255123ee14992a691a3157493e48c5843e498a460c03b24cd0476115811c85a308941684231843e08c21f1c3c907c50a861e782a084d7088c135426f844609ba138c22304e109b6111826c867f0f3419f425184420942127c221049d0a8e1e782a286830f341a0433b879a0cea11bc21f046d08ce10f823284d3088c1344239843e08e216ac22505a921de1e491f287bf0f241ef43dd87920f721edc3c907b513e62ae84f888cb1584232411990ee046243ac87710e9214e43b8852907721dc41d47fd90ee1ff20f1c8d103c5204646888109133234444c48a591a22292434c8d111811fee46887fa801b21a4006486790d2219a413c869104d1fb643487ec909721a442547d9918a1f623f8c8c50fe122ae46288aa812323ec04848f991f623e2451c8fb11451a1648a8684915b245445648b3922a22ca480c923124122f649188bc9127248c449485b9246216a41cc9231071235e49688d68fbb24b43ee48bb925a22ea457c92d115d2276496889c90b324b442c484d925a2132478c8f11211218e478886290ab23c442a4861921e218240cc91b10311f3e48d87ce914f246c453478592661e1246fc9370f092376497878491b724d43c248d992621e1246bc92b0f091a1648086848b13236c2c448d591b2162240dc8d70b11206646a8588902f237c2c4481591ba16220f1c81b03c51ffe40c81e28fdf205c0f147dd902a078a08cc7ff023102463f78090801b1f7400647d98fb200323eac7d500191f3e3e7800ca6bb11a4227438387960e0a1c2c3cb070913ee2ae84fa89ef157427b44cf8abe133a268c55f09a1119e2b08466a6b7156c2b8456d8ab615b22b7c55b0add4d261159348a66f082c99b531f87a64c7a91cc56524710fae1e883eaa5e308a49784ce38456338a973c3d325cd4bde1f892f6a6b30dd496b52bd844e4af211ec22704794b061048572a4e71ee493952b38c364b02070c0e125654a4e1f79292a52b0fbc94a52998d2e4a6293dc3ef24f5493e2db924ea48308b49205271879649c291bc227246d4a1e1f79286a41f152490752278092489a159c3d7056508fe113823e88eb15a423a4279845609e213ec22b04f909ee115827a8a231594288444f87de113a224c3ef0891111e1f7844686ab0f541aa435987aa0d621adc3d506b512b61f884ac872f0f4c1cb439187a60e421c7c3d3071d097e114825e84b708a412d42618452098213fc22b04fd0b8e11682e285cf08b417344b587e212d2257c3f1095d0966114825888270fb420944df8ace137a1a9c3d506a50d5e1ea835685d708b417542e5845a0b92174c22d05d10a061158280882b0fb420a441187da1042206c3ed0819103e1f6840e88970fbc225444d87de1132259c3f1096514662b285188a2b159428a45138aca144a28bc5650a2d481e1f79206a6830fb49a0533986e64ce2977c3f125dd4b4611592d0a537170c94d5269845a49a2923c3d5248d4d5e08782d3254a04e212ec5e704b94d5601d83f8a6a74c2409c46c78b2e1b1a45bc8d1116d213e48a884ea6a306440e4424384b2096c007858b04854d3e358934d87f24d2e43f890aa213043c9855029a05244229a4c2a7013609f29a3c80712154d16030933d25114d0e2f285dd0e4d0ac63d182b103f94d0603485e708294cfe116873b0e6a0baa99ec0e101ba009a99dc0170b22090299cc3d50dca05541ab53378ab61ee42b85331873a4cc299ac7390a921dc2258c3f10961)) (q (ReplayFast.packedGroup 6 0xbb40868ddb1d2a12f414894de910b22146bbce091d9e524c6bb8d9b08ba369a6cdcd9b08a63ac2716c0970501366ea798ea70836015401e950b1c7a0a1ca798ea707aa0f5c12d8d9b1112209c11c82f71d29366e2ca85c7250e35e623184049aeb15dc24a48859b3622146b6d4931af122162298d692a16221430a8e2c910b114c6b4881b0d0622126b4d4931ad922161ea83d704b2096ca4980190b2a35c422684fd08b235d240dc4531d3e089440d888529e60f541eb825904b6524c02680190b2a35a46b6844b0832118c4714e9fa9e60f541eb85c70b9a098402e8d689c5b524c6ad4d9ba9e638b46fc8ea905870b0c2298e9e8587107c01e94f307ae0f44a858e33050e08d4412881f0fd61f4c22e8d9b2a2a196c161551587aa0f5c2fa85c724a20982716ce2d1c16114c6fe85cd044a542c6f586152a2a205433986831c020f541eb845908ba38146c284fd013212cc226801b0b2a0982a8ac031083a540602a9500aa2300c4a8a5409805e173420e805507ae0f44440887b0fda1f4c03994090be9541ea8289149c5b00bca8395112a2a231411a82f7050e38b2a8ac41d2a270154a7a5511805e107402a94f5118a0bdc74b550f805e107402a950d8fca01d2a83d5072a163ad422a94c71b55542e1e983d72a1318940518280aa0f11742299507012e028c6cf550787a60f5c13c550591021fb403a5503a9ea08d2a80c7eb00e953fe2c5825aa9fb4f3c2fa54fb8c2a2062a7cc807027153de2ca844aa7a316c49e888c4a9eb247403a54f387aa0f5c2f3806904c153c61ea83d725b153be1ea83d7088e11242ca801904c153b600c80bc8587041c16154eb8b7e4882a74c1450a9d539e2349230a9cb13f493d54e389a6538602f8412a9bf4afc11c54dd89fa1532a6dc5770aad53661d58c30a9af1a2c36254d5807204daa69c3d307aa5346095869705d5533e47586388007000c002826f108a0b52a66c4fd0aa9532e2e18240a99303fc15e54c787a60f5ca5c54c584f609e4711c58d002209026c4d4c51b12117471154c587ae0f4408382bca9870d8ca60c137268e1ac2a5fc68d05c952f61ce8c96a95b52b411b51f7838e47daa5dcb0f161a0e7c58d54b9812e09e2a5bc41d0b9a015420354b58072201609b8805046d52ce20c85cd259552c62ed8412a95f1a0c08b84a6a95b1ac44788822a957201c09b54a987a60f54a53c2e505c652962c794a380264862a4dd49b06f9528633d86b0a81303a4a04549f8d164bdaa4ed21328f1526e3c7879d02ee1c9aa4cc71d06f9525e02194958b864862a49c3d507ae524602e8258a91f190c331548d87622422a45c3cb0e5a235a9d0c20727414ede9db8234a913126421a852523994f6634a93d88ec71cb43b154878aee1232118c0390461521605682010369520e4008136a7b7034c9ed48b5819e22d445788a3118e119c3be9478a90301d4a3fc91d046d50de0ce87450a2903563d5943680ff035406b802680f7063c0c6807f00f6009a9c0d38107c551f60c2872d070551ee104940aa8f308242ba54778b7a0fe29cec3ab27394a7e0ae802705b20d5a69bc6410cc531ae69b929f18d534de94f86371a6d51d62f78c00a8e71b5ca358917119e22dc2ba81d7099d51c6968822b0a32027c0cb827f0b3e009aa37c6310ecd51b60b084dea8d71b5c37f5469831a0722a33d2c308aa11748eb4125825204940fe54658c6618bc639546388ea122aa30c1cf25a6063c13f545f885e1832a2ec5370a7214c45a8545b86ea0602a2cc3d3032207f2a2bc191072950c60a79430a7a70c749e9545585da50e48fc485b90b621b29bcc20b26f1514e0c892e6956f0d7c55b54518d1a1b2aa27c1870a524ad29f6c1f126920e529e4c2010f5202b49e4460f91ae4fb2306c60d0b16183a940c2010ff62044940526da4da513690980f090a3053c36e81e310a20cf2a25c8a909514fc69f880f0a89300fc05d543fa87e065c171544780a60942a1fd269287e0b92a22c1dd0709510e102926ca8831cac3b1543f8d2a1452920c79124820d5aa1ec8a3119950ee1a986e905d150e608f82e2a86f4d6c97a8760a72b1eac9ca543587e20fbc289543383220732a18c6dd06794eee354812f210d22869dd88a0925324a40da542f902221729cec1850e5a4e740da53658c624d92a16c7d3103506260c48382a8571e5c3b954298bc6104aa13c80d036950960c98547039d508e2c6859d0d9550862e1823ea83f487c11f8011283b163413e541b9166232aa0cc73704fd505e2df86caa82b484c9e25413917a2322a08c36f2561503e1f0940d836a2044439540b819e03c2a04c65b0589501e9db83f8a79318bc9e4540582ae137aa01c5c10c15500633188fd119e15b29ffc18d031e009a9fec64327f718cc33153f989d6123a9fbd335039a4fd634592e8a7e707f41a682b2a7e31fe43ff53ef917a227a9f6c8f30cc54fae0c892d4a7ab190c06688c7119a20f43fc88f9255a4f5407853e983161ccc36753e78f121e443b953e58f7e4f8e39d8772a7c3227423253df8dce1e8a9eec43527b7191423253d98d221e8a9ebc64505414f561468662a7a7012490c53d18bee4f3e3e9881ea79b481c23a53cb8e7215143b953c9819a190c95353c7830a0e740da5391876e4e429d4c20124da0eac9d453c5819a03c29e1c7990565) (q (ReplayFast.packedGroup 6 0x242c30a88a7103221fc25385c70baa0fe42658e6d08a6105c20684691ce1099e6f28317187e3b3ca4d924929a60bb4161822104ce374c6c08dc70cf212eca6387571b721acc30a8903103249dc2e78dda84cf1e3c3cb876f05da0f543ce803b098e18a4482867902223204a6392770e4e38f474a828b0eae358463c890318e6099c1b18c2e99030444263803b1b2e3584a55890a98f30f541eb83d11902530c63c49059d7e49dc6d046298f1e1e5c3b782ed058608843ce85eb0b9e1be439386290cf23a343ab8c0a8c53131c3588903120a20643e986290be537961768ecf29364924a6983d707a237946d78ec524ba12f493b8ed3257e53246be4c3f9d9e30fc76a4ecf87a60f54346831f05c930fea4d924929a60f4c3c7879d07a21a646ef8dab1d8200ec26381110cf253d473d830d1d2e49dc3938c3f1d9d53d618b94a8a9370f4c1ea831d28714afe20f930a987f1be461f86b1268e04e2924c5b9110a16bc9248e0f1b5e49dc76952498b6a0f4c1ea868d05ca0c7c70548858b7a2214a4d5221803202fa75ec5970b1e182a716c013003e02f26b8c3b7175122164428d71020e36026b8c2c3244203a401e94d3061208dc41288070fd638b475e9249257e12f407f8d70a57f497401e8309100949760869518a493534c26380ff24ba35c275ec03d061208dc412880729a63af2910c03d110a534c0838da11b02364c91092491b5d488618a9221046d49261e983d50d1a0c6c1725221897e044495f4e2d80a601ba6b0c4bf0cf24922442c8851ac1099e161822107a60f541e88c251862092c13388189ac30f541e9943905da00f46b0890d104e08da6b0c1751ac136261e983d71c5935861ea83d328720bb4a04858f0ce6165c90694d31b1248846b084bb0d5a3a343ab8ec09ac30b0c9108d6100a600f411b88250fd63b4c037807501d2105ca7a84ed0cde1252910c03d046e209443f83f90d62105c9108ed29b131bcc01e83d507a650e417694090b1e19cc2cb920d29a60b0c11b88250fd621fc6c494f507f23584a8bc05300e9362617683d31d7e3b4c74a84bb0d6636241cf8baca9eb105c3054d8987a22ef26b0cd71097635f2442d4d305860f4c1ea803d110a4834a0494390ce60bb418c88c5104623c40ba8d6100a6107ca7a4d619ae235f46b084bb0d61354637c86b0910b00f4a6983d307aa22146e98d811b1212ec25b8de51bae1a3417582e50026006c176831b118a207c3e995072a6e3542a83c1f903d601b40c04d89807a0b0c6c48d5100a6107ca834d89807a0f4c1ea803f1b12379434682eb05ca006c17688c5104a21fca9883f89b13534c6e986792a2e05fc6c45517807a231441188f10d621be40bf8dc0910b00f4a6983d307aa54a446288251046201c43f88f1110a131c48a925d1ae205fc09b8e75021a1be417586730d6149760888136910b00f44628825100e534c4428ebd9b42044425e8136910b00f4462882510fe201c44294c729a60f4c1ea8e371c86044425e868d0272245417581a11ab6004c00f925c910b00f416188c5104a201ca6995272a2e004c00d952d09863af4a9c8d7100a6107c4425539903e1f4ca9bc2c30b9e54c42fa95358cb654ce0808577085a1252a98c4172a5f0404042552d821a04e40d0952caa4f209440382c30b9e0f4c1ea8111097a04e40d0952705d654b6009801f2a57041c05e55278ce61a34a935529807a0b0c2e783d307aa0f5c176831505c60b9400f86730b3a1a341408e432a4e08d41438ed4aa4f0b0c110881d1032185476a55258cb6041c1eb83d10589548e20e925aaa4301cc96e85f4aa3f0e040014d9f9b1a542c6cf551d8b9a17d2118c91d046153c634592e29b130c2c18a8dc085873624a7882c2aa37167414055198222545e1e983d529a60bac3468ec4aa1f4a5c1fc54df838e02f2161cd8929be0b0aa82c887102953fe0189504a9df170c1939218a9bf0f541eb94ff07aa0f5c12c94b3801e0902161c2c30b5e16f470442c385863622a4dc3d707a20af2a04c3d307aa3aa608f82ea9d3f05dc6f84da78cb617d26cdc1a10aad35e627e84ac9aef131c8844d6d807a502411b4d6980aa52026b0cd7d0df23582442c0392901206e1778df48587221416182ed1b4e206c70482ff1cbd206e1768da70d320f541e8881b1bda0bd41808df1293636ca40dc2ed1b4e53cc1ea83d705fe3a7c727469da79e17ca161c88529e6366c33d8d770d3a37e475482c329e63aa4229881b1ad21854a858e328d3b35dc34e8e0b1af235b2a04c81f1d4f1f4ca594d79807a10642e6867b044a0154a8794090fa220641fc8405098212ec23184371d923b0475a84fd29dd1a766bb84190b9a19ec11283d307aa0f5c34e94931aaa015412c825b003216541408deb0c2a114c40a8dfd110e35e42254d9b9d4e366c72f4ea79b363a9a8f9d407046d366e1e983d507ae545c12c469d807a087c20c85cd046e47cc412881f10fe1f4c1fc94b30bea1a743148818910b0f4c1ea83d7110a366c75394df2a2f006c175859704b55456a888236a9bf0f541eb82589d4f53cc1ea83d71c9e37b474fce6104b23a7c2ca803d07a60f5c00c805d050235747149511050e08d274fc3d507ae096a6d3c3d307aa0f5c17282e30b2e006c1304d9b87a60f547048ed31d9e397c01e94d30d1a0b9417583211d7e) (ReplayFast.packedGroup 6 0x24601e85bd05da08dc41088eb1046218c40e8843105e209c04880d103460a0c47741a391de0e040d1826b04d2161c005c00b05a9068e1c08ddf0c2a068c137800b05a1068e161824b06720cdc14e829f0702350c11083c70c2a09bc40b808d0d02068c31c83c3078a1edc10192a883470e040d183c10f5a0b0c1258339053e0e049598dcf1a8608841e983c70c2a1d6c3a7826f102e375c46d808d0d0621a46e984fb09fa30e20d1c3d307a235c2068c03d0b7a0bb411b882111d6208c43188250fd6201c40e8843105e0b0c1e9810f097a130c068828307020b4495982d50b0e19cc135826f053a02340d1837903c62edc3ffc2ed07a60f446b8813083c70b0c124835d05da1e5c3c787490ee618e41e283f30cb6069403a81e32a6634fa0d1c7ff0e3a068c36247ff8b1a3b2475a94e51d81068e1ae82ed0e920f140d28d4d03c5034601e85bd05da08dc41088eb103a1f4406894c7034510f6215860a8347130c25e85bd058638dc71c868b0e3a068c36287491c7e10f431c83f308a6196c71a953309fa356c94a84ad00a6118c23484cb080638ca21ec6110c26539471a41a38b1a539471f84531c69034614894c71c7d024617685bd007a23b44308237021e0bb41618221078e0f541eb83d1103a20944038139034a068c63b839d198e31fc19b82cd0496092440c87cf0c2210f40688d89012235243ff4c7787a62eb2430c3d310c123b61e988ed1b7221861c08bac8be70f4c2f988611b7a0bdc649838111dd21862de803d07a60f441878c9319360e6c1ce8239104a201c09d45f387aa0f444308dbd098e39942f994991c8930fe20f80748be736f42638e650986396c18785bd007a0b0c11b88251042207c3f588eb0fa630fc14185f30e92398430a863907e6196ca9995171ab917ce1ae82c30d921bcc38c8e5f0b9e541c2f995351ab930fe714950b120f39842298e5490c316f401e82c307a60f541e882f710c223bc08784bd098e130c4838335190a321c11b839d123320944038130920f2464229890698470e7c60949079daa39ec7608e3f0d161c744838d8892332464a858d891d7239c42c6859d163f1c7436549199c8638dc7158e391c6a1a2ca72871d120f163436549058e3a1b22477cdb911db542c6e784531bbd218617b83d311d9200e43a89188007099c6f68d850006200c4308db31bea0be41e988ef1bd623b61c08b8090c3099c0018e9e9007200c74f8db2903723c4476480385da37d46f88ded03d607cc096810f00760cbc40d81a1039a0de40988803120a21843a48e0b18f237ac1c0828b078924166408e0b0b6a043c16182210702185448286c50b1a16fc70485cf10961a0c70094e5120d212e16a884b102d241601d810f0ce61a2c16a8e01109212f4a7c4865910e219240dc6991bea37c438e890507a60e04570838105860f4c1ea83d707a206940d1881b18ee31ec63e8339110b1ecc37f891910ea0f8a40dcd4505860f4c1ea829d172e078e16183c7066e078c43983d307a22ea45da86ab8f660f8a314c3b71881000e6c28629000637b4161833507a60f541e88df5298e37ac1c08cbd19860ed46114003800637b4161833506ba0f4c1ea83d11bea206c194832b0d561afc7008cc1199612dc1ce8e05038e2c7a40dc2ef05860cd41e983d507a23214643839b181d1aae6f68329187e0caa001cded10361bcc44280451bda0b0c19a835d0d56382c61f8e010d06045c1698849108e1fac0014c819bd63624126c58d0b3a1b12001c5b5058608841e983d507ae37d463c8deb0c2a0e04145858918ee000c126817507e601d46aa4c79aa16241a585c3d307aa0f446428c87073a2c2a61fce0b0f2e1e3c0f981210d1612cc61f8e050a2e542c6f5877307a60f546fa875b0702330a61fc68b024212cc70584fd120f114c6fe48859bda0b0c19a835d07a60f546d984bd098e3804707868b1bea0ca464286cb070216346c48dea8d57383c25d84c11c0238140e3832b242d18a66f68629103636cc161833507a60f541e88c8b198e32fc0a28df5073a2c72314cded05860cd41ae83d5025a0bcc1948c8a84cf0f4c1ea94d3110a49241338d851c0218a417686ab1c1e0c843468db305d6497425e8013003636cc01d8e0b08a611646fe8e05026e1c4c43e83f9082e041c48380851aa9241e20b841b1bf211a4a4349059bd623bea8589048d5722141338e0b110a534c1338e012492361431482ed0d5650246d983d307aa0bac009810d003e23bc6b08df4920b37f42298e0a91df00ec25d890b100e04e4455c1a101851aae705859d1b1237ac2c7859729a6380425d867905da0b0c1108615115600146fa875705161acc3558903120e21fc40c88eb07f2175431c8453082e37e432d8dfd020e11a424748ab8b3a36246f586150b1e165ca698e01097619e46fa8757051622ac3554629a9a60f4c1ea82e328720b94009810d003e1a3431446ab85860884477890b102a18e435585d50b9e196c3798df91c12108c30248ab915612a4279845324f637f2314ce0f1c0236cc25e803b0ce637d418989050c52382a482c7490d66242c0618807034248fa133c267295118a6263803b07a60f4418987571ac2325c64f890b073a53e2133cc3f29364924a6982c304420bb418b8de504ce370473a8d931cd200ec26386790222531c6b08e2b1206)))) (q (q (ReplayFast.packedGroup 6 0x39dc1818e8e9b9f373c17883031c95373e73582f71c8d360e3f6888899af014ca404ca999ae378a21bc5650ad210e421b8ca899af36ac6c1845319ad36ee2b285690132113a66bce011ba112e666b8e7b1bca12e269cc4b919ae34ce0e38dce99af12e46d58d831bca39546ca8d8f0f1a1e6c94d872719ad34c610492aa99af4a6c6d886f90242368c25d8bea98d3088c2d594fa89731e543c6877318d212e402494ef19ae3b5c7208ecc99af335c3aa87591d31335e76587571d2512e663480491b56363c3c6879b29de489c39384b91b4a3b2c7668e790df231cc66b92750b1a047471d828b1d25335e73c81fb0f360d647108cd7066a39745ffc11f063a4e949e944b98f1a1e6c02494ef244e1c9c6c785631a662ffc0908dbb0972391469c851d1a6112e627a8d8f0972380475d44b98df212e46984dbb9cee380427a8e7297ff15945ff4d338ac607b40fa85651b6236540e786f91a7234cc2918b5698d337646f18e811bce1d543ca878d0eda36ac6c180471bb2378c6d58d8303da07d40e68dcb18d20a2c6dd8e87820e48d2634c5630aca31a45844e819b56360c73dc047299539d608b86831095398602482409b5711746d54e558b864a72720c75b1d3936ae01a8d8f1bc638346d585ad1cf536ae6c78e611bc600d470681211d86375c7208dab1caa15942b484470c22163401b8e7510f20fe425d8e7ba5363b5a73ac22310321a0c9e98e62806b39846c78e7b08ba378c72a803502423b0a72ac5670ad2173c2e68e54806b00d46eb8e750b62087c2b285691d02184422340359bae39d401a85b1103a08d2740c82f10324b1c341867906fe398c7058ed69b57105c6d58eab083a05d46bd4c6998de148c6344e7b9cc2375c22e8e409ceb0a4c1428e409ce3045c16a4e0f9c1e21ea736c1a10a9d39a60ba8d6e9cc311747304e658b9e014c1274e6188aa3ada72dc0e9082e123272bc5b10469395675593411c49393e20f94fe9c9305dc6f94e459d8e1be473b4e33862238ca721c109091938fe2e785cd1c7b37a49a08dfa9b6f082c3dc83e324f24cda252c7cf094a2062076c5670ad2173c2e68db726823732075c0eb01da4aa26cbc5670ad2365a71cc01104fd38de15282589c6b159c2b48e2726823ab2719c2ff1c9538a63da8e290add38ae0ba8d729c534d143314e0f8fa617c2705c68d023e0c841744e0986864832702c5bd046538062b28569252937f648988d89bf319e46d0923e915322a43ea4df58ace159425792ef0036165c3904df1a62a1c0a3f7c8b30fdd363e6c78eb308a63b426f6c58d04fd37ae02f87209bcb1e543c685630aca1dbc2a64ddb8222512a3ebc7d710f936062b181ed03ea15946c04dd78aca15a40518625089d374e34682e89b9f158c2b2854e9b83158c2b2854c9b7b170c95e4db38ace15946b84dab8ace15942b4840d081e165400c844e9b5304dc6d0d3470d65367e34686cc9b3b034c9eb4d97885235526c9d2bb0265363e2b28569252a36a422e8ed09b1b22043f6925a8243159c2b281209b13131c25e8db11b46361634592ee9b0307242a74121824212ba6b8c3f12531358618a82369ab736749a08d8a9aab017c2074d4d8a8602b410087a9076e4ee4a074d498e8a06741ca4d4580d24e2a6a1c55b0a661a8c2b88d41a62a1bfa69fc7bd24a5332e087867b060204dc661d2a505a9330609292e2997f0dfc13f4cbd80ae093a643c7250c15321623e844a99030a147954c7f98fe0bfc1808ef298ff3be418a8f0e98fb176c2084c79851e31e263dc7390a2131e618781a7247a08e263bc2a518eb09f461cc59525112c2e312844c920f0a447f448ef8aee122a476c17d02da07f2475c54d0326155a431c54d0aae21860c98518902f08340e444058b9a107402a84048fff0d0c12f474f8e761dba340c5cf288d19f62e6841d0bed17ce2bb91ee8b0f0d0c17344fb8aee15321e3c7910f120ce6361876e866f1bbca3642d18b1a162c2348411059b006422540d1822e0bdc16a80d104710a7e1909450853b0b5446083ab0d65099e3d983df10061bfa125c01f017d092616980d190862072048c203281d023608380c08007000c133808d1c92371c6cb803d0b7a0bf40878237104a201c09b8dc7098e3a6c25e8e8d0d16130c7488e97007a16f472482fd046e20743e882c308a63a1c1f984fd252a12b423484cb24c23a02046c00304ce07ac0f980911b1e36040e4803d0b7a0bdc0688239103a20944118821104e201c47582491b56210c4178d41011a114c6cf4249821e2c2c0d1824b070209246c6424b87a62e02124c2c304420f4c1eb83d1059a0e7463a824b0492205c3e7861103c7021c14041a3821e04c2068c2911b550246001826701210236431810f07021ffc08782c3078e0e0430a826b04de0b541e183c505a218e414f829d011a19f434087b7034a0cdc9544091858600f42de85f305da0ca41978237103a209441087d110fe23ac0488dbd034603440f184bd0986395c72d868b0e3a0ce436287491cc2185431c83f308a6196c72a953329ca13f46ae8595252a10f4029846308d2397c4718e4e86731634a72890683c70fe4730871d0c2a114c72a809903c60ce436287492a4a18e219cc58d0b7e112c72f84690832393a0f1c2c3044219cc2ce8819089617542348e4e83470a0c068d4c71c51) (ReplayFast.packedGroup 6 0xd641788e909ab300d42f584371ab616bc20c8b1f07f222043f68d6b1c4e35a4339930b05da362437986cb0b8637a41848e1702fe496c6ac4d898b5e10dc01a84190bd62c7c1fc8ea710f535a621b8035083217ac58f85af07f221e46b48e1d08a638926b5c437006a10642d78d5b26160c4c70c4d6980a2375c7098c691c49356e2b385650222043c70f8d711c292c7e01d803d097237a23a6c79503ea01741a187ff04b2165c3a682e4900b09643a6c2a5072910de3a68437100a0c3c6c284bd1d1d201621b874d006a20146c280390b6212f420c8d691ae520163a685b1006a158c2b38d6d0de610b427844378e9a16c4117821f025a01442b385650ad2131c9838e2707e24a6425792ef1cce043400f801b0b2e19cc2ce82fd089e3aec21b82d30666097a21bc8470b120cbc21b474d900a1d342638e108e9b04b42b38565163e131c9838e27095e4bbc009801b0b2e163c3a69218963f04b40fd85670f36159426393071c4e0fc494c92ef25fa0d5c2cb92f0900b12f46c28e030b8649d4761845d1b111fbe192823e8e43170c1928b1e894f170c6a541338ede154201ac5af0bd61fbc40284b90e4200d46b589151102202420f85eb0fde201425c84a7005a4c2c09982ed1ab638d41898e3e9ab717ac3f788050972170c90c80471ab6069c71f4d97864a4862402c5670ad238f23f7cde31c6a20146cb80351ad61fbc412887f12291fbe01a8d6b005e16c43f782369c1318443098dbb1c39378e4028d970bd632a401a8d6b005e16c448a8881104e08dc72b8de31c1238fa6f1ce25052238fa6cbc5eb1b56356c65485630ace15942b481211c8a365c9a084b71d023a926cbc5eb195204847228dab1ab6158c2b284b71d023882402c721094e00d46b5802f0b62365c40244a78222043c6f18e450d2e129a6cbc30f1c7d351e1a1837c806b365c7428d971a8e165470d8dfb006a356c6dd8ea108a63aaa70dcd971c3601740218109085a0212704c2f70606129c7048e3a9bd753f411b40359a8e165c2f585b1006a378c1878039051e069c48c82389bc7159c2b2810d022212d47224d4b808609026a3c5eb1bd6351c2538db31cba391471d8d4b1bf612e472a8e35061a1be433c81110b5e00ec25e94c09a97351c2538e5d1c7637ac6a585b11bd600f411b881f0fa6378c6ad845d1d55378e2d880510ac615a40808491091a196c20b85f49aa305d46544d479bd6386c02e81fb0f360b240bf835704bd32fe421822510320b543088cbe91b30c94a4b45ed807e54ba028c5eb0b8e173c2e685ed00a235ac6f588d90972378c6a88d47094d35462e385cf0b9a01446b58deb11b239746a88e3a9cbb37ac74b48d98b9e17340288d6b0bda0bb42e38e1b1cba378c9bb94970b1e38d418683011c7623642534e5d85fa0c242538e951c75351e17b8e8491b3386c076c34305ce006c3ff40518bda17342e785eb01da38d402884b91bc61fbe1888e3e80a317342e780ed1c6a107c01885ed1a8e172c2bf85850ab2131c18083f910f2220445388090fda129c6d98e4502220142253c5670ad23972076c5cd0b9e23640bb80ed083e00c46a385cb0afe16142ac8d851c8a12f408883f910f2220445388090fda014625384a90266061c03c80750402014402787ef09a123662e685cf0bda07ec2b3879b0ad217ac71d88d91c6a394c25c8ca91bc60bc46a8934106b23a469068e149ca701b47394d518bda17342f584b91bc6352e1818e8491b317b42f5830b061a3a7a3a6c36b04bd17b62e685cf1d6617b4390c4c7097a3a4471a45ed9d6617342e7857f0ace15a439085ed2682442470a8db31d1a39122f6ceb3007615fc6a885cd0b9e17b471a872107f221e442185850b8e386c3a691091ca61a3418d82e70036097a3a6c3330686394c08782d28e4317342e787211aa117b62e685cf1aa217b4390c41f02fe35aa2f6ceb3007617b46f185cd0b9e35442e585c90afe16142e3934f07f21bdc44087ed0e9a386c3908d97009a01d46b5474d80760fe443e88f10d660d746a385670ab215a49a0874d11b2213c8848e5306760c5c1a18b7e8e9b15a42b393410e9a3a126a3c5670ad2352c9a08d468bdb15fc2f64eb39aa217ac751c177195117b68f9857f0b0a17b4a564e9f8972378a74bce1b1d2b01743ff4e919b0a3912746c11126153a060e3854e9cbb394c9a08e149aa339747398d509c8b159c2b48e1f26823a8a6a8cd510b9e173471d8e5d1ad639142bf87950f1a17ac6d584b91952356c6f1811f241a0c84022802f0666052c11b81c7104621541b38e418de61dcc3644d518b9e173471d8e5d1ad639146d9857f0b8e17ac71a8e810972378c0178237104a208c3f588f11c82354425d8ea29d033974739c12d25f939767228db30b9a365c751817501da12f401d81110b9e38ec2bf81370e26201c411890b1aa238d411b8de31cab170c18f93769aa315fc2c28d509c8b39140fd879b06ae17342e785c725fa365c9788e1a9c8b07ec3cd83570b9e17342bf85c70bd604b469c8de302ea35ac0178237104a1fac7208e1b083e01d4026825e9c83159c2b4840d0e42105c9284d6b8ace15a46b593411ab138fe74285670ad24d0470c4e3b8ace15a473793411c2d356e2b385691ab5380690d87e49bcb00f48f94de38ace15a471f4dd9812e09f26e8c12102ee)) (q (ReplayFast.packedGroup 6 0x4c542ba4ec383220e4a6fecdfd0e05310676183b107323102761cc31074a3142760cb6116e60e7c5af4ebf88a63f7a75dc45d08a63e6275cc4551fcd1fc604b80be816b1fc405a4eb38d521a9c6394eaba3be11548064ea782460b9a752c031083e014c7328e0100e53a8610781c89d3f2dbc31b8c089d2f2f241d48ba89d2b19ec08782d49d272f241df8ae285a7043c1694e9196e62b6c1db8b609d1b006413e4df9897e37e2068c68301a133062d792be90a33614660455f8abe2142407c51d101d350e3d38d429d0b1ea4a3749238752248a73ec541277524c6a498930925b0f5c4964d95824e36526b6c2051ad935461048d50932f148c4cb4d69807235a2249c5af092534fe1e98d3e9cf3085ca2d4e6981a64f7272ec18b2761394e10393c49c8714a49b04243844e090a2b8c55b0ae1387e1468e1e9c830ecc9c44e3f805e395a71ec3ab28f938ee10193909c57084ca1248778f7221da713c043244934e60968d389c4b1f049ac4e218aca483a70fc08904db18541364e1d89fa11320a5c11b0295386e2d78e19807a08da70bc5bf0e3210c498d4e158bae17643d14e138d1a0c6c3654e0d8db20cf2082c01f002604140e280bc9c1316642c886049c0f019c2074dff8bbe10426f4c06303f9378e26084c7210537462e7824e9b7736ec17f82fd20dd36ee82183152291365e6cb9163062a41226cbc2ff05fa422a6cac1f503e636369ec82e89b1715a406d81fc9b1308a41f685e7018935b6291935a9ad71164229919a9ab3193c2d34d51819a51349604d3d8c621ea43314cb5814214142264c79812e09fa58fc51f258127de1089284932f061c402480f9236504c2b74805840a06d23a6c203278d1cc610180ab019e203c9e3467f8f6251aa169c67b05a5156618a83011bdd124e20c9354886f158c2b4810709250bc618d82e68493158c2b48e4280130bc41248009006a10642d785eb0ab212e42e18437007604446ac83f9110220246a58d670cfe353a2acc2f10492002401a85af0bd61d346d587311b0e36642ac803d060654523a6c035083216bc21b803b02220fe44408809104e35a46fb8d870cff0c1433f47318bd635422acc035083216bc2f58d4f1aae36ac0198d69086e501a266c2ed047d0bc612480090b5e17ac266803d05e236546d58437022231e473542f1899a00f41178035083216bc17885eb02ee32a421b83f91102209c11b830f0ab2359c176874d1ab51566266803d0b5e00d420c85eb02ee32d465444cd801200d420c85af0bd613346c38d950972236421b803b163e353a266c249006a10642d785eb1b5600cc21b811107f2220440484cd1be615646b1949705da39ac33fc1a7027115662f58e531b55133601a84190b5e17ac6d58033086e0fe444087ed099a05fc4fb44cd806a106402885af0bd636ac019843707f221ec3e985f70bea22043f688790492044434c88d924b634f433f87af0ace15642b48bdb17c619042668dfd28d519fe453867f09521cc44cb88188493002401a84190b5e36142f58da31b5600cc21b83f91102209c1248e770bd636ac2d78d850fde380c747830f051e08ca3f7c5c30fdd09262f58dab006600d420c85af086e0fe444088270fda2024019925b1ae635a470194971caa0bb47478e59034e4992004c035083216bc6c28009049210dc01d83f91102209c4028e7b1c0635a61848236900b00d40048249007610642d7843707f2220441382f11b0a39dc73d8e03046e0bb417e88051cb109262d785eb097232a40908e03007a374411b95111c55002601a85eb001239ec1248ca902ee383473e8d6906063a62124c2491cf6002401a84190b5e00ec21b83f91102209c1788e0d046e0c2417e8d8d1cfa398c3a68d7a9ad310642d785eb1952383401e8237104a1fac0ba925b1af509261768e7b001200d42d7878d0ace07b42b285eb1ad232a40bb83211c1a39f49428e63007a4c3c3418117046e35b41b182489ad30bb401a84190b5e10dc74646118b86365a004c5eb001205dc654803b006a10642d7843707f222044048d590c21356e6ad8def061e392a6adc2fd05f237da6acc035007610642d78cb5886e2c7e6c683f8900b1e540fa868d06860b9c172801b100918460bf8e7b02ee32a40888d5729aa0c3c6b340099cf600d420c85af0ac615a42f580090c2232a401d83f911021fb44138b1f020e123421689f6963f08dc447c30f061239aa308c4190b5e223c6f28b1f0062184258fc4190b5e0fe444087ed02ea27de92d8d56911f223c22c8b1e911f0bb420c85af00a21e543c6803d111e0fe443d87d31c8217da004c0350bd610dc25b8ca913ee002458f888f1cf20c0c749488f85da01140e3888f1b9d2c7e17680451be6381c0e38df702960bbc08f8dee93ef00c401e861182ea355a004c4b7083216bc02885650c222c7c3e88cb51032002410f8225080e37bc24c832113ed32d620c80510ace159424d849f0d06101c65a8055064205d46af4b1f8ac6159440e82371d02381a308c5af0c22184c6dd8dff046e544473442f180a207ec3cd85eb1ab236ac25c8ca91b1637a4090821f0b62387c1788d5b1ad205dc1ac920d1c2a1a0c58f82371c4a207470488189ad312ec7134d5b8bd6356465484b91bd20bc42d8803508322c7c8f942f185e2389c1888e1885e307ec3cd81771c2e) (q (ReplayFast.packedGroup 6 0x4c0c5e2559397723b4c5e95591855a0afc12d836907d5563e76e82871db55636142912e99033bbc6408f1eab17428cac390faab133e847d6958780a6497a157c2af2a5d497e017925f046d561602a80531f51560e02a8053220d2ab634b8aacab030d8c6db557f8d861712abcd5791662310c1d38cd8aafb1e4c3c58772aaf7231c41e8d9ca87b50f49ed5579aaf20ecc1ce8c32aaf32bf41cd8b22aaef061404853678302055c2784fe78f6a4d9a61ecfe50526431a401cfe7223e0a1486447a18f66200c1f1479f8f421e7c595c125095d2c1661e8b0507362caaabac0150042030a9b3c63326cd55ce2f78664a0f712ec83d4cd38dae334aab8c7b70cc54d169a28660a6f74dec9394feb88363faa61dc7b526cd2ca661d8b2907362c0aab7c78b0f3253be35f8726987b0ecc1ce8c3c98770ecc1ce8c3aa89f4c7ca7792e6a85f118444988c8a4e31e4c3c5876f06721aec9644ec5874649c4a17944e8cff1ec4762867eaadb0b9c2d19210814b07bc0fb80a5242155ae30e846b088d55a670681dd070555961049564aacf1a8c29980d4a5874b0c22d9466aacb02b429c936a9007200c3805563a4ce0cda128c05704a155863178762aabf0e8c1d28b3aa2d345c42299168aa971eccaa54d598a4a356253ec39f076e29f2a46c6a50f4e081c1b2948d2abb200ca35555ba09e44cc17e90b6957f082c2ba4ab792021d72556c12b09652aae5558aad157d2aae55b836506c62aaa55bcab71725556603184deaaaf05149755555828a0cc2a93c2d72a4e0e4a558c2091be129ee55883b1076e29ea558ca87075e2ac2aa9c40b00d539c633d8e70aaa305040e4554f88325472402c1851009553620c8dbaaa971e9c684554988a2116c7fa55478746336218cc19106320e4a8add08321d60bf48ad43df8f660f7aaa2c7930f161c843b755438d1a0b9a682c7b10f66341206bc0d700d5187e30f8280aa83544471f45238a4614d4688553f8bbe103232cc58b0cb154f617c9134aa7745cc8278301226554e61cc83af07622cba666c365199919662c6865899a71b6466955378c3a112aa9ac41b238154c604a809303f9018e0318410aa5f187c13e552d813e07f2a7fd21129fe009aa94c2c924e1549e0f78356aa4b00642085519841249e2a8ac539016624baa85c57723593b0e0239234937b14e449742df85be3b0a4ddc9bd1376169aa83c39916bd485e2ef9216a9ff04fc0c0549b86d6526a9c8c3652721242610183b71212200ca6454fb8b2e167432c4d598ac239743998d58a9f30a7c1ab54f5a9ea2bd41ce8c10a9eb0ebc1cc8af8a9df066413e52cd8f4e08149664e75844a39d295ac18507464ad2a76c19105ae0e4aa6ac229045a0d52a69d3150e014b361de853b0d4a4b349ad54cf8f261e2c3b74d59917a2372329c6531ab153263d386a30dfd3ae675c919ea987005c01180c2a95b0ef457d49c7864a1dba4d9c3f107da271c19b89b2a95708b41f886970b4d27564ea89d70b4d273e4e689cf0b4d52a60df80c2a9370b6c9d3477b8836434a382c5ef16dd1c06382877b0e0152660c984b2a92f1e2c3cc86c106f21c9aa3ec7ab28f9524e0c981caa9030e7c39686a30ec151fe07381fc9a831ec435385311a8151f629b856ca8df1a9c3528beca59b232c464891312021bfc3bf92cc932f08144cb4805900a15ba4cbc56f119202cc4068996a8db4b8c28c4d279a4e34643538ca6a8b73974a28d3ef1cd1119e069814f08cd512e3548b92a84b1a943518b888ebf1a943af446787fa1b74233540f876e2c0a6a0cd410ad94e3e2a4938ea8131ec42ba53dd803e006c07353d785ae491a0b0c16106b54c9e29a856ea533053c267528b87721a945595015a64e4d6a6cbc7b1180d32f66cb9015197a43ca402d28b1009360e02a94b71b0601ca0dcc1b925311d7e3af877f0dfd32f618083152161221e4438cbc91431eac299935a88cf228423348778a760edc43b53d385ae4b9a9b7c205074e4dba9e3c7b50ae94eee3da856ca02b365c80d4dbb9b764052617c3af1da52bde57b83b7185d4ee6a3f806e9da30154768951ca76314dc63353a5a40a3f6c2298fd28eb71d6c3ab9188a7230ebc43b538b833a0654259538991c2486c65e537782c20d629b0d00908323fb29accf710836471a410d4cf104132f62ea8cbca69f476c22a9008a68f3804732525184060edc4844e858e4a494263fc7250c1906e61178c7f1e160bf479d41b7836e07540dc43398f261e2c19c4ab38a76510c97a8e84955b2acc1b08aaca61f2f141b18ba2a5e3019412f52c7a1e2107c78f50a9a316107c7a45015a1ae405418090a8a57f3e8422a90dea557016c26f4df18f6237c21cbc19d072d4aa676490df08a243b2952c0692511492603292489053173c73288290be94a6663f8f20a4f31b646a152659ebe10647b9526180ce136c209525d9bc6422a929c7a70d4a1bfa928c71d0b8930b600794ec984b3094616835f189d221e415888724c149261a4825ea47b114c78b4ed384163b4a90bc46f00d21042907c4e50819433622990cca3e73c8420d90d6984b0d841b28c24a213402c7c483011f913c3e36c86fe9daf047c1734877a66e49e443b4ed38f724dec43b4ed1a5ba01ca767cc1918ce1a946324df19be215d2766c6d90e053b26229845921b50c6618c81c89d8b) (ReplayFast.packedGroup 6 0x456608884bf095319e42545047a2b2413425d9046a2b3131c25e9158aad316c471f93cf0cf9494e1b082cb0db21cb4ab4891124a5594e10881ccaad3213442c956881ab14ec10280d48427064c109854703995946293891a916322f4458465587ae19543d1536b840a4daab27c5db081958f60cd963ca83700fca0d564d813a112ab25c31f072524a64948760ac93244ca64490986c62422b22c19d275e12c4b225647833a59163a28392ac870dec96b56418b261694362563f8b7e1b12b1ec197004d58ee0f88518ac731ce428c53af833a4ebab1bc73d0e82169ab1ac4d309fa38742ce84aca9c70a9495244298852538ab19c0992c63011405f562f89a612b2b16c4c7062a0012a0dc099004d393e0298e4ea78f4f1ca0d84d08c731d5c2d986388277034c09d562b80860174042562987aa1b943d14b0b81462c2ab11c0692c45589e30085fd0b4d589637187268497004c1255621802a008405f477bac42107c3bd56238bce1042b10cf1d08323c529cfc5950b1a182a693d3d905c9345e72e939f290927f6693944b19421a9468b49f393e6297453b86a713f927cea258a5b0d4a27cab0fd08508a241daa25c6a328955876349868f0f451b9e37387a30d26137a91dd23b29913b162ee825e8fc30b2c76243858fc20e12343c6890d0e1e8aaaec2070f6655741f1561b84020efc05581b4ac331cac293875cac2f0ed41f05615840e0e6c1f0532d81a64cb29bdc7b926f5584e37086df0b4d0dde3e2837713ed58461b98934ac1f146c6db560d8092487ab05c7b528f158263dd876cac0f1094af446658f06199203cc4ab0a3101de03c800100ed36862dc88c10cf63682af3d5e717995816206953f2c07178c3d146a9a8de1aa2b00c143027a0f5c99e81fd031e4efa354cb9317d61aa460555ff8bde2e42afec229056557ee96882b2a7874f0c1ad55f9874a0ec466e55f7840e0f82ab9c7af2ae504ee32293db02760a8a9c0d38101e157d60aa8180abe7469420f8f50923300e448c8236abe31a2c25655ef8c8223faaf6c68d05d54286850828b218d55b6116815102aa55b2af5c1f10399308e6088c23184157a602f8084abcf2fac2f78be8abcb188422355e386ea27daaf0c21707d5577e3d9937b84164deaaeec6010bfa0312a5acd9d27b604ee4528840801300246c741358b7a12f408894b4800b04ec002813495c30e7c57055db91d63a842ab55d988d648c2aebcae317920eac5d455d597f230142978aecab0f14d4ac355d3898e501aae8c215028a01ec0e449378a3a24daad5c5bd2b55552e3d8954a9a0b1ebc6825599805e2312a4dc6e929350b7e39f82dea71f1ce49c753778dde4dda952c5e72549212e112884aa7e70f5c9f945d78f261e2c2eb95990edd4aae02f92aaab9f195c32582beab331b0cacc55cd88de37faae5c2932131200e7c88802a137298c534849914b13e467c8909aab1b43c4ac690089f230a5414582911f21426e84d8f95050e3eca84dc2932135332e1c08ccaab9305a40fe55c780ba56a2694c52d0a7234a2ae2c0a10a16067a4e3c109138d56de7f084bb1fd1479e8f384bd2115567eadb8f94a02f405cacf901ea02f12ec2639016ab8716e401d84c7269a1ad24e3c66b138d57061b18b9ca8031ed4a0055b58bc2096aad9cbb917ae0d8c5cd559585ae4c7a582cb05178956462eb85c10c11562e62c9303188556269818bd2aadf310c6db8c58a4e32ee46db8bd2938f38944e382bf0cae49c2987c28f1f7949c6477957c9d4b117477049c79d4a271cac28799090a55bcac89271261e24d4319958396c22dc41b18b5ca4e31e4c3c595830a361dca752cea5044e4cec4e3958524e20afa752c9c72b0a5624752556f885655baac4c2a9057d3a964e39585057e3a944bf897d24e13a964e39585020e0afc14d959101d23204176842b082e3a9287cd0bf1fb60a1488b49c7938e43e2ac1d5b30c662f146db8c009d4b3a942de9589050a562a4e3c7930f16271a87cc4210856121420b958306ba55f428d90f92b81426e1468295213543e61548107056a0a6c17680e92b6618d4319958f2b2243e4aca82952b69560e210842b090a55f41ae84172b820aa415a829b0a36041c17680e92b2256cc6408ea50b7a560a752d0f11d4a425aac7d58f051a0a4c78655c19c4a0afaadfcbc315da0ecc5b6538597722d8c1d98ae491ff23fc9c255bd883e3b82addcbc317420d8c60155b9841656e2987c935261d56e61028ae29ddb195c4774ee59dca106477651c9883e106c8e45571988e36dc63148ff91fe55c29afcc4716020e7461b465f8f6a4d7c32f55b788aa430aadacf9f1d4a3e3aad9cb611b6e2db2ac3c51d15d5561610d83eaa1f3497cac3958500aa0a1487c55918bc25644156821b057d56c69089320a80f38142de803d280d43ce2dc90f2a0ab417425d9054ab5f044425e930aa5430cc41a1832e935312ec950498b9352262cad6c363132156ae2da85af21e156a62f09288ab4f00c49505583ab06497a8c1c4c7097a460a047c0570442023c96d55a58cf219ec79955a3821e044479955a1ab423c0c25d8f0aab43131c25e8f68ab3f12f4874559d8cf61acaacdc6790d65566635f860aa5cf06749735405a80a13c2acbc7930f161dbc19cc3390d764c62abbc39d2aed4c3e9878c0696532ca45e155959802))))) (q (q (q (ReplayFast.packedGroup 6 0x26444ee83ef07e226e405793c52d961fcc132889d141e39a49d6465f841203c20dad6ef2da2197c3a481b509e615323b1c2090ac351349ad41b58cbe28bc29b856107de0fc451593af141e28940da9395075226e20dac65f145e06d45188209128e121cb7941b58cbe28bc0da851b132227743219400836b197c51781b512d250d451585210ec6041cb674763932227743219709128d197e2bb96f7146218bcb6780a7036a25a42a38a2b0a5626444ee83ef23ae10d4511847d08fe11dc5188947143e1ea4a4796e92dc915861f783f10e5a5b7a271c53b040a1eac721941326b506d6271865f036a15842408a30836b28bc10287ab0a8626444ee83ef07e2288c9ad88c71192227440689011cd24f6c51593af141e06d422b87628cbf138c51782050f56150c0d087490046005c1f783f1128e02f4961935b0aa623249d7880d2de2283a2b0c4e3145e08143d5854303421d244c889dd07da0fbc1f88643279218bc2b989470cbe232423d8901143e1d8c50793af0aa610648e144e3932227741f783f109c60eac50793af0ac2288c23e8a31279211fc4a345619456150c4c889dd086a514494644e389c628c40d08023002e0fbc24480bd2cb5138e4c889dd2792251c271847f1445138e4c889dd2792251c32187a90a860fbc1f8856101a64e1c51593af141e5584493891f114a522cb768a33090a287c9b484e3144d59ee2a28c7a932359ec15a8990acf72644b6882b70aee5b8a826d67b20995beeb7d81c8ae1b1fe4466935aae170d2c12f5709841238a2b83c21706de0faab82c2b7092128461f783f114224ebc51e570386ea4ac24a7ca09066e29824a1c943066e253ab80c1e525095bfe3d8856cadfb5bf453887b514e55bf63d787b114dd5bee0c882ea92e308441f5496592ca0cdc4b84c7b87de0fc463d56f9adf2150429d8a56adf325bc2998974a7df4e349f788d0adef120cb7aca252de70fcc50f56f1815a06d2b77c63713715bb61f683f10db21b5c4ff8337144d5bae1488fdeadd30fb420d91c2adcf0fcc51245478a8e50d2b72c8fd0ff603ba3b1c3ab0ec55b8eb6e8490adc318bc33156dd8cae5b72b6fca0f0e564eb69d78a2a916b0ff445a93acadbb0fb41f780e508e944ae1f683ef0c9611d23bbd12b0eee43b2895c283052244aab63d6c712fd5b6e298852514cd5b663c89404ad935b24b6a56d787de0fc451b8a3d0a4a10d48e6849909ca28eaa1ac19328695b561f7965aada714f42928a6cada35b34b67c3ef25855b36011801724b15b2ea3d93b51b395b260118017091202fa917c0e5245d294e10681450399280e501833714a513d6830906509ea418ab63c987075a2642b62c18d02820732b61c693095954e63178e28a57f0834a2c4ebb9d764afaa5dc3b7297552f6a5d95392979524e1069492ad830e7cab356bfa0d2432418a91b4abab5754188904cabab575480f82fb201d575617c83132169561eac395d48a131e8c284968aad7b154c96156bb86de4c5a9b5c1850a720e9c059936aad730dbc9bb56b7873e1d8ab5ac54f25852d2e28f85390a622d2a75ac45d08aa3ad2b59c53b040a4e52b58c5370a622fb2a3fd53128fd5abe6a48552a76f16f49db4a8787662a1ab56c6c10b895aae34584b2ad531adc35e85a6a76f00f49db83f8ad4f0f5c06e80a103f95a963e0874ea69b4d3435956a389fa154a858d01b05f242c2b50c67b05a909be54783631519002e1c0800b04dd5a7e7cf81a9203537962de8de4ad3b18cc29c8e28a8130824a04569b82aa4bc2984d309000905863778160ad3313f45565697842e57d2b4ac325063e491ab47c12509fa2cacb3e84d70b3a5a3a94ec5c125394b7e96f85f4ad2711a470356918e1213c2916c405245a3992b47ccb503f9140e310850308995a362349622ad1758742595689813a11b422446058b2e163c30256878a065792b42c505037a153ab41c66f0c1953de007801129ee1042b40c469082159fe345967d89fa12cab3dc2ff06220c54820504da09a0bf41879142a09b41ac17b904c8d530bb43545679898e46bab08c6e52c2159de29a8db6836b06141d581b4ac871f14b215563aac6491aaafc58d0b3a1b32a5dd4bb2a72557c5905675821a12cab39c59d096544ce1659132a7bf159c9ef5671a7b20baa45fc53f2569228e21a873303163974b3588bf03b2228c23254c190de0cee427833a987319e408894c0823b0aac94440f3854a30e408e40ef81de076407946658f5e21bc438891311f21994381566f83de0e4ab36c51f086a59ae9ad941309f159a62108474a55f1cec95755618f52558210dc7c504364a12b33c58b0b2e1b32746c25b04b2165474656658f8a27da9a2d345258144868da828d2241494e1d29252aa5b064c9c78549039a58cc0e7544584f2026ca96433fa88a0cfa8c1c7b527aa582a82ad18320a95096a128b94ab8f1e64ae383589f7b3e841418fbca8cb0a547c950f38b6a16bc2dc91f09a7716bc8794d2f8c6618dc6974c71a8ca31c431b8d3aacc716542c68606acc3051475055fd845657f2b2fc2d906a559769ff81c8acb715dc96156598b9e17d2b2ac15507aa1e8cb2a8934acaf05541ea86ef26ee1e8cb2ac35b06d60e2c6ca44678c8a119a765c09924993abe11180890f9d36966d285650ad24a5475784531d9536966d2845d1d95) (ReplayFast.packedGroup 6 0x257a4a1c1552bc60dbc92049418e5a082cb60493f8f0a26b245ec51b286a5b4a445c8bd1115230e2a1853f14b922f60d091c2902735ac8cf845123591e1640987852cf6222e0ec89a10f624dac4bf48138f0a0fc4710895a8f0b1e144458813117a008c00b81a1017a5b5245ec48508fe28dc1f98a449027204c45e888b0a5a1e14231843527f2121470493f9090a0fb41f785772372475420c96d71471204e011837f004a222c0d0819f117a14b40c5855d0f0a158c1e5801d08fa122449f83d1056e087407381fd029a250c72e945b118625044d78813074e52124a1c94b1456278249fc489090611f4041839d127e250c1f98a36928714b421a8e5d1186204c997812d0aee237249fc52d0316291468b894c9117222c28d96d0911722f4399855d0f0a0f2c0ec8949127e26444a1896512c2516c4b6847d08ee25dc4b587af0bde190c445494992de250e2a596d0927f22f43c2893f0a9625243fe894292931e1445e88c31cba246c4a484e507e628ea4a4c47709c2291a4a1c3ef07e2139427583f32dae28ecb6e847f0932277c4a491cd08aa394a49fc78509d60fcc4b548dd87de0fc48e684bd20e520160ec83ed07e2201245ec78514aa13ac1f98a3c8f0b07643c288bd14aa299c4e587b10a6223744a8820911b615d44f388d3132221d4b0a48dd8576020c1cd9302917b1e144d088bd01060aec4d081d9117a26444bf8983127e236e1049409015e505245ec51f1332076449b8db726060d8c1cd89b291430fcc51f486189324a62402c6d70db2280a3c2c86103b21e1452c8a6f14d224dc53184e709291e1645088052dba5bf41e581d912ae157439988db129e295c51a878511ba149447c88bd2ae6246c51f84e714c1236e399855d2dba5bf41e581d90a3e15b4467894311b6190c4f18495126e139c4f249438dae1b644ec93e91285255e52a8a6713ce254429886430412354422e8e289143118c24848618792201443088a10c8219144f548a1adfa228452a8a6714d214c49dd88cd11f24fec4e548a387da0fc436b86d914bd21864c883c9100a5bf443088a114ce29a41058fe713952286450851f114522861e581d9129e356452b48618f0219045378a690416062cb364805adfa0f2c0ec8a4514962934524855b126e14743998e430ada1b6446788db0c862784ac0899087930fb41f8847b1ada1e64a0241d983b20f2450d41d990c229941f783f1275e07642a6938683b30fc41f793af14d62994538886114e6296c29893bb118e22744b4880512ae1f745278435271a07647f389d68fbb15a46b680db138e1f721e4ca6514e221845398a5b0a624eec46388bb12d25bf440289570792156c1f683ef07e2228453b938f14d639743998a4f11ae11ec368940491432994538886114e6296c29893bb119a23e44b496fd2dc121864ab848714ca0fb440283f1114229ac1f796d910c122865328a7112ae12045278a5b0a620aec0419337118e2274734928c900b255c52d880507e6121c521480592f220145358187145e22845328a71040a296c29885a30b22167c2cc8a732dfa15cc49788d3025e21d45c98e25010639044ea480592f2299453885a30b22167c2cc83ef07e24ebc50d88052dfa27b2402ca1b145e29945388979040a255c52d8531100a0aec9804a2f92f2168c2c8859f0b3202cc4ea48a194ca29c44bc820512ae296c29885a30b22167c2cc83ef07e229dc2ab87ab11424e1c46384811176293c5178a6b275e286c4f6d36b13a9255e4ab93c914ca29c452d8531041215bc46687f9015e4f144f696dd28f6293a9e4c5a30b22167c2cc89d4a75b0fbc1f8851911d614421e4c3c9079e26444f64a6594b6299424183f314854e1e2d185912759299652d85a30b224e1c23b8a4f0aee138453293c914d631ec9d6c6c527594f261f783f129114eb65398a5b07e229dc29e862f23c3478425d91eea72b3d6c20c8f6aa70f290c1f98a5aa6d302bc9e2528d857227b24cbc3b3132d35b61f683ef1ad9460e1049182a3af1f244fb494f87da0fc436b86d9129d470e1f794c32cb5390e1f683f114020cdc523494387da0fc44a149d987da0fc44ec833713c925961f683f10dae1b644b24e3d871e0e440f287872509297e52f8337140d2ade55b88c89c331cec3b84d6d81b611d251ac6410c86292cb6e89e8946711548d04a319fe211748e84a2f886a4a32515c201019a02b49f8485b90b638f2048c0ab0121289e0fa87a2944b16f470c43558dca0d52422c38105aa21149594a2383220e3a50fc00d112210fa507d4bb297927fe011801729bd27c616b835506a61e44b3749dd8b7a08d24b4c6430c82293cb6e89ec928f155c96148d1ac86020a128c5d504a122fe94d81d0913f1e443b74083adce020a3eec20f0046005ca29956d28b1119628f945a836b008c2cf827d27d5020e4a38a1f08f628c4517855b128e06d451a899113ba0f3c1f783f114461914069889f14564ebc7108c7b1372283c4b4851b144a060c0f282050ade231c464889d0fba203423288bf13e2139c513814f13fe020c416812d08aa06c244fca31144628bc0da8a351322277428f84351cd2516c44f889d141e22f446388d112d24fac13194b491a323443bc8d6c9463251cb738485143d251e4c882c5128e288c23c96f493730fbc1f89638928f5bdc51789470412)) (q (ReplayFast.packedGroup 6 0x45c34180d105aa43347cc884913fe04043f580e91e2e0154038414fad92053a012c1d513320094041c51b2db631ec21c4025829e266400e81d907de0fc401284f3275e285c3d8856d119a1fe40da8a1307e61154508848728f62512012c14f010611e44cc88a1029e020c89581f1018e11e41f68481003a0764011801707e21ec42b688cd0ff209842a6940509e21e4419b8281014e02f4012865f128900962d180250a8e0e4a140c3ef28cd09860a7912b03e25b74011859f036a09f496a41b5829e1204b6e801d03b225144ed88db136d020e0a7801d03b2168c2c882610f6215b446589130502284c52480830a9e15340da873b011e1a6436594ed14020e9636c83630dfd023e3de874e810707643d8899901062944351872b011d020e00e8a13029e168c2c8873b0f7a020c36587708107389404189c1132e25b40c88a52850307643d8856d1196244c0a7801d0b46164421a88a3142a0f2450383fd050225cc1d2873b0f7a1dc434c86cb0dfe3894ad643a583b2228c0a7899914da242404182bb07490a0600e8a151332168c2c889cb09f61b145368637050113ee0c885a3004a151ca2943fd940e007450a81d90a9e1534ac081b4879310d41e483a583b21ec42b688cd0ff225441d289ca87930fb41f88337029e121c27843a5815e51ea130ca67086a292a0a7c99904c20fc41f7801d14324ebc0a783a52135053e130814f14c626641d2c3f309ce29020a7c261079229bcb7e83a513320fc41f7801d14324ebc534852503b21b5c0a7856d28e6232c1ae88b3115a133c264814d07e604b4975842d1481053e36b83f107de4ebc53486a30d4e29d44fd873b28a653b41648a0b029e218445c88af10a6231c19e93370ae20d7404181ff07d50f2613083c909f629321e4c26107e20fbc00e8a19275e29a44cc843507fa426c27083c887fb266413083f107de007450c93af14d214942bb91cc874b09841f883ef003a28649d78a6907da0e945378599149a10d4272909b14c646dc1fe84eb1481166613083a514de13ee4cc847707930fcc52043a584c20fc41f7801d14324ebc5348977030e266429281d90046005c2b587b12626153c463889d09f627ac7348a4d079202f44aa83a5015a12f449744fb87e20fbc9d78a691322265c4e94261803a0fbc1f896d10a3613ecb66965b04c2153c9d785d10c6626da130c3ef2d9a596cb68851b003a186c2cc96dd04c2285c1e489db128a11746a8426189f61664b6e85910fba0b14a29873b0f8209844b845998c3618cc1f796cd2cb613ecb68851b03b21ebc00e85a30b22008c2cf8599092204244e789b70ada4fac469827d10ea264415a9273010607641ae83651316261c0aa95568c370fbc27d938f2d9a596cb68851b1332186c24888ef01d2042420b842b0d42500432089948d430fb41f783f11496299c21a91bd23a2476c7b083f70932360a30dc3ef2cb607643d7801d2dba186ca008663142e27a447993eb0fba20f413192ad12a5186eb6e8643130517461f683ef07e24ebc4dc8a1703e2500431d864108ea284a27dd6d1133207642d1859107de0fc436284fb0d4618bc20091e9097a42342bcc10713fd13eeb68801d07de0fc450e93af09f5151e52982e68873230c29e88bd12f50f2e9048fd6874b0fbc1f891cd08aa3fea1c2c4bb23450a061f891e084c3384c3b741b5932206d20eac5772da1007649f801d04c224fc00e888b03aa20140ec87a712de151c52a852b0e5a0a049cc88bb123e51041d489c4850325bc2a38a550aba1cb41e58435148a5b7423e89e314b2190c30741d5803a2014445896f03b224fc3d385a30b221e143628a570a6e07544f986a10d360e1414080832da215349d687872bc50e1629b855b12de24ec39683cb07da0fbc1f8862b0eae114c22e947d118e5b448cc91911fbe22ec46b81c7273217448308ddb0b110a06b5b92f5266d075652b872d011e0754130c637138907561f791de811f14dc2298ab728f9007649f85a30b221e14362837f03b2009400e80230b3e16641f683ef07e21a8c29e81d505d60e1421c89910502098404781d9127e07541c2837f004a168c17586a30b221e1436285570af20e9221cc941129e10e22bcc59107de100493a81c7065d10e63d389412902282449283632c910e963c2893f03b21a8c2d185910d8a0fbc1d284019ff23aaa1c2c1d90f0a24fc0ea91c30a8e0dfc01285a305d614f435185910d8a0074011859f0b320fb41f783f108020e144c8828104c215dc047d1d923c647148af912d22161a0c08b83f507ee175430d808e874b00941f891f723520e944c344018a7a1a8c36b86d30daa1b6445189390aee10021c2c53d0d461e9ca408925122653241b18a0709ca0e1450241d5911615e421c943507e60754275896a887315dc2bc893f03b21e140128557275a10e40418941134110e63c3894288030fb41f791d9238a10d421c83f507e654142004579927e14f40ec86a30b4616443c286c507de15e48ec845323dd15e61f683f1066e24fc0ec86a30f4e168c2c887850d8a15542a696d5038e46a42bc839f074a020c4fb836913ea27e41c2c53d0e5a0fbc1f884992ca2474c45d8453123e1d720eac88b03b224fc4ba896f0d465be43d3872d1292257c1d495670ec207541c249499116076449f897512de25044c8896104ca) (q (ReplayFast.packedGroup 6 0x643a4824716d20abc1d982a516f609f42ca862504b611d45ee864501a625841518bf08367080c0c1819d25fe2fbc0968be30a5206cc40688c910da4cdc5f884ed17ea0d8c1ef496186d60b5c9eb93a717ee15dc9f3495f841a07bc0e4895d816e02e446e40018002001c09b495b83ea595a4acc7390edd255e102969c92ab1e643c587268bf714dca9c45f9a946374a2bfc5fb0afe17e24a9c02d00e921862ef960283c7486c6e887cf0536078a1f6c86107d9005e00b96a892a3005ca0d494f802e58da4a6c0172c79252e00b965c9293005c9ff4945802e57724a1c0172c25250600b9600927f005cb13493d802e56c219cc017067124ee00b9596814b005c0524939802e53fa329c0170ca501ee00b807a80ff005c03f492f802e4a7a495c017277d249600b92c8923f005c495491b802e4c6247fc01724a923ce00b92a291bf005c94841d3802e074a062c0170189057600b815c91bb005c908415b802e056a013c017004d169e00b85a686ab08b4114836d06a922e60f98a2691171eb44454281840a0a02458c3d9141d21de01e89dc90a71ee455f48518b7a34ea0cbc36f2d2d05660ac965e80f3065c03c475f802e0a6c31d933c8b4b1e9c3af45a1840a40522cdc3bf1565164e34588508abf0f342af43cf8a7e34a2010c18d2aa10056115897d002a089c46e4015804216842c9822d045621dc98f89b5002a0f3c107863b0b4a166c45888530a3615244e189c928b626fc23d83f3137522c608383ce804300841e782270c66041c48f828305123e82010c8b113460f3c00a822d045621dc98f80210b42122424082bb08964e3c4c6863b073628b45108465145122c61e78015045a08ac43b931f0c7600842d089b513a2122424089cd137e112c9c784651339214e0e7920725850f3e4298877002a0f3c3de892512fa0e84af1898490a723fc31d43cf879e24922aec0af0c664a9a1e7c877002a22e43e095e3134624f400a887711720844a968985079e22c44c443cf90ee00544b8835d05960f3cb2189a6879f18ec32183cf0f5e1b6448d855d11e6237c0eb88531c1915762ae899c92371ccc4ce48f38db21ebc31d80cd0c860f3c46f88d70ffa23cca47845d01e1230e3df93ca917318ec14d82c485474de494782a2802b25f448d88c3002a0a1c116822b10ee4c7c45c4015918618ec1328021002a54ac1168227045621dc98f896701663e52461c22d045621dc98f863b04ca259c1d988c31c4a283248dc97d12362496116822b10ee4c7c4c6491b92b20e9c11595751235247e113822b261e428a48dc0b31f6523fe14d82bc90ef25f443b82270456237640181072c4123461cc835f226522f60aa835a917318ec115911f04ca2632458c22d04525aea43bc877135522960c98a5290ef08b4115897d077e0ea44c68a2312b121c614d924a8c7721dc4cf898110e20364afe863b056a0ae44d1897d131e2294105898d073618cc47f4871916221c4b2188b890e324f4104887126fa263a458c8bd116222e64c088a5131e26341cd897c916322f41168229131e269c769835d06c64c5c4c4487192fa260443882b7132624f44d1960b119a1fe445888b89187230c46889b50772259a468c3a107462572461c9b113de0e9c4b148bd930221c443b97049173089c11588029163029ca3d48af9f760a1c7cf48a5845a08ac1c7839103e21e4cafe4877930221c443b96210b420084451c44b2cb5228610395ee91170e7cafb48778b4221c4010844b020e596a438c0e50cae57f2430c8b11235201621a93ee8fbb1ce43b847858a724c0a3b3c7190c0d1d963e492848ec31944159475d86f60dd436447438ece1de43b2472b8f221e24b8083928dbb005c07f95d08dab0e4c1c786231bb11b4e15282be8d431c2438a87a28a5f348c5a2852f1a35186e32695c68bef173c2d885f68ba31b842f445a3807604446c983f88b3f07a4af54599802e1cfc3a196268b23569479d86831ed115e6102820304022af22a3c0db01ca0dec15e45138a32144c39c855689f72f9c5738bbd10ee2fb2130c41b08323d520eac5b907f106d61bd8970802f005c27681d514ae06d445041d583aa098221cd54d19790fde3fc83f683ab07549bd43fd8a6236da1fbc87107b50fc679f84191e8d0fbe20d841f22ed0fb636e886087930e5417541d583aa0f244bf83ed267609841ec835d002e0eccb63895b0d7e55521f6c97f135a098410583b526f907560ea89a087934dfc13042818a6a4ad2130c8d1002d07664528e68836b13bc00b414f8f7653ba068c1e72509020eac78c80804b1e4c3b84023883e448a00ec4990991005e4cc814f0106266401285910b46005c365801c802f00944cc8017003b00741f783f10046474c26390710af228c2011c3ef097612f483c8579080100761f783f1239a12ec8ec4017804a266400e85910046005c1f783f1036a473446e83f507ee0a7c193914b21b6466c068828f24b23fca0dac02507de0fc40da91d108ba5b347f841b5933200941f784bd036a41dc22e96cd1f0506d64cc83f707ea009400e859107de0a7c19381b5233e453c86f80d1051e15e47fb41b5804a0fbc22e81b50af25bac7cc41b588ba0bb4012801d07de076408b8683036a0b548618847104638120ecc3ef0af23f0a0dac45d13320fdc1f983f505da009400e83ed07de) (ReplayFast.packedGroup 6 0x14438e931d0e42105c2ce8e9900ea1f9463481e31c61263e6c285c30ac61e6c38d9219001e263c4cdc42b280910f6164843c931b39fc94e8e1092df26544b7443d932a39ac6e5843d131a37dc94e84b8887b10f46e587711b4a158c2b28dab1d02366221ec9951cd60bb438d85bf282e165c21e499585da265491b899a933f35fc20d8eac9337265425c830d060a266c0048e9c9337265425c8305061a3a744ca84b905e60c14176899a933b393c48a499b848e0d7472585c30f3607ec1ac868d29460b9a4ccc6cb0d1a392a4cbc719053d26564cb899906ba07ec3cd80090b7e1c644bd94f9132926661ae888f06ba1e6c0fd824706b226544cbc9971c220c1c6fb499786160c0c74e499586ba48346e78def05de37da4c9c3011aed264601d80311aa5223e4c8888f1b860c0c6e549919be636d41828df6931f159c2b485db082926367198e9d05ee399a4c5d29d1a7125a601d93088ab315942b385591ae225a46ea49898ace15a4213964e930f16ec17f959c930b19e433d8e031b6637ba4c1c3011b4126062f78af092ff4a6c6f9497d819e190431892a692f707ec0f68719263a10c40c049798ce619e433d92ef1cb125de38c897588564c724b9cacb0a662b524b7ce491b6925b607f896b807e488404249699d8e0c5470145598ab2379c6da82ff1b7d15662ac8e6705fa38423b8c4510ee2116475b403580a6015401a4967801e48823b8c5650ad24a5422c845b1b591cae259868b0e6a1dc2068c3690e56549c1ab878701a1259687a900d050a44c24b1c09f02f257224b0c6c10d72169a48fc67b0b661d5c30a86b3120620bc421800a913b16f401e84bb269921b66a482ea8fef06743a28d4907260f7c3bfd269275d14ae29b852b196d1b3e150878127791a3e055926c8c8b1c6ca0b460f901a586a2f0c201015636749da93c48abb16fc366455b80ce37a227cc0ad250113d60ce8745286e12c41c944b581564e8221ac94903950f7e051862504f90cf60678207015e4f0421a81dd81e21df49f087f283671134310877281a708340e6404f809e2efc2a58bf10416146c0698bf30ae6234c43a81b316d24de41cd8baf03220b1c0838ea081a7013c5df854b17e2082c3dc854917de146c0698a9509022f749ad88c7113a39a415c8b7a81a71ef40ee804f177e152c5f8820b0f72146c9ad88d310ea2da4b0a9379175e0eb439d8b8b01a62fd435f876e8677083497f81c883bb013c0ee8bbe85970ba48fc41d788fa11fc16341b383662f8c0eb87bb09da2fc4165851d266a2fba165c04f177e075c2768bf104161ee43dd8145171604f40a1820d03660b2c6d2935b11a621d4939835d06be2e7c1ea81552c224ce49a1891f03fa51640128d948597075c2768bf1028a2e2c09e8143041a06cc0278bbf037a583c3dd835d06be2e7c1ea81552c224d0c48f81fd0f2a1dba0ebc1451716013c5df8bf506ca075c0eec54b2c1e2fc20ebcbf502ee05145c5804f177e0d945f186a7036646240eb8e210a4a2fba0ebc1451716013c5df836517c61a9c0d992e909621a3ca2993a7226a2ebc1658b9e836706cc5f88be309d60fcc5e741b383661afc5c587bb009e2efc1068143027a075c1af8b9f07aa0554b089339048e382c39d819103ba247c0fe87190011077612392ed0bba00220ebd3f51c422fbc5f1851d009e36dc5df41b3809e2efc9fa8e2117de2fd40a28be3171614741b28db6809f075c108804f039a06443e087730e6e17840d981dd05da06346e98735096a08440e68191175e07445f782ed16d208f463c83a1067649ec95482fd09e90cee88790a7050e45020eec04f0ee9076e8658301214d075e0bb8970809f06cc5f7854b009e2fc20d9c2110f82064c710854927ed013e2ad8971009e075c0ed8209152a0aec15a964306de2fcc5b48b7b17ea2e7c3da86330c861b6419e860f11ee213c19d404f8a3e013c3fb88cb0ae62fcc15d81b31529013e02787b12c862fd2027c84f0a3e266c9ad88c7119a22ec0ee87f911f20cec19e8a9503662fcc5b480af0c6648540788e290cc2077c02780c9006218fc31e85af083e13dc252950c867b0aec15a8bf316d24ff45bd433b92e20d743bf8733175e514c164833d06de2e7a0eec859107a07840eb833b175e4fac13181dd0ef21e041508b7b056e0ad45b48bf30aba2a520eec85903c20cec5d793eb04c606440ee81d7029a22ec41e851f04220f4427c843517ba15a46c581fd152a03945bd86cf05422fcc3be970d03650cee2f0818b0e660f7c54a82b516d20cec5bd45e19c4a2e2a294c0e3004d0f7e10880e92a5a2fbc1ef80af16d10f7e0c58733041203c43f987f916d2216446683a1277a2c7c5bd82b717e50cee1d093bc855f064c2a48a5285470ecc98141b3856e2da49b48b7a81a70d741b18b9f13e21cec06981b3177e1f04151825904be17842f288b9054a4b520d9c73b055e2ba4a7681b328ad0abe15793d303664b52157cb690766080c069873b048e0b0c0fa82af2b2a4c7c12f8b9f05924bb43d287bb07c22fd443783630db20cea157c19901a631da0d9ce3701a72da402e824701a656540d98b9e85474f4c1b481e507d506ce98f82c927d62ba496a8e25177e080c1d981b306ba0de45fa86d929820f7a069c2a500321cec069827d29da165412d40d395d238945df806900c2)))) (q (q (ReplayFast.packedGroup 6 0x15420e8952931b4c5c9bb84b0931716e49aa42d386020b4a4c4c4c711824aec0ea4985829606ec090497f92fe12dc260908092ff41ec8434979813e04824bbc21126a125d64b18c5b0c5e317a4b7c3152ba5258e31986371a49145622584490c421452119c5b70465156e66f8b7f17260d8c5c140098012156a430c00910c1250600489628d43002435049318012349a494c0092d4d2476004947e8a130024284490f80125a2a479c009257d23b6004923291b30024476489d80125112447c0092ce12156004968e8cab002432a482b801259523ecc00916551b9e00486e68f4700246c6479b801225023c6c0092a611dc6004961c8d0f0024343471b80125812387c00926c51c1e0049628829700240a546ad80123852322c0091a7d168e00493d88ad30024a2c4125801204922b3c00927e5159600492e08563002415845638012243a21bc00925d90926004893083fb002438741fb801223ca0fac0090e0d07b6004926e8237002408d41e380121e8a090c00903f9022e0c2872d125101be5e58b7717a62eac2328bd080a300242ad8410801300242168249001100d62cb858f0c1100260048035001211746bd4035886e353a004c06f082e01440048035005e0d74045878d0ac6159c3cd84f10de61c9c4c4899f0b7608dc41188f110aa0d9c19980350b7600241ae92fd01161dc46d281fb0ac615942a6854f0e92555c09e86ad0ce60b9c4bc406f80a200d4017808b144a20943f5806f24b61912037c08b006a37942b285630ee236942a6874900de131c0458a25104a1fac2de802f03c6496c72281211bea3732037c6791139014601a897700a100d6004835d03f607b4962806f0de607d46ab808b1b6a1c6c01a8d8f13121c646fd8e11130a12ec20d95a680df07d42b1879b00de363c4c485691b6a04844cd456980120d74739406f80120d740fd81ed030200d60fa85eb025a36ac0378d86801300d40fa85691b0e355c004808b0b461bcc392871d1b1e36ac708841f130a131cad345a383ea15a46ab80090b4625d46c745a382ee1f646da4569801215a42d1805180a2363a2d1c975005e022c37987250b4515a601a8569025a20aa2b4c00902ee354a01ac035086f1dc46d2806f1aa610dc0fa8d570116158c2b2854f0342359c2b488251c0a0a446bd45698116201c0024437898e12f46bf8d851ae500d621b803480df1dc46998da4806b363c01a800903ea022c2b1856902ee264465487d92b3220943f580751cb601ba3ecc08b0b5e107cad78e031b0a36cc70884b91bdd10de215843680a316f40458035083e497c07485bd0116158c2b480512b32207c3e98da709211e5640f87d32a391a0e34182d48e43163c303471b9c0604846da4645811638d42de81e28c2300bc9e844378cde10da004c1fb03da4b140fa8df31ac6158c2b38dc30c2213c420b86451cfe10ac00441e3805e335a004c08b1b1e00240f195988c8b048473b8417011612ec6f246119b86048473b802f01161bcc3088719131239fc7378679083626a2308c02f0116168e6c78051083e4f4225cc5b9132507d60fa84b925e634e20fac1f503f607b40c087711b4a158c2b294e889734bf40fac7950f1a07d402386110fb107d64c581f51a9e11546b785a30aca15a430887210022167422741f58e3612e46c7898b011607b40fa888f0c8a0c946c28da303923a3c0d38adc911f107c2d7808b2b5d20ae3b88d811b491f663b787711b82369238dd277246e0c94322c98b0b4517e6215860c8b4707b40fa81c90ee236943ca878d0ac6159409945598b72106c4c9443d8b2e1b2a110c02f28ee4a5c2d141e3923a168a045c88f02fe1564045888f03c60bb43b88da50442359c6ab8d5f061e1a346a9811f23ee353c3228daa844317e42ac80091b1e223c21e8ea30ab2022c110888f061e3a3c38e931d082e1c6c2d1443d9b1e156401a808b0442223c701843d005a1c7498e841700ea1c6e3f684bd110224522fcc5590116223c0f1871b0b7e17e47098dee8bf315642df888f0e36078c17689991c260c3c0bb8dbe8ab3022c2ac8e111d3a0c3c6f38177111d1566045888f0ab237dc18a81771b95168e01795168ab3022c188831312dd088624b8d8502421562045c1e3131e022c6c28db31ccd022e4c781e30116399c2e181e305da48640238d9108ba398a045c08b131e0bb44c68d8f097250844ca82ed1b62088493e8d7e8443069c447898b1d8e4c1c2d7841f0b45022e4c7888f13160bb47478dcb1d3a044434686450bf226546cc8dd71d16022c447898b1b96263c74e88d91ace00b434682ed1b1e0024028803504421f644159447066625fa2fcc98f1d3a170c176879503ea0e542fc498f931a12e4189898f1b322656176823c931f263425c831308ba3a624c6c2ed246d223e4ca82ed111e39fc7358311062637cc6e192f3097125ee00f827e911f26540f18e4703f61e6c4bd8009048e0d64906888f132a078c723868d05da1e6c0fd897b0012091c1ac897f85ce004ca4a497b92f616fc4ca81e3132e391a0f1c99503c60bec17c82f7131a263c4bf8dc2931b379c708898d1a71263e21e871b12e910f63b88da50ac6159425c8ca91b563a046c341e3859208944ca82ed0f2a07d421e810f060239ac6ad83931d3a361446c8e8f1ace1a0c016898f1b1e002446c8d6700a6) (ReplayFast.packedGroup 6 0x25642ab4c81847e487c2c68011089531ee2238e2308911436028810b0ce203ec08482b9020e12242438481246253141e9941f0a1a0c94191935111b20e340ce876f2d791b9e5438a27052a27ca286d4c507a64d9c0248a1b0482027ca0e4051821619c433580fb090e120402883d5134e1434b11895b18f620aa286c487091203ec3358671021601444d384f102aa0f5437783370dce078c094850c98f71e4438d4c7787aa526c27886ef26ee078cb11850c80a3042c15d866f01f6042415c81070912121c240805118ee0df465b835d19024d4463d4cb7996e0df2286c1ef09be14342594cb786ba320465b8003115e116c9384cb786ba23644578cb700df064c0374c8186ba051463dc8af196d31de0848107063256cc457cc772b1e117420f88ae98ef320420f958c863343e418c828d2b950c667c982871f61014608586710cd60aec33780fb02120ae4083848709020c641be80508633042c338866b057619bc07d81090572041c2448487090231dc1ae831903e60f4c5e88c252cc232da18ccc7b0632165413e819911b10c6663d8319071a236218cc35d03c60c6465b8c2509b2103265bcbb917a62b9429c8db698f709ec2ca862318f6078a63bc481090e041c15c810901f619bc15d866b0ce2042c028d23118ee2f441e980510b2a218413e838d003232a6914840e80a30f4c2068051071a136445c4c7b84f622742ce81570de131de6128c5bab664e92612c77b144e0a4c5434bf5842a24e49904b2f87360ed45974bef87660efc1d38ce497bb01ac4a44bd184f609e42ca9524975f2ebc67e83a919b12f3e3de876e975f0ed41cd8cec973f1a1c2d1832e97170eb41dc83bb16752dfe34a832a96f728fc9d341eb83d607e40c04b51813e09fa595c6ad2505298e2dc85bd0b6a43d251ec09908e906e66dd841b037124e60a3893881fb0f4c0f181ed14c503d63c88b2a80f703d407e803f00f602dc51e4b2b8c4e28fa58fc12313950e5e3a2839695d31dc49714ad582fa05dc0e54acf9a8a518a565c00908252b0634386cb0b161bc255fc99104b1083e10781ca957b145496149098db22422559c4e70de12a9e51f81e2953f0db44b08726952b2f545ec8bd7170a2b949458bd2950f3b9420f8fea94ef1eec3834a15a43e08fc0078a1494eb054c0354a7386d64e9a538c43704bd29be1028201152d29b61a581e294d7130c263912c94d3130c26390ee94cf131c8f7497f898625fa532c97f098e4c32531c73f0b4d1bae9ef86eb0b4d274e4e98d0694c3167413f4a5f9c0201d252ec0470fe125ce4b9851d0a422b3a52dc01712a929662ca8a3694af422420f8f0894ab2c2c9614a51897a131c8004a4f8ee2293609292e294973e3425d8f849493115483b4a479f16114c7c14a458986131c8c44a438982415a520ca411e0e106c8364a41883e106477f4a3f8dda1ba42d34a3d91ba048251dc27f0b3a0baa51cc62103c528de2ce86f0946b163463c47178e161c5c0f14a318de2078a517c7110e46078a516cdd90b1a49d24f4ceef083e40224d0ccc506c233ea328c9e91fc913760f481f71342060216fc651124a0b7c13f406780ce1372515c469252528a61f9841f1b424442513d359083e10647ae4a21806216bc76840239442008c7934a218832106c7944493892645c24a1c9430e4d28760558b309437059c0b9812093e709844f94a19ab7a3f6250bca0d0f22053a36ac0970daa09e205dc095017528562c5825e94031794b8549fb940227ea4ecc9d91fc9284e04a94a88927124c8d84a118a26153a507c7ed00ed283635f8a0b8f761dba504c25f129205740904a078f221e1c3934179940e05e45984a07876a0ecc5a44a05838a06fc0904a038c8a49ac2a649ff93fe0ed41d98b5094030ed454349ff9a060efc59a49fb94fe0efc56049f9883a3b424face9307660ed457949f3a32a107c7a649ef898e0c546f249ed841a48a24f5d173062a413a4f4c41f1dc5279e01e85b12a3a540447249e58d0e169a0bcc3bf19f905a60bc81690f19278e0bc81690241278618a8fe893bf014c2e7952093bb05ac0bd812093b70c3486549d98df23fa24ebc78d017d275604c80be8207252409040f7820603dc090444f929e113a4e9c361199127466128c0f18260d8c5c949cf95462a7c1b18aa6939b028409049b993722b722ddc5bb007235824e5c5a305cd272649a96110bb2182a4e2c50f089d26de4db89c51fda0a1489249c5850e0a4c7da444f8c42113a4e1c50d117127061c6827e937f1ce40cf459987a616640f149bb8332009a4dccb75170e2e544d78b8e936f3e5c86a828d213926d684f8f9d051a43b24d9c53b0a422d0a4cbc195004d137626e942882df01140b1816f0f1a265c05e81bb0ac926c6050844c935f50f4a2149ad971e2e24a8c8b7e93570e6c9bf49a983d24eca4d3c3d502aa04824d1cd491559268609f81470ebd036610a80d90241076e82681db2025267e22087412c7611d24cdc36b2aad034616b80d0933309cc6a44997802a1e34022892b017926563af82b293270a941ef499180ca0184090498f883e3792249d0691eae0d748cb8055083a254c3f287ed0fa2220447388e3296e132c4c784631eae107409685af0926547426384bd0cb646d48d3950b0d16124497181512641263e7ab89530fda2204261849292a7)) (q (ReplayFast.packedGroup 6 0x31746218363184d35fe1d88b729af7246c0f14d6f988636ac6b746eb8dd6078a664cc211b26304a611cc41184528366c294ad18a1233e3de877282930524626483f808a051406146dd80920c7490f460384b6332412c44898ef6290418789f2890331649bd8c428873028422442bb93224a2215cc6030b4d07666b68c62803b306421c8c528013002415c82bb09122d840ec82151b322dcc3de848115b60e741d78b5f16b61cec16b93d31b3a0dac98b819d0b2a4f5c6bd939716d62f3c3b98b69107e20b434c851b115a04b400e8b66890300546d18da516b60644a8341d9801235fc004848905762d846cc8b7316ba076456d839d075e2d7c5ad873b141a2dc41b187b924e621cc4678d8283b3002424482bb16c22d7415c8b5909022d9436e8b5b07320d7c5af92730fee21cc0ec8b6a8dbb00540a286dd12be4bac1ae937a9b33085400a83b1076e0e7c5ad8adb16be05141e9819112be36626d5cafd075e30526d3c7b10d4e534c9894da5842a03ec4d34da382aa1b744cd4da18d0e505a6cec2d7289d366607b9350960f2c1c1db8c728c530e743144d93876e2bd26c8cc6f07fa319a3d0c7730eea1cec34c87a11671363e39c81e29b1b4dec6364149a81e31ba0a0c1410292009a6c3cc5f076e2bf26c2c3b1075e2c226c1d31316cd1226004848916da002415d937f16c136063d983dc9af7002415c8d7b16b135fe2448b6c9af7091c996848116c935de621937f18b135ce323864912c225521cbd43709620e5a6b8c24704b610de16184369adf310c7698c5883db16542ce86f103d935b629893b09ad733741d38b349acf2f645e9853b15c92c6e14782831f712c3e5c58b0f076a2c6a6b1c3a7161d35861c5812705d52c361cd83b316190a167e790b7050a44526afc395032a272c1c84d5ba2363f8c14290c49ab31d14a36419b833606643a3415d87aa05740138121024e0d6a4d8c94d1361355e25983369aa75bec197469d8d3a23126a8c2d714e5353e29c853115cd34fe5e18c0317622bb469dc7b32aed34e634386c4971b1a8c5e6446597022e1c5c78b7508ca2e32699c03d1f2534a601d8f769a4f0f4c0904d25802a005c3b74d1b87e6001263bd0a105224284143911c95bf31dc78f4a67805e4ee24d9c4c314cd14be5788adf06c62b8a291c52f1366148c5a44b3b9676425a62dcc5b050e0a4487b4c7798ee3caa68bd115216e0a1c8b84d13844e4c845fa960c9a0f003c00c941d04812ebe5d78f0d05163c4a5d7c28705223c920bcc17903222eba401c8031f7a0a2414790a2997b3ec41458fce9953162c2cb86c498ef0a0c7ab4c5ba11e0a2c8484befa22e0a0c8b84b3ba1f60a0c8824b2f8c4609ea590cbef165e2c841d48b3a917f40ec88984b92261121e02a80532205042e31181e281630a3c7ed406f85220a4c7e74009820e0022028cbb926fe2f4a004c06f057219bc02880090dca1f0c24484870902042415d866b0e0e02c4085823f0b860dcc393482b97724dec5e9410b86da281c18f9338816322bc058406f80a200243e182b90cd61c1c311827b07124ce2004c1070576042c037823f243e0ae4a0f858f00260b9c24084870022163422580490012122496195db263e2f42085c05106f2042a38dc45d1d7d042e004806f0cde042402887c30912121c24082bb057203ec085882b0e364a6c35f95db117e05e48fd471b940e58943938cd90f3a1b7c370825b0e36060497f832d02460f2238dc22702ce286c38d806b014224e2612cce919ee26ac6894bd197722f4c4d58baa905748c450b871b2bb64b0a38dccbd25850026037866f021201443e1848709020ae407d866b0216002466284e919b1002600486e68a1b2e145dc835f173501be2448487090201bc15c82bb01610b467c8958c81632ee45e980b126fe0a0c144828b1f4102c65dc8bd317962ddcabd885280df01bc084866f115d01be02887c3090e120415c810901f619bc335810b184a00265e883d300120e3438d86a1145e5892004c0091951014624484870902041c15c810901f619bc15d866b0ce2042c02880b105a208fc90f941f0b1616342e1800f002201242089289089633144d395f510561e442008347072201bc67642d1821603ec084882d244e0f5408d8c77134d02c60288671057619bc08481070912121c240850d18b6489c1be8317064a02c463d839705a233144ac89e90c6e2ebc514ca2923690b4616894f7048102c624084870912041c15c866f057619c408580510a1a316c913837d062e0c9405892c3080233b40378d49263e4d442a9406faaf201bc7504ced945211747e084b9148d28a683484b9228127a66768d23135633f2058c481090e122408381090cde0aec33880510a1a316c913837d062e0c941768cc519b2134c96184012bb61d243b787390a9e06840588d0714ae28a414489e8945328a47954d07852a0a2c66f841f1db902c6af98651016218d67ab841f236102c6058863508ae37e48304cdf852a0a2c7dd4cd9881a103c664c58b2965316e0848107199208fc90f858b0b1a003c00884110896331462d4cc9821604240838cc926ce4a6c0a28cbd0eea335c7e78a1902f1335e66b82950512445a66bd171051a4452664d5b3198a332499081571c0d33260248cbd04820b449614cc5950e008c1468a26997b4a6c0a28cb78a9e) (q (ReplayFast.packedGroup 6 0x2ebc56f4da38f8600542cc87a282bf187493d40e382be038a5bfcb7f1d5128f60498a3c93cf279c522c4531e81279e229917d22ea279c85c40e381c6554a15fc2bf1b45290e5228a4320b9042ea63810b18f136d66da8ee0a17f2a8c9bd8aa4a14756dc4ce4d1796b6345c5ca50a18b461a1c1964ff7a2de16bc7fb4ff39fe62f241d68b94a13f2bb41df8c04a13b4dfc8474a85950a116c22e9186950b3f6c22c8fd694ff02bc0598a8526fe29fa84dd3a508f248c284cc1d125361dd2847cafb015a2a8a840d0552ae140fea2b8d492bc9405617d8313207d370e80a84591b8541ee3c885e8a02b461c228917e9fef45bc79e882922013fce1dd83b517053fc652e804713293fb68bc918b1e92279c85f4feb96c24dfc5b64e7781623c326c9cbbd1b6e2f9a679c3a719e52cb61df83a916591cb631b872d1b25345e1df8adc816302c473b8d16933b3f947d3899d1dc53f9e0f8806a9fbf00642814fd38f1a02f27e1c77109593aa61958ea906613ef602283309f7306844b4482197722e141b28bd6846b208411a4fb596de18bc5b94a83816602bc54142bb886e0aea7d9c12305cd3ec68198f81051a41a27d0c3b31ad526b65ca89ad15153e6651f825512693e5e5d08c0306c22e3a468cb6116ba2d6c4688b5e9f0b2b040f14f83944e0a444f94f5d8012200c5b68b7115122d9456d95b90f62033c29c80ad0ac11d9610b87649e8f4e14028495d802a257279fcb7116ba0d845ad4f29ab660c625cdcbd717360d845c2426f84de2a6a793c5db15953c5e13b82b29e1b2db49bd8b608caf195c91780e52bf53b965b68a8915b62dcc9d48b5e9da3270c0904ec78d5a169a53cc0b3015e29e275bc6571d6d3afe00480c09d6f03941594dcf958e02ac5a2427b854a3a3415e80d104f6373c13c486d90da0ca2746c2a51d193ab601880709cef0a2c148909899af16bc2da918a997b00c401d8efa97df335c65e8fda81632fbc85f406f80de39dc05890be9d57048c1754ea3870e067a35ac2c70d6a0af274fcd4928ae153a35ac0fb05651abe92387e280df39dc03794648b031ad42c086ae9d3b0adc9524e9992e20b1a2fbc097049f0aa4a974073805e17dc02985cf11c2239490d87eb049e460c0394e8b87a20f5c15e46618c62198261dc64318751f163e28e8a9d272e3c9bf8b829d1f3cf41488f489d171f0c16349eb93d642da740c12305d1086e10d9665018139fe33782c69cef3f3c85b829322e1265e3198e9e87630e441c98273132d0afe1d88cfd077a2cc215ec2bd00120afa624c67f18910d6e372835a9ce70a3c8044c3d987a46c21adc92506b5398ea3a8c0296932f645dc839f17550ec61d883af169134767318412833314742998d1c82bb06640ae4deb8b62173c6f543cf879e2d32737c94d0871200e7c888029cd712c44bf435b86b607ea0ccc01f0332048247fc12311fd076eaea81da9cd327fc6338c47076e2c02733cde9218d398e95c8860971707bc5c54e5b929a146272cc30f1c0937065de937b17cd03d63cc80f48d8f162c3634a6580764d4a091c1231b8125fe4bf8a649ca71e743c787269c9f3aec1848a469c970c4c67643cba4120f2c2288fd2948f291c524c45d14910d6e12a85d083330d6c0cc8dd29c9318742234e4797064dec5c74e4599464dec64c4e1d999a0cda6ccce1d0b3a59f24e1c9c31b31390eaa1868d1a4f049c0918d2705c939065c995ff170938de30e844c9c6b1eec3934017802e15426c7c7c11b1d28e6a7d86868c3b187451c4e338c3a1884517465589fa12ba2d2c91312021692158c65524920ac2718c70714e1388e1df83b3193d386631189c09c2b37bc5e24de3a4ba378c26191ec9c23116c22c93609b0f361c6214aa787aa2a9a707c2d725cd3826b238b0a9c0725342a74717aa6e112c22487410e2d38061c3951b05d537ee31186a09bef1b944974df58dda4e5a304c5950b1a18226f9c5350a662d22694c0371a511c862cb8720930326045774def8bde2f1a6f4cde9061e0bdc8244de9a27e0bf48334d2d8b5e383c1fc4b8b83ce0722510c419144116663e18598896b0ecc25a491f85f6247a4a5c01512951e6e106879a963f14e46964b0d961a53d2506cb8b14192c361d68b0c933f07e458f4989807626221d2c7b3074921b6346886c92bf00544af4983898e260a327c64f133d0bc634682f081b30f5c06c499b82aa266a6b0c7c11c3130e63d893128e7b1a546b040798e7a01e221bc247086d12fe25f8c3881230ecc048492fa9aa24ba49dc0151275379ea2e8d2d1699376e92382552955375e187831120b92eee07381209283026c4a048b5951e2e645df88b51775375600a892b102d37463e7887907f1373e2ca8dcd80324a22666c6972716499a4d0c9a106be33326e5cbeb2b822ef26e1c45322f53706093812080ff005403f4dbf95ca2f641db8bb89b771f0c3934db588ba3d22570cdb515c12e5e5d48b9706c62ed26dad5d7076e0e745db4ae195e62b845714d2d8a7e150c6964db3974230145c78c0324a62ec26d8c77512b2153a6cecd9d1ea5364e29b8d929b5b25640cf4dab928a2f3a6d2cda51dce114c7774da588ba11547b04da3962232641db8ca6916322c4aeb4d9da3564314ab491929b3304944874d938f564c94a3e4ab78f562adc9ad4d85988631741b28c149b07) (ReplayFast.packedGroup 6 0x13d411d88dd004e4d740354a3f9ab25af2193c2750eca19bc02780151ae60c9c0f586a114aa28fca6586231c712956337804f001200546b98275064e4bfc18f86bf0b861c243e184ed09de13a407e838f0ba2297419d86ec84eb1d94337804f002a35cc3e196112d5a3a2c51f82bd054e295439389430dbe09d47544a558d42188c4fe83291436292e04f89c093fb188c1c4897b111d279e735832c939f004c00f8ded048121d65468df31a4615045a246ed9a123362328c94f0a3115be027866f0eca13b4277856f001220ac32883ee8adf3afc52a8ebf009e19bc27684ef00121f0c4d492eb0eca1234415864b226a0fbc033810b14064bea16bcb6303f318dc5ec41598d5250945c9404f809e056416b89710f7a07e42b78143027a156c37683d5262e24d40c887990f4515be0ac82d7009e07e42b7813d12e2083443a92d327ce1dd484c8dd3126a3fda43ac15905ae013c0fc856f12e2152cb06806f1e1915be09e89710f7a071c3b993e70eea1cec49a8dbd2a86156c7fb41f982b20cec0ac820d2bea013c16b89710ab619bc0ac82d712e21ef40f5820d25fe26a491492fb24fe152c278841708f2108494a8874809f05640a282d725f6555c0ab854b09e207e4157833b014e00240a8814d133625c43de84791276273c0278ff10579013e2a5851b12e20cc4027826f2b76372c3b4820903c615bc36888cb119a22cc3fc84cf28f612645ef49cf82b2051416b92fb2aae055c2a584f10cde1084157833b08f24a5420b81f712e221d6004865b226a29744f38fec8ddb33fc3af82bc85af292c3b28159139e051416b84170cde156c9bb89351afe13c437689f303ae10321b2c87519160d941af8cd085af0b5c0ac8009139e05143648a4b15ee27f458191d71b0a44cc057900d08b2401a581c143028a083400481bb017e475c04989a712f12bde0ac89cf02860b5c00a8af7041a482c0e79203129210840354af7939e056452ac143001206ec8ba80be949705644e7814305ae002454289d51b85273e16b92fb02b12666574897e931b294452548759916331c1b08d0085af0b5c3b28159057a3a2c19d813d028606f43af8a1a85af1d940ac820d038e06fc4d481eb25d657d4914815110ea0b5c2ad487582b2071c975815103d608344d481bf245257d43b2866f0cb63fcc16bc57700120af4338866b226a3fc48508ee106520bac65486f1140505664c6876505ae1ef475f815927ce1dcc49a87390ab6295451f41598cde0b5c3b2898d02b2105c75f857710ea289c54389f3052a44aa43ac4170012521c3258e8b0aee146c64e87910e7624d443a498d8cde05641f78ebf1432002420b8a85290e11a490241599d7e273c3b2815905ae26349bb89350f222f3c57b9690931b05643b295b3139d1ba653f909d1605056616b87bd08f21d944e78ebf02b21dcc39c873721bd05663de84790906153c39c895902b2156ca109317126a1ba44c686cb057a16344cc8dd30026006ca388f5c9333266422593ae82b31ef4241854f12b2146c00484e708f21aec51f923115f2056443ad58310ea34fcadc856f119220345844159a62e056419092ff19192c265cb936f0a5d2be60ce964705ba3562546ca1d2b1529f694d92ff2c9529ee02985cf25bd273e3b28ebf150a15dc7de8f4691170a6c414414996aa052243ad58304de02ac297485395362a341b08a8a8ca3123423493a485af3afc53e82d70cde139423e841721f10b5e53e91791d7e19bc00486510eca373c581908f26fe214c50689cf14f6234c056931710ea2c2457a888b05ae2be2581caa5015a2c0a6e7c417150e1234684c469128d2c1e2298ff48ca31d9453e8ebf0cde00244fa8a790ca129f675f917914fa1d9457bc483057a2084b2d864d222a075c9184aa98aae47ea53ec7651e8e11e42ab82bd0c9a3afc9619231056624b44d48f5d0b1a398253dcb0706c62bda4e7c9cf15462aa453e89f114f52d565aa8d09077e2cda5aac3b507662d52347c2090d1d287650e93031b9d45e675f94db150945de004848ca2eb024c67fce8b1435333e67f8ccf06c634aa89ac2bd0cd60aca51fc2bd0cd64452220c441147d32763de8bcf03c61364b484c8d8906139c2ab854f0f7a256439c94f10a3114560908ae9013a14525eecbdd039d274e4e98b93193a0d8c646513395922abc1b28ab899172e4c64d836319150bd6899830d05ea4102899d06b05e6450a896cb6116e20d945ad512ba222560a615cc4d18da0d8c61551238882153a66ac2192be927ee062876e93a7274c1af836519a9273e4fd89cea23f2374035511d947e24d25dfd3ab177d446e5dc8dbf1ace562288bcc2918ca0d8c6234c89828a0cea4d0c8dd25d525e64d08c888137026c4bc4c8999122e4a88ac4dd056532266448363193144469bb84f0a217059c880c78d27452676982899ca1f3596c16683f1944e117454342cd881a103c2ca82cc87df0fbc1f8450989aa14225eed20317b943de2ab8abca1bf111c96150db944e008c143877aa187296c32250b988da04827fbce8b11a2158c0378c7901613fce15e8d7f05363cf48b7841f1fed296e00a86470c92296a6bfcff316b635fc5b0509b940e2f3a50eca1d157136466c88c508eb71d6c8c78759230d3ef6786909b17dd3b8652e8fbd0fe12c064ff8b00975f42a414a8a1895bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ea839d0f32615394e22c845320e5388e06081c513ad2c3e7118b0e937f26fc4bf4d6d8d4655724e5ce531395319e2a688eb10c6134ca364c659ada14f463742dd8182011416e4c3792360b02614cc131b6e307a60ccc2918ca319c60c9253186d24265b08b5d15b62dcc4848b70a133024c0734acd9fda0eec5794abb95764dec566503f96b22d7c5b2945b16d53fde4138e569dc31934ad44ce389de1b2265ccca929ae19422f4c1e30bd2253a657c17719c6074254fca9f195e14f465c4a9f8a6214dc65949eb9dc227ac183830321dd14ae71c8b1b23f20f4c2d145218a5614821aac355153d0b7e11582de92fb1ea44be4e39a8aa276a700cc2d1c7137de918903e99cb027c700436d86da37da48fc28b123d31066728c4095ef19bc57b4d8f87a2363a78bc7ad2c2d037606e8f16938b02844e24ff38a364b0a3d0c3d90f4128261148a0895831e245604ed784024e6a54fc6e5153d0b7e16f952e930b01144c241b3813206ca6edcddb26ed34963dd8d249ab35a6c0c04b15962a326c1d98d588a4314846574b1b93b63b5c8fc49b5963626d2593c39b164d3fc60d481ad03563dfa7f6c3bd07722dca7dec949039d3d766108af50a76307a672c3ad07420eec67241a9a09e45b40d48fce9baf38941634d2b849603049f582ea93fb27f40f14d019a024dec6954d639832304c60f967715e9356e210922e99df0b9c172812725a932365868c8f1ac6304a3eec7bf0a8a1f7260ec531285e15d258dcb1b1ab530466088c1b183230746468c0e969f12ecacd49eba18a0c2c8d749db93d62c745a789db20252d3e1838305203d27ae4f58dd721820c4c80846eb8f121baa3c2ccef169e34043c28d2a9e0b41546e04ee5a76e42da770d1fd22d92c761848303061641aa1b1cb1d169e0d8c59a4ed39dd212ec77842f585ea54ea768c049029528ce09182e292e7080405692a68fff1f8c9178a328a4f25cc29345878026161c2cb87fe8f9b15ec3e64ea989ae13547684e6b9a921132729c3d305c538e600a8e2d12a137ce20d90d09bab561c6f34dcf88fe483a3bfc77f05c9361e88f80269b0b1e047144d77835206b483345278a4e2b32569cc0b180614ec578452795b2149c56946638f5e198a688c7b10dfd2cfe6bb8d110a5a2cfa6bbc5250a7e2d0a134c38104d13246018803b1de52e065c08d18969723ac6ea8556962f324464c839d16210f3e5a58b17079d357e06d88ee9ab3326c7698cae977726441a48bba9aa72d544bf4d27acd212420f4c1f103d207221a2c345068e0e2c45c812094674a9412c95b500c211d217fd59f2402115451982ff227100860108d528a53037c294439987322c8a546ca8d08e900963c580249a13048c44748bd917a0df2681ccb5217133c6276849499c7155c4758cd982ee205a03cc07905c528ce5198fe899a3070c0de8120930f23c44c34cc78fc60974553486590ca0f12656c69528ad0e2e090838b1d0132767828c8b083e420c0d39002991b14941f647718ee24ba2645cf53083e46aa612c53f0a7a2bca1c2c385235d1486659852119592f7eafc8d03073233c21e7cb4b079d2e062908d1096ab35245568391071e1a4c9c54b53acf2419258fd00308aa475258bc5250a7e2d4a584d2a504b62afcada85e503de07c44e184de8a5714ac2988cb89607517458f8b1695ef10ac63f4aa99a9250fa546c1292b89296e05680ee94ab295417294fb126129561ca8d5f03e253ec7d949bfa4d2076a375c7910f321e7437549a39a4e0b9a4ceceb70fc648ba49cc9a329a122d622a845d23b522c612981550f364baa43ac621250d15be49592ea864f4314184906485bb07044eb4275838a06fc48e406784b610dc39d82470586096c12c8abf086e006400d89be809f013c33783272136019c13a804f2c2219bc1938a5b0f863a2c4988765057a13b427784e90ade005438486bd0d42158c0fd87390ed25b0c2e8850d11a20b7497d81670f36006413f80e085bb0b743a3cb0d17060ee457142dd80120b7423480c125851b7e5c08b83172a2e3c1cf937e864f19ac027866f0f860c9c03382752c22394c49884ed2c861b7a193c66f009e1f0c193806704ea15bc10684ef09d25844b21955f1d161a1c35086cd0e8e14346bf858b03262b2c4f946df8dbe08fc90f960d0b1a00444d4827f22691b7e8fc88d117022e0c4d58b8e864f013c13a80672c8613b400488b1064d15a68f384c7097641f2033c04f0cde019c52d909b0e121912033c66f009e1f0cb2184ed09de09d42b79611001212342868d7f0c9627cc2388327041a06442b48cff25f2019c501432781822aa218ec53d163e2bca16ec8b52be62fc45fc849917cd09d6027866f09da13a400487c30eca0c9c72987270dbe0b740b98167028a4ba4880909b04ea0c7477246ed9b0e35da18ec04f0cde13b40048b210dd2428a13ac04f0cde0c9c13a82dd213600240b98167028a394c880831d140e005427684ef09d20e4c1c881f1013e24e4376806a85bb0b74027866f0f860c9c39386e11ca61d9400480151ae613b427784e92c22426c19684b1111e006c0a8841325d638b47728b21133a27cc43a8c24916b4dfc45a4a3fa392499216ec9a925fe013c33787c3064e1c9c37086df140e09d4004801509da13a484d832d072a0b7452e833b147e155c3128ce30146) (ReplayFast.packedGroup 6 0x1a2423d84f10a9e012c07185010a0a396a344c6c90ed2508451c86cb0cb2078c56084d909ce12243828adb18ba314c6d38c5882c3057409982b506de3a2c0b6821502c2166e44e87f70a9d05860ae813307ce3a2c0bb80fb11b2058490f80110026576cb528dac82c303ec0ae813302ee0ad41b78e8b042a200c5ad81db186228ca0aec13307ce0ad41bd815d0d921dcc39d8b2f02ba04cc1bd86c907ce3a2c3b986890f2636841b7817719de03ec46c86c9284200243b9880302c211ec4e292c282c32d6c3828adb1bd25a7c606415d82660ad41b78e8b02da08540ae889d1ac2507c1bd8177001203ec46c8b0f03b62e2456e8b9516b62e445c7944b0b350576099837b06de05dc0ae921f047e48dc00780110026162c2c6858f05ce058423d83b188964b0a0b0c775001205843828adb1bc6332c8d58d7722122bd20b0c77500122a54662841108d24b0a0aece8b01f6236457b813306f60dbc0b681770012200c0ae847b14aa076c5ad415d90061dd43828b5b03b633945548dd4826705b40bb835d057a03640ae921f047e508400780130b1616342c7813309d213bc20992e302c232d45bb41618eea45fa099c15d047e163490f8011284205b415e80d9042a03ec745800902c20ec4369822104fe22f40ce838d0f1204ca1d8c15d047e16340b682bd01b208540b08cb506fa163ca1080fb1d1605dc1ae83b11a8e1cf420b95db263e42dc6768d628e7b576c98f871b0e8e42c21d8c2b327865514b578e8082c30df40ae921f002650840b682bd01b203ec745817706ba00243ba87cd07620584154895b15d245fa1d8c0090eea1f341be816d01b203ec0bb835d042a0ab41a589c322fd05863ba93c3199a45fa0aec16d057a03640bb800902ba05841b984ef1dda1c74745835d145e1cf48c1416182ba0af414d863b02da036410a80fb1d1605dc1be81610d921dac3b4894d0ec20aa404f822112b61a1c27886cb0842163402580d7076209fa4a6c2ad14d91d8610a93c302463a7c6e9416182ba05b415e80d9042a03ec745817706ba05848c18221813e0e1c5308e8082c30df407d82bd06ba05846a381db1006358a0b0c29b0c7600243b082b31d6e4f0c65a8793199a23bc210804b1c96153a0aec16d057a036410a80fb0012058438e86c906fa0574369822127ce22f20aec1610e3a0df415e829b0c7605b406c821501f605dc4a6847b0842012c0ae82531cde4b0a0aec29b0c760acc06b879902b925360b0871d06fa1b2415e829b0c7605b406c8af702ee0d74004804b0e82351c129931f129a200c3828d631cce312c8ad47419d6e122a0b0c16d057a036474581610e820aa404f8e19145d1d060b084ef06e61c8c38884e902da0af406c821515ee03ec745817706ba012c3a082ad145e270c39e897f03b62c546b147419d720a6c31d80d9042a0acc06b8025129a28343ec89f312fe2f320b0c16d057a036410a80fb02ee0d741be81612306088604f8741199a14420b0c17700120d7457b816d057a03641be80fb02c2105c1108d472307076c723422185664f0c0128ccd12fe08820b0c37d057a0d7427881611a8e076c7208d631bc62c520b0c16105663334012917f92fe13ea62ad68d25850fb66198c53184e31541f68c568dd71bac26f517da7ce1e3c4618e49258545ee234871aa2f31a346774fb382463eca8bac9f32b2544e618091b296ef002415e922f11dd25e618c8b7712f144ce543877b004623ec513512b86de24d43c49284a23f0c3ca035115aa8e2cc2587c38714651e3e3c7942a941b283458743ad875a2bf41d78c42a2034b7403b43ad875a0ee459850f99d5a00c4a874cc9a47a3c7a587cb0f1991437e38290df12ea305c80450df982e2a1a7d9cfb329f6272a85cd3a513a242de3a3871aa16300243068705160d2dde041841b136d190e5bb8ae517aa2f4c3218b62a1470fbc7f68f3e86170fbc3bd830b147d42866f490b11ccd2b365668d169aff141421c4c31ad4a1fdc2a943a398620e8c57d4c2f84a6035a17fc2ff176d08866178d7f132e088275ccd4505663adca9f471b8e363ae284ec9751451426e917848a9f772a1c7c4900b09723f223ebc5b90fad332e665845d1f76402c48f8fc8999744bc804908923e245840198ccaa0074dec70a4c1b982e402422c9002982f117422d91ea981f46c4844831323e12c1e9a788b5160d1b1e7f2845d236108868648f5704424412033c25b00ce1b1a606c70522b507ce0f981f118192bd67ae8c15193a2bd2606c12305e1119e60a8c171836303c2338c0c8e830f544d381230e813fb61688083083a26da751c8f3039a07cc0c68e8106d60baa6c0c5b10b5a16ac87a4a0f941e222252ac21500120dbc15a83e714a9339687591ed062246aa3a0c09f1d451446a1b92d104fe1d04288466598062f0c6008d810bde199252acce50e7a29527f3d2cd16e5398e9bd8e629f3f0a547cf4c2f985e2d6a382cb710e0a2d8a4abd34700ed190e3218956985f2d8456d8c2f16d93396090812319c9115e8ce91b108ae3f920aec3d502b929660c7920714b238da725c5191fce396a5dbcb8326062e3a1d0c3a107762eda679cfed15b533b65238e4b08012d5e6768400965b2cb46798b568aeb1eac2ba507b87360ed45db4faf9f5e0a2414a898922253ebe4c48faf05163f2a4fdc76f20f6)) (q (ReplayFast.packedGroup 6 0x8a4745821501d205841f58775057a5a142a788a312424e945fa82532b0505860b080310105009610a80090d2658341f586b50f321e4c01289351d3e38e418cc55b1c8d066e5b28b6d15b62dbc3208d4f0f6a500422e89bc82c3214418c808305a219644db89f90df218cc4b240359d1603ec0998a1b00120d940b0860d006a18242748d45066e590c15e866911da066c484922f0723143c2264337801218342748d451d1603ec50d82150236059c0339585057a19a447687390e76067c494909a85b7311457f839d186905861b28e8b01f604cc50d8183025a019c0b088eb066e012412086dd0b160b6c503964307222b848fd42db89e21abc16d4337866e13a46a283f10b410cde00480e909e2132c62a817921bd0b6e00484f1248e096c15a82db0e0a115c23342db998a56cc5f7416186ca3a2c07d81331436019c10a890902c2012412086dd2c1a0fac3ba83c7057a5a149d3899c82c308a40b087bb140e145a0b0c5c509e2255c92381610cfa0cdc4e393d71519058611492a52d1a485c2f38d89056a189c2d382db05c205824abc0090fc6255c3ff88af150e5a144adc705182d255e4ad8e2512ae119a4add26304b20ad44bc88211add255e7f68f2886cb00241b2860d12123adc4a1d64305792426004848a86cb019c39e83651d1603ec0998a1b0012122c4758eb71286089c02482412c1a163448484f101c626c496149438c8622bc5b98b6d15b62dbc5ac82050c5e30ea2d0cb6317b22f4c5728d670f560efc2d04457ab06115c854918d0eae3642484d49711791cf69bb961109e10d9603395e106c9145e4aa85c50eda5a14313894286cb04cc34992632c1a019c00482bd0d6a3adc3c98dff141618348518f4682673a2c03382152bea060497f815102ae04cc23d84ef0a2e5a6c55f8597056a4b8c1b2855712fe22fa1b2c2150b2e1cf497f95f506c9145e10a818102ae57d428b86930aae242415a89e7126524262ab89e7117f155c6e58a848d27002471289c70d69145e10a818102ae4bfcafa8e8b01f622fc2ab8909056a24cc4bf8a4d0fb2163c3498517047e10cc4df89b89267155c961843317b62f9c5bc8ae7135e2fb2484c55b150922fe07d850d299e0aca286d5e105790f262868c52826704cc033821526ce06040a995f500120f2476288bf2b2222f245fc067066204ca1e4c21526ce06040a892ff2bea281c45f969b0b2e0f2419648bf801208549b38955117b590c35a450d990633a468a89231a3104ce033821526ce03ec00496430302055c0a9815125fe57d415e8eb9117a282c1ca8a0d05c60bd4099880317de48dc662850c917b1e4c5038ec50d690d8e24983631f624c1425e828d223110f62c5843c8f0b143c71b476185a2020c49989b68e7b085499195f525fe0cb40a892d505d50e163d08c6507090d8e3c287611a0a1cf41b18ccf26d64dfc66e473d99ae3f54ad78f7e86cb1dd496a851b0a9e42e427e836513a242021b2cbef0e8e1cf41b248a3ad0a153c0b08501275d1e86631937f188d117e22f8b448ec302cc59a937f169919f670e92468ccb0854090892101425af232cc2d1010626dc7f68d81220219f2233cd830901117e9bf8b3088af115c8b88fcf08be119a22bd11718564dfc22b8c4e88cf3cf48b7841f2add115e9948afa82f30b4404189b71fda283ca5b4161a74a1c6c75d8303191905762ab94368267283460f8f5d2606304a06cc6c914721b2c3b4858b0cb228c2033ce8b00ce03ec46c80d909f6596a06cc0670aee15ec07d847f1d160854004813306ea0dbc15a8fb309da13940bb84eb01b245f436440d981b2200c0ed846682673a2c033817709d61394276800918fe03ec2bd8577057a3ae414d88d906ba04cc176815d064a200c899870523f6310c57e8dbf04061e820aec2bd1d7200243ba815d062e05843828c171f7505866628179213905763ba82ed057a3ae414d816123f504ce23f8133118610e4b2d41338aee28348fd40d9a43e08fc008858d1145019e10a8e8b00ce0dac1ba80fb02da0af406c815d0e8213ec1548e8d053618ec57b837902ee0d743328761064a115c7868e8b02663d1a22bc4210096035c7014133801204cc4fa95bf0ed61da49bd95b903c638545e386d11be104ce004813308ad1d860748761117a105c2a785010ad256844ab9028917b1d840048f470a9e591c280871b16522c142b4937b1bdd1d8628d8d928e83027c0918387147519960b6806706ea0af406c815d258613ee968819d16150576033837506ba3c340338665062e0c940ae816d06ea0af406c817709f6105c23d8d7f2bb6153c98f85010e82263439e8289052a22fa3a0c40116ae291c7d08fae89f7019c3328317064a057428d816d06ea0af406c8af706d605dc1ae8d9309f615446a4850116421cf67d88689898e46a227dc009138e4c7c35a87e3198a55e48ba415d82da019c1ba82bd01b22bdc1b5837902ee0d743328325062e1dd40ae877500121a2420b84fb1642354c4ff44fb8eea28a427d8c6b0a622d4a344c77500121d043f18cc502f245d2332c06706ea0d742cdc8031e1905868998dbe82bb242427d4133a0061992033ce8b02da0854099836f056a05740b0942100ce166c40140679d1604cc1f3800902c205741bd86c90ed22cac10a82b506de019ca10801502ee0d7407d8b5b11b2) (q (ReplayFast.packedGroup 6 0x85400480e9084205b446c8193252625243ec804d01ae1b4c156825703a232bc28d88032afe55c406281790c4e1aec2d340d98a0e012c07d802509ce11ec2428215001214341b78977056a0f9c51981d1102e064c06c81db08c9143607d8025042a0af41be829b02aa269c31d818f031a009c2108c2e8a0f0094273847b082e068410a80fb0a0e0dd41b78977056a5084a0f8a3303a2205c6bf819319da100438d8a471f5e3042283c0fb004a11ec2428417034203a4283832503a2205c6bf82ed0802291c2868007098e41ca283c35d2842236494985068a1b10045238da5005a01c43f48713098e0012283ce47099f100438d8313148d037614d863b0ba203744b044bf86a637d49d3449d96a20aca22fc86108250e6658b9115075e0e6222bc605282d0c3618684be8887552458f43eb88d60e46050839111710f1e391871108ea28bc050878487634b0c283854e871b398c70a436593022b921b1c0090c1a45ec8ba43378ad2332a0bcc85102f2405a18cc5ef0e010096084802484172d845b38b6d16d22d7c5b5820b101d0bfea258eb318410096083802485331d0c41d829883d7376436a859d1345046e08d88b883371dac3b488b882f3299cad0411b871a042a06ac22900d2009a033cb11182a326465193331941009600480d508560094276860c804b0354215802501f60024033811b0e1a1c7cb2181499d160af43048a1b0552027c4e081e282370024306406781aa10ac012822b01f6019c10a80092bea060497f81eb26ce055c79387190e1a1c7c08d848b009624f405196432b9e11d208dd591246e27f419640d5804a035423f92312cb5035674580250456019c10a800901aa13a4277811b2c860af4369814905524a6c2e187152842532c35081810d0e1afc00886230b4e09fc2e887452d265af20a4c02501aa046c2748e8b01f6019c50381491cc2583450d8a0b0b1a163c04f84fb04fe2be4b5e414981aa019c503964309de13a4505855723f636fc5068149065a51742588c9d12fe2c0208dc0d51d16009407d811b02f2286c04f824f1c321a820bcce8b01aa13a407d82150236164c012822b00ce4bfc025893d014605e208dc0d51d16009407d8067042a0024503811b143613ecb2186d32c221d041958a0b23f2283458182fe823703540339643140e0cc44ed8a0b141a2c0c5db40d59d16009407d8067042a035408d929b066d046e06a8e8b004a03ec033800902360a940cd81671436027c68980d7084213c4071848a83b31c14ac19181231a12ecab8419b804a046c15482b501aa3a2c0338215001257d40c092ff26ce05440ab847b2462066c3e688bf0aae26620cdc7750a9e1ce428c946d0962163c196823e82370354745802501f6019c10a82bd283e341c712819b0092046a0cdc21503024d9c196815708f612c4499855712fd03567458025045603ec03382150012076418c82b5054a0d8c09681671436060c04f80d508f610840cd80d717ea088403783530ab5035604f822b0012122c278873d01aa038c5fa855b00dd0d8e10a833783024bfc9b3815708f6164c918817886330764745802501f6019c10a82bd0632286c04f83eb049a09f218cc02507be076474580fb00ce08540c092ff02ae164c0bc41d99d16009411580fb00ce085418c82b5054a0cdc0b38a1b013e0d8c21080d717ea08841a981d886c7085439e874103b10cde15a822b042a57d4025893d04e60cc451981d8863300941ef80670a1a251a0ecc32b23f20c6208dc1670456046c50d89bb1139020e27484ef12aa2b3a01ac2951e250096004802509d613b4306802509d615dc276847f09ca002401a808316c62f345728bd50a7e02cc3199004814b02842254083950e33144ad4035859a4b0a012c009004a00d421580778e32183201ac0250d323a2c07d8067042a00d420b847b084213bc273859300ee4a6cafa808325364bfca10831f071e532c00882ed014905e628996b4814b4bfc10a95f500120294af090f6814b2fbc5cb8363074e14ba03bce8b004a03ec01a84e709de108423d841700ce002403b812d1436060c401819a80ef1a6410a80e92bea06040a68077010700245b68adb066e2dc45b482050cfe5614ac14077a3ea56ac04182d1136e05e43b080771442015436b87e50c6643e43e884050c82198c47b88b3099e12f424e8f8b1d5e40ea01ac025014a00d2099cc6503b1029694d80a501ab2d8c05ac3f316cd029600488af1e8e0ad43214035804a1a647458067042a002407495f503024bfc9b38365006a089ca1094cb0b860c7cb2186b90d7e00a41c782bd124a0a6c3508729014a1bb45208a27150e008c4f980891c3e069c05a8834814b331459089e90926117c06a86311a3d00d6004802500ce0854afa818126ce03ec74583650de6055c8fa95ab00961d8400a893d014a242423584430d4204cc35f873b07d600d21b2c1570fc6381c23788bc82672dcc5b38b6d15b62da42718b6a806b57d472188d0804b3a2c07d80670266059c50d803508f610ac21084ef004a23ac1b280490482163433283b086cb3a2c07d8133143600d4033816708f610ac21084ef004a00240748161066f2dcc5b28b6d15b62dbc32082050bf500960128183025a085419b804904821b74b0683eb0eea0f1cb42854f14e64e944ac95bb0a5e560c3d29514866f) (ReplayFast.packedGroup 6 0x3fa47df8ef120163f347f7838110ca1012349cfcb13063e2a33ec3d1042221520e9c1e30d42508c0e946658922158c2254663a02a54f482e46599a4e1252321cba90c4f4dec5d8461f897a2992304c25305d5181e492861e8c0b08343ec45fb8f12227a2d0c025092915be3b587690d7e1ab4303454b8ed61da43438ec688ff014c1e543ed97762afa16ec42d0e1d046e2a5811b0ee908e62b7881282370b7408d823907da065c15e43ed88fe120c00482dd0a9625ac0e8423985ba152c0e8847f08fa0b742a5857d001210d427294f11c42072c08d85fb0f7e52e473d859b2552204c2b7830f1822578c15e411b88fe1934241800908fa0f5c2fd801505ba15f43df854b0342168421a860505da1b0c10981d125f207343b993e70366031439589d703e2046c0148047056619bcb1182552b56137c2cd8813255215bc11c8825100e346c00283ed0a4a315a11ac5b70469181623f86050b4236f432682dd0afa1efc2a58213039a4f9c0d9811b0b36204c954856f061e2d6a302c2dd0a96074221ac0150026006c12584348bf71efc2a593e288ff0b742a5847f03a1145e21e85c313c911fe2a5957d0a2e0b7410987bf036615f40e681f108ea4f9c08d847708fe139475c447f8a2e11fc16045a18a961dd228bc4eb0a2d166e729961e8b27114c822456fa5521ddc141829108a244a228bc517091d14664ca82c08a2f0b742a5810703a1144e06c812085bb0b742be854b0a2611fc9498107039d144e16e857d0f7e152ca96878f0ee64f9c0af8737240e073a221ce4108850b762a5878f004a059c16e965a8a1b1c7470941cba52a10e40e54507804a0b0224ec1f10322127227dc5430a7231ba0b1c1630f350d161a289a281db163c2c580ec89c3009467843379d020ba400f8336891745dc24544d78cb6133e01282c6896f12dc3da8d96896f30043d78c0288cf248c6594465807a34a2220c85b1c750c7618e8de6882b2a2c0578b5a8823484c077440b8bb6108cb40434783c60d1c49843cb805e540a1d3c22b11ba0e8e13f827d0ebe23ca1c6c57722ee23ba1c2c66f0bf10d8e1808e9486a70a9413d941e810b004c00d8084866f0164073425b8696096a16dc7e30ffe142426f41b1840202b40d84285977e2e62127c991140108564cb8fb48417114c7a741eb9eb2107c8d941d99f0227847ca41799466268c0c8873f03d60e520b0c41109c210520a4cd8d189d03ee16d80fb164a0e6c59940fb874e0ecc66d40f98aee25fa071cb0d0e8e0e8c64640db982a317c61392531865036626b8a4c81af536462840d588ba3d5a05ccedf08ba3ce205bc44101e9020ea6789fa80ff15dc65b407b8e320352012ce8b004a085406c80b900f60514041407b80fe009406c80b70172005403d893c80ff01fc06b800918fd036608480fb001201fc06b860d2c86009439284e909da1c3438f833b1436063c0c982bd02923ae407140d7885601fa06ac721282d01fe084807e810704f406c407f820e035c01280f9028604f406d80fb010605140bb8167143601fc479818f0326374c06a949f06a64a6c0b084e909da5994105880316a2093c6fd4161804a1b244b88009087a156c6e78dc104ae461425b918081c738dc84d40db8106009407c813d0286051406b8215001205dc0b3807f253603ec50d88f3031e064c00a8bdd01b600540c986c912e20af436988b12146156c07184e508ce39144da8c4b0509038e0c984f10af62964b2d40db8e2a1c2471b92c280ff01fc668408381f2059c0bb8025028a035c10a800901d20cdc04184e909ca122c06d8d8b11e6063c0c980150ade102c07195630ffe481c58585950b3a1dd4b06825b25ee2c6c2908161056a0762041c02501ae03e40b3833701f6286c0418a2b2585020e01280f9028608540a280fb002a059c50d80d7066e05dc5ee808309da11fc958929302f1020e01280d701f2059c19b82150286051407d801517ba583450d81930fb223cc0bb800901d213c404186f3140e599427d86592c12308c1c243378012357c6684083810613c2107cca70c5e329207cc0f901ae0094004833b03a2205cb2182bd0322064c0c787230e220dcc2768caf11de38dcae7899d145e1cdc5a840f981ae009410a80f925fe4d9c2bb820e81f3009407c837501ae00240e888ef0aee13c41ae8215066e0c942cd804b04f6038c4a543378012035c1ae80f906ea00940e8857704ae146c0f48817042a4d444cd8337062e53443a08569100655c219bc02501f20dd415e81d10aee32bc3a480d7001223bc1ae825709e2146c0f4881713360bb40d0821506c60cdc13d84fb01c62ddc4a584d3005215a49a7957121e60a542008a471bf23ff219bc99d10aa0cda12bc38d105503e606b802503a215dc2788215001223bc65780f906de0ad41f38b0901c6252c1e58025102e063c00480d703a21dbc2818b07099e390207cc02503a215dc06b800909e2205c0c8835d06fa03e412b8b068797508402542578e0a0e345e840f9832606349038a2b0b3a355a06bc4ef01ad03664ae80f881af009410a80d7028a095c4ae80d884af11ec06b80fb004a08540b3812119a24a4c9614179857a22c42ad83ca81af035c012821512be060207cc07f1309036607c898481af05dc08380d906ea121401284e70a0e0af414d863b05da012c07d847b06ba)))) (q (q (ReplayFast.packedGroup 6 0x206208bc3dd06a63a2c1928323084a1d5c2d9831705da49d404b858d0b1e09fc1bf96470b923bd42e781170c06184c3bf8f008c0759d44254117884a568478186b3022e32fc48145c9945a0a9c07f8ec30322278a1eec323133a029c19284250b660c5c176835d24ee49d44cc858b0b1a180c111828b0c2a37246e290411b8e19ec4d88efd08b241944db891510f221f440c85cf0b9a409482f924900c21f8c502836911e2172433d85b30d6652843a8874b0dea235c405886b036e0f7457149b7884a12ec83194e508a641824d8cdc712c9180e191899d1b72180c77b896582d24932301c325064610944ce92750b1649dc4cc85b30c06116414d90370c66041c20f8db910524084924806112c9180e191899d24ee266420f8325084a0c5c818867b044a16cc30185cf135e03a4160865b2cb218b4a1649af8062107c31989de933b3ec414582951ef5180e1919021057a0da43014999a0ce0a2c81c49979e123ce44c48f7493170a4480d434986922afa4c2c0470185260629c8ada806b3b6c01a8f1e92f30274294844a92cb281406048ff84be01960838064908b043c33d8da88257114c09544038626043c33d8844825704ac45a8ff4825711648ea88ff20ea00ec2bb808d0342467409590dd05223964187881d104a1f44403962d000a04c48ee83f3097a001c08691cf2d561a2ca78938f09fe319c26584e72376100c231838c8257009400a804714ba449c0958e7b23b904ae8ce81a111fe41d401d85b51d62131c189875712d2247c6fc8417229a473c1c6812b0d2e14a43cc49618cd6125247fc1c7008a3ac43bb4799838a036450246958f321a523cece8b13091e5e74587208c0f08ac30344e189de13821ebc5af2a9d093e3ce824e8717085c895416f8f2e0e2a08ece8b02dd0186030811c83e707940f942c3802a091c16187bd1af50f561eb88fe86b70f541ad495f8452331a284c50915d11a563ce8ac087171a541c5472d87521cb24aec025151109f604d827c92b700541068fbc92af2d6c5b48b710dae2dc45b68d4116cd255653c8adb015a2a220d4cff103523f5c0d3905686e30dc415e494783a239a23dcc7b90f621ecc67c47b99a421ee467d4909a93a197a092d4e509fa1674b4484b3020a0492212d08d084a117422984591f1a41e484395331e1623bc8378909211610ac490c0251ae92426846877f203e41ac148954091df108445cc46907191dfe023810713a911fe2748d44884b22e47c68425203e4234004804711dd1096846877f207a16d42128f0b0cb60a1c43b845d103e19bc7c687d32116553c484847e8eff42342128f0b0cb619bc8458921203e11fca71906f0efe1caa490c4251e1619bc845841f211a16d432d8353205e20a414d845d145a3e32484d06f12424a92212c425121241ba49ec03f2c0d10962128009121241bc45c8f8d126700fcaf449099212407c01e842f211616c4004865b0832553c47388271cae10b45488919015e3e32491c099002a00fc70088dd14092486004865b12ce030448c8f0b054a40f4117906b05062484845872b20de1f8c9508b5b03b60d0c4ed4921853618ec57b88b11d892466216896a921310b4484842f2116010c8468109058e49f4af4906f1c4a10644ba49098086423400488ef88ba114c7c689d520f110be217866f09c2517a45fc107085a58aa45ec04724b122e622e908c88ff40bc45c85b1083e11fa45cd08d0eff0a448354079a4d21dfc9d7807880cb091c1618c2d00c2019450248afa11e02b41ce8aa091471a2c06c489f9d161c840a2823c81b7036c62e486585de0c1c2054861a7ce55f40fd475b804a0b1228cc75513ee475c3c585188eab44d4163472f8eb645cc8b6875522e1062639782cf0311216e012848e90a331e45a881c88f4b31043d28c9f18420e6c64b47a58e92308c1d483b5191d0f4e0c883d30e1e00fc9a846e1854e0af2246c7a51709037e276802509de005406f813d03220f4c50d81430a52123206fc4ed09de06441e9848b01be151c46c40df87a6064427784ed09161b844ee80df249a205a370c4ef09da009424a804f25d6054c27684ef0916009424a864b041a57d412f87c30dc2280ca19483b9b760b1a168c2d1083226da407c5b90d650d162d183448fd31fa414982911f4d1fa6882828f1f590d361148123069a273401347e584be165c75547cda0f63b023d2c3f317111056004841484b71e443c4843704b51e563b282c08f1f1afc3dd8db08f0b001c48c4273803e004413989948eef00940b981671fa51d86263898a8e8f0c2409a46ed834e2b6a36ac60d2636013a205d1650816041c37646b98cde1384306440b8daa1d840078011002600fc0228f3b08161ddc8a8440b8d7242d401e91650b6e1d1c412887f08160fe422c90471b32457a205c41f0836458c20591488eef114c8b24761a2ca275422991508e8f1ae485a887722861ae485a829122c91d0e02e85ec8e4305cc390473f88425a32395c5b11c7e10743ca43cb80aa0f2a390c02522151ae635c823d0da91c0602192448d734594376810701821ae40a2832c8d731b5435c823c8ddb11747e646b98d721b567e6845d22c91b4e27e8b0a884f17042ed8427190d1ae608392750b52162c93b916302fe3cec20f837506d60b1c15e865b053620a487f896704bd1ad605089dc8d5f) (ReplayFast.packedGroup 6 0x185416a83251eb2002c05c84591ea616e418b845d08a63b8c7a780470132108c7a8952b1eb2131c33d8d65044a06840e281bf0226230440088a7103252bc2e384cb07fe2b2c7a6442382fe101420184591ea6359409244058806002c05c817f064a10142298f6308ba1dfc778440585da16cc3ab803b098e2112201c0b902fe002c1928f751eae100c7958423130623043ac88011eda210c453836306fe045c6d28b0b0da613cc8ac8f6688070c940bf8f750016131c05c867b1eae0bb41c0803306c63bbc4248843008e201c48188c1101e06841df840326da3d8216ac0b902fe002c192841705aa3dd47ab84511e560e041b18405109111460bf82d51eae105c0058317064a0c8c4cb84238342069c2548eee85ab0c940bf82d51eb202e420b84b900150b5620b80b900160bb416a867b0eae03ae01d84c701d50b5616a800b017205fc1928451008e108c0d081ab1ede114c7b1809909fa112423d80bc8953011c74344238b6a105c08782ed14ca130c7b78d7d08a604947b142d582fe0c5c19283230b22568421182d508a3117477842d582fe0c9400580b9062e0bb422882d51e5a0f742298f6285ab043c16a8849100e0a2c30a951f026d114605c817f064a0dfc1c081171e59108e191832502fe56843ab85b3064a05fc18b8591082e002c17686b31216101643f8760878317042ed84230c1502e657b8317064a05fc00582ed08a202e48b08f39081616b4263891510f2229c440880910fa23c420291570fa2107c016857707824c2c08692e30ce603ac3a48fb90aad10160168111095248fc92b959a81730c5c19284bb08a205fc00582ed01723cdc0168025080a11747e444059cbe102c3ab85b3008e04ac04c80bd034204946fc915481730c5c19284bb08a205fc00582ed080a02e408380470076357420587570b66114c7988099017a06840928df91e6513060d0808c880b1144012857709760c5c192840b0016131c01682ed083e16cc1fc887b0fa61d5c301858510f21f44ae186f70cea19dc228851b0bea196c32e84950922108423184051ca2393446b88c70ada2f9a25dc451062e0c94205817f00160d748a0913f1e5e107c25d8577098200942c085cf0b9a43f489b87e308420da4ac945818d36131c20f802d228216cc1fc887918d2443c52e86270e35130617684c7083e00b42d983f910fa23c435885850c5e34b225dc00b02fe0c5c797802d064a102c8a085b3227e0bb42638603083e0fe4339867910f244ec3e88bcd084244dca5b84cb25c604349854451862e11448a084592279114618b8325081611443ac875722b9114618b800b064a102c19184bb22ba06ac22d84510d261dfc8a744bb88b211747e384530efe452a1e2c655003e58d21e1c4c712d10f0626584d3296e451a14ec84306c50456263811484d30dfc08b41d58c6a12e20d6c81b0b0105a610881c8827306342859673240d00ce0d38033021e19ec1c08cc3027104562dc810f0cf60a72089cf5913123cba075c7d703a9030e2d681688057284c07b8e228017002c02382410b160c8c0618ddf004a27540158a5d03ee49241ba87548057388c2cd400b81860c8c7c58317004a002c3138a4880170c8c0bf8af70186295c784832521120c5c17684250056377c00581d508b612ec52490850aee41fc27e854f2d12083442a400b884a16b481d808920d20a2482583811bc2377443c888110f620bc421800b0fda1f4c13496a10b06186430b829b000e044c08a81ad058a196c2f88ead0dee1bd407541ada0d2412c81d8381084a21e44218e7120fe0a2441792b320ee220443383d907820f0c0d081ad0e92533484241698eb213043014117946a49d2061c45d06460c5c0618f7d0b260c9421281690eae045c176862d1ef6185448f8381001611644c6885f1f0e0f142bb84fd1cd918b618b85930c4f2c2cb2392d08b27030c1918a46818718b43bf8047064a0c8c21281690eae045c18b835d0b26189c04b92750186163463c945316e5189e3ab82ed08a640d430a8381123e12ec838857716aa002c42f86270785002e41788430cf6002a316c77f0646394a0b4c32302d2184e22985c98efe41821eec6251c1231e20b4c32302b711747c041178646045c0ad8af720cd056e1918117064a10941ee815b02fe3bf20adc353204a16cc4d780e914ba02bc7c0411787ba0d4c7458295064a0c8c21285b3062e045c33d815a822f0f741a98e8b064a0c8c21282950b660c5c08b815b9efa408c516927724ea0a6c824858d18f2172477c841f0c6620a208bc3dd06a60c9419184250eae0a542d9831705da045c22c8169083e18cc301815b1ef220a414d83df148d056e1a98e8b044e28b40239275012e0a6c153858d0b1e20a463c902b2c8e40a49c584ad0f32056c07b92348c071acc9a5891482d30c94191842505da11641ee83530eae16cc18b816924ee49d481690830b1a163c63c837f2c8e180c2ea906d0c261acc48188431ce2114c83e94e520e9184eb1785688c0731e41bf84250b6618b42b494e50c06184c83a416986460a5457b8f88822f0a541ee8323022e05a471392771db105a674583231e0e3e240b492750b9237b208bc3dd06a63a2c1928323084a1d5c14a82ed022e3b647bc8d4b0b9e16342c7894126923a2c13f862d131a4e2c4f1462d844a16cc35989030c5a)) (q (ReplayFast.packedGroup 6 0xd5412a82bc86ab3a2c27486e5099e13bcb088d45067e4a8438c87c3002a526c360891b09da0d5430e806108ea122a1b1c1331b390cfe74586e506e6133c3e193391aa2526c00a8e0b028a1c9c49f87970ac61874570871a865f1b941b98025058e19bc6dd40d79a92230c7158adb0c52035a196c32508160c4c77c841f20910c9617c82fb08490c5e74588ec85df009473f42dd8d761b0c2d341039d16083408142d5843220b2166c46905990b4e745802502f60b7213ec20d129503b600580ed2431056e197800b0659041616985951d16056c77e827d00ba41a400a845908a6117483290611f0200fc04c8951250e23740828d0285a73a2c0ad8efd04fa01740129069002a0184229906108b211748328f81007e02644a88e01020a282213ec27d20d2114c22e831684fb3a2c812815b1dfa0094834901305aa09f482f80570baa0b4c833845d1f0200fc22c84530fe241948309033050e21dc9db881d0fa231a409284070936418a16ac2d505a6419a16ac41905a9056e83482ef02b50c8e018807485df0bbc809861320d10c5e2e48f8085df41a4177828720660b4c833841f0b6a114c319906113260f7c445902485df0b4c8338e3f2a220b5613e905e85a70094834845920ca0a762bb866f0856125213ed06908b2114c83288ef20c109a69c483d6844b3a2c4b241eb875a305464c83b31621069e0878cc0834b06940d390cb052646d20d3c28f052a43d20d2cfa3120e40320cdc1eb22620a2480641399d1609f209bc30305de0c1480741178a5a201208ac00b0479044e01284ef092903ae35386d91a21000e2bb842111de0e34237847102265a442788d4501d61c74270804f02ea017c4ee87011d6a000a089c57711de134c210838d08de13640758a1108e200942748495041a27b44d383d129e6044c027817719b2029c001832506f9044e01281751266205a075c19b11d5030e3b4876b086d02e626994f081530dc412c4087801648da019d27d00172bdc005813705da044c05c867b0152021c3ab82d5015204dc04387570066011c05c867b02fe002c19182ed098e03ac4c1891f034204ac25483dd0045021e0198047026e02e4005832521e6030c043811506c6212440388ab1181045601980b9026e19ec054811300160bb41bf8381022e44bc20f82d507562622061c1370016131c0548113005a02e4087822505da030c08a80530272210c169836306660e0413491250fc643ea09cc4c7005a520a08ac10f044a1f3c3ea88011206211c08a40c380aa106c6e84033817204dc054800b022605fc19282ed21e604e406181a7021e131c5328033144e107c45a94e7225d030e33d802d021e4024263841f018629941fc82d5034a21e43a9939d053904e605481370eae02e40bf800b06460bb418b81390eae19ec0758459130632741ff8a86862f02a409b8757017219ec089800b05da0b5620f80ea83ab134c1e24139834e260a09bc0a90016044c05c810f064a0bb409b81d502722bdc8f8900d034e43cc200841f14ca116c25e91ef23d213f42f9854e82732bdc09b832503aa0c8c0e8800b015240340d381130172043c18b82ed23e243cc20f8a65097a47a416a84010da604e48988a231d420e041448aa085ab04dc19281d5201a02bc192813702260754806832303a2146c2f980e900160bb48f8841f0152069c05c810f21e6299425e91e903d20d7420084fd18f619f42408479058d07561928137020e075426080470016044c05c810f05da02fc0498ed524ee49d48f890f30b1e107c53284bd098647a43cc91ee83ab041c1928137008e3b5405e80950126236209bc1d50efe0c5c0ea8627004a02a400580b9021e05fc19282ed03d62bdc87981370aee23bc22e8daf1f7e402c7f783810c2a17344258e750ce6400427e8d792cfa153c2a684d5003e06843a4866508c61aba0f5c28b052a3efa0eac025064a075409b8047017e030404a8a5283ab00940ea80471d1605b471141d5864a100209bc45908ba401a054c0a9064a05fc57b81eb236a16d474d800b0172043c19182ed08ba11642298fe9235e46840238099020e02f40d0812523522992054c13708ba04dc08980b902fe002c17680a913120b5431a40a9814e116c8d6867b021e08940d080a90e3607544778749232e106c07541d5a35a00b4a8588ef2d46154c8cb91a709e601544549158826f04dc05c800b02fe075409b81130172002c25c82d58836109c8cb4137867e0b540d080b90cf6002c089802d021e0c9419182ed026e1c941e0884305a60ccc016810f044a101420180090bf104de4008903026e13145a9807f0e4a19b42fc44058ab23f72201c047017a30b40438ec5090e1f3a19fc0b90016044c0bf833f08b212e420f8c8b07ff23bc095433f93e612e216ac2d50c2a0cfa1eec421020e026423480bd0916084c22443cd88d24a1a19fc5b3017219ec0058113044a0bb42638459118226244008807082e107c20d88191216171ca5086f3280646ac09588ef23290b5605c867b0016044c01682ed06ba131c4c4935708360f3422982d51c5e3a24a738e8285ab16cc33d802d044a131c4c188c113124d5c3a8874b10021c4c403841f0c56210c2c4890b06c61b6ca508dfd0e06174c488884d10b20cfa089c17f062e100c202811308ba3b8c1ee820a8227100c202817f1e4a) (q (ReplayFast.packedGroup 6 0x152a035c5bf0ecd007600e847d004a083427284eb0af6084c1e28577080a01ac276811b086a075c33986c901f20e7c233827928660b8c60c81cb245e0f240dc8d2f257a170451341cba4f616540e5427982d609e2233c155032e09e61d6924c83af075c00e41cba4f628dc0af401d804a083427284eb0af6084c1e2857700d613b408d848f0396119c00e82b70c9a09e41cf896b12ce11cc0b6837d11e6002c2c884bb02b61b1465492b70c5511ce027825f195203e46e58dc2873f01ac2bb81d084f3009400a846702aa0074275848f0c9a09e41598253020608344d3818f11e60adc2bb821300d6072c2bd84ed02360e7c0f192b70982596c02392a108f50e7e1a58cd5249a4b0a13cc46702aa23cc10689a7004a13ac247801d056e084c03584e50af60f14276811b16a2093407c8564803b01ac2bb801d03a105e65ef8c9b19260e7c659401d89d611cc0c7819103de119c2bb821300d608340e5802509ca15ec1e28405023615b49268279008e4bec15e81970eba19cc57b817901f208e400e447b8f4a204a239c467041a0094275848f09360ffc4d3847b009d119e2bb806b0b3d0f161e2858308e6123c3268646842701ac10941b98d922de41e481b91926119c65846478f3e4f7425745658aca2d9c5f683b5177915965ed8be515262ef419e8b66880b15dc035820d039a13ac2bd84e5023606440c9856500d60744162c02512cd01ae27584e5080a01ac0dd81bd059a4b0a035c405037606f49618167080a064c01284ed09ca05d40bb92b10af6050c00a894903e201ac2e49293116211f416244058aee083427284eb0cf2050c09e8cff0ebe009400a852902ee05d40b3848f0af6013c32384510a2a101233cc025002a04f40a18cff12f21d7c29484eb02ee05d40b3820d091e013c2288405880a4b0a33bcf6f21de55048e24675840e4e02339c7cb2bc519b60fe939e8cd30f649af83b3164d13ce0f1873909e5199622884928cc318c4714465d8fd23e3a32ad5b90df90e0e0c283828ca3566401795128c6b03fc48c462d8126025424d462b8de2078a1a4ce8b069100ae745802a824b3a2c09246299d163aaa30ece8b0fc9186674588a2869b3a2c1a646179d16248a309ce8b10c1181674587768c073a2c35a409b9d16026a28bce8b0a2d074e74581d28c033a2c302454b9d16152a1f6ce8b07d915be745856e866f3a2c19b43479d160d1a22fce8b08bd0d16745834485b73a2c16d41799d1605e21e3ce8b078d17ce7458f848be33a2c3a042219d16088206cce8b01b117a67458ed08bab3a2c4a645d39d1628ca2e4ce8b14b116ce74585e88b4f3a2c75445a39d163f4a2ccce8b0ee1164e7458cd08b233a2c68445099d1614222c4ce8b1a0516167458da28b073a2c7e1415f9d16057a28ace8b0a2909d674582748b033a2c502456d9d16275a15dce8b057515967458d1c8ac73a2c574455d9d163a022acce8b1c6d048e74581228aa73a2c71945239d162932289ce8b0c3913ce7458e4889a33a2c38b44c59d1638c2260ce8b1a7112ee7458b9e89733a2c565449b9d162772249ce8b14e1121e7458a2e88f73a2c55f445b9d1627b2228ce8b132111067458a0881ef3a2c07b44279d161a82211ce8b12611016745891c88073a2c48743ff9d1623621eece8b11390f5e745888e87a33a2c42a43c59d161f621e0ce8b0f450eb6745878c86ff3a2c34343719d161c3a0a5ce8b02950d8e745922886b73a2c2d143559d16159219fce8b0ac507f674581fc83f73a2c0fd432f9d16237a0face8b03e9078e74581e282433a2c09043279d16293a177cd8912bd0b86745851285bf3a2c3de87390d5908ae75e963e81df009406080ef0d92557c06f8c7881df025c01280c101de037c38a87090d820b7c08540ef812e03bc126827e81df009404b80bf007e259c11580c112560834afa8ca904be013ca198d751d16009411580970182259c495820d017e00fc4d492ff245213ac012824b29e2025c05f8081107e297406080a7041a06040a692ff1336009413d804f058e0b0425b821513ee594c14d87870652146c43182c9086648c42318461112a226c44b88991166213c3fe88cd11fa15b45f88c0316da2a5c6028c0117421b5c26880ef0cc248b41a0424597a62f645ea8bd7004a2a4410482450ae623345b188f912c634f43c08b8d156d09162998bcc824f5834005928480cf07dcaac4017802e0dcc37280671c6a1af499c868d002a13bcb0884e91a8a0d6c4a14017867e4ce4170868d0aba3a2c1709339002e0cfc6e98013048a049c00d801f1c16590c3d284e905920554b088373004a00542778d452cce557c13f806113ba040c24989f31c5a3e446198adb1886110462f42e1ac860cba033d64305dd005e00b964306e61b94012883b2c22590c3728025002a19a41aa4017a6720b8419f86cd0b160dc400b9643067e0554b089339004a0b1c9cb87c305561c1c0bd816e802f3a2c1b885bf0b8616342c5833f2c86037c50684ed2c224ce41b986e5004a005437982c70f8613bc383926b09d20e2400b8d4506c627cc058880300ce148c390832686e3590cb0882ad05790d562cc82c6867f590c74586e5293613b4b08933906e6009400a84cf0f8613bc19f83552c560c7c4cd92ff0e4e4d0c2748601127e49dc25885630c3a1944b5e4355ac22) (ReplayFast.packedGroup 6 0x17fc15c446582ea1192334c64d0c92192c6e695368c9f193432593dc8c8f1c64b1f42ff85fe3b3a31dc0250f29189691886250b11067e8d690c505263f8a03bc19f00ed18ae15288028c2f1c543b594d685e70414aad830905e6429a309c02525621d9424a460d987a182c73990f08c170a447cf4583820a262c84442df80be160a115c71929d608acb5582df0c19136e26d935e8c0f030c654460588b23d4a301c1551d4d05c605681708bfb009496745e5ab7215e459b4307860e0c1421241dd840e033c0ee93a0807b00f464845dba1ce11747cd44df8e3e1c3426f4231807208c403a4317862e182a094c129293116161718cad05cd10d6176843513b514f6b588c050a7a2f9a188c30f0622109226dc6691ad511fe1a789a285970bb416543f593ea3a421e5c7cd1d2e3b0214ec4e925c5041e82d84db1df632f40839059083e0f2c440882707ea404414e845d1efe0264229905287eb0fd472b429d88ba22f47bf410788fe11747bf81070539136e22e86351efd11fe82b845920b50f2e2da83cb07f111ce1089432879711cc1e543f58522413a1e5c42507ea1174229845907e63dfc8299057000610148288efb209e1dfc8088291079511ce34c9055148611742298f7f024a414a22fc5db2445104620885fb1c69104600a8daa881f03843ba43cd8ed21dac0f14377830a0994367436d8cba425c14a909085b72e0c6db8b8e81bb1e1c1c940a9940e1c1a041c411281101fe00e80c080b70024060801d09de037411e805b001201fc74287110e4a1c7406089670f8600542458961147a02fc02282db245e11d4054859f0b66020c2a642db8e221f0c2a9839108da0ffa02dc0090c6a259c0278ee10cde0b6c02d80dd2cce002431a804f12ce005c12f40dd8cde0024060801d09de002400a83791ae60b6c384807f01820ddc15e80dd04f61b0473d87c30496259c2458a3d245e050426f855904aa21b206ec0151ae6013c06e924c85b700244b387c308ce18d402741cb8916490c00e9448835b1d5c0d686388383094c1b641018f6619d207ec7b1121101fe210800900fe047407e81c1037605dc0278d452c46136c23940fd8f2e01fe004824b01fa1f0c2f284212b9a040416d845f079a1c740f1840f00fe0e340df81c508e2072c26d8120881f0f341bd85e5084257343e183cd0e3a0d74274840f0ac611f44bf8dc0879b1084080847f009d0b6e3e1845f0bfa31f4392858529624984027924705b503f6337842102021f0c2f2845f079a573400a8379009e053c39385e71d3a39ec00186c101fa042c40982391d811796004896682f325fc0bc88128bb319ac0f143cd8a260f3222fc7910dc6117a2ebceef1db60a44771458380b211d226fc1e3129e156205ec045017911be3978c2080cf137c238806686a3122c327854e833f385c218817f00121c642df817529d63af49218085045619242ec85db087a0b7c4e4817b0c8a5aac175940506520074021819f06e10b6604b944885a31af435b892514ed0a7e32b82c084fb0094545427798b62cea0c6c35f05a2208203ec4372511006e346801b0d8601f4174818d1c16092c40b407d83224fac00d86c30b1a08349a489a71c85006e07082d9053e07a45c588f301c21a3423787bd05b20d44365822d12361da40f18e13053e160c00d82eb154e25c40f4811b057a0acc13b827d004e013c03e873c84fb2e2caab80810e79006e009801b04f9160e1a785e504be006c1eb4351a7c6382c0e842d98b061a34116846f12361ef40708769038a384c36581e30bae0d4416c834f0b020eb40278059007e009a2ebc1c5037e1ef4332804f007e1fc4695459ba426582a2c1c0e10d1a1b2c346831b0b0511be0708e131d311036237840c86af00946eb41fb802a246a0b2c29b0c762492070c0df0f761adc35e86bf02ca25c40fd80e103a22e2c3b481e9002a00941068817067615740c7870903a60d5c303859184921d52070c1fb02ca005435b86bd0f761c24012814301c21da40f18925186d03861068971002a1eec3b9861312b6073c39b8b5101c20af20b1c163057907ee0b28971020e016c1634165836a083438580150d6e1af43dd859109c20af448d833f03c607ec3b481d128c203840b2459180b613822c1c145041a4f9c97c859f28664bec1d68629007e24bc02e835882cb05943cd4565a1da130c80e43a7841a026c1d3454ba552166c1878812895f5a241e844ad895e5294256435fa25a2d6c00b8b6106be2d7228cc45104bd11ee0aa810288e711c40904467940e13121d1c579143a0a8c67e8ab928861a3c46481df284d02466918ac7168a33e462c87ad096a077c048405b8e3a0e8c3b4873b0e6e002400a86bd018a1e443e186b71236042c233803f02ea18b4a24859f002e126c0c6851900b65242233c0150d7a0e8c06286b71236013c2f387691d7e046c2778009091628f4b1892fa816302c424043a38d7a005435b891b084d016e277803f0bda490c042805b01c20e8c6164435868a076a080c10112791016216821287931c641c243c58ce2078a1cfc01d24c50b8627686c882e302bc56d40bd817a05940b883ac84f301140e38604842704047008617003a11b424541d7821258aa0e5c57709e20ffc50341b98a020b8204ec09d0c0505be3c8816f06ad03e69cf8ebd002a58fc2df94170bae))))) (q (q (q (ReplayFast.packedGroup 6 0x102a0cfc2f9227105163e0927e82870094248413d827a050c0b38177028a23cc3af81a682df50ec49a414582ce083409e8143028a04843af8177034d05160bb8143041a00544a481ad0c764a143c4814504a624d20a2c16f028a06b4b2186c902ee475c0c981bb037a059cb06813d02860074a1c91f917261484135880300de067c0d283a70df2598c30591ea84d73cfc23741ad837a05bc0bb8145003a1e940cf835f026645b20cfc193037606f40b7817702ce0514b06813d0286007440183a70b3a557c1658521033d05be0bb8167028a583409e8143041a009400a8971057a0b1c3af879b0c9a0a3c3de81210f3a164c00c8d95119e4f9c0b786ad100623420d3c63b0579062e33b91ec821f00742d040fb8c9a265205bc00b05da02fc027827b04d606b42e194cb063e4a6c0078013016e043c14d8e25057902de35f80730df6002400a833904f64c7c3de82ed083e16bc0c58739118649fc46781e300fa124c28d86ef01ea02dc15b8d3f29e210ccb7f95b9034e233426d80fb0ff23074a3d828b1511062e2d7841f05da5aac0d3818b1f1656bc7ff418b8b5e107c145845308b2062a0d3cfc1020a4c140d3428b85da0a2c21895af1f6d062e0048a8916c62dac5af848303161ccc5b682092cd506b613587bd0016013c13d82ed0bd602fc32d8a170eea2f3c4ac83230e6a06b403986f90336107c5b1840108f25a1a0d6ceef1de23b7437c8615051606b476984c725ee3b62135c26b00161d92191c5eb13b201ca135c00b009e09ec17680bf057a0a6c19185c329960c7c94d8013021e09ac082841f0b5e56bc7f094d7071f1a2c14e426b87964bfc1c7410f9dde3b8c76e8edf1db218541458381021e1164229826b1dd63b9c419967f108e1a0c7744323817e002c15e804f0c9a09ec17685eb0cb611fc37c83231dde3b8c76e87570c2a0a2c0d68c731da6131c3e196250b323b62191c6f90bd6013c32d80730f86281c38384670fc62a1c2bf88e50fd60134191447f9de23fa40cd841f16c22dcc5b183cb076e100423c8df715b510ee14a86ec817f002402380bf01263afc4b387f1047a002c8eb9275057a1d542c588bf0452097a218cf8b05220a2c7bb8f7b1a96002c1a9804e8563170404386d4849f093c158440d8d2211fa1a4c1ef06910c1e18386628723144c1c84077886201da1fec5df081908862e0931083ef07c411041dd83e2077206cc1f701b10fae004864e862f10ac18b43e18b023a8a1e3c01513f50ed60d088ae8767089c28b437783e20f1a1a0c1930b910aeeb208cb885630ac415d433d8a260faa193c155097d0ad62d38326845308a445842a183ee1862110c1e50be107760f2822081b3079c06c414d8c52056a08bd4e11a8a013a059c4e5004a57c4a7884ab0a02148c00989a909d60dc2039c34100e6300c0ee80b300e6300c0a682a116fa0adc15a8a9b180e2dc40578c0b040225f41bb40b380e6300c0a682a116fa0ad415b8c0716e2046c5788beb016614fc31980c1022e1514802411780e6300c0a682a116fa0adc60382b51536046c5b8863315e22ff41bb8641019e045c3bc8972854301cc60182a1090a2a6a150c07318060a842418c06854303a4438414d829a0cf4150437788ee2f8219ec0731806046c578833d178e01cc601811b15e2080c1a0814d180e1edc1f0887306ee2a6c27c853f17d50dde039848518050d065eb83f317d50cf65e383b316e10a860398c03003a19ea0a6c073180605340eec01d15e105365b88bc717d614fc004814d18162a6c0398c0303ba11f45f041dd81560ecc0398c03067a07743988bfd08662ed42a28666829b002454d82071e2e21cc05583b30a864a02039cb7100e615ac0a68ad318162bc41508c0700122a6c151c68f2886077c30788c885430534605807315e219845b8414d96e201cc578867d029a301c0398af1004a2a6c1509374829b01cc5788b710a720a8c5e3814d06822ff40048a9b16e201cc578853905462f1c27c884110ba389415b8b7d019a0ddc5da97070fed0d060048a9b16e201cc578853905462f1c055818706823b5c0668686868301cc5788b710a720a861518bc7029b0ee47128b9280e7053460383fd00e62f1c5b8869b18160ed4350414d89ae01ce012807318162dc41508c070c6608444d28a9b2a5a0824057869317fa38a42b98d31268a1e0431f863d118e232446688bb11261fe4230865f083e4b2c2d780310876077c06588e1094a13da039cb710d5e0eec5c9837516e21abc1d48bb507762e4c0688ba5032214dc31b87ab05420844942878723fe515c164802504c6301c5b88a9b058202bc90a92c1268a5c2415388cb11921e0c090884f1072053414b8341083e01ca357c5370542301c5b8802526ca2a6a356c2a904fe1cdc0f146a1a60614cc5f5469b92e22f1c5b88025058e26ac1478bb48d2714c45f543fd86ba0a845e383fd17d50a860048a9b0412084415b8b7116fa02bc06693c50fe61fe441e88cd0aea302ca968bfd0a3e4d6c3be82a104c609949f58bb48d0f0adc5be467d8a6a2faa33dcc0b15e200946038bc71a9a2a6a33cc4551ec519861df82050a7618c433087812d6519cea1087748baf1f04b5294190edd0a4ea1094ce851f514c004801b011d00d62eb803505260a3c7ab430386120c0c08245ff972633ec1d78b468573) (ReplayFast.packedGroup 6 0x395401d88090262043407f80052d560a0409680b30aca11747648f9d0a160faa059c809007604c408680d901fe53c426a96ab025a13fc1e5817b02fe02cc012849512c20f1207fc0d91caa202400284bd0502209c07f90e31caa0d8207fc0ff00ee386c8f240ff9c0a0a4403b8e1b234903664048005098e0a04413812d01b203fc1288109202e381414891a88213131c1288407082a493c2638251050e2ab434b810905821404094900705b229aa160c25105a600fc1604415898e0944534969908a64382203caad098e0944702845d14d23e8c28083eb807e0b4a07fc809000a036401d84bd098e1fb407b8f2121d212c426990d723e6496a07bc8271449036601d88090262001c002828103461fb407f80d9097a131c7b4803b01ee01d42e0841b237e19bc22f40d981fe202400282810fda1a5c25880d909a60fac2639277080e04b47b791c512a6378a203c04700550fae26383eb200e5a6420043f3833644821f5c4c707e6115426391df2d3226ca07fc809000a131c140825107d603fc1f9c45d0583401cb4c8ff881ff03fc05f82c1058d0fae2638251097a0fac8e98ecb08ba29421f5c4c708a609421b0d0e708a6176c20290d886af3c6420f90e485c700ec03a8f1b1e3259fc66440f7897a131c01d812d08160b8c07b91e7187e3da207bc03b0d2e12c455680d90996134c51f80751ee63dbc7af85af2d3214042e684070fa223842fa86790cb63bc407b8d7485c700ec096841700ea0f2cad042818986001212bc5c3063e367a0e6cd17159a33ca07ec07b171210544c640eb81fa108a03dc4cf17d201ec577801d180207345fd851d004a2a64104964300e615c4465891304ae3024af08e2506ba0dbc5c880eb1745095e5f4807b15de007460081cd17f614740128a990412590c03985711192240425b87490d460854b0c41cd804a2a6403d8aef003a3004104820d027a2fa40c981cd181214cc3d581c9014e15d4464889316de1d8c670872d018e10cc5d9845b2c8907360c98549039901ee5f48025153208041f5807304ae2ecc03d8c010a6a15c4464880d05024ea41f98b9084af01ec1f5807317d20d5c5c886a7025e0b8c5f98025153208040d08c01096e14d42b8939104ae232c5e28361115a2e8c2649707092e12640ae8bfa86af0b8c5f98be903420d5c604807b1802138c5fd855709e90fce6048e2526622f121f5d64317d213b460083eb17890b8e2728025153208045f48c010a6a0b8c60483f3172213a403984b70ae21a9c9c888cb178a244c3e082172e0e4a145d1835d1e1d0fce1718c09180238945e28be907d74ccc5b742e39802009454c8b6f054714ec151407b97d20fcc2758bd480d716fc03d856f00d503f617183eb0ba5033606680fc8853188c525441996ba2d7c5b58b5b16ce29bc3f04327864e52421fac27f13290b0621680330086075c93e924500b200940ba817b09360b040ad92850f121e2c49a81f705650946216825121ea010c922805f2396016421791f103ae4434012817502f6109421882ed0852352c16090f30b1e0a6c20c95af07ea221a218c42d04a243d421791f102fe463c0ba84250086491402f91cb083246d41828b84885310b412890f5085e47c40128043248a017c8e580bf0832403454880af16c50946216825102ea05fc0bd8425231e2c7409a91e9086210bc8f88419239610a426985971aaa11c429144319bca10044d984fd095d094621685ed02ea0174886805f239605fc8c78b1d084a08bc5318d69026a20748f4921b04a20ccc19a840b066249a21fac4cb0a4647a2035c719195201aa1e5c4e7096103b600580ed001e161a183c54309f10bd618382f4874f08141d2811b0a360f2c5f3851f074e2f921e5c205074a046c28d85310a4a2fe41d3c19301a704f406943a5840a007429e439b8422064c09e81cc840b08146128ae70a862fb2102cd4f040a14fc5f38301840a14b429f88c317c908166a78aed15ce14944618aea81e3153c56d8b6d0a3603c45b093031b6e0e741fa835f16be383c3c7958281e32b6c5b68205004a2a242ab895516ce0c041cd80f103be03344de8b590f6a0adc5b7439b8ff2233461c832286730cfc39d86450c923492191d64300e50c060978e2516b50bee06682b716b102f601280bc85d700745e142cb8a8649441db940c855f3adc283428b884211c424742859952097a12bd46b262a15c20dec37506ba00747868375004a095c5478257027a08340de9351014e06441b5837906ea0d7400e807317861ec4a0480fd0106232c06388b312260d8c5cc8ecd083a0a1212bc13d041a06f4a19851b06d60de41ae801d004a36dc54b8073027a0834a19851b1b6e4d44053801d1742081c355886f1226213c3d983a50d32056c1648e0d03c219d20dec35d003a009412b81bd26f62a5a0dec257037a0dac1ba835d040e1aac435885910de244c9bd813d003a0a2c36c83a50d32190c1cd8be729923014157815b2a522fe2145d37b1741095e0de836b06f2002c1ba835d1732009454786d9082e04f400e820d17861ec4a3c8ab10412232c12b89130dfe1a645de927917920abc3de893b0976056c5e080210c52147405380c70ec509ae12582ea837b0de403941bb864a06b411e8fe8835b0c941808104834f1a34314419f833e109408282fb2091067e0cf913f0626)) (q (ReplayFast.packedGroup 6 0x554410835d0432007423e87c715ca02b40d882d5009e04fc3cb838d2cb648c4334851508720e5c0398bab074e34ea0d8c009152201b452d87f5101a02b41ae847d0396055430d808524861f1c00e8563071a05d4b2d923108920e5c1028ffb1f0e1d3425e8ce88307002455c801d166202b423e8cf50486502c3fa880d09ca1f1c10c815505aa04b409f879719ee013c1c6965b0a7e19a40d881830a29095e6a284130bc624d2128c13d2925090e1008207166108d69ca841f2a6908b691c801f0a1108ae2d8869c826f0bcc09b8107061e0be485242278d1204120facd85156d06960d283ee814b0cf405240d9852a03620f6ca0d03221e920ecc03107f106e60dc84b2839b17bc03941bb8b5648ac11a41b592ea17bc63841a5882e2a140d1c66f1241066e20e865082bb05742a84187838e0ca20acc20902af3124627414d8ed61b2209ccb290caa2ce2098d3e7067d04a61b4814c821b00544a281f4821314dc90a40ff8f5614dc2b040fd827a4baa07cc13d067502f609e80bc819b01ac15e40b981224b3c207409181c202443ba40b3948e100438d831305b50246106866f01c21eec3a7811b09160244059866b00b602e42f3837719b102e62ca85d108e206d409e88510ea902ce05981b5057902ce3dd811b016603843a7833f041a122c33580b9002e1ffc97885888173039432b849d24c20482059c0e10bf50246070841080ff01ac95840779b7e359c048956f074636dc598407183e24f32035c177000f001c038806b056e0dd41bd821702da01dca11813880ef487c10b80250ada200a003c071000e01dc00e8375056e0dbc1bd84e5120a508c34a944f0cd611f41808d8f207d01de15b837506de085c01282f11c8611f49ee400780e20dd41bd86c906f6001c278802500d6085c0ab817f0ada055c012837b06de0dd4003807100d6487c15b821706ba508c09c866b22f24c7c21e937116b61f2403b81e31b1e1da40e8841915b501de36884d9091202e2038c0b300fe085c1ba87c906de01ac90f837b00e22d6c0ed80eb26a22b6c1ae807700e63f9c5b640b382da01fc038837500d6487c1b7837b042e0d74059921f034a01dc0ac40b3842e00945c988030136175c4d6407f80d6085c012816d0ad901c6012801d018201c400e837500d6487c15b836f004a01fc401847d04c62a2c5ba8add0bc22e1a03fd21f042e007403f8077039901fe00e802514f20762038c01d06ea01ac90f82b70f920dbc10b835d15b62d6c0ed82c901d61fdc4ae8b5d05f62dac10081870abe13945b4406b82fe0adc1b78013000e1f241ba837b0cb601ac038823f0fde489ca0f858f05ce02cc03f80cd01d30fcc0cd8fe8819b004c11f858f244e1fbc06640d9a2260a247e540cd82b2256425980fc80ff08fc2c6941f244e1fbc158807f035a01cc35486a7289e2de45e68bad065a099488740b3802608fc2c782e716b601fc03986a716cd01fe2058325037611748da407182ee012c035c071008a139405f82b706de004c00387c906ea0dec1ae80252d0619ac4e5806b03b61d7403f87690006078c24486d1016502e662c8c531a823172059c07317a635045e6407f817e233c9f3873902be152a035c0a700d62e4a03bc7c903b65a940754071804a01fc003837b09e101ae5c78a8b019a2dd2003c02506ba0dec1ba848300d602fc06084e7056e0dbc4b387c9042e11e484c816d07fe09d400392930472255a035c17702fe120c20b82b706ea0dbc1bd865b06ba0094337806b047e487c3f782430b52163c009802909ce4b8c4ab807300e256842b48a7b205101c65bc8a9311b62f9a035c483056e1f241ba836f06f6085c1ae84e702da001c4018956800f0f740f68138800b001c4048005098e00ec0d18071081604c408684bd0502209c03b806b2d5602ccb3f85010172010c16940b9944a42ac22990b28167457422e84531f8e28948a5877f215d01ae8ab91551c3642b473d845d1f89001e4048005098e00ec0d18071081604c40868007097a0a043f680b300d63ccc61f91550e3210ac07c406b8fda209c01d880903460a0400284bd0262001c0868071098e102c059868b29e2036405c84d501d201ac323822b067e005415c40d98b865aac27f94f10d16185c26a81e3053a1a2c2e181fb044e194ca6b86cb11860422059c03b1e6a454c05c9145083601d2038c03b101204c40868007000a12f414088270fda04b406c80b300e203fc094868d0b860c7c1c786ca81ff03fc18f94208253289478d90e300ea02e46f940ff944a4b92038c0d90d1a08b401d88090262043403885c3063e095c365954324321da421382d1001e56a4b08407181b21a3401d88090262043403894f12d56135427f80ff025201ac32385bf058504a63f6882710120a0400284bd007604c4003810d01b202cc03880b901d104264e3849081ff1fb441388090502001425e803b0262001c08680d9016601c405c810901d328943bd82e280e302cc06c803b101204c40868007000a12f414088270fda215c3ef80ff05e204a451287e30d1a00ec78c90bb219e106c4a9807121ca03a403586470e324b6400d82b70a5d04a60848a2506ae0b8a07fc33301fe04245128f19212a1a04872410980d616fc286804e81ff0ccc1a18a251e3242ec03a8367082e107c37980f921c902ce4138a2501b2) (q (ReplayFast.packedGroup 6 0x1de02e8b31004a053c0368cf9157202b432f81df002e1ee44de9565025a01dc1b581ea80ef4bfc0128077036207aa0a7c02514b62ae2047c339073101760cc814f06ba00941b9836b00ba023c5408ac9155e080c1d784e515862b14353816e811f017423e814f06d60dcc0cc835d07b2081c0c784e5011e1ecc0bd85ff07ed063e103805d08fa053c1b5837303320d741ec82bf07b621cc3fd817b17b206e4272948d031d06e61838b1080bb01745e9419980ba00745e9414f81020f640a786f300a21ecc0dc805d004a4e9c0e582c9040e1aac435885903322d140e98d0d019e12d462c41d3840e192c056867503be0b2c69187bd0c8a078c6758729073a0e0a0ccc47d0331053e040805d07b2005c028814f1a41072e040814f158d06e604086e50dde06e423e84f08103055404041b98dca06661ec80510916053e03e8cd50f2e02462bb8a8480bb4dec02e83d9004a0d7402880910cde1b940a790c307324dfa02ec05d02aa4dec1ae8081808603f202ec05d0ad60f640288d671b6d0176040805b0ad60f6488d835d027a017419d408180b615ac6db851b033202046db419984a2359a047c01d040e0f6402883e310e61fec0bd808f031f342c13a8b40811f081c1f188732aba1a643ee808f167e21a43fd818f167a2d0c72e8b22831f081c13a80ad2aee339a0bdcb4704ea343a0b7c6d704cd058e2d885ab2191048ea118bce823b0824121801d19f103fe05780fe822f05dc082410386ba02d609e92fa810306645c04067a362117402fcfe5004a040c8b7805f2c6604148d885b508b204548d590c7024a101447791a51eaa020425e81d910fa23c405a91b3062a019c31b8b4e816b0094081916f00be58cc08291b108b246ac09291a5097a23bc0408405022a431c05a8c77276d040e8d88103020a117422c812b1fca46ac04c88bd218e04943a391a48223105cb4689f282071b1c13c83a72355039e22880f2816b00943f88045020a02d406081a10b7a08bc001871d13e6039c8d28111097a299417690a100362412073c025018207140df824b0d1604940dc96ab269215242c682ba816b04b4012916f0e8e46c422c91a523561a2c04681c5049626a40dc406780ce25bc863406780ce3f92040c417042627ca033c77f00bf04ac8d84043841a04f4021819106aa10b42f6935080871d94033807d085a122c325809d0012021409e80430ce20f0498b805f0e0204dc246405f80ba04f4325820d008601f400a805f05be0d54038833d0682163431084d503a63c12033c07d085a122c004805d0e862a1428d81d70c96021401d813d008619c41e081371851017602c805d085a083409e800907a5017610680430012019c02e8327272e165c174833708f2021202ec06700ba010c00a82b70ab602d40408294816b0adc021803b06bd019e0218009016a019c4b8855b262e24d400d85fa816b010c00482b70ab605540b7842d0109019e106804300fa0024036806702aa4c5c0b78085024611e49ee4067874a01cc0048db310a61ec490a8f3e8087019c02c91d7085a02d4ac1805900fa010c88840b580fa016403391d7050e0522033c42d00750166216809c8087005402e91d7057a0aac0b58103008600fc24d816300fa07440c7800906520cc400d8b4a808305d40bd81d700860024253927d248a0dc402c80670eca0102033c00900ce1d943aa406783ee056a01dc0e700fa1cf401d40418e02352c93e801900b216344f8827f0ea900ee337803b00ce047402188030eca0af41538041016a045c24d411d82ea19bc01d8067023a200c3b280b5022e0b4a08ec175094e1d9407380090e0249f402c815b0eaa07dc169406780ce039c03e873c80cf002403392432891019e3b281cb017e002408e80a7016a01f4036806704d604dc02d89d31556020c5c9426b8012092c2c24067839602fc004811d06520cc434680670f22515c135406780b6002408e80bf06620ca40e5807d0012006c106803f002a32a449c816b0c5a13c49558067065d08ae2c18c77097a47920e5c03f00121fc208bc55b03ee0ca2073c05d0bda0024073805d054a490c63a40e783ae200a05ac96d17de01bc021921f094e002492182410b1a09fc0ba82d3070e056a04ec66f00771d9403e87c300b600244b0848b0de605d40b584e902f60274236849b016a0ad419e8a850f221c24879897f0eda251c3d080e714fe0c747c390071ff600ec18640e7802e1f0c00480df25a2164205ac48b08da11a41e8858906a202e4475409d80b61bcc32d82df160e4e9438084651d76393c11585c70b9e173408b922f272e441c22e8fa880fb4ac43e3800908fa120c2bb84ed09ca355414e807d0c9a158c0e59243157a2a14b2d81f100a248c422582b1273e010c70889b5016901f623e800900fa01640739099013a596a03ec47d0f8e4ac4004849b0562003c01f965b2462271403e87548563126c23e816b003a15f49588009002a168cb2d92311cde01743aa429d8012021214ac2ab08f50a2617682fe850f2d84aef8b6c829b0534a1183b28503131c2dd88230c6e261a13ac0ad281509961bd92b0840b014426741b1a7a655e2028c0092b660d7441081b1248e4ddc9eb8205003a266c0eb80511692006caaa4205977256cc410835d03624f5c2728bab15ca0e7402841b189e200245dc8a912b66) (ReplayFast.packedGroup 6 0x2e40718029284650847498feb026e200c4bd8dd2817300a402180f8811f13bc02c87bb09da02e46d8405989da044c35b86bd03f600a43dd870900b211f404240598d6e1af40fd842700b21c7408686bf01c204b4277804f1b121ce4384802902120f3c11a808f23f5016638e805909c10426b2186b70d7a04240fd816482131da42134103840209d2052c513014903de2dc8b4e81ab1eac084406980d20352075c6990359037e0f3834881a704f440b40c783ce0a82059cd59009d029e3e1846681170bb429540258756022a010c13d03ad001e1b5820d027a133c0ad8007051e00a43de893b28d20f5a003c37906d60d74010800705d601cc5cc81572a322f22003c021004a029c00384e706f20d7400e8db700e62fc46b68c04814f0084003813d02b60f2c28d897e804b001c09e815b0592139c1bc836b06ba00740128db70a3622940da4025822e04c407b810319a648eca184021899e05b409e815b06f20dac005835d003a0834338866b1a0200941ad954b00420f8405380c70b3e040428d876305d5001e0878003827a001c00e820d00060dcc06f87c306f202e4075805b102e064c38e80710cd6121c95b823e80e3076c36f4003800606f409e801d01a6146c003835d24e1000e09e800726e601c400e848b0006034c2388580800704f4038801d0916034c28d800706ba000c23480b284730cb4091c067083e030a038c13d000e0df400e848b0c96034c09e8239102e07a403884750c42048c475423982aa007424580d3027a001c2c080e50579034e09e81d10052007406941ed8ce21762069c66f027a001c06981bd06ba20aa069c13d000e08e40f680d2847305fc09e81d100ce030c20f805b00b908ae2cd865e829f053c5ec416582ca1d6a0ddce3f279e06ea112c225045642f418290c484570c3c184916c844b4064181810684273f1c7c382fd1f39082e2ea849280bb005c02e4025804a2aea05cc0250171081e012828a802b005416e4203802a361a0ffc01509bd07ae012829e8037009400d41e3804a1f120ecc02512a9075e00a89a0828300540a041d3804a1d520e5c02507d9071e0128658837300542d941b5804a149a0d8c0150a5106a60128a788333009485f418f804a2a0a0c1c025248503d600a80f482f70054227416f804a29ba0b5c01516f502ee01280ba82c300942bc4159804a30b2013c015004d055e0128a8e829300945524139804a2a8a098c02515ad04760128a90822f0094568410b804a2a5a081c025156903ee0128a9c81ef009456c40d5a682588c20481608147028c2888b0a808305fc020817f0261030e06180d48183009409e80c08187030c07b8f57021603ec0818067004a030424a811b036a25d45b7811715bd030e014810301ee3d5c16b80c308a611647a788ef1ea5045e08180c31eae539c10540f78206019c0858f130b62009420b81170cb600a421080c11e9a173408e85f501ee239a08ec10b1e2604747ac8315027a041208ec2ed01f61b2208bc025018204f420b810b1e26041408e811713de3d6208ec6051ead045e082802501820684125810300ce042c78985b1022e152400d96ab1e5e3d44ad182fd0c3d045e10a8f5682173d5c3bf820a81f7047408a811d022e3c4c07d8adf0bee04747ab871d0e221c8c2438f5902160a041c48f2e81f73c4c08e8f5700b61c747ac896f082e03ea098c025092a4ac4163411d80b6086c26741038856040a06ac0d51dc5040e7ab866f01f7009422c8d751ea5031617e8104818709847a64085879a13cc9614009801202143de8775005215dc6448db0810b05d4198842d0081002609680090d860af406180c5008601f4216817509e205ac01d8085065203c43de8015119e04c499f911d05de376c37540c5818600a4062880304f6013a062c12d002a1b0c15e81032b0603ec46781311f32031207dc02901f5040e014810301f7322407d410380522a1207dc57701e1030e3de83c9025a00a494d84a72996013c00780c309261da40e880fb15b6560c0d440fb809e09ec096802900122fbc137852f0156017a061c31f0d76002400a83c9094e013c13d931f2996004c94d812d057a1a6401482552d2a0b74971833f02621b4428d85771ab20cec0ff80c317de29e402fc0b72012337c02f40c3825a030c0a4888502ae3132061c12d005200245b380c30dd24c12061cadb00120ed405b813880533afc0148077844a010a014c0c300d6030c03b81bf00521b841ff402980ee071c0df80bf0012030c15e864d00b6039c337824b0f7a49fc201835d0236146c053875501f63adc06380290916105c21081030d32139c08e90bf029204040ac82ea823b56ac32d8adf04ee364c53d822a820717141e340e785560ffa061c0770012259c05f87bd023606fc0e381c5051e25c402780e700b639dc0408d590926156c0618b7e80ef233c098873924f601dc75f80430206370a03bc009018201ac467873b026231e408a835d0e7249ec08d82391e190176035837c802f009402e801708fa01fc55c8cf500ee0dac03e818280ef01fc08e801d166202b4a0587f5101a326467b853f025e07ac0db401780ee0d7400b876500a1053e0128a9115ca2f4c1518b6280ef01dc02e8bb880ef01dc035808080ef01dc096c06b0ec901de02e802519f22cc42f280770ff2233402e932719ed)))) (q (q (ReplayFast.packedGroup 6 0x8340594033800200e4401803d0f8600cc026804f007619a450a9237284202a201dc03d0066013c334803f0076004400c94cb014d00ee0968033007a013c334803f057a000401c87c317de0154a65824103824d0c2c692f1089611e4031803a80ab00cc01e804f0cd200fc3e1803900022fbc0078049098a140c0e8803a807f177491285c1002207fa01ec039006600f40008bef0cde00fc026c42d005900fe000880301f200ea01ec039000200cc5f7812d100608fc93e9237243e013c2c680110e7e112c662847900a100ce01c8001100604b401c80010066002c043823f243e1634008844b08f211a42368cc5002e28540e9403b800206a402f4039a46211e49688b0b033a11b44c983ff005a013a01bc1571b6e042a017c02d0002013c9d28a851172146c338866f034a00dc00b811d015e04346b88fdf04b100b6036802f02fe01f401d809d00e607644ae808316d90006000803f005a060ca958077000100be0018042805b10b40004029897604a2000c66f0001001e10582b2800b3e0c3bd400180d201c42418417000e01a405e805b06d6002c17680290cb61084000802d005e3c7c78a8ef30b565474473853d1e36366c002402f8906108420b8069017a00a432d85b1005e00e46f588c5103e1f4c29e951d0bea3d6c79185c711fd00be2d8865b1dfe3c24a8e8291279e08ca016c001090601a405e805b00160bb40148f071e3a3dc422c813502563daca6e8f648003120c2108417000e01a405e805b00160bb40148001005e43c4869901b00aa00b403a87ed110256acad783f9098604ac87294dd21d500be1768029005e00f492d87e7103e16f411b403da0da471c14885b704621e140d081ab0aae4702000c483084201a402d837900e6105c00380bd06d60bb4035835d0cb600f401785b1033623146f58825103e201c3f587d300ea17d402685c70b96097c8839027052200043c281bb02c20edc6a18bc2807b01a402d80bd001600f424184790842105c034805b06d6002c014865b016243542d58a7b212601942ca92872199019612f80650a7a4342058c65b2a461fb447395ab2a39001e02d82ed00d2002c06180670cb602c420b8163017a04140168a7b0842001c881819b2121001e034805b06d60de40358029011a0b141428006816301a4038c0030119016e046806902da05dc058806b0052000c23c84e7017e016c1ff85812526064c300817880b700a4034817702da000c23c806b09ce02fc00e817d075a02c402d9537250e21d42c692bd0ce20d1c038405b80d2000c00e802902ee167c2a6816d00d6016c1be817d075a02c40f8842108f2045433586710dc2171407a81b90556072a05fc01d11e637dc2cf96450a9902c6014805b0d9101a602d808d23ae013c04682bd04520b14027866b0ce2023405f802904be162c034855b027a13041984069809e01a416280f3090602fc73b4069809e19bc338808d017e02c4958847d0aee01a415e82c5054a04240288017092621d46e1410987de436c04040b1811a475c027866f011a02fc15e82a501620144040810921b5020604095828213013c15e8109011902c602782bd054a19bc04680bf01620fbc084c2290fc503f6010952a818f08640844063800603f202bd62300c60aca01bca19006e2fbc5b14037806e3e4c7ec85af1fb6031c7d285cf274a043c72b805729f9043e7ed83df053618cca7382691fa1031e06393a480af00dc7c994e724623f44231805711c618cc7fb8888821b0adc2bb956e818f04341529509018e2c2c00b86710e8a35c2086cf932d1a3f447ec8bef018e196c00b86710e562a1400981830a060922063c921150900de01b8d328083141c09682bc805710b402040139e9204346da82791d4a031c78880130522030a009cdb5020e004c015810d88b23d12015cf1100563d2c4b78453082e3d04b4681a307dd00ae78883c908a63d040928f43097a1cfc1f7911f0185004e027810f02260304083810d005612f426180131e863d14b55808d0a920852089c89f020e39ec2638f4a821f031c7888e8f16cd04367a58f11020e27bc22c841712423d12063c77f148900ae08384c7097a130c7a58f431e8a031c015410982aa022c0c040e188a20502048d64d0241022e0bb807f89da030404580e100fe0242070c17509ca022c0278d4501c20e7c10c965b07e24e7c2ee93932d3624a4642408b81c213b4060808b0aee2a1495888208117030427680e102ea022c087810c81170424070839f0af613b42728219003a095c045410d82120384276817504320074958885b021a01242fc830a821b052c072875a821315dc06080e1073e13b4272810d0211043e22b83f0821b52c416684428213030427681752d060fc2045c41307fa081c21e85e9011503862bb84ed2d06042427680e12e06081203fc07f00a10426060817507e2030427282cd2cb503860608a8481731b5c9e381e10455021624580e10f7a00a4216804f25fe508c04292c30896111c334822c810b10b43b492ff0ab61ef4014804f0cd602141a78393017103860ba92630d9210f4070848309ca4dc4209929b009e04b4014825f25120a940c683ef002d0386027817324c61b2421e80b92512193415282ab0c8a103498f40b98d9202e4a10812d005210f407180e102ea498c0278feb0c564a22070c6c9025a) (q (ReplayFast.packedGroup 6 0x1b4016944b0d9200dc2a0802509d600340178b8304ca0e1401c91ec804b00340178b832562003401b806d005a150413e8201005e2e0c132944b17261e9c10e87cb06de01dc01280330aaa3524b2380790c4a57644cf4077806e02b413e402f806201dc13e800d00da01f4016803708ee38ec01788730ff6040a03ec00d00da2e54018807704fa00343178d4d00fa11dc589407d806209f41ec800d00da2834450407b801a01b45ca4077801a01b41ec80772d0600e400e8a0d00cd01de276800c80eb15dc8f64031803a00365ad80010c660e9c5c7807504fa1ed410492c12e124d1405792151196231c46488d327aa1e0c3c086410c7e18f43b18859117620e444981df03c20324065803108c2107c2d7807d00f613dc21f8a1f11221f6c03b8815059e0624006868480f701ec21f8a1f11061f6c43c881509460fe203ec21f04460a5a03dc4a510f20fe4250849f25b500362d7841f00f6209c03b9599052e088c1c0800d00fa10fc446888311e221e407b8761023101f627b84a5120603da03dc891121a10fc07b84f680ef20dc41382712b320a5a03acb8f0f6a18c413e820900ea4b049b29709268a07d446493d5075218fc31e85ad107202bc06a80ff019200c420f8077052e1844351898e80ef088c1388835106221fc46a869f07f101d63a48a9e80a739940298a5e80db15dc0364071811a47ea036c06d2e06008a036d3e50046046c0ec806d0f7e55f4958877506fe19cc0bb811b011a023c1c2941105ca428410984eb007a14fc021406da56205fc0bb8197118619cc08d808d011e0e1427284eb182200e4306406ba562008a00ac02300d60054036406b8f8217eca67806b0722034a036d3e72afa05143e0821103660e440e7406b8f8205142fd815e80d3002c50a4065811e3012031c1cd0001017eaf080228003000403d405d80022dba02dc001041d0166000824480af0004110405580021382028c001038d013e0008214809b0004697404380020d9201ec0012bcd00ee000870480730004720403780022c62019c001192900be0008caa805b000465d401f800234d200ac5770002133c000814308da11a400a801f0ed657841f2802d068a189c157402d80020c6c0f58627263d0056000876b0ed210dc0168015003e0dfc1e68059005e006c2fe811b02861114019803706520d2c5594037ad0a070c07040338002002c4fb84ce805f00b43b58769086e00542bb80012246050a016c76b00b21da4a118cb50046578410b824e80470004267401f800211acab585450285005eb5287c106de108a004c0010b41000e0a18001825a007c0008003258615dc02a80088007000c0118009244e002c00f8001148e19bc961866b029a43cc2008017082e15dc338871b196e0c4c0d083c280470024035866f2b56000400f800902fe005c20b8da5258615dc5838ff306ba196c15e8037053602bc4148803054a197200bc01f000200240bf8da5258615dc3378b0706ba04b420f882a800713bc004871109da007c000848b03da000c2a383b107fd002600f8001274a007c01180170002002420086f909de01ca004c01f009a0004961804f002e120c23c84ef0c0e04b401c855700120212011c01f0002008a00bc01f0002005c011c66f160d005e000801f258601340278023071a1ffc20f80168047013400f80011b49007e337801f005e11e40168033009e00ec0218111007a289c0008a8707de013c32d82bd13260d7c14d802305da1854044826d11f620bc3bd88e90c7228fc94d8a4101f210ea021c12d003e11e423e80330902007c23c847d005e00b4000805101f2023c88d403d805e007c23c8612807711a400f402f803e11f423c8033007631640178003130100ee00f84790cde11a40168001150e007c23c847d00660d7401d402f86ba00ba01dc06b000605c40cc402f80d655ba00fc03b005e00cc000801f090601ac01e80430a3614e456d929315a900f61bc835d029231846368c4d019e00f4080404386f20d746db8c450272313c06787b10ec600f60b8929301a5007e01e801f019a00ea00fc02d007648c4000864d003e112c2ca862100ae19b41f8401f8c9a00b491880010022007c4ca866f2c460fc201ec03316c500ee01d803d09de00cc0278247090610cc1d38b6d12ba2d9403980cf02761ec43b18b5903b20adc0408f0c807b10b401dc48b09da00b4027962309164ac43e3866f0002031c10c807f25fe19941f8820500b900be01e804309164ac4019835f008600f401d802e8087010c019812d06bd010e019803d0086120c02d405dad0e2a1202dc00101e22a12021c03d00b6010c027405b806610cc1238b6502762d6415b835f003a3c3201ed231000200f4066864d125a1654310805b090600b402b866d07e2154c02e405b80d600cc02ac35d1e1900f6334803d0f920f9415b825b01be144c1c88090807b19a401d8033007a0df43f186f30f86015405084390a0a143c0ce929309a213b4b0481fd0492038c56d84fb1b39015607382bc807b0af4155834b03da27141ff403b8076002c640403b8076389c91285c1009e004433485dd02f60c5a01dcc7b246200cc000803b09160e3495880d7000247ea01dc04d18f63204000803b04a2000460d8a8503b202da01dc04d0ce2120c64096870076155c04780088077013c21b8039827a) (ReplayFast.packedGroup 6 0xa017c015042e4a143c58787002215ac216807525fe26a41e5839501460142015c35d2bc2002ca6d401986ba006410b92850f0e005427795e1049a4fb43648007085a0c840b38147027e38f404d801f8842080a00cc217250a1e1c00a84ef2bc21b241e48033085a105c97f964b0082183414d8034802b010400c80110ad6000a008c4eb00560044277801e802300ac00884eb00e60054032402b802213ac0158015000100ae00086f3002213ac273810b17e230140b780ab0dae38945f3800d025e0ee4353802b243a245c40881b7035e146c0c292af176100ae71297071f2d0056318802f021500462758aed001700fc0058011085a0dd407c40118016005401f802b1006010415382a9027a338c01480108057002c0068211284208fcb06858d0b1e00a40f488510aba0184074400b805600e40208033001603040068015009e0e8448296be80570104002842d00160dd40608045006d005601f801500da00aa01fc005008100ae0208d5b0005006600280071d6e4b446ad400b800a1dfc6ad811500464ac400140058046006403886f32d06018c309817f000a00fc033800b022a1fbc913800d19be303a00cc019005607e2023c3750019006600c802b80da002200cc0190056003403880010f5e2f641dd86a5008e2f2c69b88f70b4a23d2023c11d000e3adc13180af074e0a62015c0710de6008c003838b1735006603886f300465a0c00380051d6e5c0c245400580320d7400280710de6008c95895e100b1001600c835d00560a9c0388023042e014c0608033008e4bfc0028c7906c6165425c405386ba1bcc0298063000e008c10b92850f1224d4af092b101f2427c37383fb03b200040118217000e40247d5863115e603ec5d3816f066a02e47e48bf703ee0d8a031c6f300c5014e0318066806b001c01a91f500a61fa41b64047808e025c07e401980e21bcc003802300325ae4a0884f08033008c01582a700320ffc1ba8177013e0774006807703b601a40044077801a008ca1085d7047207e45ec83bb14510066011802b054e578403d807d003201e403b407d842e01bc060803300ae069c01b407b8046578410b802b054e01ec03780c10066174c02b407b803208f403bcbaf00ed01e61549275012e00cc4e7807880570a9c0ba849b03de07940bf802b000e015c0fb83590f124a140114079800e163411d83f480ef00ac091407585ea003a038c323004501ae19591f9001900a601989768033008c035814f2cca0162003c007003200a4401406980da0b82003c007004608743e5812706a6006495887ef01da002c074800d00c303ac03080d922820a34887406181d63f041898f7c80530a9402040078052179c030825d000e0142014c007000648bc02040198032008c1ba801900820aac0148023055a001c034837b00e2056421e825e80e30074028406980320dbc0114057865204dc0064019804600a400c8635008b023410880c1006626a405a81970072069c0c3403f95be107c63b8067225e0a0c96340298032008c02080c100660ab41558011806e0f9c1f280108033008c10b80410556008c01992750b1e162c73d823d008e227c0148019012a02ecb62815b0c12110200cc89f047a010415582ad24ea162c73d835300321462014c04105560ab493a858b1cf608f4023889f06a60b14509825f0033159c0ad4011886a00a4006400f82b60032003c0111326008c02082ad0556003c3f783e71006026404682c51402001c03b8558801f006402082ab004600444c9803f2842170ca65831f001e5784654824d02d6097a01fc8031d960234060803300720844194899b034d006600c80230022264c38e821b1005006601181e300224a6c0344011808a01041568011007e015a008c0450022487c005802325ae01140118011243e002c3bf899317de03a4120858d0b1601d402082ab0f120fa400c8253069a4e9a00cc0230f82078c1f4877f1326097c28c8019196a11346a4807118361be45964011808a010415580230056264c0078011009201e41f4807b142a097c0ad85951cd6187203dc197004501e60228049004601a60158197042e01a49424075808a00ac07c802304220104156811507ce01a41a5922707220722022c04500e901de281839a80eb264c401404580ea026492c8045058a023401b92f90b3e008c1f383e514020294090407581324964022808d037e140c0e2803700460f9c127403992e20304b32823d007100ce0608021806649d4023823d0b16034401081590952261405d825f072a024c3c982b300810086019823d022a034493a858b008e00ac108819113ee14643c5804104e60082019c08d08e615dc019403da02e0c441134033806602340c8803d07fd00ce0468191006600dc4fb878701de0e5202dc2a7008100f602080e5000500e6364803793b60cc400640338e761f043b7808d0063006ca29402f8f52150c1df830711fa249c9c1402d877a019a012c26500da0d74006836f0aee13ac2728177070a1b24012800100e651bc18c8425122e04bc45b8be326562e72012c26500da1b240068bd9077a39f401e8066801b2e2400684eb004a00340178b8304ca01eca25806d0d925a0c01c805b23e1009603d800d005e2e0c1328b93004a17bca25803100da1b2456e96830a8201d2012c00d003a00340178b8304ca))) (q (ReplayFast.packedGroup 5 0xfc047813d002200ec00d90a08027001c002802300160bb45ec8013002b0dbc1bd802901b5004e00081f907764322008c2ed299e005c0ed4007800e0014004400780460014005806d17b20994176803f004a0ef456d40058022002c176801f0046001408a8169032625dc003801d09de004a002c00700160bb40118011000a1c74482806d028a00c4009c4e700e62dac5af8b6916da24dc5b3400585da007c0ed800707960012008c35d0016001c27384eb09de003e0398b6715b62db45b486a702de19fa002c03d16cd00060008005027a008c01080c103b2578400c831d009e4012002c001000a08bc02b400182ee001400083c9004e003a000c001001700440064001800200540098633004e0bb40028069001600546f495410012108489b830f2085009e002904c804313ac276802c802b0bdc0624013800a4504187904a8017001401780c3061e0bdc77c4005800a1ae421580058082002c00380048017002c011801306de590c00a8027003e0082013c0232c8600b41b783e51c8652fc0f9805b25aa338a010c22f004e4eda009c0110017004c011803506421a34020802f045e137473c8217032e05440a9928500161e1c010804b07a900d601192b1005e08bc19880190eea2dccb218b6718ca00b403984210d46062a009c01f005e00341818013020e0c3c033841f045e3b9425e84c32a8245ac112916903aa459a019c37b002900b600a802c805f008c0bf842d0c2500b601f8b628057001c01f4029827a00a2013c00d03b649a401e4019803204f42bb8027002a023c2ab4027804615dc00f8e252c860162012c06701860094021401f803e022c004401f89d613bc0038177001a006402f8ce302660bfc4f591af23121b74432401989d6001c09e80f0802b01cc00a802300da105cb41803f16e65c0c006801900c600b200cc01d082e00fc56d400b801600da00ac417001100461ba8022801757b402b40078046000e27380150066085c2778003000e200c03783e700820dd40bb836f054e0aa400683ff086a10a42f940078006085c00a8033000e10b400c837517de4a1400581670dba012409f809b01ba009c0f8842114e9002e00a801906ea10b410b92850f0e29f471280110ad6002c03a802f0796057200cc4ef002a139c00c87c12d4a1cecb8382930be50066001801500660044273800b19c615aca2e855709ea12b4542817712fe01340c79004800700541ae8217000e10b49428019005600bc0b380031c7a01ac06e809b009207c40ca801e800700bc00580110ad60054af084e709ea37540038217250a1e2449a8033023e2ffc40189eb070e003467f81470362) (q (ReplayFast.packedGroup 3 0x600a802300aa00240008007002610b4273819700162dcc4b8800e800b1ae40024001802a008c00b842d000e004c02a87490002085c0068181099a01d42c78010802f015401640018046001c009842d001a065c144800b0001001e0118047000d005657b8004800f008c958802b0046001c4ae8b6d00aa082402e8b7300e62d9c3518533009e07d2009c2ed003d00461768602801b0bb4671400b85da3cfa003ce250019000600090c0800b05fc00280330045001601180050016004408a80070026023c01f82ed027a0dbc4bb94a7284200ec0cf4013800e001401f802300160bb400a4011800a008c00580070026) (ReplayFast.packedGroup 0 0x8c0008003002d0006000800709d60012003c0232562)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35133 : (runProg 6 (evenMask 217) (s35133,get4 s35133 0) p35133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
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
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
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
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6413 := (m.poolC false [24, 34] [30] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,Z7026,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4440,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u33 33),(R (R Z5307 u20 20) u84 84),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2684,Z6210,Z2684,Z2684⟩⟩,⟨⟨(R u76 Z182 76),Z3641,Z7162,(R u76 Z182 76)⟩,⟨Z1075,Z4758,Z1075,Z1075⟩,⟨(R u104 Z2066 104),Z5463,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2930 49),(R Z6498 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3837,(R Z7332 u94 94),(R u104 Z392 104)⟩,⟨Z1298,(R (R Z5081 u86 86) u106 106),Z1298,Z1298⟩,⟨Z2328,(R Z5736 u106 106),Z2328,Z2328⟩,⟨(R Z3095 u44 44),Z6740,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4194 u20 20) u84 84),Z7675,(R u76 Z612 76)⟩,⟨Z1452,(R (R Z5223 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z6030,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),(R Z6890 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z7053,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4522,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5339 u86 86),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2743 113),Z6280,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3683,Z7199,(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R Z4787 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2090,(R Z5544 u106 106),Z2090,Z2090⟩,⟨Z2976,Z6572,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R Z7443 u94 94),(R u65 Z441 65)⟩,⟨Z1324,Z5127,Z1324,Z1324⟩,⟨Z2351,Z5784,Z2351,Z2351⟩,⟨Z3115,Z6763,Z3115,Z3115⟩⟩,⟨⟨Z671,(R (R Z4240 u20 20) u84 84),(R Z7711 u94 94),Z671⟩,⟨Z1505,(R (R Z5243 u20 20) u84 84),Z1505,Z1505⟩,⟨(R u113 Z2536 113),Z6078,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),(R Z6915 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R Z7096 u94 94),(R u65 Z63 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4580,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1911,(R Z5362 u86 86),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6344 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3739,Z7237,(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4858,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u34 Z2153 34),Z5596,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3006,(R Z6666 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z491,Z3992,(R (R Z7586 u94 94) u118 118),Z491⟩,⟨Z1367,Z5151,Z1367,Z1367⟩,⟨Z2367,Z5879,Z2367,Z2367⟩,⟨(R u127 Z3164 127),Z6821,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,(R Z4284 u86 86),Z7791,Z708⟩,⟨Z1521,(R (R Z5263 u20 20) u84 84),Z1521,Z1521⟩,⟨(R u113 Z2571 113),Z6122,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3294 127),(R Z6960 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3601,(R Z7120 u94 94),(R u65 Z126 65)⟩,⟨Z969,Z4680,Z969,Z969⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5393 u86 86),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6442 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3793,Z7271,(R u79 Z343 79)⟩,⟨Z1274,(R (R Z5061 u20 20) u84 84),Z1274,Z1274⟩,⟨(R u108 Z2273 108),Z5659,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3049 127),Z6719,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4132,(R Z7630 u118 118),(R u79 Z557 79)⟩,⟨Z1398,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5982,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,(R Z6861 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z735 15),Z4340,(R Z7838 u118 118),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R (R Z5290 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6163 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3335,(R Z6986 u94 94),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3420,(R Z7034 u118 118),(R u1 Z10 1)⟩,⟨(R u15 Z767 15),Z4456,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1799,(R (R Z5311 u20 20) u84 84),Z1799,Z1799⟩,⟨(R Z2696 u84 84),Z6222,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3651,(R Z7170 u118 118),(R u1 Z200 1)⟩,⟨Z1084,(R (R (R Z4768 u20 20) u84 84) u86 86),Z1084,Z1084⟩,⟨(R u104 Z2076 104),Z5511,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2943 113),(R Z6503 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3847,Z7387,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1302,(R Z5087 u86 86),Z1302,Z1302⟩,⟨Z2338,Z5749,Z2338,Z2338⟩,⟨(R u108 Z3100 108),(R Z6746 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4202 u20 20) u84 84),Z7684,(R u15 Z630 15)⟩,⟨Z1491,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1491,Z1491⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6038,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3249 127),Z6898,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z7062,Z35⟩,⟨(R u113 (R u65 Z853 65) 113),Z4534,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z1853 108),(R (R Z5345 u86 86) u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u38 Z2756 38),Z6298,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u38 Z256 38),Z3703,Z7218,(R u38 Z256 38)⟩,⟨(R u88 Z1159 88),(R Z4798 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2108 u33 33),Z5561,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2984,(R Z6594 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R Z7466 u118 118),(R u65 Z450 65)⟩,⟨(R Z1335 u94 94),Z5134,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2355,(R Z5843 u106 106),Z2355,Z2355⟩,⟨Z3124,Z6790,Z3124,Z3124⟩⟩,⟨⟨Z689,(R (R Z4248 u20 20) u84 84),(R Z7722 u94 94),Z689⟩,⟨Z1509,(R (R Z5247 u20 20) u84 84),Z1509,Z1509⟩,⟨Z2541,Z6092,Z2541,Z2541⟩,⟨(R u63 Z3266 63),Z6923,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,Z7104,(R u65 Z69 65)⟩,⟨Z934,Z4632,Z934,Z934⟩,⟨(R Z1919 u102 102),(R Z5367 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6406 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3759,(R (R Z7246 u94 94) u118 118),(R u15 Z302 15)⟩,⟨Z1235,Z4866,Z1235,Z1235⟩,⟨(R Z2159 u44 44),Z5604,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3014 u106 106),(R Z6694 u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z502,Z4012,Z7604,Z502⟩,⟨Z1375,Z5156,Z1375,Z1375⟩,⟨Z2384,Z5895,Z2384,Z2384⟩,⟨Z3177,(R Z6827 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z718 u94 94),(R Z4294 u86 86),Z7795,(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5267 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6127 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3299 127),Z6968,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R (R Z7126 u94 94) u118 118),(R u65 Z130 65)⟩,⟨Z1044,Z4700,Z1044,Z1044⟩,⟨(R u104 Z2004 104),(R Z5411 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2892 88),(R Z6450 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z353,Z3810,Z7282,Z353⟩,⟨Z1286,(R (R Z5067 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5665 u106 106),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3057 127),Z6725,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4148,(R Z7635 u94 94),(R u76 Z599 76)⟩,⟨Z1421,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1421,Z1421⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5994,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3209,Z6873,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),Z4356,(R Z7842 u118 118),(R u79 Z744 79)⟩,⟨(R u88 Z1652 88),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2645,Z6172,Z2645,Z2645⟩,⟨Z3355,(R Z6991 u94 94),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7041,(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z4476,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1814,(R Z5328 u86 86),Z1814,Z1814⟩,⟨Z2700,Z6232,Z2700,Z2700⟩⟩,⟨⟨Z218,Z3670,(R Z7177 u94 94),Z218⟩,⟨Z1094,(R (R Z4774 u20 20) u84 84),Z1094,Z1094⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5522,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6518 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,Z7420,(R u1 Z415 1)⟩,⟨Z1306,Z5105,Z1306,Z1306⟩,⟨Z2342,(R Z5769 u106 106),Z2342,Z2342⟩,⟨(R u108 Z3107 108),Z6752,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4212 u20 20) u84 84),(R Z7697 u94 94),(R u79 Z647 79)⟩,⟨(R Z1495 u94 94),(R (R Z5232 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),Z6052,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),Z6902,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3521,Z7069,(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z885 u20 20),Z4544,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1864 108),(R Z5352 u86 86),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2768,(R Z6308 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u38 Z266 38),Z3718,Z7224,(R u38 Z266 38)⟩,⟨Z1174,Z4825,Z1174,Z1174⟩,⟨(R Z2133 u106 106),(R Z5569 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2989,Z6618,Z2989,Z2989⟩⟩,⟨⟨(R Z480 u12 12),Z3883,(R Z7488 u118 118),(R Z480 u12 12)⟩,⟨(R Z1340 u94 94),Z5138,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u38 Z2359 38),(R Z5852 u106 106),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3138 63),Z6810,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z693,(R Z4258 u86 86),(R (R Z7730 u94 94) u118 118),Z693⟩,⟨Z1513,(R (R Z5254 u20 20) u84 84),Z1513,Z1513⟩,⟨(R u49 Z2545 49),Z6100,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3270 63),Z6934,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,Z7109,(R u1 Z90 1)⟩,⟨(R Z941 u20 20),Z4648,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z5372 u86 86),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u127 Z2847 127),Z6415,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3763,Z7261,(R u15 Z314 15)⟩,⟨Z1256,Z4890,Z1256,Z1256⟩,⟨(R Z2214 u44 44),(R Z5636 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3018,(R Z6704 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4032,Z7611,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1383,(R Z5177 u106 106),Z1383,Z1383⟩,⟨(R Z2397 u106 106),Z5958,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3188,(R Z6833 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R Z722 u94 94),(R Z4302 u86 86),(R Z7806 u118 118),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5272 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2606 49),Z6140,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3318,Z6973,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3617,Z7146,(R Z163 u12 12)⟩,⟨Z1049,Z4716,Z1049,Z1049⟩,⟨(R u104 Z2010 104),(R Z5415 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6462,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3823,(R Z7290 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1290,(R (R Z5071 u20 20) u84 84),Z1290,Z1290⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5692 u106 106),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3068,Z6730,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z603 76),Z4168,(R (R Z7641 u94 94) u118 118),(R u76 Z603 76)⟩,⟨Z1427,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1427,Z1427⟩,⟨(R Z2477 u44 44),Z6006,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3226 u94 94),(R Z6881 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4380,(R Z7852 u118 118),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5299 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,Z6186,Z2668,Z2668⟩,⟨Z3378,Z7010,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z7049,(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4504,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u34 Z1821 34),(R (R Z5333 u86 86) u106 106),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2718 49),(R Z6252 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,Z7190,(R u65 Z227 65)⟩,⟨(R Z1100 u24 24),(R (R Z4781 u20 20) u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2084,Z5532,Z2084,Z2084⟩,⟨Z2965,(R (R Z6528 u94 94) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z429,Z3864,(R Z7438 u94 94),Z429⟩,⟨Z1317,Z5112,Z1317,Z1317⟩,⟨Z2347,(R Z5773 u106 106),Z2347,Z2347⟩,⟨(R u108 Z3111 108),Z6758,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z7706 u94 94),(R u79 Z658 79)⟩,⟨Z1501,(R (R Z5236 u20 20) u84 84),Z1501,Z1501⟩,⟨(R u113 Z2532 113),(R Z6060 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z6909,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,Z7079,(R u1 Z43 1)⟩,⟨Z889,(R Z4564 u106 106),Z889,Z889⟩,⟨(R u38 Z1879 38),(R Z5358 u86 86),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2775,Z6334,Z2775,Z2775⟩⟩,⟨⟨Z284,Z3724,Z7230,Z284⟩,⟨(R u88 Z1218 88),Z4849,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2142,Z5583,Z2142,Z2142⟩,⟨Z2995,Z6626,Z2995,Z2995⟩⟩,⟨⟨Z484,Z3922,(R Z7580 u94 94),Z484⟩,⟨Z1356,Z5146,Z1356,Z1356⟩,⟨(R u38 Z2363 38),Z5871,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3153 127),(R Z6816 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z697,(R Z4272 u86 86),Z7772,Z697⟩,⟨Z1517,(R (R Z5258 u20 20) u84 84),Z1517,Z1517⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6110,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3274 63),Z6942,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z7115,(R u65 Z115 65)⟩,⟨(R Z964 u84 84),(R Z4664 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z5378 u86 86),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨Z2855,Z6428,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3769,Z7266,(R u79 Z334 79)⟩,⟨Z1264,Z4900,Z1264,Z1264⟩,⟨(R u108 Z2223 108),Z5653,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3025 63),Z6713,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4122 u20 20) u84 84),Z7622,(R u79 Z550 79)⟩,⟨Z1392,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1392,Z1392⟩,⟨Z2401,Z5968,Z2401,Z2401⟩,⟨Z3196,(R Z6838 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z728 15),Z4320,Z7814,(R u15 Z728 15)⟩,⟨Z1606,(R (R Z5276 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z6156,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,Z6979,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3632,Z7151,(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1070 u86 86),(R (R Z4751 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2062 104),Z5442,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2920 49),Z6480,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3829,Z7298,(R u104 Z383 104)⟩,⟨Z1294,(R Z5076 u86 86),Z1294,Z1294⟩,⟨Z2319,Z5713,Z2319,Z2319⟩,⟨Z3086,Z6735,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z608 76),Z4184,(R Z7658 u118 118),(R u76 Z608 76)⟩,⟨(R u76 Z1436 76),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 Z2492 108),(R Z6022 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3232 63),Z6885,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4404,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5303 u20 20) u84 84),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R Z2672 u20 20),Z6198,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3395,Z7015,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,Z7031,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R Z4444 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u33 33),(R (R Z5308 u20 20) u84 84),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2685,Z6212,Z2685,Z2685⟩⟩,⟨⟨(R u76 Z185 76),Z3642,Z7167,(R u76 Z185 76)⟩,⟨Z1081,(R Z4761 u106 106),Z1081,Z1081⟩,⟨(R u104 Z2073 104),(R Z5466 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2932 49),(R Z6499 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3842,(R Z7344 u94 94),(R u88 Z393 88)⟩,⟨Z1299,(R Z5084 u86 86),Z1299,Z1299⟩,⟨Z2329,(R Z5737 u106 106),Z2329,Z2329⟩,⟨(R Z3096 u44 44),Z6742,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z618,(R (R Z4196 u20 20) u84 84),Z7677,Z618⟩,⟨Z1470,(R (R Z5224 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u49 Z2514 49),Z6032,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),Z6893,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z7055,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4524,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1850 104),(R Z5340 u86 86),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2744 113),(R Z6286 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3684,(R Z7200 u118 118),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R Z4788 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2093,Z5547,Z2093,Z2093⟩,⟨Z2977,Z6580,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7458,(R u65 Z446 65)⟩,⟨Z1328,Z5128,Z1328,Z1328⟩,⟨Z2352,Z5785,Z2352,Z2352⟩,⟨(R u108 Z3116 108),Z6770,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z677,(R (R Z4242 u20 20) u84 84),(R Z7719 u94 94),Z677⟩,⟨Z1506,(R (R Z5244 u20 20) u84 84),Z1506,Z1506⟩,⟨(R u113 Z2537 113),Z6080,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),Z6916,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,Z7098,(R u65 Z64 65)⟩,⟨(R Z914 u84 84),Z4584,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1912,(R Z5363 u86 86),Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z6346,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3741,(R Z7240 u94 94),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4861 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u34 Z2154 34),Z5597,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3009,(R Z6668 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z496 76),Z4000,(R Z7587 u94 94),(R u76 Z496 76)⟩,⟨Z1369,Z5152,Z1369,Z1369⟩,⟨(R u38 Z2368 38),Z5883,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3165 127),Z6823,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,(R (R Z4286 u86 86) u106 106),(R Z7792 u118 118),Z710⟩,⟨Z1522,(R (R Z5264 u20 20) u84 84),Z1522,Z1522⟩,⟨(R u113 Z2576 113),Z6124,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3295 127),Z6963,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R Z7122 u94 94),(R u65 Z127 65)⟩,⟨Z1023,Z4684,Z1023,Z1023⟩,⟨Z1977,(R (R Z5399 u86 86) u106 106),Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6444 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3794,Z7279,(R u79 Z344 79)⟩,⟨Z1282,(R (R Z5062 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u108 Z2274 108),Z5661,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3050 127),(R Z6720 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4134,Z7631,(R u76 Z593 76)⟩,⟨Z1401,(R (R (R Z5198 u20 20) u84 84) u86 86),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5984,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3201,Z6862,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),(R Z4344 u106 106),Z7839,(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5292 u20 20) u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6164 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3341,(R Z6988 u94 94),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,Z7035,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4460,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1809,(R (R Z5312 u20 20) u84 84),Z1809,Z1809⟩,⟨(R Z2697 u84 84),(R Z6226 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3661,Z7171,(R u1 Z201 1)⟩,⟨Z1085,(R (R Z4770 u20 20) u84 84),Z1085,Z1085⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5514 u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6504 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3848,Z7394,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1303,Z5102,Z1303,Z1303⟩,⟨Z2339,Z5762,Z2339,Z2339⟩,⟨Z3101,Z6747,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4204 u20 20) u84 84),(R Z7685 u118 118),(R u15 Z634 15)⟩,⟨Z1492,(R (R Z5229 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6040,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R Z6899 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z7064,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4536,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5348 u86 86),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u38 Z2761 38),Z6302,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z261,Z3704,Z7219,Z261⟩,⟨(R u88 Z1161 88),Z4813,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2128,Z5563,Z2128,Z2128⟩,⟨Z2986,(R Z6596 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R Z7484 u118 118),(R u65 Z452 65)⟩,⟨(R Z1336 u94 94),Z5135,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u38 Z2356 38),(R Z5848 u106 106),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3127 63),(R Z6791 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,(R (R Z4250 u20 20) u84 84),(R Z7727 u94 94),Z690⟩,⟨Z1510,(R (R Z5248 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u49 Z2542 49),(R Z6094 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z6929,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3561,(R Z7105 u118 118),(R Z87 u98 98)⟩,⟨Z935,Z4636,Z935,Z935⟩,⟨(R Z1920 u102 102),(R Z5368 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6408 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3760,(R Z7247 u94 94),(R u15 Z305 15)⟩,⟨Z1236,(R Z4884 u106 106),Z1236,Z1236⟩,⟨Z2189,Z5606,Z2189,Z2189⟩,⟨(R Z3015 u106 106),(R Z6696 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),Z4020,Z7608,(R Z510 u106 106)⟩,⟨Z1376,(R Z5173 u106 106),Z1376,Z1376⟩,⟨Z2390,Z5918,Z2390,Z2390⟩,⟨Z3182,Z6828,Z3182,Z3182⟩⟩,⟨⟨Z719,(R Z4296 u86 86),(R Z7796 u118 118),Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5269 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6128 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3300 127),(R Z6969 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z139,Z3614,(R Z7127 u94 94),Z139⟩,⟨Z1045,Z4704,Z1045,Z1045⟩,⟨(R u104 Z2006 104),(R Z5412 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6452 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z354,Z3813,Z7287,Z354⟩,⟨Z1287,(R (R Z5068 u20 20) u84 84),Z1287,Z1287⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5668,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u127 Z3061 127),Z6727,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4152,(R Z7637 u94 94),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u76 Z1423 76),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2454,Z5996,Z2454,Z2454⟩,⟨Z3215,Z6878,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z745 79),Z4360,(R Z7849 u118 118),(R u79 Z745 79)⟩,⟨(R Z1655 u94 94),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2647,Z6174,Z2647,Z2647⟩,⟨Z3357,Z7006,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z7042 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z4484,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1815,(R Z5329 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2706 49),Z6236,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,Z7179,(R u65 Z221 65)⟩,⟨Z1095,(R (R (R Z4777 u20 20) u84 84) u106 106),Z1095,Z1095⟩,⟨(R u104 Z2081 104),(R Z5525 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2955 113),(R Z6520 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3860,(R Z7421 u118 118),(R u1 Z420 1)⟩,⟨Z1307,Z5107,Z1307,Z1307⟩,⟨Z2343,(R Z5770 u106 106),Z2343,Z2343⟩,⟨Z3108,(R Z6753 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4222 u20 20) u84 84),(R Z7701 u94 94),(R u79 Z648 79)⟩,⟨(R Z1496 u94 94),(R (R Z5233 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),Z6054,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),Z6905,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R Z7071 u94 94),(R u1 Z40 1)⟩,⟨(R Z886 u20 20),Z4548,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1871,(R Z5353 u86 86),Z1871,Z1871⟩,⟨(R u38 Z2769 38),Z6314,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u38 Z267 38),Z3719,(R Z7225 u118 118),(R u38 Z267 38)⟩,⟨Z1181,Z4827,Z1181,Z1181⟩,⟨(R Z2134 u106 106),(R Z5571 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2990,Z6620,Z2990,Z2990⟩⟩,⟨⟨(R Z481 u12 12),Z3884,(R Z7567 u94 94),(R Z481 u12 12)⟩,⟨Z1341,Z5140,Z1341,Z1341⟩,⟨Z2360,Z5868,Z2360,Z2360⟩,⟨(R u63 Z3140 63),Z6812,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,(R Z4264 u86 86),(R Z7731 u94 94),Z694⟩,⟨Z1514,(R (R Z5255 u20 20) u84 84),Z1514,Z1514⟩,⟨(R u49 Z2546 49),Z6102,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),(R Z6935 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z7110,(R u1 Z91 1)⟩,⟨Z960,(R Z4652 u106 106),Z960,Z960⟩,⟨(R u38 (R u34 Z1930 34) 38),(R (R Z5375 u86 86) u106 106),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u127 Z2849 127),Z6416,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3764,Z7262,(R u15 Z320 15)⟩,⟨Z1259,Z4894,Z1259,Z1259⟩,⟨(R u108 Z2217 108),Z5639,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3019 63),Z6706,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4036,Z7619,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1388,Z5183,Z1388,Z1388⟩,⟨(R Z2398 u102 102),Z5960,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3190,(R Z6835 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R Z723 u94 94),(R Z4304 u86 86),Z7807,(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5273 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2607 49),Z6146,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3320,Z6974,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3618,Z7148,(R Z164 u20 20)⟩,⟨Z1063,Z4724,Z1063,Z1063⟩,⟨(R u104 Z2013 104),(R Z5417 u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2912,Z6464,Z2912,Z2912⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3826,Z7291,(R (R Z379 u24 24) u40 40)⟩,⟨Z1291,(R (R Z5072 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2295,Z5707,Z2295,Z2295⟩,⟨Z3071,Z6731,Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4172,(R Z7642 u94 94),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u76 Z1430 76),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2478 u40 40),Z6008,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6882,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4396 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R (R Z5300 u20 20) u84 84),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R Z2669 u20 20),Z6188,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3392,Z7012,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7050,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4508,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u34 Z1822 34),(R Z5334 u86 86),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2719 49),Z6260,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3679,(R Z7191 u94 94),(R u65 Z232 65)⟩,⟨Z1129,(R (R Z4782 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2086,(R Z5535 u106 106),Z2086,Z2086⟩,⟨Z2966,(R Z6530 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R Z7440 u94 94),(R u65 Z434 65)⟩,⟨Z1318,Z5114,Z1318,Z1318⟩,⟨Z2348,Z5779,Z2348,Z2348⟩,⟨Z3112,Z6760,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4229 u20 20) u84 84),(R Z7708 u94 94),(R u79 Z659 79)⟩,⟨Z1502,(R (R Z5237 u20 20) u84 84),Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z6066,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),Z6911,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3534,(R Z7080 u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨Z910,Z4568,Z910,Z910⟩,⟨(R u38 Z1880 38),(R Z5359 u86 86),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2806,Z6336,Z2806,Z2806⟩⟩,⟨⟨(R Z294 u86 86),Z3733,Z7232,(R Z294 u86 86)⟩,⟨(R u88 Z1228 88),(R Z4852 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u34 Z2144 34),Z5585,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2998,Z6628,Z2998,Z2998⟩⟩,⟨⟨(R Z485 u12 12),(R Z3946 u106 106),(R Z7582 u94 94),(R Z485 u12 12)⟩,⟨Z1363,Z5147,Z1363,Z1363⟩,⟨Z2364,Z5872,Z2364,Z2364⟩,⟨(R u127 Z3154 127),Z6817,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,(R Z4274 u86 86),Z7773,Z702⟩,⟨Z1518,(R (R Z5260 u20 20) u84 84),Z1518,Z1518⟩,⟨(R u49 Z2550 49),Z6112,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z6943,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R Z7116 u118 118),(R u65 Z116 65)⟩,⟨(R Z965 u84 84),(R Z4668 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z5379 u86 86),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨Z2859,Z6434,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3771,Z7268,(R u79 Z335 79)⟩,⟨Z1265,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1265,Z1265⟩,⟨(R u108 Z2224 108),Z5655,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3036 63),Z6714,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4124 u20 20) u84 84),Z7627,(R u79 Z551 79)⟩,⟨Z1393,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5970,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3197,Z6852,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z729 15),Z4324,(R Z7815 u118 118),(R u15 Z729 15)⟩,⟨(R Z1627 u24 24),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),Z6158,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,(R Z6980 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3633,Z7159,(R u76 Z172 76)⟩,⟨(R Z1071 u86 86),Z4754,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2063 104),Z5443,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2921 49),(R Z6486 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3830,(R Z7305 u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1295,(R Z5077 u86 86),Z1295,Z1295⟩,⟨Z2321,Z5715,Z2321,Z2321⟩,⟨Z3089,Z6736,Z3089,Z3089⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4188,Z7663,(R u108 (R u76 Z609 76) 108)⟩,⟨(R u76 Z1439 76),(R (R Z5216 u20 20) u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6024 u118 118),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3233 63),Z6886,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4412,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R (R Z5304 u20 20) u84 84),Z1765,Z1765⟩,⟨(R Z2673 u20 20),Z6200,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3397,Z7023,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R Z7032 u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4448,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u33 33),(R (R Z5309 u20 20) u84 84),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2694,Z6218,Z2694,Z2694⟩⟩,⟨⟨(R Z190 u84 84),Z3644,(R Z7168 u118 118),(R Z190 u84 84)⟩,⟨Z1082,Z4764,Z1082,Z1082⟩,⟨(R u104 Z2074 104),Z5509,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2935,(R Z6500 u94 94),Z2935,Z2935⟩⟩,⟨⟨(R u104 Z394 104),Z3843,(R (R Z7351 u94 94) u118 118),(R u104 Z394 104)⟩,⟨Z1300,(R Z5085 u86 86),Z1300,Z1300⟩,⟨Z2330,Z5747,Z2330,Z2330⟩,⟨(R Z3097 u44 44),Z6744,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4198 u20 20) u84 84),Z7682,(R u15 Z621 15)⟩,⟨Z1471,(R (R Z5225 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z6034,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),Z6895,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z7057 u94 94),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4528 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1851 104),(R Z5341 u86 86),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2745 113),(R Z6288 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z3686,Z7215,Z244⟩,⟨(R u88 Z1156 88),(R Z4795 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2102,Z5548,Z2102,Z2102⟩,⟨Z2978,Z6588,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R Z7459 u118 118),(R u65 Z447 65)⟩,⟨Z1329,Z5130,Z1329,Z1329⟩,⟨(R u38 Z2353 38),Z5787,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u108 Z3117 108),(R Z6782 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z683,(R (R Z4245 u20 20) u84 84),(R Z7720 u94 94),Z683⟩,⟨Z1507,(R (R Z5245 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z6088,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,Z6920,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3557,Z7099,(R u65 Z66 65)⟩,⟨(R Z915 u86 86),(R Z4624 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1913,(R Z5365 u86 86),Z1913,Z1913⟩,⟨(R u63 Z2826 63),Z6402,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3756,(R Z7244 u94 94),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4862,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2155,Z5598,Z2155,Z2155⟩,⟨(R Z3012 u106 106),Z6670,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z497 76),Z4004,Z7601,(R u76 Z497 76)⟩,⟨Z1370,Z5153,Z1370,Z1370⟩,⟨Z2377,Z5887,Z2377,Z2377⟩,⟨(R u127 Z3166 127),Z6825,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z712,(R (R Z4288 u86 86) u106 106),Z7793,Z712⟩,⟨Z1525,(R (R Z5265 u20 20) u84 84),Z1525,Z1525⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6125 u94 94),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨(R u127 Z3297 127),Z6965,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3603,(R Z7124 u94 94),(R u65 Z128 65)⟩,⟨Z1025,Z4688,Z1025,Z1025⟩,⟨(R Z2001 u40 40),(R (R Z5401 u86 86) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6446,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3799,Z7280,(R u79 Z346 79)⟩,⟨Z1283,(R (R Z5063 u20 20) u84 84),Z1283,Z1283⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5662,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3051 127),Z6722,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4140,(R Z7632 u118 118),(R u76 Z594 76)⟩,⟨Z1407,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3202,Z6871,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z742 79),Z4348,(R Z7840 u118 118),(R u79 Z742 79)⟩,⟨(R u88 Z1649 88),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2635 113),Z6166,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,(R Z6989 u94 94),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3452,(R Z7036 u118 118),(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4470,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1812,(R Z5313 u86 86),Z1812,Z1812⟩,⟨(R Z2698 u84 84),(R Z6228 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u1 Z211 1),Z3666,(R Z7172 u118 118),(R u1 Z211 1)⟩,⟨Z1086,(R (R Z4771 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5517,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6510 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z3849,(R Z7397 u118 118),Z406⟩,⟨Z1304,Z5103,Z1304,Z1304⟩,⟨Z2340,Z5764,Z2340,Z2340⟩,⟨(R u108 Z3105 108),Z6749,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4206 u20 20) u84 84),Z7686,(R u79 Z645 79)⟩,⟨Z1493,(R (R Z5230 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6042,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z6900,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,Z7065,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4538,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5350 u86 86),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u38 Z2763 38),(R Z6306 u94 94),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3710,Z7221,(R u38 Z262 38)⟩,⟨(R u88 Z1162 88),Z4815,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2130 u106 106),(R Z5567 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2987,Z6600,Z2987,Z2987⟩⟩,⟨⟨Z459,Z3881,Z7485,Z459⟩,⟨(R Z1337 u94 94),Z5136,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2357 38),(R Z5849 u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3128 63),Z6792,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,(R (R Z4252 u20 20) u84 84),(R (R Z7728 u94 94) u118 118),Z691⟩,⟨Z1511,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1511,Z1511⟩,⟨(R u49 Z2543 49),(R Z6096 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),(R Z6930 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z7106,Z88⟩,⟨Z936,Z4640,Z936,Z936⟩,⟨(R Z1922 u102 102),(R Z5369 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),Z6413,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3761,Z7257,(R u15 Z308 15)⟩,⟨Z1248,(R Z4885 u106 106),Z1248,Z1248⟩,⟨Z2203,Z5615,Z2203,Z2203⟩,⟨(R Z3016 u106 106),Z6700,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z512,(R Z4024 u106 106),Z7609,Z512⟩,⟨Z1381,(R Z5174 u106 106),Z1381,Z1381⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5947 u118 118),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3184,(R Z6830 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R Z720 u94 94),(R Z4298 u86 86),Z7804,(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3316,Z6970,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z7142,Z141⟩,⟨Z1046,Z4708,Z1046,Z1046⟩,⟨(R u104 Z2007 104),(R Z5413 u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2902 104),Z6458,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z364,Z3814,(R Z7288 u118 118),Z364⟩,⟨Z1288,(R (R Z5069 u20 20) u84 84),Z1288,Z1288⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5671,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3062 127),Z6728,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4160,(R Z7639 u94 94),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1424,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1424,Z1424⟩,⟨(R (R Z2475 u40 40) u44 44),Z5998,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3224 u118 118),(R Z6879 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z746 79),Z4364,Z7850,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2655,Z6182,Z2655,Z2655⟩,⟨Z3359,(R Z7007 u118 118),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7044,(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4496,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1817,(R Z5330 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6244,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3674,Z7182,(R u65 Z225 65)⟩,⟨Z1096,(R (R Z4778 u20 20) u84 84),Z1096,Z1096⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5529,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6522 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3861,(R Z7423 u94 94),(R u1 Z423 1)⟩,⟨Z1308,(R Z5108 u106 106),Z1308,Z1308⟩,⟨Z2344,(R Z5771 u106 106),Z2344,Z2344⟩,⟨(R u108 Z3109 108),Z6755,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4224 u20 20) u84 84),(R Z7702 u94 94),(R u79 Z656 79)⟩,⟨(R Z1497 u94 94),(R (R Z5234 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),Z6056,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R Z6906 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z7074,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z4552,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1873 38),(R Z5355 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2772 38),Z6318,(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨Z268,Z3721,Z7226,Z268⟩,⟨(R u88 Z1216 88),Z4834,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2135,Z5572,Z2135,Z2135⟩,⟨Z2991,(R Z6622 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R Z482 u12 12),Z3885,Z7577,(R Z482 u12 12)⟩,⟨Z1343,(R Z5141 u106 106),Z1343,Z1343⟩,⟨Z2361,Z5869,Z2361,Z2361⟩,⟨(R u127 Z3151 127),Z6814,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,(R Z4266 u86 86),(R (R Z7732 u94 94) u118 118),Z695⟩,⟨Z1515,(R (R Z5256 u20 20) u84 84),Z1515,Z1515⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6104,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3272 63),Z6937,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,Z7112,(R u1 Z92 1)⟩,⟨Z961,(R Z4656 u106 106),Z961,Z961⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z5376 u86 86),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u127 Z2850 127),Z6418,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3765,(R Z7263 u118 118),(R u79 Z328 79)⟩,⟨Z1260,Z4897,Z1260,Z1260⟩,⟨(R u108 Z2218 108),Z5648,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3023 63),(R Z6710 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4040,Z7620,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1389,Z5189,Z1389,Z1389⟩,⟨(R (R Z2399 u102 102) u106 106),Z5962,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3194,(R Z6836 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z726 15),(R Z4306 u86 86),Z7812,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5274 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6148,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,Z6976,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3619,Z7149,(R (R Z165 u12 12) u20 20)⟩,⟨Z1064,Z4728,Z1064,Z1064⟩,⟨Z2029,Z5420,Z2029,Z2029⟩,⟨(R u49 Z2914 49),Z6470,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z380,Z3827,(R Z7292 u118 118),Z380⟩,⟨Z1292,(R Z5074 u86 86),Z1292,Z1292⟩,⟨Z2300,Z5709,Z2300,Z2300⟩,⟨Z3073,Z6732,Z3073,Z3073⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4176,Z7652,(R u108 (R u76 Z606 76) 108)⟩,⟨(R u76 Z1432 76),(R (R Z5208 u20 20) u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6014,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6883 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4400,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R (R Z5301 u20 20) u84 84),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R Z2670 u20 20),(R Z6190 u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3393,Z7013,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7051 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z794 79),Z4512,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1828,(R Z5335 u86 86),Z1828,Z1828⟩,⟨(R u113 Z2738 113),Z6264,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,Z7193,(R u65 Z233 65)⟩,⟨Z1141,(R (R Z4783 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2087,Z5538,Z2087,Z2087⟩,⟨Z2968,(R Z6532 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R Z7441 u94 94),(R u65 Z437 65)⟩,⟨Z1322,(R Z5120 u106 106),Z1322,Z1322⟩,⟨Z2349,Z5782,Z2349,Z2349⟩,⟨(R u108 Z3113 108),Z6761,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4234 u20 20) u84 84),(R Z7709 u94 94),(R u79 Z660 79)⟩,⟨Z1503,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6068,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z6913,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3536,Z7081,(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z911 u84 84) u86 86),Z4572,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u38 Z1881 38),(R Z5360 u86 86),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u63 Z2808 63),Z6338,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3735,Z7234,(R Z295 u102 102)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4855,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u34 Z2145 34),Z5587,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3002,Z6658,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z3982 u20 20) u84 84),(R Z7584 u94 94),(R u76 Z486 76)⟩,⟨Z1364,Z5149,Z1364,Z1364⟩,⟨(R u38 Z2365 38),Z5874,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3162 127),(R Z6818 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,(R Z4276 u86 86),(R Z7774 u118 118),Z704⟩,⟨Z1519,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1519,Z1519⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6118,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 Z3292 127),(R Z6944 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7117,(R u65 Z117 65)⟩,⟨(R Z966 u84 84),(R Z4672 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z5380 u86 86),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨Z2860,Z6436,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z3773,Z7269,(R u79 Z340 79)⟩,⟨Z1267,(R (R Z5059 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2235,(R Z5656 u106 106),Z2235,Z2235⟩,⟨(R u63 Z3037 63),Z6716,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4126 u86 86),(R Z7628 u118 118),(R u79 Z555 79)⟩,⟨Z1394,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5978,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3198,(R Z6854 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z731 15),Z4328,Z7816,(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),(R (R Z5286 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),(R Z6161 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,(R Z6983 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3637,Z7160,(R u76 Z176 76)⟩,⟨(R Z1072 u86 86),Z4756,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2064 104),Z5452,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2927 49),(R Z6488 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z390,Z3831,(R Z7321 u94 94),Z390⟩,⟨Z1296,(R Z5078 u86 86),Z1296,Z1296⟩,⟨Z2326,Z5716,Z2326,Z2326⟩,⟨(R Z3092 u44 44),(R Z6737 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R (R Z4190 u20 20) u84 84) u86 86),Z7664,(R u108 (R u76 Z610 76) 108)⟩,⟨(R Z1442 u84 84),(R (R Z5220 u20 20) u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6026,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3234 63),Z6888,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4420,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1770,(R (R Z5305 u20 20) u84 84),Z1770,Z1770⟩,⟨Z2678,Z6202,Z2678,Z2678⟩,⟨Z3399,Z7024,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,Z7033,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4452,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u33 33),(R (R Z5310 u20 20) u84 84),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2695 u84 84),Z6220,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z194,Z3649,Z7169,Z194⟩,⟨Z1083,Z4767,Z1083,Z1083⟩,⟨(R u104 Z2075 104),Z5510,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2940 113),(R Z6502 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3845,(R Z7368 u118 118),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1301,(R Z5086 u86 86),Z1301,Z1301⟩,⟨Z2331,Z5748,Z2331,Z2331⟩,⟨Z3099,Z6745,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4200 u20 20) u84 84),(R Z7683 u118 118),(R u15 Z622 15)⟩,⟨Z1490,(R (R Z5227 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6036,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),Z6897,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z7059,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4532,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 Z1852 108),(R Z5342 u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2750 u118 118),Z6292,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z247,Z3697,(R Z7216 u94 94),Z247⟩,⟨(R u88 Z1158 88),(R Z4797 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2107 u33 33),Z5550,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2981,Z6590,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z449 65),Z3878,Z7465,(R u65 Z449 65)⟩,⟨Z1334,(R Z5131 u106 106),Z1334,Z1334⟩,⟨Z2354,Z5788,Z2354,Z2354⟩,⟨Z3119,Z6784,Z3119,Z3119⟩⟩,⟨⟨Z688,(R (R Z4246 u20 20) u84 84),(R (R Z7721 u94 94) u118 118),Z688⟩,⟨Z1508,(R (R Z5246 u20 20) u84 84),Z1508,Z1508⟩,⟨(R u113 Z2540 113),Z6090,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),(R Z6921 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3559,Z7101,(R u65 Z67 65)⟩,⟨Z917,Z4628,Z917,Z917⟩,⟨(R Z1918 u102 102),(R (R Z5366 u86 86) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),Z6404,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z3758,(R Z7245 u94 94),Z300⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4864,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u34 Z2156 34),(R Z5601 u106 106),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3013,Z6672,Z3013,Z3013⟩⟩,⟨⟨(R u76 Z499 76),Z4008,(R Z7603 u118 118),(R u76 Z499 76)⟩,⟨Z1371,Z5155,Z1371,Z1371⟩,⟨Z2378,Z5890,Z2378,Z2378⟩,⟨Z3175,Z6826,Z3175,Z3175⟩⟩,⟨⟨Z715,(R Z4292 u86 86),(R Z7794 u118 118),Z715⟩,⟨Z1553,(R (R Z5266 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2594,(R Z6126 u94 94),Z2594,Z2594⟩,⟨(R u127 Z3298 127),Z6967,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3604,(R Z7125 u94 94),(R u65 Z129 65)⟩,⟨Z1038,Z4696,Z1038,Z1038⟩,⟨(R Z2002 u40 40),(R (R Z5402 u86 86) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6448,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3800,(R Z7281 u118 118),Z349⟩,⟨Z1285,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1285,Z1285⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5664,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u127 Z3056 127),Z6723,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4142,(R Z7634 u94 94),(R u108 (R u76 Z595 76) 108)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5988 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3203,(R Z6872 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),Z4352,Z7841,(R u79 Z743 79)⟩,⟨(R u88 Z1650 88),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2636 113),Z6168,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,(R (R Z6990 u94 94) u118 118),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7040,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4472,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1813,(R Z5327 u86 86),Z1813,Z1813⟩,⟨(R Z2699 u84 84),Z6230,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3668,Z7173,(R u1 Z213 1)⟩,⟨Z1093,(R (R Z4773 u20 20) u84 84),Z1093,Z1093⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5521,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6512 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R Z7412 u94 94),(R u1 Z414 1)⟩,⟨Z1305,Z5104,Z1305,Z1305⟩,⟨Z2341,Z5766,Z2341,Z2341⟩,⟨Z3106,Z6751,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4210 u20 20) u84 84),(R Z7687 u118 118),(R u79 Z646 79)⟩,⟨(R Z1494 u94 94),(R (R Z5231 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),Z6050,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),Z6901,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z7067,(R u1 Z38 1)⟩,⟨Z864,Z4540,Z864,Z864⟩,⟨(R u104 Z1863 104),(R Z5351 u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u38 Z2767 38),(R Z6307 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u38 Z263 38),Z3716,Z7223,(R u38 Z263 38)⟩,⟨Z1168,Z4816,Z1168,Z1168⟩,⟨(R Z2131 u106 106),(R Z5568 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2988,Z6616,Z2988,Z2988⟩⟩,⟨⟨Z478,Z3882,(R Z7486 u118 118),Z478⟩,⟨(R Z1339 u94 94),Z5137,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2358,(R Z5851 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3137 63),(R Z6807 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z692,(R Z4256 u86 86),(R Z7729 u94 94),Z692⟩,⟨Z1512,(R (R Z5252 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6098,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3269 63),Z6933,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R Z7107 u94 94),(R u1 Z89 1)⟩,⟨(R Z940 u20 20),Z4644,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,(R Z5371 u86 86),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6414,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3762,Z7259,(R u15 Z309 15)⟩,⟨Z1254,(R Z4888 u106 106),Z1254,Z1254⟩,⟨(R Z2212 u44 44),(R Z5634 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3017 u106 106),(R Z6702 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4028,(R Z7610 u118 118),(R u15 Z531 15)⟩,⟨Z1382,(R Z5176 u106 106),Z1382,Z1382⟩,⟨(R (R Z2396 u102 102) u106 106),Z5956,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3186,(R Z6831 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R Z721 u94 94),(R Z4300 u86 86),Z7805,(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5271 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6138,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,(R Z6971 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3616,Z7144,(R (R Z162 u12 12) u20 20)⟩,⟨Z1048,Z4712,Z1048,Z1048⟩,⟨(R u104 Z2009 104),(R Z5414 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6460,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3816,Z7289,(R (R Z376 u24 24) u40 40)⟩,⟨Z1289,(R (R Z5070 u20 20) u84 84),Z1289,Z1289⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5691 u106 106),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u127 Z3063 127),(R Z6729 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4164 u106 106),(R Z7640 u94 94),(R u76 Z602 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6000,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6880,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4374,(R Z7851 u118 118),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5298 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,Z6184,Z2664,Z2664⟩,⟨Z3366,Z7008,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7047,(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4500,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1818,(R Z5332 u86 86),Z1818,Z1818⟩,⟨(R u49 Z2713 49),Z6248,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,(R Z7186 u118 118),(R u65 Z226 65)⟩,⟨(R Z1099 u24 24),(R (R Z4780 u20 20) u84 84),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2083,Z5531,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R (R Z6526 u94 94) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R Z7432 u118 118),(R u1 Z426 1)⟩,⟨Z1316,Z5111,Z1316,Z1316⟩,⟨Z2345,(R Z5772 u106 106),Z2345,Z2345⟩,⟨Z3110,Z6756,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4225 u20 20) u84 84) u106 106),(R (R Z7703 u94 94) u118 118),(R u79 Z657 79)⟩,⟨Z1499,(R (R Z5235 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6058 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z6908,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3525,Z7078,(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z888 u20 20),Z4560,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u38 Z1874 38),(R (R Z5356 u86 86) u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 Z2773 38),Z6326,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z275,Z3722,(R Z7227 u94 94),Z275⟩,⟨(R u88 Z1217 88),Z4836,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u34 Z2141 34),Z5577,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2992,(R Z6624 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z483 u12 12),Z3886,(R Z7579 u94 94),(R Z483 u12 12)⟩,⟨Z1355,Z5144,Z1355,Z1355⟩,⟨(R u38 Z2362 38),Z5870,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3152 127),Z6815,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z696,(R Z4268 u86 86),Z7770,Z696⟩,⟨Z1516,(R (R Z5257 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u49 Z2548 49),Z6108,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),Z6940,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3587,Z7114,(R u1 Z104 1)⟩,⟨Z962,(R Z4660 u106 106),Z962,Z962⟩,⟨(R u38 Z1934 38),(R Z5377 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2852 127),Z6426,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3767,Z7264,(R u79 Z331 79)⟩,⟨Z1262,Z4899,Z1262,Z1262⟩,⟨(R u108 Z2219 108),Z5652,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3024 63),(R Z6712 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4044,(R Z7621 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1390,Z5192,Z1390,Z1390⟩,⟨(R (R Z2400 u102 102) u106 106),Z5964,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3195,(R (R Z6837 u94 94) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z727 15),(R Z4308 u86 86),(R Z7813 u118 118),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5275 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6154,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,Z6978,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3620,(R Z7150 u118 118),(R (R Z166 u12 12) u20 20)⟩,⟨Z1065,Z4732,Z1065,Z1065⟩,⟨(R u104 Z2061 104),Z5431,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2917 49),Z6472,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3828,(R Z7296 u94 94),(R u88 Z382 88)⟩,⟨Z1293,(R Z5075 u86 86),Z1293,Z1293⟩,⟨Z2318,(R Z5710 u106 106),Z2318,Z2318⟩,⟨Z3082,Z6733,Z3082,Z3082⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4180,Z7657,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1433,(R (R Z5212 u20 20) u84 84),Z1433,Z1433⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6018,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R (R Z3229 u94 94) u118 118),Z6884,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z751 79),Z4401,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 (R u34 Z1730 34) 38),(R (R Z5302 u20 20) u84 84),(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨(R Z2671 u20 20),(R Z6192 u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3394,(R Z7014 u118 118),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,Z7052,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4516,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 Z1834 34),(R Z5336 u86 86),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2739 113),Z6272,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3682,Z7198,(R u65 Z237 65)⟩,⟨Z1142,(R Z4786 u86 86),Z1142,Z1142⟩,⟨Z2089,Z5541,Z2089,Z2089⟩,⟨Z2971,Z6570,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R (R Z7442 u94 94) u118 118),(R u65 Z440 65)⟩,⟨Z1323,Z5125,Z1323,Z1323⟩,⟨(R u38 Z2350 38),Z5783,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u108 Z3114 108),(R Z6762 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z669,(R (R Z4238 u20 20) u84 84),(R (R Z7710 u94 94) u118 118),Z669⟩,⟨Z1504,(R (R Z5241 u20 20) u84 84),Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6070,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z6914,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,Z7095,(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4576,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1897 u33 33),(R Z5361 u86 86),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2811 63),(R Z6342 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3738,(R Z7236 u118 118),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4857,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2146,(R Z5591 u106 106),Z2146,Z2146⟩,⟨Z3004,Z6662,Z3004,Z3004⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z3984 u20 20) u84 84),(R Z7585 u94 94),(R u76 Z488 76)⟩,⟨Z1366,(R Z5150 u106 106),Z1366,Z1366⟩,⟨(R u38 Z2366 38),Z5875,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3163 127),Z6820,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z706,(R Z4282 u86 86),Z7786,Z706⟩,⟨Z1520,(R (R Z5262 u20 20) u84 84),Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z6120,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),Z6945,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,(R Z7119 u94 94),(R u65 Z118 65)⟩,⟨(R Z967 u84 84),Z4676,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1944 38),(R Z5381 u86 86),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2881 u24 24),Z6438,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3774,(R Z7270 u118 118),(R u79 Z341 79)⟩,⟨Z1268,(R (R Z5060 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2241,Z5658,Z2241,Z2241⟩,⟨(R u127 Z3045 127),Z6718,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4128 u86 86),Z7629,(R u79 Z556 79)⟩,⟨Z1395,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5980,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,Z6855,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z732 15),Z4332,(R Z7817 u118 118),(R u15 Z732 15)⟩,⟨Z1629,(R (R Z5287 u20 20) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6162 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3328,(R Z6984 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3639,(R Z7161 u118 118),(R u76 Z178 76)⟩,⟨(R Z1074 u86 86),Z4757,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2065 104),(R Z5457 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2929 49),Z6492,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3832,Z7331,(R u88 Z391 88)⟩,⟨Z1297,(R Z5080 u86 86),Z1297,Z1297⟩,⟨Z2327,(R Z5734 u106 106),Z2327,Z2327⟩,⟨(R Z3094 u44 44),Z6739,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R (R Z4192 u20 20) u84 84) u86 86),(R Z7665 u118 118),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1447,(R (R Z5222 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6028,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),Z6889,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z758,Z4428,Z758,Z758⟩,⟨Z1773,(R (R Z5306 u20 20) u84 84),Z1773,Z1773⟩,⟨Z2679,Z6204,Z2679,Z2679⟩,⟨Z3410,(R Z7025 u118 118),Z3410,Z3410⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35133 ok35133)
