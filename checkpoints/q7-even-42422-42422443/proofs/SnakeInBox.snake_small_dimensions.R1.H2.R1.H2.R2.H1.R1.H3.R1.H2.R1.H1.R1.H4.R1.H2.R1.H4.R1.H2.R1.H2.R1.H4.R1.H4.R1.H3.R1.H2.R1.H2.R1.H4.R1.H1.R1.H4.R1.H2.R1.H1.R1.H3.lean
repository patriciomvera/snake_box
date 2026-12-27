import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s22647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497396790) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 860280996443275272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510733439179) (lf 115460130095146) (lf 121510733439179) (lf 121510733439179)) (lf 1056833)) (node (node (lf 10268778629) (lf 1117010368419266646) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 1099000916034355242) (lf 1466419) (lf 1466419)) (node (lf 7986815079) (lf 1098993765584617528) (lf 7986815079) (lf 7986815079)) (lf 3506491)) (node (node (lf 1812111379) (lf 927825091356885016) (lf 1812111379) (lf 1812111379)) (node (lf 614467) (lf 738665110243147784) (lf 614467) (lf 614467)) (lf 16175194347) (lf 3277173)) (node (node (lf 1794203) (lf 117653516058668) (lf 1794203) (lf 1794203)) (node (lf 63227757764691) (lf 891794094777991188) (lf 63227757764691) (lf 63227757764691)) (lf 16577880279) (lf 981874339165716504))) (node (node (node (lf 1597579) (lf 113262784528442) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 1004393985764278284) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810645) (lf 557112) (lf 1810645) (lf 1810645)) (lf 3178765)) (node (node (lf 11476787339) (lf 9150269686876188377104) (lf 11476787339) (lf 11476787339)) (node (lf 2007189) (lf 15571083368) (lf 2007189) (lf 2007189)) (node (lf 66528037642281) (lf 9002956972751445442630) (lf 66528037642281) (lf 66528037642281)) (lf 3211591)) (node (node (lf 46730922074131) (lf 927825091357048856) (lf 46730922074131) (lf 46730922074131)) (node (lf 13893165191) (lf 9002956938666584981512) (lf 13893165191) (lf 13893165191)) (lf 132507192107241) (lf 3383707)) (node (node (lf 1810573) (lf 1080959575597252654) (lf 1810573) (lf 1810573)) (node (lf 8929188018558074372242) (lf 11006312484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141303956283625) (lf 927848736896958504))) (node (node (node (lf 10000375941) (lf 119859854393408) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 1062972117538930708) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1990885) (lf 16375513156) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 1155205) (lf 1080943082922672144) (lf 1155205) (lf 1155205)) (node (lf 1107989974220161190) (lf 14965932088) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16175145129) (lf 3473751)) (node (node (lf 1220741) (lf 1116985074618040360) (lf 1220741) (lf 1220741)) (node (lf 15772377291) (lf 9395798028) (lf 15772377291) (lf 15772377291)) (lf 16443662547) (lf 878297594512916496)) (node (node (lf 1564823) (lf 8043735279319965663286) (lf 1564823) (lf 1564823)) (node (lf 16443416787) (lf 90165322645540) (lf 16443416787) (lf 16443416787)) (lf 14020102025499227619420) (lf 113262784528428))) (node (node (node (lf 1122313) (lf 1080977171206242382) (lf 1122313) (lf 1122313)) (node (lf 1351139264859291684) (lf 12819152934) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 7047258181) (lf 129757136912476) (lf 7047258181) (lf 7047258181)) (lf 3440941)) (node (node (lf 44531361898505) (lf 954842294161932304) (lf 44531361898505) (lf 44531361898505)) (node (lf 11584834533905444192282) (lf 1062972121699680338) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 68727060930667) (lf 3178857)) (node (node (lf 14429905047) (lf 9150539916047970631720) (lf 14429905047) (lf 14429905047)) (node (lf 44535523139655) (lf 7748371182666264117268) (lf 44535523139655) (lf 44535523139655)) (lf 13724936103172250566740) (lf 89619862355984)) (node (node (lf 352291) (lf 8855392031758801862734) (lf 352291) (lf 352291)) (node (lf 14430134423) (lf 11140530214) (lf 14430134423) (lf 14430134423)) (lf 2023663) (lf 927837191689322542)))) (node (node (node (node (lf 155659) (lf 954870335600754742) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 122604673761288) (lf 127005338443943) (lf 127005338443943)) (node (lf 8191345281055680184474) (lf 134151828045866) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3187075)) (node (node (lf 11342585993) (lf 1117012567442522202) (lf 11342585993) (lf 11342585993)) (node (lf 16308953267) (lf 1564728) (lf 16308953267) (lf 16308953267)) (node (lf 6912794663) (lf 111056043720772) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 5570453523) (lf 83571205570584) (lf 5570453523) (lf 5570453523)) (node (lf 1728707) (lf 91268592222216) (lf 1728707) (lf 1728707)) (lf 16040943823) (lf 3375481)) (node (node (lf 1269909) (lf 1080977167783411756) (lf 1269909) (lf 1269909)) (node (lf 63227757748243) (lf 7748542319452104507412) (lf 63227757748243) (lf 63227757748243)) (lf 16577650871) (lf 1116999920173121560))) (node (node (node (lf 1409359877) (lf 119859854393402) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 122604942295052) (lf 57727112241161) (lf 57727112241161)) (node (lf 193522637176912) (lf 14093533240) (lf 193522637176912) (lf 193522637176912)) (lf 3375377)) (node (node (lf 13624500363) (lf 756683906530738192) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 16376389748) (lf 31339772796967) (lf 31339772796967)) (node (lf 13282196226605860044840) (lf 990907372917112912) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3293515)) (node (node (lf 10182981044251920580612) (lf 83571205734424) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15637995657) (lf 8707529812508821061644) (lf 15637995657) (lf 15637995657)) (lf 132507124990184) (lf 92369916026920)) (node (node (lf 270351) (lf 8043735274921919152174) (lf 270351) (lf 270351)) (node (lf 51132995625029) (lf 11006509092) (lf 51132995625029) (lf 51132995625029)) (lf 1153058410315284712) (lf 963877533915988008))) (node (node (node (lf 1105927) (lf 131954482479168) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 12819136548) (lf 32438747504683) (lf 32438747504683)) (node (lf 1990887) (lf 134153707094086) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 5301985295) (lf 819734301314039824) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558569) (lf 122609103093828) (lf 35737953558569) (lf 35737953558569)) (lf 7315742795) (lf 3490139)) (node (node (lf 3691192343) (lf 7822239234749645635624) (lf 3691192343) (lf 3691192343)) (node (lf 8634058124478159274122) (lf 129751768203276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846315731) (lf 107212047859728)) (node (node (lf 2214797329) (lf 136347495432250) (lf 2214797329) (lf 2214797329)) (node (lf 134704470319253) (lf 1062939679261229092) (lf 134704470319253) (lf 134704470319253)) (lf 1007735) (lf 117660831105068))) (node (node (node (lf 9739988966106397196292) (lf 113260637421646) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142112669538808283150) (lf 122606687125542) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7315693605) (lf 134156257230956) (lf 7315693605) (lf 7315693605)) (lf 3506479)) (node (node (lf 10035389081661512728588) (lf 756688303235072024) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 532543) (lf 5460866824533992112136) (lf 532543) (lf 532543)) (lf 13429788193594314408036) (lf 3342697)) (node (node (lf 10330428900450345598984) (lf 9150666016837537234984) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1071978770998051014) (lf 93468420816916) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712114389) (lf 89620398571544)) (node (node (lf 1400995) (lf 9150666037728258162766) (lf 1400995) (lf 1400995)) (node (lf 2040023) (lf 115459861659686) (lf 2040023) (lf 2040023)) (lf 1958079) (lf 954870335063883822)))) (node (node (node (node (lf 1204357) (lf 1080963977066709046) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 909832137216704520) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810525) (lf 11945836594) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 2885787659) (lf 131954482577520) (lf 2885787659) (lf 2885787659)) (node (lf 1466533) (lf 14966898758) (lf 1466533) (lf 1466533)) (node (lf 16040911047) (lf 120952453726276) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 14161191059) (lf 9150368770466037219352) (lf 14161191059) (lf 14161191059)) (node (lf 11953940565910645915652) (lf 9127362568) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040714415) (lf 3539321)) (node (node (lf 10805747853) (lf 1117024657037197356) (lf 10805747853) (lf 10805747853)) (node (lf 133605361361107) (lf 9003001981259928535060) (lf 133605361361107) (lf 133605361361107)) (lf 13872528070710259515496) (lf 878297596123529256))) (node (node (node (lf 2483134469) (lf 13087244346) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 1004393986301149204) (lf 57728185999369) (lf 57728185999369)) (node (lf 843877) (lf 16375513144) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 24740152582149) (lf 9150341744470226436112) (lf 24740152582149) (lf 24740152582149)) (node (lf 65424633258023) (lf 1004411580500721714) (lf 65424633258023) (lf 65424633258023)) (lf 16712016103) (lf 3539279)) (node (node (lf 10268876947) (lf 9150539907251877609496) (lf 10268876947) (lf 10268876947)) (node (lf 58829979639883) (lf 7748371178268217606156) (lf 58829979639883) (lf 58829979639883)) (lf 1990771) (lf 119857706909763)) (node (node (lf 1319063) (lf 100059853570102) (lf 1319063) (lf 1319063)) (node (lf 46734814781461) (lf 129753378816036) (lf 46734814781461) (lf 46734814781461)) (lf 8255332443) (lf 1116985077504344104))) (node (node (node (lf 9597689991) (lf 13087244352) (lf 9597689991) (lf 9597689991)) (node (lf 128654538793122) (lf 122606552907812) (lf 128654538793122) (lf 128654538793122)) (node (lf 1925315) (lf 15570108496) (lf 1925315) (lf 1925315)) (lf 3162407)) (node (node (lf 13892722831) (lf 1080943082922835984) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136297) (lf 129757338239044) (lf 66524279136297) (lf 66524279136297)) (lf 16846266603) (lf 3440993)) (node (node (lf 10268893331) (lf 1080956277062369320) (lf 10268893331) (lf 10268893331)) (node (lf 15906611341) (lf 945832893065232396) (lf 15906611341) (lf 15906611341)) (lf 68727597867123) (lf 954852740864573456)) (node (node (lf 270353) (lf 1080980466318344256) (lf 270353) (lf 270353)) (node (lf 1098999269653364884) (lf 9002956954059747770404) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2105595) (lf 136350381572140))) (node (node (node (lf 92918464454791) (lf 981901280086278228) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384971431) (lf 1044957720237375526) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906709733) (lf 1044932977064607794) (lf 15906709733) (lf 15906709733)) (lf 3277107)) (node (node (lf 88520417976457) (lf 7822176175558769311768) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564855) (lf 630578718380752904) (lf 1564855) (lf 1564855)) (lf 16175177957) (lf 3342701)) (node (node (lf 10268876937) (lf 927837185984806956) (lf 10268876937) (lf 10268876937)) (node (lf 8781650092016033906830) (lf 9932668948) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147479) (lf 878301993096364056)) (node (node (lf 88255274378863047984037892) (lf 9150666041026793046100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2039961) (lf 801731996895559718) (lf 2039961) (lf 2039961)) (lf 8658067569) (lf 981891932828155950)))) (node (node (node (node (lf 1204359) (lf 107214598537270) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1062954524547579912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8389369941) (lf 120958225186866) (lf 8389369941) (lf 8389369941)) (lf 3227913)) (node (node (lf 9597722763) (lf 6715299469142098378768) (lf 9597722763) (lf 9597722763)) (node (lf 16443138213) (lf 14966997074) (lf 16443138213) (lf 16443138213)) (node (lf 15503777959) (lf 1062977062656868420) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 14161240211) (lf 7822239225953552613400) (lf 14161240211) (lf 14161240211)) (node (lf 12027736546106338197510) (lf 127552476479496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 70926084186193) (lf 3391869)) (node (node (lf 1810593) (lf 7822239238048180518958) (lf 1810593) (lf 1810593)) (node (lf 120410953375891) (lf 765702101170208804) (lf 120410953375891) (lf 120410953375891)) (lf 13872528070710125199416) (lf 107213658472488))) (node (node (node (lf 4630814725) (lf 116561319460928) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 105013293023252) (lf 128104447385737) (lf 128104447385737)) (node (lf 942187) (lf 14093533252) (lf 942187) (lf 942187)) (lf 3326229)) (node (node (lf 9731940491) (lf 927820693310373904) (lf 9731940491) (lf 9731940491)) (node (lf 100617327796375) (lf 1099000916571226162) (lf 100617327796375) (lf 100617327796375)) (lf 16712016101) (lf 3424597)) (node (node (lf 10268876933) (lf 819747494782402600) (lf 10268876933) (lf 10268876933)) (node (lf 12175328519691862294538) (lf 93467883945996) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8255332403) (lf 878294295977984016)) (node (node (lf 1269911) (lf 954863182198341686) (lf 1269911) (lf 1269911)) (node (lf 64327672045589) (lf 7748434241857140441124) (lf 64327672045589) (lf 64327672045589)) (lf 68727732019293) (lf 107214597963820))) (node (node (node (lf 11208351879) (lf 963883583041880142) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 1004418176631062564) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929278100447367282850) (lf 127557442535506) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411)) (node (node (lf 13892706439) (lf 927820696397660176) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023577) (lf 1099000917913403462) (lf 66524816023577) (lf 66524816023577)) (lf 16040943787) (lf 3539297)) (node (node (lf 12282159251) (lf 8043708250025619996712) (lf 12282159251) (lf 12282159251)) (node (lf 129757137682572) (lf 9002956940865608237068) (lf 129757137682572) (lf 129757137682572)) (lf 66528306045013) (lf 981891930814890000)) (node (node (lf 10805780625) (lf 1117012562409111616) (lf 10805780625) (lf 10805780625)) (node (lf 1540295949585891350) (lf 93469628776486) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 2105535) (lf 95668450836526))) (node (node (node (lf 11342520455) (lf 116561319788628) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 14966669354) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15906676901) (lf 115454224400440) (lf 15906676901) (lf 15906676901)) (lf 3424567)) (node (node (lf 87970662170764) (lf 756688308603781144) (lf 87970662170764) (lf 87970662170764)) (node (lf 1441222253865320480) (lf 81372987424776) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 7584210991) (lf 3482023)) (node (node (lf 3959644171) (lf 1116992771199516716) (lf 3959644171) (lf 3959644171)) (node (lf 7583965201) (lf 127553281785876) (lf 7583965201) (lf 7583965201)) (lf 7986667575) (lf 107212584779800)) (node (node (lf 15369314469) (lf 1004384089891045384) (lf 15369314469) (lf 15369314469)) (node (lf 51133398212635) (lf 11408965674) (lf 51133398212635) (lf 51133398212635)) (lf 1056889) (lf 95668451377198))))) (node (node (node (node (node (lf 155653) (lf 107214598045750) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 12818907144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138003542139091) (lf 120957688315946) (lf 138003542139091) (lf 138003542139091)) (lf 17249018097)) (node (node (lf 11342520453) (lf 117660831416406) (lf 11342520453) (lf 11342520453)) (node (lf 11289920813158002606098) (lf 12819251250) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7047274567) (lf 1098999263142838328) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 3422724115) (lf 954846689523761176) (lf 3422724115) (lf 3422724115)) (node (lf 680003) (lf 7748371176069194350600) (lf 680003) (lf 680003)) (lf 16175194343) (lf 3309941)) (node (node (lf 14698111123) (lf 131948912050220) (lf 14698111123) (lf 14698111123)) (node (lf 47834460741651) (lf 81369229721620) (lf 47834460741651) (lf 47834460741651)) (lf 16577880247) (lf 981891931351760920))) (node (node (node (lf 7158066364012550996100) (lf 116561319460922) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 12818939916) (lf 57727112241189) (lf 57727112241189)) (node (lf 1827035) (lf 13288128568) (lf 1827035) (lf 1827035)) (lf 3244301)) (node (node (lf 13624270987) (lf 684626316519211024) (lf 13624270987) (lf 13624270987)) (node (lf 16443023509) (lf 15839256684) (lf 16443023509) (lf 16443023509)) (node (lf 13282196226605860044900) (lf 9003002008747719229510) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293511)) (node (node (lf 1243006692703223812) (lf 954846689523925016) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8486466157489704943750) (lf 6051198665889813790732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 141303419347177) (lf 3473791)) (node (node (lf 990879889287708812) (lf 1116988373153087534) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8929206032956583854226) (lf 11006410788) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 17249018101) (lf 954855490918711336))) (node (node (node (lf 11074117765) (lf 131948912050211) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580040) (lf 1099000914557960212) (lf 127554691580040) (lf 127554691580040)) (node (lf 1876163) (lf 13288210502) (lf 1876163) (lf 1876163)) (lf 3490079)) (node (node (lf 1171471) (lf 1116971880478507024) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 122609640030264) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16712016041) (lf 3490135)) (node (node (lf 14295408773) (lf 92367298592808) (lf 14295408773) (lf 14295408773)) (node (lf 14698504331) (lf 9395896332) (lf 14698504331) (lf 14698504331)) (lf 16443662515) (lf 819744752043212816)) (node (node (lf 1826967) (lf 9150539923744552026166) (lf 1826967) (lf 1826967)) (node (lf 14295916693) (lf 945846087204667428) (lf 14295916693) (lf 14295916693)) (lf 14020102025499227553884) (lf 116559171977260))) (node (node (node (lf 13745036271623) (lf 1080977173353726030) (lf 13745036271623) (lf 13745036271623)) (node (lf 1351139264859291660) (lf 14966636582) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7047258149) (lf 134155183489116) (lf 7047258149) (lf 7047258149)) (lf 3457325)) (node (node (lf 44531361882121) (lf 981863891926204432) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751532957909034) (lf 1098993770618060882) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 68727060930661) (lf 3211625)) (node (node (lf 1253401) (lf 954855488301465640) (lf 1253401) (lf 1253401)) (node (lf 12322920481182758551566) (lf 8707601874500905631764) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16712114419) (lf 107212048400400)) (node (node (lf 417827) (lf 9150539936938691559502) (lf 417827) (lf 417827)) (node (lf 14430036119) (lf 11140628518) (lf 14430036119) (lf 14430036119)) (lf 2023647) (lf 954858784151683107)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877534855512118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 122604673859592) (lf 100616656707719) (lf 100616656707719)) (node (lf 9224371956933029675162) (lf 801734195918815274) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3219847)) (node (node (lf 11342651529) (lf 119857707188314) (lf 11342651529) (lf 11342651529)) (node (lf 16308920467) (lf 1826872) (lf 16308920467) (lf 16308920467)) (node (lf 16040927463) (lf 990902974870536260) (lf 16040927463) (lf 16040927463)) (lf 3473729)) (node (node (lf 10134659219) (lf 6715398552731947221016) (lf 10134659219) (lf 10134659219)) (node (lf 1459221260487139394) (lf 93467615510536) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16040943791) (lf 3424633)) (node (node (lf 1269901) (lf 1117005965339246636) (lf 1269901) (lf 1269901)) (node (lf 63228026183699) (lf 945837291111841812) (lf 63228026183699) (lf 63228026183699)) (lf 9150697582724241866934) (lf 107212585271320))) (node (node (node (lf 2483101701) (lf 131952334995514) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 1004418175020449804) (lf 31338833158153) (lf 31338833158153)) (node (lf 193522637176864) (lf 14764703800) (lf 193522637176864) (lf 193522637176864)) (lf 3457297)) (node (node (lf 7453250302387237781643) (lf 7600815242275805528080) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796951) (lf 105015306289202) (lf 31339772796951) (lf 31339772796951)) (node (lf 13282196226605860028456) (lf 1098993765584617552) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359055)) (node (node (lf 1243039678052057092) (lf 8855364980474223640600) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1908873) (lf 90169349013516) (lf 1908873) (lf 1908873)) (lf 140753663541484) (lf 107214597963811)) (node (node (lf 221207) (lf 8855392014166615818286) (lf 221207) (lf 221207)) (node (lf 64327672045651) (lf 115459727441956) (lf 64327672045651) (lf 64327672045651)) (lf 2056315) (lf 981891932425502760))) (node (node (node (lf 2617319431) (lf 136350381572160) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 14966620196) (lf 58827831894059) (lf 58827831894059)) (node (lf 1892547) (lf 134153975529546) (lf 1892547) (lf 1892547)) (lf 3260709)) (node (node (lf 9731956875) (lf 9150404794865009737744) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558553) (lf 14965932100) (lf 35737953558553) (lf 35737953558553)) (lf 7315742763) (lf 3318163)) (node (node (lf 5838675991) (lf 9150404808059149271080) (lf 5838675991) (lf 5838675991)) (node (lf 15906611403) (lf 134149814779916) (lf 15906611403) (lf 15906611403)) (lf 16846315699) (lf 89619861864464)) (node (node (lf 4362346521) (lf 954876376337989696) (lf 4362346521) (lf 4362346521)) (node (lf 16443482325) (lf 1098968476817063972) (lf 16443482325) (lf 16443482325)) (lf 1007727) (lf 119857706909740))) (node (node (node (lf 9740061023700435124228) (lf 113262784905294) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594852366) (lf 1004411579695415334) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852564549) (lf 97861098733618) (lf 7852564549) (lf 7852564549)) (lf 3522863)) (node (node (lf 10035389081661512728584) (lf 6715371531134182948888) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 516155) (lf 6051162634893771505672) (lf 516155) (lf 516155)) (lf 13429734148749317144620) (lf 3178861)) (node (node (lf 10268893333) (lf 1080956277868068904) (lf 10268893333) (lf 10268893333)) (node (lf 999912930287337614) (lf 8707628896098669903892) (lf 999912930287337614) (lf 999912930287337614)) (lf 1117027414004498644) (lf 107212584615960)) (node (node (lf 1466531) (lf 1080977168588996686) (lf 1466531) (lf 1466531)) (node (lf 1761433) (lf 127554489745446) (lf 1761433) (lf 1761433)) (lf 9445859000902036996286) (lf 963865988708352046)))) (node (node (node (node (lf 1335429) (lf 1080971125167358006) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 1004413776705437704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241869909) (lf 11945934898) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 5033271307) (lf 136352529088632) (lf 5033271307) (lf 5033271307)) (node (lf 1466517) (lf 14966931530) (lf 1466517) (lf 1466517)) (node (lf 16040911015) (lf 134148203872324) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 12013723795) (lf 819738698957897752) (lf 12013723795) (lf 12013723795)) (node (lf 11953940565910645915652) (lf 9127460872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8855513644349823500462) (lf 3187075)) (node (node (lf 1319061) (lf 131949717749804) (lf 1319061) (lf 1319061)) (node (lf 120410819158163) (lf 91270471270436) (lf 120410819158163) (lf 120410819158163)) (lf 13872528070710259515448) (lf 819747502097350696))) (node (node (node (lf 4630618117) (lf 113260637044800) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 12819005460) (lf 92919941079177) (lf 92919941079177)) (node (lf 942181) (lf 13288128580) (lf 942181) (lf 942181)) (lf 3195157)) (node (node (lf 1206973497100812292) (lf 783705503087034384) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 65424633258007) (lf 1004418177570586674) (lf 65424633258007) (lf 65424633258007)) (lf 15638257833) (lf 3211601)) (node (node (lf 1220755) (lf 954846692208443416) (lf 1220755) (lf 1220755)) (node (lf 50033081278475) (lf 91268860657676) (lf 50033081278475) (lf 50033081278475)) (lf 7852679251) (lf 10939760707)) (node (node (lf 1319055) (lf 954863182198292534) (lf 1319055) (lf 1319055)) (node (lf 64327135158293) (lf 134151425392676) (lf 64327135158293) (lf 64327135158293)) (lf 8255135803) (lf 92369916493864))) (node (node (node (lf 10134560903) (lf 954876381639639118) (lf 10134560903) (lf 10134560903)) (node (lf 128654337392778) (lf 1004411579561197604) (lf 128654337392778) (lf 128654337392778)) (node (lf 1925283) (lf 15838576720) (lf 1925283) (lf 1925283)) (lf 3211559)) (node (node (lf 11745222795) (lf 1116971880478670864) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 134153237332036) (lf 66524279136281) (lf 66524279136281)) (lf 15906726091) (lf 3473761)) (node (node (lf 10268893319) (lf 1116985074618204200) (lf 10268893319) (lf 10268893319)) (node (lf 15839494346) (lf 1062926485121695756) (lf 15839494346) (lf 15839494346)) (lf 68727329415253) (lf 954870333050617872)) (node (node (lf 532513) (lf 1117009263874179136) (lf 532513) (lf 532513)) (node (lf 1761367) (lf 8707908128071660404772) (lf 1761367) (lf 1761367)) (lf 2105591) (lf 136352529055788))) (node (node (node (lf 9731907719) (lf 1080980469741125716) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971407) (lf 1062972118746890278) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443580645) (lf 8560235103986494619698) (lf 16443580645) (lf 16443580645)) (lf 3309875)) (node (node (lf 720655664502898824) (lf 8043537104443686584344) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1564847) (lf 630578719186059272) (lf 1564847) (lf 1564847)) (lf 131957302051044) (lf 3285391)) (node (node (lf 10805780617) (lf 954858784151683116) (lf 10805780617) (lf 10805780617)) (node (lf 7583965263) (lf 9932767252) (lf 7583965263) (lf 7583965263)) (lf 8121147447) (lf 89620398686232)) (node (node (lf 10773348921001831055364) (lf 1080980467123880020) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 136353804877976) (lf 8560090982201348735014) (lf 136353804877976) (lf 136353804877976)) (lf 1056893) (lf 1080971124630487086)))) (node (node (node (node (lf 1335431) (lf 10939269178) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1099000913752653832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832853205) (lf 127555295051826) (lf 14832853205) (lf 14832853205)) (lf 3260681)) (node (node (lf 10403029131) (lf 684626312492679184) (lf 10403029131) (lf 10403029131)) (node (lf 16443138197) (lf 14765514844) (lf 16443138197) (lf 16443138197)) (node (lf 9076870068535266164902) (lf 1099005860212703300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509)) (node (node (lf 14161436819) (lf 9150404799263056248856) (lf 14161436819) (lf 14161436819)) (node (lf 12027736550504384708614) (lf 129751499767816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 111225898279995991999184976) (lf 3416479)) (node (node (lf 1220749) (lf 9150404811357684154414) (lf 1220749) (lf 1220749)) (node (lf 133605092909203) (lf 7748398213060121411620) (lf 133605092909203) (lf 133605092909203)) (lf 136905775554793) (lf 92369916002344))) (node (node (node (lf 9463472261) (lf 117658683621440) (lf 9463472261) (lf 9463472261)) (node (lf 92919873962120) (lf 122605479067668) (lf 92919873962120) (lf 92919873962120)) (node (lf 106994141370981130044981282) (lf 14764703812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375385)) (node (node (lf 9731940491) (lf 954842291477250064) (lf 9731940491) (lf 9731940491)) (node (lf 135801968418983) (lf 14965833784) (lf 135801968418983) (lf 135801968418983)) (lf 15638241449) (lf 3359063)) (node (node (lf 1253525) (lf 92363272060968) (lf 1253525) (lf 1253525)) (node (lf 14698537163) (lf 765688907030675468) (lf 14698537163) (lf 14698537163)) (lf 7718199347) (lf 89619861700624)) (node (node (lf 1269903) (lf 1116992771199598646) (lf 1269903) (lf 1269903)) (node (lf 64327135043605) (lf 8117369123332002562084) (lf 64327135043605) (lf 64327135043605)) (lf 68727329366109) (lf 13086703660))) (node (node (node (lf 13355835527) (lf 981897979403911246) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 1004423674189283364) (lf 59926403964941) (lf 59926403964941)) (node (lf 1876069) (lf 129756465823826) (lf 1876069) (lf 1876069)) (lf 3309867)) (node (node (lf 13892968591) (lf 8043735258429244735504) (lf 13892968591) (lf 13892968591)) (node (lf 66524279021593) (lf 1004423676739420234) (lf 66524279021593) (lf 66524279021593)) (lf 16846250155) (lf 3162467)) (node (node (lf 14429642899) (lf 8855364989270316662824) (lf 14429642899) (lf 14429642899)) (node (lf 129757137682572) (lf 6272631656766815633428) (lf 129757137682572) (lf 129757137682572)) (lf 13724936103172250681428) (lf 1080953530431176720)) (node (node (lf 1335331) (lf 1117024657037197376) (lf 1335331) (lf 1335331)) (node (lf 1540295949585793046) (lf 6567806593440074252326) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 2056439) (lf 107214061125678))) (node (node (node (lf 92918464454789) (lf 981902377450422358) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260750) (lf 122606955462698) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443547813) (lf 120952453627960) (lf 16443547813) (lf 16443547813)) (lf 3506487)) (node (node (lf 87970662170760) (lf 783709901133545496) (lf 87970662170760) (lf 87970662170760)) (node (lf 1597507) (lf 666607515399782408) (lf 1597507) (lf 1597507)) (lf 7449960495) (lf 3506545)) (node (node (lf 6107389979) (lf 100063880069164) (lf 6107389979) (lf 6107389979)) (node (lf 1513271052884099088) (lf 129752305074196) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16712130803) (lf 927848735823216664)) (node (node (lf 1026913085091496068) (lf 860277697908342792) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 50033349713947) (lf 11409063978) (lf 50033349713947) (lf 50033349713947)) (lf 8658034753) (lf 107214061666350))))) (node (node (node (node (node (lf 90119) (lf 927841589735833654) (lf 90119) (lf 90119)) (node (lf 100617059377319) (lf 14966390792) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510733439131) (lf 127554758180906) (lf 121510733439131) (lf 121510733439131)) (lf 17249009904)) (node (node (lf 92919001391241) (lf 1080983770423492698) (lf 92919001391241) (lf 92919001391241)) (node (lf 11289920815357025861650) (lf 14966734898) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7047274535) (lf 945864778902454340) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 5570207763) (lf 1080947480969183256) (lf 5570207763) (lf 5570207763)) (node (lf 1630403) (lf 8117306057544056471560) (lf 1630403) (lf 1630403)) (lf 16175194319) (lf 3342709)) (node (node (lf 14698111115) (lf 136347495432236) (lf 14698111115) (lf 14698111115)) (node (lf 63228026216531) (lf 7748524305053594992660) (lf 63228026216531) (lf 63228026216531)) (lf 16577781975) (lf 1080953530968047640))) (node (node (node (lf 1089541) (lf 117660831105082) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 14966423564) (lf 31338833174537) (lf 31338833174537)) (node (lf 1827031) (lf 13556596792) (lf 1827031) (lf 1827031)) (lf 3293453)) (node (node (lf 11476885643) (lf 756683905188560912) (lf 11476885643) (lf 11476885643)) (node (lf 134152365310100) (lf 15839518828) (lf 134152365310100) (lf 134152365310100)) (node (lf 13282160193960349040680) (lf 8117513259410799607882) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162443)) (node (node (lf 10182981044251920580612) (lf 1080947480969347096) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1908935) (lf 6272559594774731063308) (lf 1908935) (lf 1908935)) (lf 1153054011731837160) (lf 3506559)) (node (node (lf 270363) (lf 7822347324439237607470) (lf 270363) (lf 270363)) (node (lf 8929206034056095482002) (lf 108862657576996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712114409) (lf 954870334661230632))) (node (node (node (lf 11074183301) (lf 131952334995520) (lf 11074183301) (lf 11074183301)) (node (lf 127554691563656) (lf 1004393987374891044) (lf 127554691563656) (lf 127554691563656)) (node (lf 1876131) (lf 127556637229126) (lf 1876131) (lf 1876131)) (lf 3522847)) (node (node (lf 3154255887) (lf 79173159059472) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220062870) (lf 129757338239032) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 9150666052579048063144) (lf 3359067)) (node (node (lf 1745045) (lf 7822203205952626606120) (lf 1745045) (lf 1745045)) (node (lf 15772246155) (lf 120955675049996) (lf 15772246155) (lf 15772246155)) (lf 16577880275) (lf 878301992559493136)) (node (node (lf 1564815) (lf 954863184882860086) (lf 1564815) (lf 1564815)) (node (lf 134705007206611) (lf 945846087204765732) (lf 134705007206611) (lf 134705007206611)) (lf 1056887) (lf 116561319460908))) (node (node (node (lf 13745036271621) (lf 1117005968225271886) (lf 13745036271621) (lf 13745036271621)) (node (lf 1351139264859242508) (lf 1004400584578973734) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 7852630117) (lf 129757942218856) (lf 7852630117) (lf 7852630117)) (lf 3359023)) (node (node (lf 10035172900632860393480) (lf 9150666003643397701648) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957909018) (lf 1099000918718709842) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 68727060930605) (lf 3260777)) (node (node (lf 31337759285257) (lf 8855401018067335692328) (lf 31337759285257) (lf 31337759285257)) (node (lf 12322920481182758518798) (lf 9002749779680795328532) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16443662549) (lf 756694357796782104)) (node (node (lf 1351843) (lf 954876379022393422) (lf 1351843) (lf 1351843)) (node (lf 9076798001593970114710) (lf 108862791794726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023615) (lf 954858789453594670)))) (node (node (node (node (lf 1106053) (lf 981884785264377910) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 891817738707189768) (lf 127005875314855) (lf 127005875314855)) (node (lf 9224371956933029609626) (lf 990885382684442666) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3285391)) (node (node (lf 6198790635083801870468) (lf 119859854671962) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 133602945163411) (lf 1564740) (lf 133602945163411) (lf 133602945163411)) (node (lf 16577798375) (lf 1098989367538040900) (lf 16577798375) (lf 16577798375)) (lf 3506497)) (node (node (lf 10403094675) (lf 783709902341521432) (lf 10403094675) (lf 10403094675)) (node (lf 1459212463387459588) (lf 97865662087176) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16040911055) (lf 3449251)) (node (node (lf 14832328845) (lf 1080980466318344236) (lf 14832328845) (lf 14832328845)) (node (lf 102158438020455122562727954) (lf 1098959680724140052) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2039929) (lf 92369915838504))) (node (node (node (lf 4630585349) (lf 131954482479162) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 1099000914021089292) (lf 57728185999397) (lf 57728185999397)) (node (lf 1585337443753263136) (lf 15570108472) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3490065)) (node (node (lf 1155085) (lf 7822176171160722800656) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 122607492333618) (lf 31339772698647) (lf 31339772698647)) (node (lf 136905372803303) (lf 9003002015344788996178) (lf 136905372803303) (lf 136905372803303)) (lf 3457359)) (node (node (lf 1243039678253408260) (lf 9150512885654113337368) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 15570878600) (lf 738667308461096972) (lf 15570878600) (lf 15570878600)) (lf 140753663541480) (lf 13086752803)) (node (node (lf 10551816850932691550222) (lf 9150539919346505515054) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 51132995624981) (lf 120957285662756) (lf 51132995624981) (lf 51132995624981)) (lf 8389615707) (lf 1080956280485314600))) (node (node (node (lf 4764803079) (lf 136352529055808) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 1004400584444756004) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1892515) (lf 14093533264) (lf 1892515) (lf 1892515)) (lf 3309861)) (node (node (lf 9731956871) (lf 927820693310537744) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 122609640030276) (lf 66524816023607) (lf 66524816023607)) (lf 7181262891) (lf 3375457)) (node (node (lf 5838659603) (lf 927833887450071080) (lf 5838659603) (lf 5838659603)) (node (lf 14832722061) (lf 76970377805836) (lf 14832722061) (lf 14832722061)) (lf 16309182643) (lf 107212047908880)) (node (node (lf 270361) (lf 1080977167783411776) (lf 270361) (lf 270361)) (node (lf 14832803989) (lf 9002902910864219226148) (lf 14832803989) (lf 14832803989)) (lf 974959) (lf 119859854393388))) (node (node (node (lf 9740061028098481635332) (lf 963886881576763476) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594819598) (lf 1004413778718703654) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852564517) (lf 945853783786061874) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 10035389081661512712200) (lf 756688304577249304) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 516151) (lf 76974940848136) (lf 516151) (lf 516151)) (lf 13429788191944845590572) (lf 3244397)) (node (node (lf 10268893321) (lf 1116985074887098408) (lf 10268893321) (lf 10268893321)) (node (lf 1071978770998050958) (lf 97866467393556) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2023543) (lf 783715955561054232)) (node (node (lf 1351717) (lf 8855401042256591503444) (lf 1351717) (lf 1351717)) (node (lf 2040021) (lf 129753513033766) (lf 2040021) (lf 2040021)) (lf 2105473) (lf 963877534318641198)))) (node (node (node (node (lf 1597573) (lf 1116999922186387510) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 105012487913480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8389369947) (lf 11946033202) (lf 8389369947) (lf 8389369947)) (lf 3178761)) (node (node (lf 2885902347) (lf 6198790635077291409424) (lf 2885902347) (lf 2885902347)) (node (lf 2007219) (lf 1826896) (lf 2007219) (lf 2007219)) (node (lf 16577781959) (lf 1098993765584617540) (lf 16577781959) (lf 16577781959)) (lf 3195205)) (node (node (lf 14161207443) (lf 819738699360550936) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 115457848393736) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 3219847)) (node (node (lf 1319053) (lf 136347764326444) (lf 1319053) (lf 1319053)) (node (lf 133604958691475) (lf 6567788577942053109796) (lf 133604958691475) (lf 133604958691475)) (lf 13872496543863466164280) (lf 878301994170105896))) (node (node (node (lf 2483200005) (lf 113262784528448) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 14966489108) (lf 128104447402149) (lf 128104447402149)) (node (lf 876647) (lf 13556596804) (lf 876647) (lf 876647)) (lf 3277077)) (node (node (lf 9887652990688889487364) (lf 819734300642869264) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407855638) (lf 1004423675128807474) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 136905372803301) (lf 3244369)) (node (node (lf 14295408787) (lf 9150666008041444212760) (lf 14295408787) (lf 14295408787)) (node (lf 58829174300683) (lf 747674507715854348) (lf 58829174300683) (lf 58829174300683)) (lf 7852679219) (lf 878285499884830736)) (node (node (lf 1564833) (lf 1116992771199549494) (lf 1564833) (lf 1564833)) (node (lf 64327672045637) (lf 801730897383931940) (lf 64327672045637) (lf 64327672045637)) (lf 16846315739) (lf 107213659013160))) (node (node (node (lf 11208302727) (lf 954876383787122766) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981793255562) (lf 1004413778584485924) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1990851) (lf 16375513168) (lf 1990851) (lf 1990851)) (lf 3309863)) (node (node (lf 13892706443) (lf 7822347307946563190800) (lf 13892706443) (lf 13892706443)) (node (lf 35737953443865) (lf 134155384815684) (lf 35737953443865) (lf 35737953443865)) (lf 15906726059) (lf 3490145)) (node (node (lf 12282175639) (lf 92367298756648) (lf 12282175639) (lf 12282175639)) (node (lf 14765605004) (lf 1098955282677530636) (lf 14765605004) (lf 14765605004)) (lf 68727597867109) (lf 963877532305375248)) (node (node (lf 1319065) (lf 116556554731584) (lf 1319065) (lf 1319065)) (node (lf 1540295949585891398) (lf 9003056033251550101540) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 2105583) (lf 10939760684))) (node (node (node (lf 92919001325703) (lf 1080980471888609364) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384938639) (lf 1099000915765919782) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638241445) (lf 8560280139982768406578) (lf 15638241445) (lf 15638241445)) (lf 3326259)) (node (node (lf 720655664502898824) (lf 8855193843688383250456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1441187619047669792) (lf 9002641686692668473352) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 1957999) (lf 3375473)) (node (node (lf 720660063086346376) (lf 100059853537324) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5436465169) (lf 115458653700116) (lf 5436465169) (lf 5436465169)) (lf 7986896983) (lf 107212584730648)) (node (node (lf 10773348923200854310916) (lf 1117009264142909524) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51133398278219) (lf 9002902911963730853926) (lf 51133398278219) (lf 51133398278219)) (lf 8658067521) (lf 1116988376039227438)))) (node (node (node (node (lf 1597575) (lf 13086752826) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1004384090159480844) (lf 1384489) (lf 1384489)) (node (lf 14832853205) (lf 129754318340146) (lf 14832853205) (lf 14832853205)) (lf 3293449)) (node (node (lf 11476770955) (lf 7600743184681767469072) (lf 11476770955) (lf 11476770955)) (node (lf 1351829) (lf 14967079004) (lf 1351829) (lf 1351829)) (node (lf 1908841) (lf 1099008059235991620) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 7748434236364146507923) (lf 83567179153432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14430101703) (lf 134149546344456) (lf 14430101703) (lf 14430101703)) (lf 13577380161132323242064) (lf 3506557)) (node (node (lf 14832279693) (lf 954858784151830574) (lf 14832279693) (lf 14832279693)) (node (lf 8929206034056162730178) (lf 8117333094534983532580) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16712130805) (lf 107213658521640))) (node (node (node (lf 10000343173) (lf 117660831105088) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580068) (lf 122605479165972) (lf 127554691580068) (lf 127554691580068)) (node (lf 1892581) (lf 15570108484) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 1155211) (lf 963849490866208784) (lf 1155211) (lf 1155211)) (node (lf 135801968320663) (lf 122608834625592) (lf 135801968320663) (lf 135801968320663)) (lf 16712081641) (lf 3408215)) (node (node (lf 14295441557) (lf 927833887449907240) (lf 14295441557) (lf 14295441557)) (node (lf 15772278987) (lf 97865930522636) (lf 15772278987) (lf 15772278987)) (lf 16577896691) (lf 107212047745040)) (node (node (lf 1826971) (lf 100063880151094) (lf 1826971) (lf 1826971)) (node (lf 12544200348022960848916) (lf 8560090981101837107236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 114852675792889672658419804) (lf 10939269164))) (node (node (node (lf 11208417415) (lf 981897981551394894) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 1062972118612672548) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315726437) (lf 134154512400466) (lf 7315726437) (lf 7315726437)) (lf 3375405)) (node (node (lf 7600842263877932630150) (lf 8855391997673941401616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439015923739) (lf 1099000918181838922) (lf 32439015923739) (lf 32439015923739)) (lf 15772246187) (lf 3309923)) (node (node (lf 12282159239) (lf 9150512894450206359592) (lf 12282159239) (lf 12282159239)) (node (lf 15839494284) (lf 90169885884436) (lf 15839494284) (lf 15839494284)) (lf 13724918087124272316500) (lf 1080971122617221136)) (node (node (lf 303139) (lf 136347764326464) (lf 303139) (lf 303139)) (node (lf 14430134471) (lf 765703199876530214) (lf 14430134471) (lf 14430134471)) (lf 2056431) (lf 95668450885678))) (node (node (node (lf 9731907717) (lf 981902379597906006) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664227982) (lf 122606955561002) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1892455) (lf 134148203774008) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 87970662154376) (lf 819738698689380376) (lf 87970662154376) (lf 87970662154376)) (node (lf 565315) (lf 666607516205088776) (lf 565315) (lf 565315)) (lf 7449927727) (lf 3539313)) (node (node (lf 1269907) (lf 113254932676652) (lf 1269907) (lf 1269907)) (node (lf 1728595) (lf 134150351650836) (lf 1728595) (lf 1728595)) (lf 16712130791) (lf 963859940656201752)) (node (node (lf 1368103) (lf 1004392885984198664) (lf 1368103) (lf 1368103)) (node (lf 12765696388745191374874) (lf 108863060230186) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1056881) (lf 100066497347638))))) (node (node (node (node (node (lf 155655) (lf 927848737836482614) (lf 155655) (lf 155655)) (node (lf 96218610196615) (lf 1004400582565707784) (lf 96218610196615) (lf 96218610196615)) (node (lf 9224371956933029675210) (lf 129753781469226) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162371)) (node (node (lf 10268844169) (lf 1117012565295038554) (lf 10268844169) (lf 10268844169)) (node (lf 12282388627) (lf 516152) (lf 12282388627) (lf 12282388627)) (node (lf 7986798631) (lf 1098987168514752580) (lf 7986798631) (lf 7986798631)) (lf 3408193)) (node (node (lf 5570256915) (lf 1116976278525018136) (lf 5570256915) (lf 5570256915)) (node (lf 1663171) (lf 9002749773083725561864) (lf 1663171) (lf 1663171)) (lf 16175194287) (lf 3252619)) (node (node (lf 10403094669) (lf 8322023468) (lf 10403094669) (lf 10403094669)) (node (lf 50033618214931) (lf 9002902902068126203924) (lf 50033618214931) (lf 50033618214931)) (lf 16577781943) (lf 1080971123154092056))) (node (node (node (lf 872488965) (lf 119857706909754) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 122604942196748) (lf 57728185999399) (lf 57728185999399)) (node (lf 1827023) (lf 655416) (lf 1827023) (lf 1827023)) (lf 3326221)) (node (node (lf 13624369291) (lf 6715371526736136437776) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 16376127604) (lf 1499191) (lf 1499191)) (node (lf 13282196222757368004648) (lf 9003002010946742485066) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195211)) (node (node (lf 1243039678253408274) (lf 1116976278525181976) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1630345) (lf 81373255860236) (lf 1630345) (lf 1630345)) (lf 1153054011731837160) (lf 3539327)) (node (node (lf 270359) (lf 7896161322331974303790) (lf 270359) (lf 270359)) (node (lf 1744981) (lf 111061680865316) (lf 1744981) (lf 1744981)) (lf 17249018089) (lf 963862690173468712))) (node (node (node (lf 738671712145571973) (lf 131948912074816) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1400875) (lf 1004396186398179364) (lf 1400875) (lf 1400875)) (node (lf 1925351) (lf 129755660517446) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 5301739535) (lf 7822203192758487072784) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 122608834625604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925227) (lf 3391835)) (node (node (lf 1237015) (lf 819747495453573160) (lf 1237015) (lf 1237015)) (node (lf 129206509461643) (lf 127552744914956) (lf 129206509461643) (lf 129206509461643)) (lf 16577880243) (lf 89619861815312)) (node (node (lf 8191210140627507527822) (lf 8855401025763917086774) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 121510330785941) (lf 1044925280483311652) (lf 121510330785941) (lf 121510330785941)) (lf 1056879) (lf 117658683621420))) (node (node (node (lf 22541666230281) (lf 1117005970372755534) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 122606687027238) (lf 1433647) (lf 1433647)) (node (lf 7315693637) (lf 134155988795496) (lf 7315693637) (lf 7315693637)) (lf 3457327)) (node (node (lf 10035389073414974177288) (lf 1080943083728535568) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11585104751532957843482) (lf 1099008066416705644) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 68726792429613) (lf 3309929)) (node (node (lf 10330428900450345598996) (lf 9150566937645734903848) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 113813078204559) (lf 91269397528596) (lf 113813078204559) (lf 113813078204559)) (lf 16712114405) (lf 878294296514854936)) (node (node (lf 1368227) (lf 981897976786665550) (lf 1368227) (lf 1368227)) (node (lf 1761493) (lf 11140726822) (lf 1761493) (lf 1761493)) (lf 1958111) (lf 954858784151855150)))) (node (node (node (node (lf 1138821) (lf 981891933365026870) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 1004411577682149384) (lf 100617059360903) (lf 100617059360903)) (node (lf 9224371956382669815962) (lf 1062942977796112426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293443)) (node (node (lf 1138699) (lf 1117024662070427760) (lf 1138699) (lf 1138699)) (node (lf 1089971177395601554) (lf 1826884) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15638257831) (lf 115454224498756) (lf 15638257831) (lf 15638257831)) (lf 3522881)) (node (node (lf 12013707411) (lf 7822203197156533583896) (lf 12013707411) (lf 12013707411)) (node (lf 1459221259480481796) (lf 9127264264) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16040911023) (lf 3506553)) (node (node (lf 1810587) (lf 1080981565829988396) (lf 1810587) (lf 1810587)) (node (lf 120410953392339) (lf 9002956945263654748180) (lf 120410953392339) (lf 120410953392339)) (lf 66528306077753) (lf 107213658357800))) (node (node (node (lf 1409392645) (lf 10939760698) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 1004392886789505044) (lf 57727112224777) (lf 57727112224777)) (node (lf 193522637078560) (lf 15838576696) (lf 193522637078560) (lf 193522637078560)) (lf 3522833)) (node (node (lf 24740152582155) (lf 8855193839290336739344) (lf 24740152582155) (lf 24740152582155)) (node (lf 30239992635415) (lf 122607492431922) (lf 30239992635415) (lf 30239992635415)) (lf 16175145191) (lf 3490127)) (node (node (lf 10268876947) (lf 8855392002071987912728) (lf 10268876947) (lf 10268876947)) (node (lf 1663051) (lf 738667309266403340) (lf 1663051) (lf 1663051)) (lf 140753663525096) (lf 113260637044803)) (node (node (lf 1319067) (lf 954858786836348974) (lf 1319067) (lf 1319067)) (node (lf 64327135158341) (lf 127554355527716) (lf 64327135158341) (lf 64327135158341)) (lf 8389615675) (lf 1080971124227833896))) (node (node (node (lf 4765048839) (lf 10939760704) (lf 4765048839) (lf 4765048839)) (node (lf 95668988559498) (lf 122606552809508) (lf 95668988559498) (lf 95668988559498)) (node (lf 1990891) (lf 14764703824) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 11745239183) (lf 954842291477413904) (lf 11745239183) (lf 11745239183)) (node (lf 31339772715033) (lf 122610311200836) (lf 31339772715033) (lf 31339772715033)) (lf 16040960235) (lf 3408225)) (node (node (lf 5838921751) (lf 954855485616947240) (lf 5838921751) (lf 5838921751)) (node (lf 15906463885) (lf 1044912086343680012) (lf 15906463885) (lf 15906463885)) (lf 2007157) (lf 927831143100301328)) (node (node (lf 4362346513) (lf 1117005965339246656) (lf 4362346513) (lf 4362346513)) (node (lf 16443416725) (lf 8707809048879858073636) (lf 16443416725) (lf 16443416725)) (lf 14093889000144529899582) (lf 131952334995500))) (node (node (node (lf 9740061028098951421956) (lf 981901277938794580) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 96218744414351) (lf 1004418176765280294) (lf 96218744414351) (lf 96218744414351)) (node (lf 6778560549) (lf 990889780730855474) (lf 6778560549) (lf 6778560549)) (lf 3195187)) (node (node (lf 79724190736521) (lf 7600815246673852039192) (lf 79724190736521) (lf 79724190736521)) (node (lf 516143) (lf 6567671468958578475016) (lf 516143) (lf 516143)) (lf 16175177963) (lf 3309933)) (node (node (lf 10805780629) (lf 95661806960684) (lf 10805780629) (lf 10805780629)) (node (lf 1071978770998018190) (lf 9932570644) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8121147507) (lf 878297595049787416)) (node (node (lf 10773348923201055662114) (lf 8855419056655101018196) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1745049) (lf 134151559610406) (lf 1745049) (lf 1745049)) (lf 8658067577) (lf 981880387217866798)))) (node (node (node (node (lf 1138823) (lf 100066497888310) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1004418174752014344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 68725718605909) (lf 115460666966066) (lf 68725718605909) (lf 68725718605909)) (lf 3211529)) (node (node (lf 5033517067) (lf 684626311150501904) (lf 5033517067) (lf 5033517067)) (node (lf 12013838485) (lf 14094426194) (lf 12013838485) (lf 12013838485)) (node (lf 16577781927) (lf 1098999263142838340) (lf 16577781927) (lf 16577781927)) (lf 3227973)) (node (node (lf 12013756563) (lf 7600878297068635340824) (lf 12013756563) (lf 12013756563)) (node (lf 56630687948871) (lf 120955406614536) (lf 56630687948871) (lf 56630687948871)) (lf 62129722695761) (lf 3375485)) (node (node (lf 14832377997) (lf 819750793988456494) (lf 14832377997) (lf 14832377997)) (node (lf 133605361377491) (lf 93469494558756) (lf 133605361377491) (lf 133605361377491)) (lf 13872528070710259417144) (lf 92369915953192))) (node (node (node (lf 4630683653) (lf 116559171977280) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 860285395295158292) (lf 128104447402121) (lf 128104447402121)) (node (lf 942183) (lf 655428) (lf 942183) (lf 942183)) (lf 3293461)) (node (node (lf 1206988890263601156) (lf 79169132527632) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93696104730989123407757334) (lf 1062972119552196658) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16175145189) (lf 3162451)) (node (node (lf 14295408787) (lf 783718697226567720) (lf 14295408787) (lf 14295408787)) (node (lf 12175328513094792527882) (lf 7305658327697637818380) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986896947) (lf 756694357259911184)) (node (node (lf 1826977) (lf 927841584031465526) (lf 1826977) (lf 1826977)) (node (lf 51132995510293) (lf 7305712384087305895972) (lf 51132995510293) (lf 51132995510293)) (lf 16846250203) (lf 100066497314860))) (node (node (node (lf 13355786375) (lf 963883580894396494) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 122606553006116) (lf 24741897609229) (lf 24741897609229)) (node (lf 1990819) (lf 120960372670546) (lf 1990819) (lf 1990819)) (lf 3326247)) (node (node (lf 11745222791) (lf 9150512881256066826256) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023593) (lf 1004418178912763974) (lf 66524816023593) (lf 66524816023593)) (lf 16040943819) (lf 3514795)) (node (node (lf 14429659287) (lf 7822347321140702724136) (lf 14429659287) (lf 14429659287)) (node (lf 15839346828) (lf 7748542315054057996300) (lf 15839346828) (lf 15839346828)) (lf 68727597867093) (lf 981874338628845584)) (node (node (lf 1319057) (lf 1080981565829988416) (lf 1319057) (lf 1319057)) (node (lf 1540278906820018198) (lf 9003074047650059616292) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 2105567) (lf 878301994572759086))) (node (node (node (lf 10268778631) (lf 1117009268907638868) (lf 10268778631) (lf 10268778631)) (node (lf 855780147877691534) (lf 12819185706) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443613413) (lf 5369266232) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 79724123619464) (lf 9150341748868272947224) (lf 79724123619464) (lf 79724123619464)) (node (lf 11806492703664705568800) (lf 6051198663690790535176) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7584211023) (lf 3457393)) (node (node (lf 3959644179) (lf 954863182198259756) (lf 3959644179) (lf 3959644179)) (node (lf 62127843434513) (lf 120956211920916) (lf 62127843434513) (lf 62127843434513)) (lf 7986896951) (lf 89620398735384)) (node (node (lf 11342749829) (lf 1117024657305698416) (lf 11342749829) (lf 11342749829)) (node (lf 67626206978123) (lf 97867943788586) (lf 67626206978123) (lf 67626206978123)) (lf 8658034801) (lf 1116999921649516590)))) (node (node (node (node (lf 1204363) (lf 113260637044794) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 1004392886252634124) (lf 31338833174565) (lf 31338833174565)) (node (lf 1810651) (lf 134152364916786) (lf 1810651) (lf 1810651)) (lf 3326217)) (node (node (lf 13624254603) (lf 8855121781696298680336) (lf 13624254603) (lf 13624254603)) (node (lf 2007205) (lf 15570821224) (lf 2007205) (lf 2007205)) (node (lf 66528037642343) (lf 7748542346939895201862) (lf 66528037642343) (lf 66528037642343)) (lf 3162439)) (node (node (lf 1220629) (lf 1116976278525132824) (lf 1220629) (lf 1220629)) (node (lf 15503843527) (lf 7748434226463977652232) (lf 15503843527) (lf 15503843527)) (lf 13577380161132323209296) (lf 3359103)) (node (node (lf 1810581) (lf 963865983540789294) (lf 1810581) (lf 1810581)) (node (lf 8043744303020015894674) (lf 97867541135396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130793) (lf 927833893154439208))) (node (node (node (lf 11074084997) (lf 119857706909760) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 1004411578487455764) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925349) (lf 15838576708) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 1187981) (lf 981863889644126224) (lf 1187981) (lf 1187981)) (node (lf 855784546461073558) (lf 122609103093816) (lf 855784546461073558) (lf 855784546461073558)) (lf 136905372803241) (lf 3424599)) (node (node (lf 10268876933) (lf 1080956277062205480) (lf 10268876933) (lf 10268876933)) (node (lf 13893197963) (lf 9395699724) (lf 13893197963) (lf 13893197963)) (lf 16846332147) (lf 783715955024183312)) (node (node (lf 1237135) (lf 9150512902146787754038) (lf 1237135) (lf 1237135)) (node (lf 14832804051) (lf 90164517339172) (lf 14832804051) (lf 14832804051)) (lf 14020102025499227619436) (lf 113260637044780))) (node (node (node (lf 13356032135) (lf 1080977167783411747) (lf 13356032135) (lf 13356032135)) (node (lf 1351104630041640972) (lf 1099000915631702052) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7852597349) (lf 127558113624156) (lf 7852597349) (lf 7852597349)) (lf 3391789)) (node (node (lf 1187857) (lf 9150539902853831098384) (lf 1187857) (lf 1187857)) (node (lf 67623924949035) (lf 134155384815696) (lf 67623924949035) (lf 67623924949035)) (lf 1941613) (lf 3342691)) (node (node (lf 14429642887) (lf 8855392010868080934952) (lf 14429642887) (lf 14429642887)) (node (lf 1695823) (lf 738671707312914452) (lf 1695823) (lf 1695823)) (lf 13724936101522781798484) (lf 1116999919636250640)) (node (node (lf 319523) (lf 8043735292514105196622) (lf 319523) (lf 319523)) (node (lf 16577650899) (lf 97867675353126) (lf 16577650899) (lf 16577650899)) (lf 2056415) (lf 107214061174830))) (node (node (node (lf 92919001325701) (lf 1080981571400237142) (lf 92919001325701) (lf 92919001325701)) (node (lf 8781505959233624260750) (lf 1004418177033715754) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449944167) (lf 990907372917112888) (lf 7449944167) (lf 7449944167)) (lf 3391803)) (node (node (lf 1204243) (lf 83567179038744) (lf 1204243) (lf 1204243)) (node (lf 581699) (lf 90169080578056) (lf 581699) (lf 581699)) (lf 7449731119) (lf 3178869)) (node (node (lf 1269899) (lf 116553870213164) (lf 1269899) (lf 1269899)) (node (lf 50033618231379) (lf 990873288056438804) (lf 50033618231379) (lf 50033618231379)) (lf 16712130743) (lf 963877532842246168)) (node (node (lf 30239724216359) (lf 1004393985495842824) (lf 30239724216359) (lf 30239724216359)) (node (lf 12765696388745191309338) (lf 11409162282) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 8657969217) (lf 107214597996598))))))
set_option maxRecDepth 524288 in
private def p22647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1639086c48d771c8435d46ab8e421aaa33ec7210cf919de39086768de71bcc38046b58e0e1ad2311c7070c451ace38a86b288771c4c21d46078e26181a35bc7130d6d173e39185ce8dbb1c9c2e746db8e4a173a322c71f0b9d10ee36d843a8c871b7421d41ad8c8606b2320c6450359183e32081ac8017183c00546078c0e002a170c2eb05c10b9617582e485cf0bac173433986020ce21c6c303071935b60e98d6c9ad308cc6b44d67846a359a4a5c2331295353e0f38d4e9ab307a46ac4d578612355a691c1d11a4532be3008cae9a3b153468e4ce985fa33a2676c46919d933fe17f8cfe8723108c1c84cdd85e6337213cc2f304f109fe179827e86e3109c1b8424f83d2093a128c1e904a1101e211840686930c1c1a4436b884e0daa1b4c42706d10dbe213836e85830bc416042c585e20b12163c2f1058d0e76184839c8433079c10c421583ce085210dc1e70435094e0f48252874b0c241d2439f86120e7a109c1e704250f9621283e4857f0bc415f42c385e20b0a147c1eb051d09560f4825486470c1419143a386120e8a65ec5051979103e211840e8817108c205440988461022206c423081935c61828d709b2f11e46884d4d8612353269dc1e91a7533ae1788cea9b2b141c2964d9381f6016410b4d91807602326c7c1671b1b1b4431ec70d0c79362e1248b9684f7084c10c849304f5362620c8d5a9b0f00dc1884d858256360e69483108d871b5c36146798e1a19e26c0c067161d35fe0678d7d83b203ea6bdc55d062235e634d87029aef040c4934d758c6e1c0a6b9c05901ae085a13ac5eb04ea071a6b8c05f09320c8a06bc0d701a6008a188c2fd0621005600a844303f535be225801d042d35b6300842a87430c241d04d6b85e6033c66e4d6983ca00fc6a7843d03f5359e0f2848f1a2e003410c46bd8bf235941bf86c50d8e1c8438d86cd0d7a10ac0d383d89ab7074c6ad4d6582f616cc1bf83fc9ac707640ba49478a06140422c491585e2055415f48ed8da21c2e386870a91d724544a388ed059a23aa4a3c2d905a6251a48ac2db05a20b5c48a4d61891e13126afc055007a02325c8c0fd0d252b965c88c97076232b2493c2fd006e04a46948310874315341d048f7924e23da521ca4315ca0ec456a4d5d98822df41d88c5c8743046c1d04d5b8c0210ac684807a9ab30c1c26e8458937706bc0dc8174929700fc02a808c924f249c16a82cb1295249e4a982cf1375246e0db81c302e923de48d88f70592249a6abc1110745355600a801d0119354e00c808c9aa310941f94d4f80aa08626a6c423084a0e726a5c497092617aa141c1e3050535260ea81749a8f0c2408883a09a8b0c241d04d4389060134253806d1a831b9c30ec6cb0c3934fe3d0877b05aa20d269ecc4918960d8462a4c87990e32341b08c928dbf079c24782148a6f03141364487890e14dc158843b0406184c36f4d3b89ba02a4129427d85e609f269cc461094d34de13c850f8a1e142c22c430d85fa0c3269ac1e101220932699c461062134c658780e3167d34be019831388ce0c4a34dc6cb0d3518de36586369a5b0b6c2ae4d2b85fa33a46818d298d3a18e63418638997f126465f45df8bba177c18e83689a4f13e417780c504d50be62f982e903a60be2692c5f505ed348e2fe83790859348617e8467061d347e0488cf68cdb0c142138425064503f6389866c81ef03f40d980f681eb034407a4c9d9a3e11b42348c9c9a3f2f242328bca9a3b046c1d242b585da0ad268dc02d061e01a468cc6170d29345e23a81fa995f0ba46574d15805a0c3a02dc30500b6036c191428d8046330c14682c29a2711d4688c04303f5343e34286658e4219920fdc1e503f5085e0f38216997f079c65f4d0d89f2147a1b6c42701b60db21c8c5b50722102a685c42d1a131a3436ac6d70da9341e17682c9195d3416020810d004533ce21d8cf309d9340e1dd81030255340623181f299ff1224027831a99fb07c40358cfb8c92185e38a861699f3077411781f299ef009c07180b499eb18243494cf38dd61c4c36d4ced83ba00c467644eb8996096c2754cf1830e06440e34cef8d2e1bb638386ec8c1b1834380855e99db09740fa4ceb8b12058416146a58d4a1c4c3494ce988d600dc1dd831299cf148c29085ea99cb0ecc082812a99c704ac670c64b0c6b1bcc31a45a1816e1a9438986208b37166c2d085ea8e1f18fc36b870e99bf14142954cdd8a0e09f266dc2ed029215cc15b859719b319dc39087088a5f167c2d385ea8a5314a42ea852e99af1324276410d821a042c0e34ccd8cda1c4c37f4651999a19421b6c51106d93356179827a99a705540ba4657884e0db2309c6130cad334632a86a38d961a8a34fc7130d491826304869e999f1a7c666c7130dc1196638986588d431a843534ccb82ae071a664c48306311b8e253860b8c161b8a338c60d0ce11a8630586a08d531a9438986ea8ca71c54329427785e609da308c6110d51331e3898650998b1214253462b8da6057e37c862a82b7056c0af8022998705740ac80229983054c0a88022997f017c10c4cbd88460cec1b64cbb8cfa1c8438b407b85d20be2038c07100f6008a59ccb3904ba301a65ccb2b1762096c5cb4cb784ba2d2a65ac1e7003a112c10d4cb3876a0ea464041f183ba07c2658c05900ba071a657c1d305ed) (ReplayFast.packedGroup 6 0x3ace1788eb1823615341474ea185e63a82757c985059625e2696c2f31c051bfe29a81031d5e0a0c33980fd0c6e1bfc69681289d5f0b3c1688ead825235d42ae4eab812202da754cea503e53a9e3658ea58c9a3a8e34d830e9d4302741274ce1825233843654e9f8906013418d4e9d820a11b474dc035025233840f94e99890634e274bc5350ab93a5617882f31d2701541094e9189f21472747c2eb0b5e1912746c03906163a2e6f881f08a9707a40f382788a8f152c2a34e898b5e170a743c5d30bc2149a0bec1d1018e05f42174e85805608ac236806d1d0733ec0f94e819a320c3273fc315093a0cb2726c5f31c9939f606580cd004539ee2f984150859387e0e883751c3d39e62bc814f056d39de0a5857107b139d61158bae9ce711bc1884e71976208b46324e6f961e30b41178ba09cdb330c01182870585341604e81e91a09046616981189cd70b4c0a48573056d39a65a3825d175d399e59f825d174139960b083e49c4316b46d34d8d839a05a265bcbb3196e31a24f1c5710b2504660a489e2822b046408a81c693c717e40e68d8c881b03642828e20868306041a0840c91bf278c1ba88de87af234c1ba89ce86cf06ec18a836707ae0df420449e98842050c09a802291cb02fc07b48d791ae23941ba89e891af0de41b988d69cc7144406d836e9bb3398c4c84dc784ae29220bfc17f01aa371a6ddc2491bb119fe0e982490b6605ec6dd82e70cfe1a1a731c379118538be717830e9cc3135412a4d0f9a1e09aa72fc1d31b75397612482630cba198c332868b04d6171c03d4e5b8c5603a272cc1d11bde03aa72bc04b040539162888e449cab09dc0df82c69ca7136c12943638b5a170a0bec3630d5a1b4a09ac17d026a068a728c14b0359393e20c81cd1c9b10ac6d285c09c970e941e84da78be6369a724c0d704f9391e18483070811391606d827c9a2b10840dc815302a237240a18d149c870db469d8daa9c830d0c0c2840c9c7f0cec2e885d51c7b10340dd86569c7711841874e398462147a71bc1bb081938d6102827904ee178471a461186ca0d8c2418611067138d60df82c49b57036c6d540b5816a38ce313869c9c631214717c4a71c5b182c34a4e2b80c207f424e824281eb02fc07a4e29807a35cc0114e279ae60232712c1bb01f5388e190836a9a17074c6854e2186420dba363c6c70d9d387e06380e89c3b37c41884e1b8d761b342174e1982fa05fc0114e17829205a2708c4f9018a1ac4355862f0cd61bd47084e1589f2031436686d30cca057c37b8e119a4e384407446f18c4e1bc22c0c5810bd5151e2a385ea9c2713fc1354e1184b61472707c4a71c1b182c3244e0b8c8e14d421d4e098d1a381e36a842e8c2318443214e058bea01ea686c6d30dee057c3668665018a13e46868537045203aa701c4d504a1332e2128cca827317d403d85c30e021a1a097c139025e008a700c24905cd0e4e65e833b01b203542048393004537fe05f8dda9b9706046e54db39b6614726c6c42f1b1a05a20a1c0c10286068a6fec32f06c537ee13b827d0a17142c1294df9975237de2378df5807237ce18581f31be3193c34e4def8c5610ba6f6c6650c5137ae0df81749bd30bdc31f81689bcf330c1624de581920d926f1c4c10a5937861bc8d0a9bbf05541614db989ee36e26eec0cd01f5376e04480f69a0313046804dd982f616cc1734dd782aa0b126eac0871af9374e02a82169b4f369c2164dd1891e085a6e7c14b02d137360c0840c87ff16b41ff4dcb867610326e4c1d5027a068a6e3c33f0155371605f80f89b871bec28f4dc18bfe01ea6dfc0cf19a936f603d82650cc61a2a6ddc60100f5342e3008d0b00f536e606383629b6f35e42b046fd8d1e1bf26dac2d505e936ce6d7842e8c7f18fc3464db1885a36be36a86fa9b5b141c66a4dab8a2233526d4c4ff04d9369e2e18da58e021b3a6d1cd231b4318ac0754d9f84522eba35ec14b0d79367605f81a29b371a6c3214d998c8a1b326b9c05100a6071a69bc00b0c8534ce23884c49a5706b436d4d258a0a0dba68fc0170119346e2358d7a9a2b02f40114d078a0a1492681c0c701d53406282852c99b72e8c2358bb299930ebc5b848f795da2c6c12d8b0a91d700dc6bd47278a0e09e235ec63d02d109d61798274851b0bc4146427b83ce09ea243c5710d79077e0ef84868e4b0bcc69b472385fa346a390c1e71ae51c7e2fc842a8e370b4c66d4719805a34ca29bc2ef0a6d1c5647588f68e270ba4692431385fa0c4a386c2fd1a291c1e01b8d2a8df3096c68f46d785fe3322365c1dd1a011b263008d068d2300dc681426b85de09aa126c1e104990c6e17f831a856f0bb415b420383be080a100c1df040109b6177826c84d30bbc134433786020cda171c2eb05c507ce0ee81f283df07740f741f583ba07d2142c1e305090bde17482f685eb0ba417a430f85fa0c3a185c2fd06150c6617f83188c831a44320468f8d221a3a335c6910cd518be348862e835b1b5c0d646af8dae1aba341c6d70d9118b636b862c8c7f1b5c31f464f8d06193a313c6830c4d187e341861e8ceb1a0c33a400b8d96002a312c6cb0c491bde37c86f68d5b1be435646678df2199a331c6f90cc51ae638686b88d7f1c3435f47018e361c62363c71b0d8d19fe38d867e8cbf1c6c32f46458e421912307c7210c1d)) (q (ReplayFast.packedGroup 6 0x2afe242848312b2047c7ab83f5045a279c01c8f4293cf10c40f9864d0d363d0c218830e92b310942138abd1ae2299a338c22f1d910fd621284271e8d0f2651a8f5714f22a841e483f514b2287c1a7835114aa294452d846107523cc418543f5946a29e4550867112b228942c683c9069e0d445648acd159e0fd44f3834f15923d0c2318425084e2b2c1b08ac71ae229a411184a70dd2193c0f9802b064e282a4f3c423084e15a44efc9df0832279a4acca35079229e455084250846109c512834f1e0e08b41118351153a299c6b88abd15862afc56083cf06c20ea41fa89de8ce33d7c4ac8f5d146a2a8423183c91e862b345348abb05362abc29d810905520a0c33786710ca6192c101800103e5256651a83c91ebe2b3421384251ae23d7c7ae8a3514f228942118427069e2b245638351159e2b2c1fa836112b20cb404583cf1aa13d7e7ae8aa11e0f118c74543c987923c1a7aecaa11eb708b45454f598846109c04f83489e4b05c47924f57853a28d279ac3c11e1129e653c8f509e3f0f147844e2d9c5a34e269bc6e1094d0e161c28d3694f33c7c78e8f3504ae29e279ac0311542118c79a869d061e2a3a79acaa10c9e3cd278fcf1f033e28d27aac3611e553d4e1518ae69ea328d414e8a4a9e673ccc34a4f4f879a28d27a6c46303e13d2e2c788d69e93135412943c7878e3c1a7a3c485090629146b88a529e8b074c30082f71a1235b21c5c607071610ea518c425084e12142418a311ae228fa72cc375018e39627a1c425084e12142418f4194d235c45634f3f862a0cb279ec425084e29d46b88ad89e770a8451a4f3989aa13ca79bc5fd1b6536be6d7851c9e6b118c01881f4871b0fd41c64f338c16128a798c3f50d261adc1c68f2f85362932782c30d1e0a1a72796c3a706193cae027848906313ca60e685f9085623b42cb4f2787863c1a792c3cd1aa13c8e02b866c8b43119c18543398b420ce2306c60d0d313c8608181289e333c640944f1f815a0d5278ec423084e3c6e05484dd06913c6631a869906193c5e21284231e0535d60948d750abd3c5616182c505123c4e10684589c2711ac4934d0f8192384a092cd290249188e06484ff1a1d186603480b30c461862788c5fd06f2348c787cdaf0a3d3c3675186e69e0f10942118f069e170ebc5154f098a823532783c111073d3c1631c812a9e070c2468e453989e6134c1aa42858a7216bc1424f0183ce079411e4eff8832155c38f88ed0b253bf671684a49d4304541e08d448403013c1004e0d88ba280470681f09ce706042074d4181263502732c483009a0c626a0c4c9066d34d6265825b1a69335e2428e56955718e40944a9b8b12399251cc03100562bca51bc0391ce526ce54689b3149211bc01c83a71a8126ce5468a491422288c4d98a33076e068454d49b393663a8453b49b3955628dc36089b3055228e2555c46f00722aac0818d8493670bc417989b3133209244bb4aab88de00e43608cd715550e36084838c9d7711bc01c8eba871b14ec1c64efb88de00e41874ef9899613b2388c68f0e213bde69c86e70d360c2a77ac43f1de7113c2b546138c261a72760c32b04793a9e21b8282942328441488a4895c7181c3184ad382ca249a508ca1108de11b414a8ad294232a341498a1114662a7c760858d1d662b8c1dd8ce90d321bcc753855c95c700e47598ae31a830c4434e864f007235040f94ae3876216945714ec19d663b041d383b107762b8c2398ef18a8615aa760cdf51a8335043604ea78a662a5a745c0391d51350610f8a8892170b3416c890a99af087c6f94a61954e0ebc54b4a19875e157250ac58f0ab9284654680390d82088c7534a0d84ba07c20f7c6e90c9e07ba500c4830a2e12924fdc06b1a821292360ca0113f6288c5308ebd0d82095c53b49fb9de21b044fd846303ea3bc436089fb08c6193434d830f151928065468a011de21b044fd8463141a08bc7458cd6941b280477886c113f6118c5308a0d03e2087474a8a02941b1b044fd84631d4928067788a61151a280474a821d0d8227ec2318ea694033bc45468a611d7a1b044fd84631d820c3c349869f1de62834500825914320d3c5088a15012e13341b083369de71a743278ef10d8227ec11786ca9de31b0401c8a8c99af1b04015830e8de3120c25240b7816e1bc466b46a18d420cda32dc65b1ddf18947554eed8e2a2a224fdc9fb153d1b065308eed0d822922776ca6113f63b041964eeb8a823512774c2cb116927ee5468ee908de0bc453082f30dbe08d411b89fb043a3aa2774c2f114c20bcc36f8235149127ee01c802d13f53ade2398eb69dcf00b41888d1900d53b9675281f08c871a8c3214ee385a60b644ba4ebd85e20bcc1288ebd049d1b061198e948d5b1ab43604ee18e1e059a76fc2c913853b7623b856a9db71bcc2ae4ed988020e726bbc3bb1aed3b5601c8ed503e53b5e026806c9dab1924769c60b1d313b46026816500d93b3e1e0856a9d9b193434d870c9d97137405482549d9300ac3654ec79c1a1292707c463045a383a703c4cd066d19ee703867a9d8b118c707ce0f0d953b0e23681f291332264166889a99c3040c6704ec185e20bcc75fc49900be086a75ec447002e086a4cbc46f0072265a75dce1d03e93ae604b84cd0671265e75281f4921b265c169890c9d6f169475ac5410ad5) (q (ReplayFast.packedGroup 6 0x15cc16985968a3717f428d842e9e8705841624f41807207ca772c0391dc9080624482009e7b00ac0258e839d0601aa79dc3bb1d75016e6b8805b04ed22ae457837311553cd616d89249e63017410c4de9839637a268cc05f042d01be68c806e9e5f0dd44e64f2785ee1c442cb49c7829605244e34f0b8c2a01aa783c5f9039a10ba309c6131c191a8e32a86a319fd38260e98e089dff0b3447e4efd80522c02079c1bf01e538263008e09195d3b762428e2e9dab15cc2cb4ed1805a3b426cdcd9b19d126261ba89889da301ac766cd190e193b2606782768a371b4c37b851a8a2709c42894ae395c604aa763c037077614d468d4ea980663a8e77e830e8877154421d4a2182062882717c4611c5d2b4e2308ad29d433cd4750428d88aa0a3250ac45f14290e36018838c9d1b11846fa4e7f80660c3a73ac5ef1dfd388620a8e209cb711bc7464ce1806a33820bec37502f9393e2308ed49c3b39a46324d158be6393a55ac1b11a29122e2458ab494d307445344a0d8062283270dc03503e538362308d869403117450041438842050a6f0c1d11bc136d60e48db48e3717e438d4a7582ba29d266bc22919ad28e601c8a388683107c1a04dcb883e372a697c2fd1a5d1c6617e871895b700fc56d4dfb823e3d5a538c64914e137ce0d781bb01f13536230870c9a3b11ac1884cf99bf6093a671c4131ad929ae19f80d506d51236230803914d51076245848d0bd50e3e20e838e856b15cc15a4add813a026466a438f871e2b3a56dc2391a2d2b3e0c0840a872f16d41cb4ac9837206c40d1439783020e5c20f840a956b133c23884589503108420f83a294eb082c1624a73846239d2537c6c10442280a3bfc1cb02cd1df63be877f08b129b6284845894d303141bc8e5b1a450d96063837709ee0d92533c09d04a503d60eb80f494cb13dc7884a5b83a20dd473d4a579e1628a24f1c5f913c5290e56e8f1d1501288629a8282942717e40e68e1b1ced278671683108d6f04140818ab2874b1094211854107490f2601a8ce303e5078e0f18a8e871b097470641e383c612741e4838d08c20cd401b86b6879328d41e4819f06b91ade0828d848ce7041429d8927059e0a0a0f1c1e3071b3cd454c41e39e760a7c0f18461066a00dc18886930d3a1adc3278aa5069e0d4433981f314aa296c1c68295149919ce7ad8a4a83c7078c10e8a8b045a19ca48dc9e106ea2372339ca4b070311ec68841e394c611840f18f57066a00dc18886950c16280454a41e394c6078c2308df508c20c2c34a860b1402295a0f1ca63066a0ea451a81e30072067452d41e38752118417f83f50ce6246c3048381087607740f18f2e87030ea423083f5070214ec18d804d0536281c5268ab51e4a163476a491b8d260c3a339c461098e13247ac8a5515b63b540f9858d1d9a3c94509464994c60bfc1fa849d0ce629e47ab8a351442291479381dd08c629bc48d8a4314ce08b414d8a650a7629a432483c903e629cc3238a6d0875290e53a83af14d1246e3398f57148a118c533822d14d219246f94673866a29a4324846106221a7431c812b084a108c082810314de3c0c5324649806e00e47ab8a44866b298c73f83a7066a3c2448d803508c619241d88ac3045a3aa2324c3a7066a246c01a846307ea070c2f18a69157608b40f986490c162b242c68a430586129456585430a2e19ca564c6490c16118c1fa84a6948701541fa842507e6022c2528acb0432145c22486739dba2b4219aca8f123600d423183a7023e298c1fa84250846109c1dd8a4314ea0c2468e839f1a9a2ae407f801f00321124298844f06922b743398283054e086410e8ed50b1a0fcc19a808b14350cd623181dd05fe013467c86470c12181c21d83351cc919ce751867292371274763891b159229441dd8a5e95930e9c08f81c3084a178c2118acf14d22b245664acf874e047c0e184250bc6108c1dd8a4314ea2b261848d1d1a9a2b3c16184491591246e76383a714c63c245668a5914de118401b847b1c3a2b0c08f8a1712363b22763ca6307620ecc5288a6915aa3b1c73f4ec99aa208c40b2858d1a853b1e23d8e1d807e08cc0fd4d7b80523b42567c5d7084a178c48d85a907e529b626384c91eb229b2560c425084e3d02531ca6315212afe76381f294c7109c2128d7114c528c6349831093ff078c21d84c704a5279e30b863292b300d4094466d8d2e1bb427443f5890a120c4ac84310cda3c5c1fa8ac113ce27fc7a1810507622b4a4ffc425084e29bc6b88ad693cf2afc51a43f58cda3c5c242848312b210c421b832715ae2afc51889e713fe0fd479e858f1af63d0a1fac66d1e2e120c1938ad7157e28c44ff89e7090a25642188f431c3a279c218829907ea29ae11681f293ff0ec47a149e7806e3d0a336c4850906256423e81c30bc60b0c55f8a310cda29ac4f3803500520fd45648a0e93cf12142418959157e28c43368a6b0386178c161847d13ce0fd44ff8ac98466353a4ffcabf1462120c24289590cda2ac40818ac113fe10c41d38ad31e8527fe55f89e707ea2b242eb85e3093a354414f85a88cdb1214218847d084a108c2138d710cda0c9c53289ff0032040c0b28f43124e0ec41d3839f14dd279e242848312b208b44f34ac98386178c1618483090a11f448d832714d6022c6a74ac1884a109c5078d7113fd) (ReplayFast.packedGroup 6 0x38de1b4836b0bc206fc1f24cd986d20dac2ee8e36856b3d1c66c82b48b6b16d42db8458a063141432b502f869e03da816c4d308b140ae10e8b64a05308b470d46598c123a7a126c659012a09340bb86068a7714ec14150279f2e3b2c32b502585e215fc2f544b58a0e04b2256c4b5095a1162658ccb10435408e00b80d3043233722a2c5490a8a17aa810c48f043132ee65d82e68d6b1ad434b501f8a7e14f42f5501d8b5a105c2de501b897a14926d4c1330282035a064c0c91b511bc627f81ff0a6d15f6344868d0d7e1b547b38f8f0de2333c36b457b8afa15ec22c463f85aa18fa80cc4f706ee147280bc5710b2d18fe0338d8d0c7e32ba7b3c14b1ecd404e2fe9012a02b173428f501383a20de42174cef85b232ba65cccb919de08b41138b92a023134c1a4500f81c62d2a806c54b0046035c02a827c84ff079c13f500b839e01ea779c4771de613ca804c30708a2110c2798352a00f15041ce4ff59fea30ec63183bb16ed401621e844709e532e66168cb91741316662c8c3d07622de2801cc3b18ae0ec45bb500189a213ca293c5dd0ba2149a7ffc1e3154104b625f81278c0614b2001c12d0006049a7fec25718093fee2308e7e9f7b119c73f44878826121a289c4d90a252f4e2378bd29e87137c7de4ec98b063b22757c5831d5d0ad616982b49dab162476a4de589fe3792506c469141917162c185c49be316247a14d19893234621a0c5b706810e2e181838a8ce70ec433943939c8e0e4a677cbeb043e2eba65cc22317c12cb66178c21167e2e842338b2d1be233b2596c30f1df600cc5964b9989d233bc1854b49807e3fda59cccb91fd62ce412b8b4896772cec12e825b17312cee59d8259165d3fe643f888506fe21d27e9c2231d193a2e69d83549b6f05a431f82f497a301547ef4b6588de3a2a5a8c3b316a12d865b08bd116c92d861d783bb16c135762358037077636da5bacfd316ea3572599cb4704462cca7fbc47903f53fd67fa8b7d076a2dc27fac3b9076e31027b0c2cd129136be2fe8daf1ec1124e24982149b6317f46d8851c9fe72a6c1f945138926144a7f8cb0f185a08a45f04fef9276250416689389fdb24ec47482d912813fae65c825916713fa66328b1b045e2ec237ecdc10dfa3322703c0971c0d36de6db830e9fcf11ac5ea4fe585ae0b444ba4fe384562c227f0c1050762249a5e9c46708c22f4a64cc46308d211bc64c4fdf8926085a7eec22300723b127edcc6907762dea7ecc2231d89336e66d846d08de3102640cfd907760ec46404fd998fa0ecc63c4bd187622f4279ec2211e793f5e28b8b1a9fa309645b44d9f9b3e2c647e88afe9b3f3f5c6cf8b929faf08bc1108bea9fab2c641168afe9fa735741d983bb18713f46117822316113f3e3528336978b2f145af83b317953f3658d8aff04b22c2a7e5c2d71e4d3f265f08b0f04422e827e3cb0915fe087c5874fc598a609645ff4917859a245a7e1c27104a93a0e0158e8280df1c34016806e9f8300dc1dd8d1a9f4f01340258be48a9b15347d34e9d87663a7257ec03515f93efe23481f29f7b119c64e4fbb975209745a14fb9975e301412c8c649f6f2fec12c8ba29f6b2e9412c8bfc9c5738ac47f49b785a626da77fce2b1dfe241a770c2d31dc116562fd859505ed3ece1248d0e9f632d1c2c78b4a999317fc28e4b7599922dd27d7c0311d893eb60e98f158c0210bc6848e5e9e273d9478a49b59eca05847a18ec91e25247e48f82cb1369393604582428e23155c20c8e4c8b2b1c442ca4fab809e080a7d4c31d07c93e9e08d83a29f4b04ec6a44ee58ae60b34793491d88de3b9244cc91d11320b6416988c8923b234c45082cb1195244e48e82cd12253e8e2ff82f69f430f74196449189220c8a7cfc0d106d53c9e2fd8f2699fb00ac67e4a7594ea39b2079c1b101e53e2653a828c9da306c47c4409b88ce3b4204cc09b0132071a12ac4d904a93e7619683eb06453e4e05281c69c4b33047c98022835f06bc71248ed836223b27cdc32b0a513e6603081689f2f1364128476b85a61daa7cacd55065939560f481e703d6395273cc1ff1cf13e4e09881749f23079c0f2823a9f1f07441ba842e9dc305242b98ee09f1b0c241828a9b0f913e2e68881fb007e03da6f9c2c30582057410b4135817e108407b80f91be604d40d1803d1cf923b60df80f88ed707347bc88ed0bf21daa1c8c18107213e260df80fa9ceb073473a4f87899e13ca7c2c08904853d960f381eb058129b62868a6c9dc717bc2ab85929dab058476a8a9a92f70b2c4bd4ed58a9a0b1a757c20505120b02715cee31d5d1f4e0f583090a9a11623b5cf65023238ac76a47698ed21dac22c47d18fa21f4c22c4ec985120b0a2e2c2891bbd16660f481e71d9116562cc85c50b293e0e0c081a29f03021c07b4f7f814209527bec14b1bd10b8e2d782e28e270b643894f3f80c23cfa7bdc4b71eed364e6e98d929a2b073473a85570b923452770cee10b253de62fc842e9eef13c42944f7582c20b1a7b9c14f07b13dc6030823e91730de41b988b89edf17542f085a884031a8c1004f6d83ae37127b5c5f3083210aa28dc373039a146a7b4c20504790ad60a482b49ecf15c41ed4f65839a19ea7b1c5fd085d3d862fe84289ebf35c41964f5d865a0fa46b8467b8cf639aa7adc4831d893d6601c83109e8f)))) (q (q (ReplayFast.packedGroup 6 0x20762448faa8fbf0744300879d085e1b4c0af87de9007206454d88828fbf1e740e8830509820cb40308e6b1a0621aa3cec3751cd621aa3bcc411082a218a3a6c4df1fd50bee18283071f3d080642882010ef2104420a90868403080426f83070f3a0bec3a6479d86f20dd44248e6b10691de62f981210fbe1de43a680c503a210b4369815f0f3a02b4074479d8402137c6d947798402137c18382fb817e0d5a100c5f3208e1de41008ded1082105417d88030b790bee17d883904020c242a7831685f708046f68841082a1de480d85f3208e04843ef82ef05f61e7436d42fb840237b442084150ef217cc17d884d103a10a2100c5f3083e108442088391b5e08044268db1103b1b34362883d207e20726d8c4110be61de42144daf88221de42f988038e3a1e7636a84288ef3406c6d788490be6411c09087df05de0c1c735883506ea1d346ff80bf0f3a35bc1aa8411084220e42e1871d0e2e1b54332864501920bec0ff884d1006416c3bc81cd1ed536be83e84111b623c1c09087df09f236ba83ecded1082105483e8db09e0f0c1418383731e0d36c609087df09f21d340e883791b61411e2d7881ca03704843ef8305060e13d427f836910693c1e7cf8834907b0fa441e4e6b860a0c1c8404e4781120cb2090cead024136ce1838356995317e42144c918cf239aa509c41310c737b43ac472d8bf217f4447467b87ce162a1c3c37506f2218a1c2c3070612391c20381bb0bba33520a6c4f71e6d04860a6850702410e0e30a806c85f70c1418485730ae2200c54d883c829b1d341b88835060e0dd40a6835303a20c2426f88510be60bec36787011bda210420a85ad0b7a153c6488ca9075e20e418bc14507a10bee73d9086829b0dc441a874d06ea0744208814d09be21442f9842d0d9e1c0420f83631081080620f8421108220e42ab901c829b04840a6860320350536428874d06e220d41ba842110721154221884d0ad64222090d04710920dc441a874d04ce42142fe81d109ee0ddc39682fb060e05342c683e907e20fb42178db302fa20f43bc88390da21b3436984df00c6019435c86ab02be1bdc1b28e1f0a3e0c5c056809308ba129c69a835b0dc21044303812107060ef20a6c5fd03a213dc1bb872d05f62134100816307d620f42b8842f02fa1b4436686d30d7e1aac0af83651c3e0134049802700da0fbc30a88390c0e05341c183d8840321342fe81d109ee0ddc182830706121de4783806300ca1b343698db302fa1aac0af86f709be13241b28e1f0a3e02b4049848308ba0d6c1c283d31536080433d8802870b1de4426872d05f620f41f98a13083621041c38384a113155c62a5085a11a1d32823c371106a21243a688512112423c10e9085060a0cb41f89046a11b21241b8883506ee031c846508f90921d341b8883506ee031c030908d83a203ac0af86d32025422e20f8dec86e314441b85089818e0ddc0e880eb02be1b4c6918a5b0822421e6f6884086e30c1418380db06e142163a6877900ce1e72841c4bd0659420628283689bdb06047234d0f9c3e37b4687507f89be0d4a83ec0bf060e0d5283dc809153621b283cccbf1c893e0e0ea8f82a0ef2a040d146b588ee41ca268c6b506f5133e26784d10bd541d60a482d31b1941ce287845909aa3352838c4770a8240f264cc287023902e670c81d7038e03e405c8cc297a7133c26a8dbe93132624460495b86ea256a1d1c54107450d1e06a8346979332645e98bc908ba2f1a0c2c603030909f626a827c9aef11ac6bb506f806e0c3a836c03320d711842428ea2a0d322a416688a6a0cf174c2f0852c84fb3d2412880a104f90d1e1a38656a0cb39c45b24d299a52000a495c3751255418e0689030a0c313545334f798c0612f46ca4f7583a23de274fc1551e610a0e29a82829b07360c0014e2d8b123dd269ace2d1a99196e32d8d34871331a45a5825b18110c0e02683030c12181c1c48e9ea0bf11ec0fd505d84321b7c02c8cd4a0b715fc6eb5027849e0354813501984ae265a752c03308ce3a946764dfd889e0e8a1acc68d0d5e0ddc27b80c71bfa031c1bb868d0d1618b437b80e9203202b426f83588b0310942c04ead819e3db20d4c479048903b629981051d59039e07381a901d940562fb86890d161c2c37b90150b2d190617681490c810b1e2c18289058d41661bc892ea0af4014699505589261b7c2964f93849e02847c95053843e08845874fe39fc62f82828c4f91e1f17f480983791e1d38562fe901306f238521cec4030739413e2a68a9a8a77042429d504d8bc22f441624e339c6602ca77fc35520220d72715ceff1c553f9e2308fe69e6b0b5c79a4935926a0b544ed504b888e10fc262504986c23592823c44b08861312822c44d088a131213fc1e904fd303e2bf82c296a70a1c15f4b3b9676303c5e4825716a515f6344870b0d7e18f416c81d319c617e47b3814b202e278c31f8d8d08be01342be5043859207fc5f05041861635e450a4283890a0aa411384a70dc2331c07e8203000e0a0a7e7c0451a2d02d605a870c9acb3f3c77d4ce3a02634247d146c78826338c3638d64a07f105c6b24185928e14b20c1c185030540f6301856aa0770cec18e8cd89c7b0cec71e503986760d4a81bc4730ad540ce1839032a05b0c1c23b902ca06b12f429641838306008a819c33d08b1) (q (ReplayFast.packedGroup 6 0x10a42a8c4191e89147618283091536069c1b185711049121e1b1837f07f610a420c8ca90da21c2c0d387ff0ae63b8c16682008853069c418441787f60dfc22a8443062e15ac0d3830907fe324c65583b11706208418b8305060e0c241b58e37037e0fcc0b88fa487ff105c1fdc1a7062e208a1edc5550aa2366a1bfc1a7062e208c1fd8429082e37b41ed845508860c5c2b581a706c60c1418383090832328c656836106fe39ac7cf8e371ff20de43a4437f87fe0dfc42e4429860e0d5405f87630f3a402220bc1a70a3a0d8a1fdc1a706c6147422a8443062e15ac1fd811f06122dd21fdc3fb060a115422183170ad60c2420b8ca1083e10441ed8307171e06745ac8357012600cc26f842902c605c459080e3009a186220bc41f07f60f6c22a8443062e15ac1b183b1082e15641bf8552882f0c141b0819f170d0fee20b841f082e0f6c22a8443062e15ac1b18305061216b42ab888d07f632141b0886b05f639ac3b1837911210fee2ab8411060a0c1c18483b306fe220c71b848707f621aa2d6c45508860c5c2b58309192a0c1c1828c870ab20dfc1b185538aa639ac1ff455386c60c5c2a983ff90d6172442c83ff07d61dea2a9c305060e0c2417d8e370aa61d522acc317060a0c1c184885d05f639ac71b87590aa70de47fc44179bda115422183170ad6069c1b188311052155c20b8c9687b7115422183170ad6069c1b1830707b6323428ec5571061121e18283091536206409d878b0b7a07343f682d31b1d0f6e22a8443062e15ac18383db189510a61b18317060a0c241f98a9b08520d8c2f784870ee2203c0e6901d1b4a1c7a243c363034e1dd41ffc57307fd10a63c588190bf2073477043db88aa110c18b856b06c60c1418383090aae15641da83af07760f6c64f8b89085204ec73f878b07e61a4c1e98a9b0b7a182440c86d119fe3242214c30706120ebc5ab43db860e0c246458ca5075e329a123c573059a164a0d2c1a51975069e1238ded0b5a0d8c18b842910e210540d383da88530d8c2d6845508860c5c2b583070612155c20c8ae503360d521ffc2d31ce9091e2088363062e107c0d3824707b720242a98200848f0d8c12385ac85d716bc0e98710848f16bc38881d30401069e1b185ad0bde16bc1758317060a0c2454d84870a3a21c4436817b0b6621540d386810d1a1b6c27f87e9024232bc16b82e70f4a091c71a41a78daa1b0c341842b08520ffc0d3836107b516ce1b882fb1cd61fa43a98875202613e46cc44878b5a0d8c2ab830506122a6c15385ef0b5e121c43e817b0f921c442e081d30e2e048433e8e010e25121e2d68363090e15c42ab85ef0b5e1c442e081d103a61c5c3ac81211d1e0bec3f884ff10b916b61b18317060a0c2443c85ad1536220c243908b111916b6845888d103216cc1b18783062e21e417585f90826121c44185bd0d9a1b6432285ad0d1e04841668cae8b5b16b43fd45bd8e3e07341f5878a8b670c1c18485ab0b6639cc44645ad89fe13e4426886a8a3b0d8c18b8305061214722a9c2cd1e8914762b8857320f50ef61828e4686c716b41b1872d111e1fdc2a986d30dee14741b1888f077a139444943bd88aa110c228844b0fa10e2e0e984131f46332470f80c706ca05f478880eb09060cc4199845d004e013411884a71a8634d4370816507160ef22a9c363111e0de42a945ad862e21dc845888908260d8c396888f202610a42a9c75f06e60bec433436386c6107c6f683639cd6219c18b887700420c1c444841306c6224c2f985ad1dfe0d4c26f85530e3a1b547c780bf0ebd154e2f985c287f70d845c04363862e21dc4448e6b10ce1154221856b11260d8c3af83fb06ea22041bf855307e604ec5c2436391260c5c43b8413060e02fc1ab84df040217cc6b68da506c5154e1848c8f077632aa1fdc30506122a6c40a8e6b10ce1d7c1ba83fb033e32ac73588670ebe0dd418b88770aa60c245c58fc1191d0fee735886714b61b3c38086d906ea074406385ad0be60c5c43b8413060e36cc0ce835709be16f41d7813b19121e241fd86409b6739ac433831710ee0c141838db307660ec46434db3862e21dc5c1cb8d075e2e0a5c0c305170e0ebc5c04b85860a0c1c1848b8917160d845c24b5787762d5c0ce8b889b631cd417d877a8f070c1418485710f0536be5fc8ba104b230ba6a0c1d11c2934260a5877e93c72fe45d08257167d21262f9900b1a123e3a18bc3ef062d200e3bd814b10b117261828309100e2a6c42c43178842172418483168fdb0c14184814b0292200a2e4c3070a9e17243c588930bf210843f68355017e40243b18e6b1f1e21aa3f6c6d10e1635042fc83050612164c4f187838ae6200a389c30506121f5c54d87ec8b93153c21085f3060e37b4424841511121e0c0e682010e260b6434486870e161c041a9859309be17242df4849909235b410048499bda17cc36786d90e021a3c6d781cd04021c4c42488889b5f37b43c185ad0b81350616c8200943304843b748638b5e16b4414485181860daa426ce6b112121262d685f50b8121061158df68e0b11bc7a0467588d614d429d86750e0a2862140c28103fa0aa43ca883d8afe0b02329c2a90ca614ea337ccc71039194e337865310391a961b08e7f0d4a350241cc2350431196632c86928fef13e427b886706e21fda41acecd00d9) (ReplayFast.packedGroup 6 0x9fc6858e5f103e0b7e208835885630bb40f581e703d217fc0e78c1517fe2f9c16e82df055e0ac4695442b83ce07a439343fb8612079c0f4872707f5105e2fa900a87f70c2413f859907f60ef41ffc75b06ea21821fdc1e503ce2ea45f3821f184d0ef6184827f070f0de41c3438b9bc2342c1c3c3730e9d09fe06d851104fd0e165a1825717510c263fc87dd061236243f243098ff20e143f787d90b5e107c0c087dd0bea0e2c03d86870e021a2435f83091b9205143b683870a9e16fc26f835c870f0f441f383ed06fa1fac73b87f4870b0e143fc43098fba02fc39f81a1061202b43fc83870bea402c346862d1c3e40e43f0438b83a61f721c3c7f90fde0e161bf87dc86131f743fc85f5088a114c279834f06a2137c05680bf0e7e402c344868d0d0e1afc31687011c3e1f84282865706d20c743f587d91d12105420c87ef0fca0d9c1f7814b0ed90c1e25e8d06860b1a0436a831685f7123c11b8d4e856f00dc23586fe840316742d185ea834f10d4336414f99ea0c3a096c48508c6088c253412188de11845d740218c0640d200ac021040200540e98ce302421cf417d87c106e60e12090c201034e0fb41c3812100c2053c0e68163002a00841828309070a32bc09683730d120bec196863d10aa200c2d28c810efd0486100814f039a00540108385195e338c1b98689070e1af4090414f834e0fc400a81a707da053c6d88373070a08020a7c01501be07446a08a19025b00540108f4519c6104415b412190b20bec3aa401d854630c200ac1a7029e0fb42618015003a112c1c583070242086c096438b804221d41008f4508322242183c3fb034e130c01083051e8a1044196806107fe0ade5098752825b08f4096829f1edd053e1de8307002a053c1008387003a112c10c82b71ad60e2c01081d3195e1a2431e8679082e202c6e78770882f008422a844308a2112c20b877d1cf21dba20bc0211c2d0ade0d384bd060a0e2c7ca414f802a204c1de830700420e1c1c5887f0f0e15e40a78d8d0c7618f433b8689056e07fc3f986c902410ef61838021034e0e1c1c587a90ece052c1f68d8d039a1e9431e86d11ed61ed2183c1a707e20c1a1c2c0211c110c1e030842b0f0e069c0e68387002a271c1f6887500420c14184832d0b4a32040b3863d0da23dac4484015860a0c2454d801510fe0e2c3c3814b070a1ebc100863f0eba075c6e281a7037e033c6b78362802b0e1410081a71ef212f41f68d6f06c606e46b78015034e180c0108307061214b465c85dd0f4a103c7a284130f550e1610083bd070a0fee1fd81a6870b0e140108f450ef21d8a1c2c385034e01841f683ff9cd6073c01086010fbe0a047a2841910a90ef6100838b060a0c2454d80210f0e21fc0e5814b070a01846db4371853e0912010c021077a0dc2010c371034e0fc40d384c3060a00841964385834e0c1428d402180c2008439a83850f0e0744735877b05021804100438583a20c1418385fd20260de4369828102be1dec42880ea86e30e140d3830506e212f41f88f9486e3069c1f880210ece1cd43c3901306f207442fe86d31a1a1bdc3b783710ef60a0427b8e38870b00841c2838b0ece1dc41648200870b08040d3857f08960bec1c583850c063de425e85a9052a37ca1c5c3f1034d0e16010877b0f0e074c20b402180420e2c0d383050402146c1c240218716121c0d384c3093a008421582fb02c6154c09082d51a7e1ebc3da84f707fd154e010838b034e35bc7688362890f0e2c182832c8857069c18290828717008410082d50112069c1f687a51b121ed21c3c3e9034d0e1616582d50f290a0606383751b423e3a010c1630042114412982811aaa0e1c0908e3505960e2c407855907090e1e10081a702c60a046aa84c30856008422882530596121c11e8cb50aa60fb41c387bb1f1a1f1436387cd1bda15662088d5a870f058c6aa81a707da0e1c3f4824910450e1e0e58559070e1d222acc1cb04921d041c3c3871e29154e0d3858d060a2ff45fd8b971c9e30121c3c305060e0c241bc8553070e1fcc416836b06d219fc0dd85dd081e22122a9cd890fbd121e0e581a702c6252c1f68553090e1d143eb88091a823c544098d890f39121e0d38305060e0c241b1883d090e06fc14c829706d62dd442a83750ea5154e0d383090f721f1441e82990a3b0a5c5ba4281834e0c14140851b89860cb2243c1cb1e290a060d383ed0856008422882530e721e3c3d2828106e204843d088490f690a063cc81a7061235bc3c8824917b230045fd8281075e0ec45fb8c0905362da2215c2d5040110a68298fe28717069c1b88807071612d4409438b8e8a1cac0d3858d0bfe13dc1bb8f8f0da21b3436986d90d721aac0af86f70d1e0e2c1f68808882f0dcc7b186d90d1e37021dec1a709860ef21ffc51b09ca1e3a1fdc4bf07790dfe20a8d5a86c715fc16243178be610aa120c02d1069069e243851d04820484182830906c60dfc1fd8429083232a4368870b07fe17e422a8443062e15ac0d385911dc6127416c8775192632ac19683b102e22e32120c36306fe0fec214841919521b4438583ff090e154c28e820105ae0b6436686650daa105c0d38799048207f406487da84830d8c2fc8591093a0ba40d3830706121f6c3ba84ff1bae245436d85db10c6022c20789bb052e09022a9c20107f6))) (q (ReplayFast.packedGroup 6 0xc24056819b0342046406281eb03ca07a41bc8845039e20ac1248e5d16d22e5c5fb8c0309ce040c20c83c8847f1f3c3de81df839e1b746e0406583be01943d941df8f1a04640f581e703d2152c3c9879704922f645fb82a917f1019639b876503920acc00d8013011a1e3408c80c50e520bbc0f281db03d21e6c3cb841704921a343438b0b17fe2e5c0d6865f01c6018c032817902ee098c0d5c00b0c9a3efa075c1190e6e07fc3a140e983a203a205bc1ab01d60ffc05b41ab83be02dc126811903be031411f8833103e1efc2d7841704921a2434286bf0cca19f41358e011b7617340d5885b083e09dc2e88603159e21941be82eb10a60e3c1ec885684ef077c08c87bf049220cc06284170d0a199413584f50b9a09a40e7872f03ca07a4130879f0a5a2e5c24e84bd043e3c9c43242618232092406284170d0a199413584fb09fa13d433e82e30d0e1c0432f85af0bea073c0ed821d0982149426f8e5d04c216fc058846d1c163b0a126c37510d108fe0ef8375016d077e3a587610e9e074c39d874b0bea1d1c08c82490c4601ea075c387016f046413b823f056202dc0e880c50bfa13e435886ab1c2219ac31786f51a4e03ac0748e910a3e009c265845d09da3bbc37740b784ee08fc158886903a2046427c8db906ca0ce42708f37023202dc1988333060203140ed81df1a46190c5348a650d9a009c026845d09061b142768cf30dd616c4126830307f9077e08c80b703a20fdc1fc81df1c3e057c3698f6283bf0c040e88119018a17f427c82ef20a23d8c140845d0d9a3434013804d0cca19f4322865b03be09b205bc33303a203142fe84f91a4e343c33486650c5a1bd40758e910a3e009c22e80b689c30ac413b8d4102310ce61588277047e21a46dc81190bfa13e42b486690df6349c748851f08ba350477c86a91d710ac63b0823f856209dc08c84f903a23eb479b811909f203142fe88330672370c08c80c509f2074419c866904da349c27084e309ca17f40f281e7093a15bc358862f01d603a403082290096188411f87288adf046406284f9067219a41368d2709c2138c27285fd05de076c6dc83650602025c027856f0452188470f8a690c5210542dc86450c2215dc2ba84308adf04643348d271b72025c18080c509f209b4242849d09c2138c2fe82ef03b6190c20a85b90a223ae430886db0d4e15bc37146218d02046417781db004e08a432d8eab0b5e188436d824d03bd0ce627084e503a21b5431686af1cf603ac07480271b72024c19c46dd8d1a15a636a9012885b05240a5843084ef1c4413b82b19f5a1d2a13bc2771f5a213a13bc119056217cc7d6883304fe200427f827685633eb4419881b023213fc13f85f303a2031417781eb03ce07a42b4884b085a1e6c0ff86f117b22f7c16e82b08ad3046427f827f0be60bbc2b986dd0cd63ecc3de442d8be607440f581e5097e1c4c2168419106e05142b482a48e2707940f386d302be3dc4681427782320bbc0f581e71c5a09dc41d884b0ae236647ba47119f5a21121a2c35506ba0d1427946ff9a2e0a92364c41f03021b2237bc47109e50d0e20f80bd06860d52258c4b9096211622e4c5c903451b3e35c81a28d93075c6ce46a381b2008a321c37903a2368a000c001000e04a2255c643063112a623588ea88631a8c40e4393895610c42544185884206041c9833b01820d5200ac01503091b1e00a90728173005405c46b5802a1ad2361c0151c9116d600a85b4830700540c146bd802a403235cc0151c3115ee00a857a8d4b00546d44683802a379a256c015095919fe00a8f128cf300544da4677802a29d2336c0151c49199e00a8a6c826b005409a448b802a122a320c0151cf918fe00a8e6c825f0054097463b802a27a230cc0151a09143e00a850e8b9f005455a45c9802a38a22e1c0150e41170600a89468b7b005439245b3802a330a2d6c0151981056e00a815a80e300540384023802a008a22cc01508b116760198e3306211646602822317b10c1e30183068ab3115c2228453089a1edc2a587688aa7128480a454b83d6079c48a45498e2a278a1c2c38506ad146e2058efe8a2307940f38cb8890f1774296445588ce1a92228c03306190ef622b83bc851b115c146439d8a920e72225ca6f1491110e2378fe68857118c814442982b22d4a1fdc09d1ca50d1e284834681af0054133811901ad0e4e20d8392877b160c7c4438b8a823a82146c5830519016e6d5805a870b0d7420f834886b310a45c98ba1044a2bfa184c1e503d23f145d442ed870a2ffa173c14503450b9608c886f106e19fc3e142df81a2195a159c1eb03ce05240a587931c5a1e9a158c6690cce06b415985ce834b16bc2fa8e89034a04e213fc5af1035077e17281df05cd09de0f581e71079092e4178415104d077e12581de82330c2408c8599077a0d641ba842b0eb50466184811903ce07a42cc854b0e4e13d43ad81e503d21d2c0e9873b17fe2ea412c86fc823309dc1fd879b061209dc2a585e11caa200413b81e703ca08ec780808b00c21ddc08c84c3109509de0e880df07f60c2413f81e703d2180417684430716397c16f854b04ee178427a80c31caa0ac4402444388561eb40f281e70a96178472a88111c120b2c11d808b0f090bb618482ed03ce07a4393882a86b309fc0f381e90e4e2182176c60103a2) (q (ReplayFast.packedGroup 6 0xe9c5058e8d13f90ace545812515423ffc113817b146a059414f82b314a2282c2318e1b064e191c3378ac685670a7c545812515423ffc113817b146a05940de83a708c238346fa869313fa331c193881d14a505ee182812502f63ffc55083010446118c0de83a71c363a6c32680ff0c6e0e94159417b824a2a841808463037a0e9c2088a8b045a0c1408f8ce107a237d40bd4305946a05140de43039e2e2ab2180ca8f060200dc7a84301824a2a8423081bd074e292c6c18f5685d71a543058693198e0fd411384a70b1e2ae456c82a910390b960928aa11412286c503858f05050ac60928f571bf606f42088fff07a20b8c1588a0885c7070c2f181bd024a37ec2088fff07a23c5c1618aa11ad21922092c1bd028a0492170c0fd0a7504961958124855f33a434980fd02060aba092ca8f037a104409283d1055628d478b81bd074e0ac4556810304ed0ac678b81bd074e0ac40818a07157205942358d8285630b8415881bd074e18c4349812919d2059450d42e1837a0e9c5038ab905bb059470942b181fa06f41d382b1055f14d41578a20856306f41d38a1b02ca3c62157c46b19d2384c34c82d31db50496092832b05570aac01b802d13f10aae51e8029141504961578125053e2942092c2af147a06f41e08acd020a2aec09283a70656282c115816505550abe0de83c1074e0a7c158846f1eb237d434980fd06560abc16e8a8b08de08ac3398295140d0b76561822b142d0ace4ac82950d6d0ac60de83c114b228bc0828a4f037a0e9c195830d13fa1a740b28aaa855f28ec11589f8824b0c940de83a7157a2b1c15883cf078228fc56b8037020a0abc0928325147e00dc79681bc855f0c940b282ae85630c941588a53158e2af40de83a708222b64235829d07a228fc78b8ce915621a4c34c81030a6a03f43798e1314420b4c2ae42b1864a2b1c0de83a708de37d41928abd04560abe1958a0e855b0aa429d42ab92b2279c6bd4281891e20e213fc0371b0509de01b8f04816b038c05a426b837a10441e842698a6a0192130c42508462adc7818ae083b7076c542425f8446292a126c4b308b107fe16b8ede83d3233c1ba89ca837b10440de81b703fe068c06080bf002602f40e181e9052a3c2408e8023053e092c5508a351ffe0fd4126858d04be070c2f182c30846293452c8a4f075a0aa44e284151381097e01a8fd8849b070c0db8d5100ee05d2125c1c3036e16946a8832b02e907a60ff8a35049600dc0f4424b849a092c547812b8bae10942f1842319d211ac34e8d830c72058c0958ce507e603fc1cf85a915860cac0b28a1683d310440de81b703fe068c05f81e91595093620881bd036e07fc0d180bf03d22b7a125c1ff146a0ee41db8ad483ff066c09d82a103fe10442128423084e0fcc25e84b9068a3bfa0ffc5d70bc616a46a841e9884e07a4209841513ca0dd447041e98846109c0f4837513bd07a646d841911c5076e7818a98835b074c37e41ab8096013453141a588be118c52f417b9e2e2aba0bccf69040a3abc0fb81f90852143c36141778af23dca09cc4ef09e21162075c03b1c4d03162b3856308b102de0b280ec80cb11ac1da85bb0c1a0c4a009c013016e019408c81e710361dcc2a590430ff9004e03280eb043a006c0f281e70026058c033808d1f8d02de032811903ca079c0f480b70f7a09245ec8b97043e2fe205bc06501d605e408c80c5039e05dc05680e502be18b43458139016d05e608c81e503d20184033817903fe08846c5855882f307940f38fe3172505de0328119043a006c0f381e9002605dc5ec8b09049202340b190430ab105de0328119043a006c0f281e9002607fc0bb8b9715fe092404681630ab105de032811903fe03ac0e7821d03d6006c0f48013043e0bd434686850cfa05e40468b0b161a092416e817682f304640f281e902c6152c09d8559102e09243a68dbb034a20342088f8281d703ac08c824b0e7503ae032821d003607940f381e900262f645cb80eb0442152c0468b0a82ef046406282ef03d6079c0ff85590f6e38b472887c6816f1ef46da82f505921562032c065016e1d8209cc249018a19a434681ac816f019405b81cf109d02de032882f00ca1f5408c80c5016e092409c817902f605dc445884f035618a40af86650d1606b613585c7201506ae427811904921ccc06281db1cbe1a1434386650cbe09a40d68e5d01ca097c015804b035506b6056833b083e0d5209cc11904920314126811905de07ac0f381ad028e04e415f88168273079c0f4813905560abc5ee424d82320924334868104d6172c700413982320bbc0f581e703d20b845ed8681035a0ab4605406580ca04e43ad8119088a114c0f4873b09e61394603824b84921d1a09cc74b016e115c09c80ad06fe1d5c19d8cbd037606cc20f8dcb034610242ef823f828a351a09cc73b02321d2c17c86870cbe1a3436a81d3016e3dac3a88d5b084210543a3875704920cec83f826280cb019405b823f027217cc0e884150832093441f87cb04961cc4172807b04c20fbc3018781110e15f41f3887a849b104471f8d00827308fc05b824d083e38fc6e585ab027209dc3de4139816e073c09c84df19bd09de08c81e503d2206c1248b9d16ca3032126c1191ab61ef40e8827f107e206c0bd83051c0108fe0f2844508a607a4279823f1672) (ReplayFast.packedGroup 6 0x35ea19bc45f19890a0e22f8282866b014c02881c686670eec6fb4331807e417a194c46b1b0d0c4e0c381348617159435a430981b63492075c5f91e8e1c3c83a4001800203aa182c0010b91080600082008607000426740b9800202e2180c0010a5d0bee0008f928133000404c42eb80021512171c001203d0ab60008cb084ef000481242758002107212fc0010a8d092e0008618822b000408a4237800235ca0f1c00104e9071e0008cf0838700046a541bd8002166a0d2c00119cd0436000810c82f700042f541358002071a096ca731fa904ae0eb8134824b10d419b4001800204940bd8a78824b0004547812b024a2a7409681a5143a0f1c52b8a2d1e4a05ec2c68aa11eae3ffc1fa8fdd143d06960008125153a067451a412d944a05ec550812d151e092c7ff8039034a04ac0928a9d038606f20d2c001146904b60008a8f025604b4230846708d62a840d28a2f05d629020d2c12b034a08e46cb8f52834b049454e835114b904b60f18001152a2a3c0958125153a069451a8f5714aa0c2c34986990c121a7c379812d14c63ffc1b08a5f04be15740e1c58d1e4904b65478a9500023d5c18586930c12078c52a812b1eaa04b20d2c12b0652078c01d8001152a2a3c2f3827705f60694153823714a6295451781c306160d8434980fd0d3e14ec7038a4d148e043c04e86bc846f04ac11b8d1284ef04ac19482e3055a09dc52942e384ee2912156c1e302562b6c54a8a8f14aa0c2c67a8f5484ef2b6c095425f887210dc19b800506310006095832b055a2a3c01b8125153a2a8471d86970dda000478e834b03c6097c1138a8f08c22a5453d8a2704c22b1212fc00103c6049454e834b065e2a545478037154238ec34b86ed08c23ffc12f8ae7145a290c130c51709d5097e550833504be2a3c01b8aa11c761a64379858f142a14cc130425f8002078c0928a9d06963c745478037154238ec34b86ed055a097c130827702c635dc1818ac284c3049454e800106962a545478037154238ec34a860b08c20fd425184a90a2e14d41304277951e11840928a9d0b1a12846a883bf145629fc2758ae084bf2a3c01b8aa11c761a7431c8ce480032a4c55082ad025609dc0008a63044604b61938a528003097c13b812d152a2a3c01b8aa11c761a54359869d0c721a4c30483f5055a08740958f5506c229c419a831906f60154000835701be058c6c8412d952a2a3c01b8aa11c761a5430586930c120fd41568517094229740968a631ffe0cd41b08ae7063212a400284391ac909de12f812b007e179c2eb8a950a4a2a3c01b8aa11c761a5c37686950c1611841fa82ad043a0bf42138aa50a2e132427484a303f610f423d8f2315522a441ed836110bd097e156821d02562a4c5a48aa1055a097c54a8a8f006e2a8471d86930c120fd4531833506c20c640038276855b2a3c01b82ad02f638ec55042ad82f60c0434a860b0d2603f41718a8f15420fd423084a514962a840958125153a0c141198aa9151629c478f829915320ab45424305825600fc54a8517169207ec23d8ae6860305ec34a860b151e2a841fa8d390b1e2a2a175c2391b2d0b8e5b28a8e84973f4c54741a580aa08dc6e8417b865604ae5028a8b025608ac5b28acb02562a2c1158b6502f62b54236824b024a2a7407181a506a228a2125ce831e7a013456041a5951604ac1158b65005605ec56a846d03e619343128125153a06845688a2904960d5a0bdc17b024a067c54e417b951604ac1158b6502562a2c51e817b02ca0692155c0e30e45092e78e8a7d0df22b2a0f1c125069a2a72095c12b1495076e22084c48387049454e8a59078e28ba0dec42508462aa417185350a66076a0d2caa11ffe0694338412b82562a2a0d5c375129904ae502812b024a2a747a781ab02560e9c0928a9d077e2a64547810505b906ae0d58aa8836f14d41548a21199a2852095c1c3036e04ac6fd81751aa104ae14e81ab0bc6175c2d484c3037a0aac5478b75155204ac51a41bd884a108c78b839f00221bfa0d5c1ab15420a8c0bd41ab9eae37ec0de8abb1eae078c1258229035600a40928a9d1e3e05940368615198e335c15482eb05322aca175cf57020a05940f18229035600a4036861b0c6a048a125cf571bf6282c0dec1b7038605d40f183f5024a2a7478f8425006e11840de82eb1412285c11383b104960fca175c037036e070c0ba83f5084a06ac11483f30b1a34e4373861d0d3601b438c816507622b0a172c4ef0a550b8e5478d1b15510ace21083f28563184c40e426b84ba24720d2ccfb0349092e2c689e0837b04941e58a9c834b00ac025822100d905ee0928a9d0796092a092c12502f60f3c0de412582f604946fd8aa1037a0e9c0d283c3151609ac5288a5914be14cc820426b951605ec0de83c3024a37ec55081a507ea0e9c1168df515aa2b342c78533094e04940bd8dfb154206940de83a70dce1b9434d86f30616285456a417b85c605ec09282b3060209ac78b8a351516059455081bd074e1184706803705620b9419382ea85c705ec09282b304d60c0478b8a35151605945508ad514162abc22f858f05060b8a180c2b304d63c5c15242b382f6049451a8a8b02ca2a841fa8fff044e0acc169829f06020c9c1828a51006a3b12182c125154206f41d384611c1a37d434a8ed314a50c060928aa1037a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c9a2acc0ad0b36114a265c57f1fd9115601b8f1888972cfc6138c21184630bc22a8c2486cb2e945d38b93175219445cb41ff83fe26e416889d285bf106c1ae42478bf217cc4ee422985863d942d941d78b9a079c15f41cb8c0e28c20d7c5210a46123c324417b9eca1a0a0b4c9611ec2253a08bc1170269059e36082251405052635988f0828f1b0410f8a48810b0b5416489188037006c0a3808501d73e440ec85b8803703ac00d878d028e076404385b8828f3ab43218529028e079c0a48089048a0b7c07b4149828e3464196814920ce051c0f3807d00aa1aaa0a4c1471d7e391c75f8e930659051e7c2817b01d6006c49d88e91286250435b801b01d624ec16c81cb20ce145406f8be105ee30b4344863d0e16051c16281491271051e0a38f991da1052616c81cb0292091c0b481670aaa08a20bdc0eb003612f4301852d0ac63c043c640f3899605ea075c21d01d6190436280f3091e3a7c0d740f38c82087407586c501e6112c0eb816300363f2434082a70ab207647c08dd50b923b442df80990082043c15f41af83fa1b040ec81af06c91b1632080eb1afe1b1410e8d190c820cb2079cd131a2e03cc0228d628c83021c0754579868a085a1ffc4b708b10e1e1df83cd070d03ae472832b043a03ac29480f71b2e075c00d857f1cdd03ae05f807d00e6144435c801b03ae15fc07582f1017204ac32083ff026615e42088f4488130f2c8388ff28443033c05c41d78c0612f429685050a5208741f481d701ee365c7af8d9e83af3de425e86030a5a08745e886c481d7075c10e86c90e2a102400d88ff12ea261424e821d096e3e2c5d080eb04421c6a0ebc21d03ae1b12204c01b0d86087400d84090db72e844cb8c208d93180c10e84bd1ef24154362c21d0a5232e423c8f8a83af075c2df8ead04251b0e16a82c911f91af6099814100451ade2fd85f513291a067f28985059225e22d5cceb15360a4c364854c8aff15fc4c282d5120d15fe16b82db11fd15d649d88e9059624e22b1c5010a06104a248c1fd042a070e36081c287ff261447f89871a2a25fa00dcdff0812006a1bfc57f060615d200dc5630b56180c32183ff003603dc296837f09210ffe34086430b5613bc30184f107fd158e2d58dff0d02190c27783ed0c063654278852d0a062f442718cb90f661e6c6c487a287ff13842b183fe8d6b180c833801508ee16a2359c94f05962522358c12d1cdd16ae2d588e481571ae405546af8a0e2f422d5c0bf1f0216ac03e807311da190c83386af058910965b28b2b084a2eba357c1e70d5718fc0658f6c8d532cfc6168c21197241b45f045ab9bfe23b42d585488d4f2fe46138be1184a194461146a196822e8c12b8bfa8b571a040eb8ead0b551a063218528845300a4114442380721214211467d9cfe120c79944238446109a114c229084519ce21e84490ad502de01480b689a31344690466d972214ea1b2c3651b25190e05f86428cd708ac6134651899a194232dc467076a16ec5cc4651812e0d843508f548c930bc422c84f504be37ca321c32b01ed18be7d689548c5b288c551825d149118a614882c28c4700346e846219f6e30fa09fc1d9027e358a30dc6511039186626082448c1b34b43064615899a4122309cba10c232d94610460d94ee371c51145eb97f62d0412d8c3e8bcf118422e8c3e8bc72fe4617825b167d177e01b8b5c80e303c403845d789a6195a2e6c4f50585172e27a8dde8b930cac1bd40a5814a094a229c19508a507061dd8e12836b06d40e08174855b0ab411d45c788e2161a2dfc0731bb916e66be80cd019604fc1bd45b584be0a92038c0ef021a01c22d8c46b08de3d0c5eb42ad891e0ab209fc13f0cd916ae73084e91a5a032c09a459b833626ca2c3c30309e5161675883d088a7062c000444588a61114279458185d635122bdc33f0cad121e2e884868af3075c0d1457789ea05ea2bac0c50b51159e179827919aa01642b3456f80b20862248c32d07d212422b4c50704ce046417986030af605ea0d5c1ab1151159e0e182188a8f099c08c82110b8a04e2265c5810b0a11621cdc4cb13b90e561ca839b07e5151606080468a5f073444d45258832369a287c37311a913fe2008f1a89fb0ec41dd8b58822b04546a244fb9f420fca27ac5870b061162276c485166d13ae13e827889d302947a44131836606fc09881748143028406e44e793360b2c48844e38c060314270c57b0b51133e0b5816f02690a0e2c78282899726f41698928899311e479c42bb83fa1b0412f82bb0606116216fc043011202ec1a7832d1d7e19dc2f0858905be35c225cc2190d7216cc09a44ad88ce134438644a98bb617442d444a5832e063409a44a1838e064402e824a88af075466544358906109e2308ea2884b11847544423809612144fd441d82da05cc09a4413818a3dba205c6b90269043e087802288133e2c23a8f7687ff13c427784ad002905f627f817c87fb22dc45a82cd11850fe67dd8c52838b060c20540f9836a071407c43f78b6a101a1fac5d30bc214aa1edc9cf059626fa1eccfb5188d0f265d68c0304b231821e3c46d1c350eb67338c2e874b02ec01142e58a020b921c7cc6f02062dfa1c3c15902390dfe66f834f20c50dee0d98dea826304c409f80d686cb07640678134868b017402c8134816b00b405a43398462) (q (ReplayFast.packedGroup 6 0x167665c866f1bf230da2bbc18b026915d62f285d90b5114ce0c08e4a89bb11dc2c344a3967e167461044a188c23a640198f0c869337f41a4447d92be0de4456444b8676401a200c401073d0f5e2d5803700662c9a1c2c89f06e622721b1c53311750b7e1788576855f41e473141db8bfe1aa2062c6c7187a319c5bc82b7183502165198a8300fb0eec1574015818a0d5c69d801507d20fb4062832b064e163403e803f03b607ec16f83311ede0d5c220835d1db223b421e8dbf1ba60212167c2cf0ae90b7e06280150b1a0cac193807d007e07ec21f83311ede16e4046805106de0e12042c363010a098614e8b7483b730bc59f8c21184e30b461184670a2e19f203ecb2d03b62f24250807d01722d040188ba2817300e423e407d8d560c3c34e86950c9e182c24684a309062e9200ac0c5002a0cac19382df01be09841eb84a103ca1c54476807d03f610f405c8dd30d6502e603980cf017109866178b3f1842309c616844b0066348428b869709a21bb41af826117f21374054838485bf0cac0628015002616e416f871507ae128401f894b0b661aca250c1db0942145c5d89065187d0b7e193832b185e2cfc6108c27185a112c6118b2d00663484241803f12961a4c34b808d17c21824376804919fe0c6413083d306be2fe478d82df07e50f5e36488f507ae2542364cf3512691b1e11386c397be2f8c5b382b717dd1ace14882be8d572e8c619822d1eb516466178c270a2e30b2167c6c312ea0b3c47f455d96e60ee462a44a187f21282299c379131913fe4528379127d13367658b38888b0d5c27f835c83b7387426641498892076a042c149010a26e4167892286ff30c45b783bb18410bb674b855d0a66305a110cb6717c60ec45f4418f98422dbc1d88c28831b3d1446740c58656031207cc44109e503160c78015088a40140c680f911da01cc03e822105da13540628f6f04f90bb61b18b490b1a32e435586b30aea1a842c8812116562e4c7188e7e8443353c1108216831b2d240c785b906fe32e47a48b490b1a005417686b30cde0d7c193818d174a2e4c5d18f2b199e3a621bfc3650b72005480284451692063c6af8e9500aa353c10b837f011a17540128f491b56335417686ab0d6606ec0d981bf0cde303c764822d17460484187869d0c722d7414a90770d8a33945d546c5976630245a5901918811ade1e58565205a0d52359cb47175e3ff426642ed85da1282355c9e30db519be455895b06f222aa30ac66706dd16ae5a0802f16e112865d48997186d11f60198b2a831f2d240c743d785b225a216dd0051a9d063e00a818f0e2a2cfc5d0803120ae40146168d4f19721b2c326869b1df630820c7c015088a063c09582db064e16aa182c3af17550b6e09583f283330e641f940b985e201f405c418f969216e4193832b06ca004c25081991972184c265818f007a0f5a0c7ccb9054e063c14a8f4919b618543508591006e0c3c5d28b930cde1a4a0c7c2f100260b0415f8583037206c40ae818f0609066625080150b720c9c1b280131abe01543558289052a063c6af8ff519b616e47a48015200a374c731847d13c60bb430a86a111ae09fc16d82d90355063e0098199031e2a0431d8ff28d570a948028ef31ba60f2c303830a8a9330dc60a8c550e0e2dca298c3a116e9133661e8997175d12ae16c88ee84f73a5402a8e93019e09ea250c5b90e2a30845d089971e9215221ebc2930b660afa1b2c0111aa5016e68c849900b50056195801505ff180c296801b0026158a0c6c4ab186630f45f18b410906088c7d7401587ae3e6c1958b490a2a063419583d71f3600541a5906700361aac56482c4802b3e6c00d85b91e920d9400d801306563e6c27880150a620f5c5a482fe86cb0f5c7cd8b4906561454250818c85ff0c9c1b282ff095716444cb42ff83ba30f46198c3517c62fec61b846305fe120c1b0804f099a12aa355c5b9007a05ea250c3d700360d547cd84f1002612842e082c702c20aca250c32b20ce0f5c1aa8f9b064e126c09c8ed505650f5e00d85b91f363d241eb43b39d7a1282130c45d04c102de1d980b68d530b647be46838b321b1a15bc3bb056d19e62c486788b7b16642de416782ce2a220a3c147151119060aa8fa4827304e431fc01b002516662cc80128a37020c03c80890026008a0e1c1fd038503b61d980ec88133d9431f43d78036357c7cd840906960f5c6d58d190c0e34921ebcf9b08120d2c00d8055011a009419586af0a5a180c6af8b490b7240447bd848707ae11f43208dad0376146c321c3c11d69190610b84490ad60f04567447d899610965b78c2117423cec61843d7890e0bb43038dad042e112423e8acf1d9e18543508ff50242006c28a89e3084a360c16a82db07ad181e0dd81b303451026357840906d216fe1b68d188813006c02a808d06aa0c9c008832b0d5e14b43018d5f1f362d2420482171d2611241598a81153510263018409099616fa204cdad036606ec1aa8411004a180c00d82ed0d421524090830f08121a4c0a1869f0c8218541dd86068c2b18545ae4641989634f47038c088c2b2da412b8b268c0f356c0f445918d422d9459982570b21063638a86a88003065c0c680008b9b0b6c46945bf97422cfc6108c23184e2fe461280910c2916e60078d1e8b372e8c61f825d168115fe5ae8b7b04ba) (ReplayFast.packedGroup 6 0x11ac048436591f2105447942ab8bf217cc2fe89f684eb035435141b580b20dba0b3c2751a6502d6221846d08c6326a048c0910169054e668881c81e7176c2f085e501e504f609e83f102cd04f60b3813b0036004c0b38d4903aa04f44dd8175034504f60b3813b05560d9409e816707de35240a98151036a07544dd837b1996334c20f834b073e40c47ce867304862dd40b44365855604f41a8836483ff13f45a88b5482d307fc0b44385802e3d22155c13d0a5106ae1a0839708b104f6260813c82fb0f341ae413d855613340be847502ce07ec1c28011036a04f42908523053e0a4448a81ab07de0fac0b4858116e90cbe2578138827b006c0b3837b19ba06d44dd801307ea375c1ab835d1d9616fc288829f03aa115c09e8401065d0aae0be84cd02ce058c6138c21161e2f8459f804b055611ac2dac29f18611336689817c865f2dd40b4417d82ce04ec11d832502ce0fbc257835900360dec0da8cdd1a4a16d42e68357065e13340be45cd82ce006c00985ce8b6b148429181390b9a16d22e7c1751f4916b62d68d4882eb030405e85ac827b04f42e78174816f163c22f80b685a70b4c4d845cd8a4219f22bac5cd0ae91aae4e182cb13a51a4616982d913710ade6108ba11b5e24720b3c167056e0bfa335c90912f6261a2d9c8971dd222da162ce0912750ade25e8166835719ac3618225163a2c3415b8af882cf06ac2d9824302ce1c546f883f320ce0b140dc81b105660b9a2d9c1ab0486059c38a8df107e616cc12187151be2121c83382c106a20a4c14a83d11e060d3c6e645b38a5206ae26081aa84fb2c9c0718b72835706ac29184710a42059c257801b00261c5413e85b28c932d9459545b38e4e13bc32443f996f62da412d8b26861b2c440b28b708357059c26084af096e0fd419281ab061a0fe414882c10e290fe626583f900360d5c1ae84cd082239142d9430d87ea059c1ac81fb070a003c18684cb0a230a4414f8510861b1c5416281bf19f106ae0b38d1106b2132c1868d11035615ce61b84a396ca2ea2186c35907ea059c1ec86211f9a00b438a82a71be20b041f98293074e0c34349869d198e187c40e8d7b16cd06ae1fa801b00261c5416082890356356417841678ae614540b382431fe20d946cb8c21161e2f846168ba1005641aa1b2cff10a2a1aac34842eb96ca2e820b3c57309e213bc00d8013093a148429184c1095e04e419286c70e4e1924364855b0d663f246108167167e2fe41b2829d05d60b8c048846b16ea128a364c34f0d4d1b1e2b9852104f915ce2b985288d6722a40e988a911623b9445345738d66127400d855b0ae60eb42f18c21161e2f846178b3f05fa00cc233804b1a42026c349821d1a2e003c148829f064a30446188c230a6a12244ff45739186225c1ae84111e5215c42b988bd1be222d2359c4c11a263f2430946ab98422f848368c2c8d231a445a746a99c1222da34bc8b711860b6444b469195e22d340168b35090a2d3c2138b4c82fb250449b88a502fa24f2340c963129e22b44248956834f0c3c0d3842682fb17e40be405380a6308233ec2e3206d173633e82d50b9919f644d82d7114119ae588822517c512ae16b81e8835715d40d58375095625722ecc0451fed16fe3408fee8af3070c2bc45b9a0d222c22d9cd5b035516ae5cd8b3104b62f3a2d4c36f01b237422cecba90cd62c4a2bbc517072515d644a88b105b222a22b0cdf715fd156e6988c268ab3123c82e404980923082299c4f50581115600384548a2323dc11286c289a337cc36f445396362bfc12e8aec80d300b40344433805a00dc57d442396de30846188d7718210a3e23984c48227044c147441b8ac210cc2ad440f8b7e35c21d2c41b1c790e1602281fa86cb148409c852315120b8c618433589f23cda178c66706d10b1e1bc88b081f3113c07c41db96c22f120c1c4630446121455f407380e60dcc1bc88d8822f0c7c819410d86da35c2078c2c7185903be0c1840e81bf0e141bc892a80030cac0ed8000811b145c5bd4015832a15da000c001002a0234198857508a502362ac801480e7239c1ba89ea80a7396c5d0400180a6000403980df0e2a005407780f115123084125810d03ca14440468116821b005407880ef1512043401d83a484f700dc6c241178f1a1ec43b2879305a636ba089c113022d037e000801501be014c38a8b6f185a30846138037011a30bc28b84d11a421a7431c827b17c2108c5d08331052230c416dc691182109ee6138cbf04f6308c1b08d3b1849023600d8d9717422d9416d8cb880a7014c0008073002a006c01d8061017610242c482f10852023401142f18002005407780f100e600ec0f382bd08150b1e28b8c2e811b144404641db817e0052046c7b10f5a1d943d381db0f35015e6248bef1812194462540018002005401d808d066a014e1788eec809337dc5d04001802a065400a803b011a015400080490e2a005401d808d00aa015c5f08b6f185a308c610803708c20c3c349860919fe0f4c1f940499be20fca000c3e7074e005401d808d00a20154029805700920b1c38a8c2717c22a245b78c2d1846308409a8e0d0d26182436b8f5506be30941a78f9b0b3a00ec19881fb08820002163c3a7002a00ec046805100aa014c02b82f1057e0b1416381350bc2419c1b7859d053200061b280010a65))) (q (ReplayFast.packedGroup 6 0x2c641138ff083d7398c76581ea8b53141473185a88c7f08d46b042fb810a0bea1edc2351a250ee61dc869112320b3449143b98d5624c21b0c21d0d5e32e213dc42b0c961bcc2c783b90b76106a139c58f16f9051e1ed863f125902163608a8d010a2a241398a110e462a0c0a38a330dea0a7c553427384e62a2404286c106c22a9c13d8283052e2a0a1b0c29f04e509ee51982731512021454686c1154e0eec0db8291150509ce5468033015a02143608a89044e29241398f4d0c9a1a6c7fd4085828e28cc54f8725015a02145468eb3052a2a5c5308aa7020a11ac13d408594662a340428a4904e63cec75d8aa7074e3adc1b04085810a2a32392ca8d142226cc042c29f01091c8e0a389b28deb0eec0db46b98206048a268c48f09a11ab61ee8eea83970bf402681ca805f00bc014803715e5157e232855f1af234ba34fcde50d5a3d9a136c4f904d919665878c21184630b432c8d4c8c0711242e282188ac708945b34093809a024a2a5c1030a6a35d2038c14700e1033e0678d9282ab152c0aa424b828e092a22ec01b0d3d0c4e0c88147062506be0f381ae8157003c05541a788ba069a24dc21d09351386282860309c1054e0a98f2a897f12fc2b1424d8976093234fc4c909aa1bdc34f86b901ef0d4407b46b998be30ec5d68efb0d3a193c0448671162d1a7e2088683a0c23a2a33ec1d50d9d03a60e88def01d1199e23b84f28127024c01380e3024a3c2a1b0ca3307622a5a092c69f0c1201341b081250631056e0df82c30add03ce0ad80f28c4b35c416042bf82ba0afa1d5c3ab0dea320a1d5c3ab18fe0ebc63d43ab99660eac63c45e988ce09022e3cd61209614ca0a3c147053a29220a3c1ed028e2d9454645bd865604f22cfcbad168a09746304329853a0b6e5b783bb06521a7431c829105b516662f485d50bc214842e34549810e004c0ba41eb86d207ac1b545118742313225ac5a70b3e171a236c9af13e635044704373848a103a089c2190892044a0d6c4f706e606b222ac2890dd90ea681083850ab107ce236802b045607ca10fc21f1c350e563128cf680d31154034436d83ae086409e428b822a04d2103c67d075214420e3c23d000104c610e866681a30f9c068411d8086365c23c85990e4a2b740e384b509d608cc10382090d72008c09c81330516418466a81bf02620e5408e41c788f2365c279868301f23ce42698bd306da0d440df85bd038e08cc11a829f05223fd439185488e4b141c7c347238a1e03ee1f3810c819f033c07d4309881a1304257832506560c2410b813c89c30b8c270457d8afa33ba07bc0871bb603da07dc087000203ea07bc00101ed18ae5928b2904b22c8a073c62b01cd00c601881f0843709bc1d941b59d7e06d410d40dd96ca30f2028c05101b908be5958aed045e2d1a226cfdb187d0ab67048984822b0f8408a420388ca117463341d9890a080a09fc1a11fe9032e26690030e2102165448085154d021e04380ca81d70e8415240d1a09e33aa065c3f1019503361568244819703ac0ec801b01f63b4406580cd01a2113409f8f9c889b0334065844c827f411409f444d889a04fa2d8c5b119391c867d6897e81e703cc1f2471d9b5e014a034c02d1d0201a22dbce71185d13762ed85d109b9101e69d82530b6e101a362c63d0d7e373c79f8f668be717cc21744638d8a0eec350412182422e8c2318c3c8e372ebc6fb8c3c8e3331046fb8bb28e2f081472247139f4e3b9a324c649168114be0e9852e88af115c1bc8f2e8a5f074429747118e2230ea2b0c56116211c466fb8bac87530ed41d48c5c84f336b42b782788e1f2c440718b408e0f22fc20a88c48d4b1a94631467f851204e231fc917124118b603985570a1d14c60df867e845b31445d4822d184d127e29882a48877127c21d41c38386086a142c1030509183667585cb07e5144662b83af18c513661968d19027907be23181ef094d0f6e28883da866f089c19b41858c7e06120bcc59902f1036606c8e2282ff02f40bf42738c1a18b20f5c4d904e5043e0f5810e8e03004c00d88728d6b004c00d87ac8157005c05544b983ce12e2285c6b50a5109562858254857707ac15d430b8b320c2a287c91b06f2143a1e1c3c30af51a9661d8b770e0e3062288c2d9136d139e27389a287870c8436b4335917226220a6c335029a25c2179c3c30a21071e17980130d4a071a341d00501f21a0a37ec3270df908ee760823a8dff134c37b46fd864a091237accb318f91bc65e0899718ed02466108b3f17f22c3c6188091184d1bbe70488fe84e709cc7bf43378b1e0cda376c4490b0637ca079c5d301e5199e00086b089371ac46b08358863f13d422c86670966083418f849a82ab055433fc4f50cfd0b4616b82d1119109c61388dd08abb157462745cd86da34642e646eb8cce195a372cb1d08bf403c62a42378326062411b40b5816a110c5e5845f178d1b762308ef68db7120c71746d784ea0dba365c3b117551b265ae8b6516e11b1e1d88c368af7008c13a857a8d6730f45bc8c671aee306a22bc45711a1022604486a3810e00021e2c3c51d6919f661c8c41075630ea086c10d065917f6016803715ed17965d18c3d045e2c422e7c997188117361b5836901b23f7a288c3dd074113f61ee8d7081af035c66a44cd975a317c1178b1688af0dcc1bc88cc8123) (q (ReplayFast.packedGroup 6 0x50401d8159047a08340bf818119d505fe11e820d02fe060614481390a5105fe152814507e505660698059028e006c00981f703f20a44105815902ba0cb411982c10a6613bc743415d99d60c8c24a862482b305e400d8013204e419c0bf8676828f05740c08141003614bc02c852909be226401d80d31c8613ac0a3820906ea04e462a8c510b1e05640cb839b0b5e38842928da713b20ee42088390832f050400d889906ea3eb20aec141003601642948e2b113200ec069821d0026139c0cb81471c0605fc20686bd042e057428a8c0518122da41c986e70d3633a45fd4217842e0924602858f1811085e48982d905a5065e1ba8c5518a2163c2738e2b1c0605745ff418182820164715801b113200ec283850509ce051c1ba8f9718aa31445ff858f02bb09240acc91f139100ee02c85290076050400d889902ba034c02c8de30bda05640a3829f047a390c75f81b521020dbc339834f069606ec0d982e682b30a7c12280611cb102ae1ba81468077050401d8145053633ac1f9403b80b214a4069805902f2380c23b803b052a0a7c122801b002613bc0eb81bf02b22b241a580ab0a3500ee02c80d3053e091400d8013007602f4833867682bb140c280850701a605042ee85d500b2006c009818108b2057414f81c28303016423b852882bb11042b282288283016400d801302821124227844109c5050600d801300b2142a069c05905fe000409e80d300b2000426c40d38e2a0844069814102ba13547fb800f04a5057602c85288283141c38a805919aa06fc0a08e870c51050638a81bf1d9204e2069c7150996083c1088507028233540df80d31d9204e438a805916723a1c060840882830164294871504de084433f8ceb07e6051418582a480b3130425e8715000204f4247801b0026132c0a085070a0214847ef845508b209440ae805908ea065a0a0c4bd0982132c38a8001027a123c0c08217001a005c0ae80591a2e0504127819708e2148c15d4197802a2ce20a0c4c1000204f42478181042e003468b84bd0e2a05740a0801b00260b0c15285d305ca07220c0c4c1097a000409e848f0e2a06042c185d3027214aa0c0c4c1097a1c54000813d041e0504247819719aa034c0ad8409018206020cbc4c1097a1c54000813d041e123c1378365034a34ec1ab8353018202740cb84b886cb13040008141027a123c00d80130ba2136c0e48253001e345c152825f07fd06061488046828312f40c984c1000204f438a8145064a050424781330b860fcc0b080d1030204d215fc16506c9082e10582be89cf139c485890c84472fc41118c70855f31441188b1284270abc10940e781ce3dd2296c15b1b59131600d80130af5096663482591811125e0158afc89270594094433398422e84618833316dd0c4e6948d2e82df05ac0b7809900260c4c02c812e8923304c61c8be30ca630ca21bc61b14010cf619e82f080eb01d47d243858036004c2e0431f9c86409a0e1c23d048a01540e14307860e177c5d14307807200d45b842298cf20fca087c10f0451068e0ea81a3159206ec03a89ba834f145c01681a683c7078c2bc42f5868a0862174c491092e08641c2856685972dd41f0839e84c7141c37684930279049e09385a505fd049e25e8f6f024d073e0ad8cd509a1072623982e308b104661e086ac820313747c382011de503d62358d1d1a361a5421b86e281c32b24314407f88e616942624075810e004c03f807508150256296890f012a26744d780f5118e105c34686d501c207242f940e18a5a243c0e780f5118e04644ce82cb05aa26644a284c306f20dd418389ab134a13bc2788085063d02564ce80f5118e14b448781c905ea1a1c32f86890c7a1a1417487e30fce18042b889a7029634246f48e09005225cc03180e101c60c1c30784df0202098c04a8ae28ae30fa40e74307839e03d4463837906ea26ac18389a48a5b0fc40e7c1cf13390b3619285a90b79073e1668e090d82073c48782cd135a03d44638375134a15f47a289af134e105418e89a9067642020e7c2cd01ea1bac657868d0daa251446381cf0d8226b437a8375134a14141f589a70ae21c7c7e58411093a14b471f89af082a26a237ac2cd1c111bae04582cd023226bc7a28411082a04ec7d289a902ea3e0a166c6eb059a243a375c9ad05b22672166c99d135a0b5c16689451332022c32046c181ea231c4d581df13390e6604488e4838b008c1cc81c481eb3ab407a41ad92ee0b2c48140f592e6006c4d586c1011226bc27281ad01ea2692360cead13391abe315825b04ba2d6a270cb7d0b1e2de2042c08509c1044e0428112896b021425a4237810a08da08ac0850229033604280cc82cf02140b344a5810a12922bcc0850af1160604285808b0f02142c344dd810a137200ac0850029133e04284ce883b021420e4345810a0d1225cc085097108060428200860702141814099810a0262171c08505c50e2e042838a84bf021412f41bd810a06f20d2c085034904d604281348d4702246af428b810a0a2a1b8c6a306e11aae1f88ef514cd1a8e2d29037089e299a2b1c56315f1192e58d816516f50c06042830080e301c4351440b810a0754205454b8b76152a062ccb9053a0a7c14880c48847045c37540c5843a192c0008163018a108a348c3eb0741192e3258ff1046208945f5464b9612) (ReplayFast.packedGroup 6 0x7a600981e904970a1c36b40eb82c606140758ddf07422dd412b82138e36163c38c40eb81d605a2053c32b01120c9c5a48221000201140b8817302da0fbc1f580a71972127c23e40a7800201dc0408089093e004c2878e6304260a94143904d014d05a605a8b7502d208f65b78c211fc230a211cc33b0b99088623b82211f0e137407c82010ad608b61f7800084430004110834f0696006c0098171010201dc33e422182e20cc4195801b0a2a08b423b832707e20fbc84086431de20314183868104ae3164110906b092108b602a847700020fc41f786030ad507d67d88b3e83cf195c2ee8dcc83cb0de4082418592da079c4b4801b116207d41ba895d12a6074c70281e50d1a061436a8967082a0c5a0facfad12a5079e1cc82c7020907966c4896083bb1734062407b80f6370410b41cb895e0ffa071c0e314722c040138b2e82c31b5c284850d0825029e13a80230cae029c09a41579fea0e745ba412987d20c8a092c5a5206d046e2fd85f71305044e19a85cd018a13fa088c4830a2e109a085c5a30c85041661b8045020a40ac5d440ed8b4a044a022c04501da3f3c0854105853a03b60228c37020a0e9c05b8b7307763adc62a4045823631440768044820b04145b9829d022104160768b13020a059461341138782150481b4105820a18d40014105820a1a645d48a37186d041634c80ed162600a414f8c551a3a30da05bc0b7020a313462a8c37075e04460768c37175216746fb40b7816e0a745b940b7820a055c08280ed016d0416626810502160a8c3638b72821703b42ce8572820b0414076829f0b3904160828b73186e37dc1518ba8820b313408280ed162600a46138165025218cc30b810b18a22b4c61b410b81da0c940928b1281db309c0888b73186e0cac62880ed182a042c62a810d8b1e3b1a085c11116e603b41958c37022600fc628905f186e00dc10e810b021903b61958c37022603b414c8c5481db30dc0888b73065631442308037184e0eec2c7810d043a00040b180ed07de0fac2884111986e0cac0888c550546044a088c171065631440b0810917ce309c141811082c30cac08dcc37022708b42514111852e3052022c161093a0cb40f28c37074e044c5b98045054631541da83af189e31341ee8111073e101420082f3182a315424e8c2705062f9c27e8275099e195c7b783f2822712741968b13186e0eec1d88c55189a0464613811b0225058661b8b13005a309c24e82af021b30dc0b08b7308c237dc5d48c2702d6315414c8c150206249c569816316260004084810d17cd05ae2c780f482c330dc23083111bee1a645d486f3052e0a8c60a8c550a6a285461341578656315461b8c4d0762041458982dd184d049676b8c428227305461b81651aee0a7c62a410d982a040c10e82a9021a2c4c01481650096065c1c1410d982a08740868ba9055230dc38281130c8d043611c8c51182a04341418c54821b12740fe8243047a042c60a82a9043a30dc158810c821711ec085823317ce309c11c821d186e0ec462681250b1a0f12092cc3718a2118460a82a9090a34dc089ccc7103a04361938c428217309c11c8c5104662f9c60a829f023e31542ae81b6821302244a540cf874e3fd46ab8206819b0cb40868ebe811f0ef4066401980320a040679020804b009402ecc21065216d2012c48f00ba023c2608219057205841538025037e06c45d08c1118420a941c58efb0cda30a2047c48f011e11c408485a5051e18fc0b54109811e11c408484b50c7d023e195808f08ea08d468b83db0c7e003c2d2810b0bc60242085c05d04e2394c180408f8216023c19281eb1da20cd4378410b811e0c940f58513075a2e841fd8301021211cc24d86108213017401281bf03620a9415c8113019f0874199408f804a023c2d28daf0849023e047821d056d023e247802500ba086414782b90549009614d8fcf00ba0a6c6e88157004a0c940df81b11b5a092c351808f00ba37440df8dad1e922cb2047c08f015230945878ba11842308c015846f061e2d9434981250b39009614d80cf00ba123c10c82b902c20424020804508e20eb4220823f08b60094153810b177e2f0c5da866d061d042e0fa89970c8e31ac1708c7882130a6c0678041008a0174085848f04320ae40b082a703ce171c2c685a507da2e846088c21186219d44cb8c2913c609c412840cf80ba055c085829b091e086415c82bd02c21a8c6e881b103ce008c19281090b8e169c0678e631f9e161c6178c27066a066c7334109811e116c220847308ea08fc5878ba11822308c6108c31185200ac0ee8109075e072a14dc23502d72e8410e861082af05ac14d848f1d3e08d410e816316de055c5d08c291d3a30c20abc48f1d3e0a6c11a815707de03aa14dc48f1d3e08d40a8815707de3bac0b5821d04af2e84610818f1bed094611f85810b4e0522127c189032604d2124c0390bf900d601b80351df908a6482889720a223ea10bc5fb0bea27da106c6af0c562d8c12b8b6a816f309c6288b1318aa02dc626400584ba0012105c2ab085d014e4f18052830316e41688180841308ac6184197998e03f47538e56830322c446982c9119505fe3e981d681c700cc016803915d500160718469006233f43268005072905664c5890105b225f20a0c3bb1879034e634858f18c900ee0698059028e)))) (q (q (ReplayFast.packedGroup 6 0x28c2b2808306560b34192807f0b4a005461080bf020a1c3c35583f3153600f200ac0a30aca12bc041832b0a8614f409e84d102b60b3403f85a50072265c5b2859d01ca00541d640e5845603942298b1504360ec457c403981461594257808300260cac2a1853d027a134419285a508e600e415382191e62408c0068fa5017900e61958543173e2eac5d880390a762e4469040bf8aea17140c040a3895e01fc23983851ab20d4c1e5903d0a5501fe051832b0b4a11cc2b58ef100fe14fc29e81a5017d039625588de8147159405140bf889204f413180be81471694051832f20ad028e1d3832b0106004c2d2847307de0a5414f80e508b2072c24780a306b21c5438e40e58b4a0a541e583530656111c82584d7017e04f206dc0c706ea03a205fc3f5039d020e6ff80bf010502f632183f31dea03ca059c29f0475020e00d819901aa0d7203bc48f09823a7c02c802480a700941614009820a27cc4e88077125e002420f805280ef0e644e8850f05f2356c3448411082a1afc4f7903b067633644f681e702960d9a004c9d113e60024029c9ef082a0e6446e80530d1a105a004c13b00123e0a029c6d51ad900261cc88dd03a2021c05e80c1015a1c040ba85ad07e2018403b808b065627c4205812b01ce030c28780e501b6057c36980c50e3e08e40414003816618e400183bb006e1ae40048c1f041e048c07f83b1074e07a4327811f00a6305c19580451dd604641e98331006e2f2408587050446087c2468bf282172f245ca8bb7029e33fa029c32b01fe04942a08eeb0746014c1ef818902162eec63a848d071d042e2018405000205cc20e81e302b610f4085418987d60422092c32b18e604941988bb8824b123463640b38c72000c01b86b900120ec460b8639000600dc09180ff07761ae40048c1f074e150408c81250659002614a820f0c72000c1d883bb03d2193c08f800901660114634818903b632b467681a103fd06260778000816718e4001800907762ecc327863900060eec38282091639002631c8003023e2dd410b820f006e18e4091800900060e9c313861f07420f7405983a707420f4c1dd8d13023e2c74624814106721962059c11f03120eec01b86e50165085e10786390006085c1d383a107d6000210bc11f16e9083e01b86390246001c00183bb0d72193c08f821d0e0a083c1108c1f16ea0eec1d383a107a60f74148844317aa085c5e64221853e193c10e8705044218e436580028443083c327821d0e0a00dc31c812301fe001c00183a70d723bac08c83d3052a2ef45db8461042f120c18d86090d2641ba107c64f043a1c1401b86390246001c00183b107760e9c0f486b90c3e01b4195820f163a085c14c8b1e842f130c25d8eb4841f130c25d8b07160a0f1458141e9876e000a00ac0250029073619a807311ae17bc6de84568387130406a8013098611cc150829f0cce03e477983ef0c860c94195833d074e130410e8257020a1584364816501bd04ae4a8812b0386257a095c1e912a20fb40c2812b039a22ba0f4c3ef11e907361f3857d12c904ae4a881c312be1ad409541c39b1225aa0dbcfd7163105ee0068017041e05ea0d7c43f089e134c1784199879601fa0b3c48509062fd207bc517020903be1f7869081ab03dc044902f017e0d5203fc5a50ce601fa043c98301de17e40438905039a03544c782d919de1a2438586c5093a405a077c9911306356c4c9841907da2632043c3ef131a021c46081d113263dac36c868f082e260a06cc4230c29035606a83eb120903560e683e913220f9c4c680d50e3e1b643478cef1305035620c899280f3035426986f7065a008c03c408388da10544f7407981aa134c37b832d008a0d2c1a780d900f2020c009836f03661b3a06cc0d509a61bdc1968a6b008a020c03c84f308f2398c2f085d50bba10240e140d5802603641b58369037606cc06a85e10baa142437b81971ede0cb40b380830a36022c0d78351004618ec1b48f6f0bba036400981b7033203ba0dbc3691ede17841b581bf054a15347d483f2835f0da42f0836b037e33641aa819b035e0f9c1f2854d054906be1f983d11e060a920b3c5dd0baa01140b3832c832f11e42c34193827a13643118d1683132c9c5a583bb16810506633814116f105be14a8584821b2bcc57a8aef021a2ba20b4c2310309058608182a9032d0476300824680a30584294811d1b2e0874833804300360a740098515017a19dc028803b16de30846168037084e41ac2418be11d7e308a028c1610a52006c14e80431b2e047405e834f0026014203acc3d16e231045f181b7182501460ba85ad00ea0144193908082c313046894039805a00e457f414784b22eca09ac65b08720192099c50509890456043816e81d717fc10b40cf8072125a05ac4750c7d014e0df805281570a7414f8b7c814f06bc36f40a3a08a171a040c50704f1014e0d88114807b02ac44c4023802600f40b88045053a0a841498145026608dc0c4819f0326066c01183270656029c535834306aa1a0c0518135043a0fcc67583e10102051c1d58052810303e40678080814f004c17f84a902c203e47208105019e143a040c1050e361c647a58052808b029c1108b49065602241938001008a419c0b883f101020fbc1f580eb06c2127c0b182a5016a0e840b481e9047a004c16b824b11bd) (q (ReplayFast.packedGroup 6 0x2de2012ce63021500661398b6e802f0cac09e84c1095e01640678219002e003410a856f002a010400c802507ce0c9425b809907ea02041f2813906920d4c2528444819f0c9425b84af0272034202cc3eb00b10266184802280830cac09e809907ea010204cc4c1065604f409d84bd02fa033c1f940418082123c2608191030e01dc17a8099068a043a067c48f052633ac798856f049d02360468104806b0924067803482ff0e643834013802606ba0bdc399039901e61cc807882270e64089417580260cf20b7c3990451057e00985ac81b3004c06c415d873211b2097c013025d056e1cc862c82ab0e64297414f8732115a0a5c0130785050e1cc836281bf0e6406f4139802606aa08bc013022d04ce1cc869682530e641fe4125873216ca090c3990d5101ce1cc807282370e6423e41198732143a08ac0130d6d042e1cc866e820f004c1fb40ff802612c2079c399066903b6009902c81d3004c24540e787323762072c39911ad03861cc889e81af0e6445240d5873222ea066c399118903261cc889681830e6445b40bf873222ca05ec399114502ee1cc88e0816f0e6446740a987322342009c3990025029e6108ba304562c42050c2190b121022027c2a9009e0762047c0230255002e17786650d760324218881d085a39dc32a860f020e002a044c2d51b01021661e828317c5020e5b38b7905062db2038cc21185a30bc0d38b0e80b7145c83540558b1a0c1c0108b65175e1b6c5d2405382ca0702028c14502de0a92023cc1d167a096c5fb403d8656008e0068528803f0354011401d801a11e429c401b808a0cb2006c4ef09e2006c009800d0982148429185bd095e072c00a80a704be007400f85cb0ade156415284e9099d007e27884ef001a148429185bd0036004c260801f034a0b7c174401f89de003426085210a4616f400d80130396097c2ed83a90076014a00ec25f0982006c0098d171ace003c27a82df1ca614b2006c4ef09e2006c0098487003e014401e8b49032607ec09e832d0ad2003465f84990a8e116400e828900e100f600f8051007a0fac726808b008e03341a58082808f13bc2788154807b011c27784f1027a0cb424c805f007a0212023c01f00a2006c1938023043a14541eb803b016d007e05086fd0142011409e84d90932017c00f8e431f39007e27784f10142011409e848709b215a42838cbf00be01540239067003a022400f800f04a6016a038c60d00e2057202dc04500aa007409e8cbf0036004c6d5805b011e404200fc10f003e02a406b40478142121c27784f10036004c05d80bd008a04f426c80470932017c65f85070ad21164146801f0266035c7ce80a9003902f605d80a100ab049c022805481771bf405040b7984630b421a8c2081430cb4022808b043a00ec309408589821864028808501130d2c00e832c810b186402884c10486419c14e80e10c0e0cb43418dad1d7d01c619f834b0036004c18e84ef09e204f424c845900be0a3403881b90362050a038c4ef09e2006c009813d093211640bf81d70a860f443418297048a016a01ec3250036004c22c8085025100761aa8411064a13bc278801b002604f424c805f003a0f9c191840f019a14c4818401d89de13c400d8013027a126422c805f07e60f8c04483f3063a0c9427d813d09de13c400d86fd00e2081405b803d0ab63084614818d075e00740c74071827a19e475f4055864a0d3c028805500e20fcc1f1824509de13c400d8013027a126422c805f01130db4144821880e30144192813d07ce0dca02ac325027a017c24c8f9d022a0dec8184031843a38ba015c02b0c121a4c3708d21188e3a64632402b8056348434a860b00622fac74c8be480633cac76e8c448057311c7958bec80430fc40158c21053a0082015c2ff187a30cc24181050b1a04845d18131094e1b8437386090c3a00c45888245009a3994015812b06ee01aa018c58d184230f46198483017a2dc40988ba3020a071c02a8031004630fc1c68b4103de18841d9821b03d60282018cc2100023c0461e858d024230cc2418131094e1ba432780bd16e22e8c0388b41141a00c461f845d0d4101c605d807080432dc419683f1017e0224009800107d20fb408f8021186630f40fe81c70002087408280e5018230fa072c517086e00241548c1307420a645ba40c183f230cc08284c909e62fec2698651186902fe1f8832d0b1a30f46198be31842120c08480bc804312fc01040bd823e0c1c7078ba2816706f4147409b96f62be404d8b70814717fc08d8984811f0d041cb81cb0b1205ec6f882110272149c1ae834301820712029c0530581020e09d81a280ff0c940f540399fa22d7200ac2a1053e11cc0418013002a0c9401c807f0aca0cac2d2808f008e028a047c29f08e6020c0098015064a00e403f8a6b1cc60cac2a2818b032a023a051ca6b0b5a02f203fc33d049900e601c832b01da00540e184c1043a020c2d2854f093a041446b833501460a7c03f40a388ae14bc06f82d90b2901fe00983ef02763e942878175167608345b283b10b5500e601c80150656070c03f835707960dc203fc015096613042d284731ab202cc289860505c500e600a81c3014500d601a8b5e802b1694239864300fe00540cc8039014734ec1a940398b4a415a00ac083002612bc00a85990a4613bc0e44015853e) (ReplayFast.packedGroup 6 0x2c6461e8c2d16f2119c0b28241000e070414f8c668163005c14e810501e206dc02085170052059461e80af9a4202a6001869c804b2dd403c400d801a0092004c00d0011028e006812a810f00340434099801a044a04bc00d02dd025600680b4812700340ae408f801a050a046c00d01bd0206006811a80f700340a44079801a046203bc00d01e501ce00680e680d300340724053801a0382027c517002d001614e81450336002c00b8105064a005400280e315fe2ecc5d18b2b1a421a7431386f9172e00340828ba303d611141828118807b04140f680630a2e0372002c03d009e014c2e7800d03da005435882450256005c0828005036d014e006801703da2d2c00a822f168e091407b812a809f013c0f68015007a32da027c10503da005c0398e68807b00f40cd835c807b005c011819d16822c4408281ed014e0012011c023033a005c75281ed002e2bb45b2803d132d01360f58f1a807b08ac733402383da005c0cd80231d760d6c69d874c8047066c0f683b50b3e265a00bc03b1762005c58d802302e201e4000403b853a008a00bc023053a005c0308fe900ee2ec200bc023064a311c14e849d002e2ec41158c2e804700345bd803b163630bc0b2803d004608c41128c6517da005405a83ed07e230fc226810520b201a2011c03d16f600ec58d8c2f02ca00a461f80230d3a187c036800700a60a7c634403d985e2ec401e8c6516f610ac027864c807b00ec58d8b7b02ca00546348e85009a0c94623403b807a2dec045803b06560fc46178c65030a034c011807b0d3a2ec4327842a807730fc5bd832b18ca16dc2f3803b18d201ee0458330807b000401e8bb100f3087403bcb65187d00f661f8b7b065631942f3803b18d208cc6178bed064e311c01e8655009f1a6c011403d809e0a6460e403b99d21a7434a864f0c1600ec000821d078e2ec41198c2f066e2fb201dc1631aee30747f080ef18b5008e61f8b7b006e33a4634801518ca179c187401798ca013461f802d00c20054634846b04820c3c34e864f185e192c0f9829d17610036011803d027a01e401d800d06ba005c03b8fa5056501e604c84bd1eb9019e2658b0f058a048403386ee807700f4093803b07de01e201dc03b004600346178c21161e00b428a8015186204d40d08c2a80f301e4011801707e501e62a48fa480e7145c031c2450d62023a02ec5eb07f20eec1c4404f844e013a02bc5150145012621f804880a30e9c0ab4049889e05d2010c13b02bd00761dd827e802708c408640118dba120c276400b80220f9c0098011003a0fbc0068021043a002c082807318422d9402e8ba08017015c02880130092004400e83ef02aa008410e800d139a276c4d0814f01522494421884713ae047410580c71cb2036c34f80b1015e1dac36680630015015e009800d00ae053c0824057802600441f78021001a015c082807381ca0b6406f4057804200340758013002200741f781550c0a08741d384df18423e8c17e8b650d122e8438584790992065c2798bf90ada131c08281e101ca01cc0bd84510b26165c349855508750146009804900220fbc0aa800d09be021c079814c80270124008801d07de055400680210c0a03e480284df00260c74082831500a2015c0f6847903ee065c80080d9022e052c2b6858b074a030c0dd81bf050e04dc2148c9903fa0df41c383c106aa02b4352807904ca021c1bc817e80f3198432e86630d7e199434583d500f6275c136899e80af003400986fd0039014600680130042181400e85e1032e1bf2024c01d002200840288e35001a181407c9005009219ec0cb4049803a004401080511c6a003430280f9200a012433d83028093007400880511c6a0034333804880a3003426a84c90cce1bdc0bc804988420142010c3ed0021007e5958baf174612845d2401d803a003400880f9003e11dc1d3900501da00840248351079e0fbc1e080450262095c06581070ac20afc3644049801a401408a40219b2e045200fc00d09ba03a480280b2803b004400e800d07da415a00ec01f002210846cb801c803f00441d383ef02620fb40c2801b84260122008c105016e0034802801108e20c9419584b50dfe1bdc6998f3900260394263821d02b6310469e8c49163a312c6048093012e19445a58d6517de0f6c5d9401180f202dc00680f9003e006c010831d002208fc0cf82068023007c00d8021063a01e405b800d01f22dd41d08d4500223fdc1524021803e006c0228079016e003408586b1018a176427e8b74803f01e4006801f08f21bf400980731b12053a00fc079016e00342798f390102134c1218327003e004c3538b7500e6015c2ab80e507d200841d083bb0105020610e8079016e003479c808101e60234196801f04663fd41a884630d91023603c80b70dfa13f41304081801a3e1c79c84f300f202dc8028013063a0c8404083471b560c9c37e81b3037e06d405d83f3181e0e8428e4079801a03e403c8325020a04640678117011a025205dc12f19a5025608c81dd0235023603c8105001a00241bc80bb0232033c79c8dab012a02040618325064e090c0fe826d0cca1a1417c808c819f01e40828325064e003423c81a90d62046a03cc079020902de0068477020101e60068119002701e40098666811b0de405b4081801a13cc7c385d680b30c9c7314041811a))) (q (ReplayFast.packedGroup 6 0x34610800302620baa003c013002a005c001800d0262001c0cd800909ca258c0088245064e0152003c015001a0f3c1e583c1060e001c001800d0262004c00b8245064e041400f8fb90c4204441ec401f813a101c00f4007802a000c00681310002001a00fc245064e01341a940199dea094a009c00d167234ec1ab4011800600f400484e513ea0b644ea4003800600340058b391a760d5c001c01307de000c03c81048007004403f8003064e07aa009c13b001a004c5ba80ef0549004e1d386ab0023002c00686210276005c0078011076e06841e4401187de00340058011002a3ee400b80f700110046005800d028e0fbc09d800b002e003c00686210776002c00b800909ca041403c8dab0125003e01c800d853a0034610829f001a0b6c618400d8016005c006829f0522003c56d81050022058c1f786b30a2e04fc004401180c20a440008109043a004400c80830776004c01b8030803302ac01b8022802701f4041401198820214609400f801e0c34007800d053e0a4400b801303420042009c04715f100460b2802d16fa2db41348b76801f0034148829f001e005c0088c4118262c44232802900263fd42a58c3a802706840064011801a0a440078017006e02ba007c29f002e2be45b88b7d16da00b429a806503422dda006c00f0026025400a800d00220f5c00c801f044a0a4436140198522006200fc00f012a005c0128291003d009604a83251f4e05942f4401f82ca304c5f181610c621ae2009c00d0022003c00b829f0086080c00983d702822dd402e8291003208c400f8243004a31042c78d4318660c7c27e402581520c3a00fc231030a163c00f4019808e2c42006c00d00222b6c01f8033011607ea006c011087e11d400c8033011605cc0b68327020a009405282fb083a01c40064019802211d4021847b08b6003c00981410032007e62080a920dd00661dd858f162207e40b440118032007c0308adb00210066148801f002e00bc5bc829f0032009c0568b7c805f2be400780950095007e007801f005e025414e8af90097158c5b3804b15f209f404d402f853e0a7400b805302c6080c00f8b7116f22be4118827d00dd007e007801715b60a7c1938053020a05c41fc84e100d1004600b802f0022018c5b8401180220a741fc4011820a0c9c14f81eb00f20fbc116801f043a004200fc3ef053a007a017c01715f22c641518291004e2c742c780ac8027047c0218027002e00bc08f829106262d1c5a5801302d5011e586807d1639009e00b82030b362c4461e8b411882009c148858f18263a5c381829d0c6e2dc40b28f208087058c0b2803316220a44586807d053e2c72019c3d7002e0a7c000823300a60874082829100ea008c03e803182d6306a011cc6700b62fba00fc291003e2be456d829f01062df200fc01716e20f5c0078fbd0d3a187c0118b790462007a011c061012a0c942b1827d1f4e01aa00fc49d053e02ac029801901e9003e00b800f002a008c73483ad003e04b412280a309ca145c317401f801e005c2cd80150b1a0fc4193806d0262007a011c29f001f008c14883f10046163400b800f188230c45a580330156010c58e8adb064e00040848c6702ce00c2021c16508be011a007c0230b1a005c0078c2118260a745b883d702060144029804300ea1c0c084863709262c42028c29d16e2308456d8b1102ca011c3878104801f163400b809f15b602b456d84c307d2001468b8051004a003c12a8300815b119402187030d3634bc188802d15d9010e2328042813f11942c680530b421a6437980439d2e106c17684e50b7600241df8c18804732dc0118293002e15fc2c6859b013e357427283ed0011008e65b801700860a9429a83f10046166c05c80650b3e0f340508053001213942af40a186560012034c1eb00d101c6062826f05f501b614f801502621922011c4df16820a8414e8b4b1656008c000821d0c9100465a38109064e07d4008406389be01b2029c4df00a6018c036c29d0b35018e03184df00a601c4036829d08a60eb409883270c92163c00f406389be014c0368061020a145c14e806280db0a7470e405380e2137c5ba805d00da014c1dd8af909be1114082804104fa0d7c256405389be2dd402e806d02822dc458881050e1e308428b816500a5020e57c810901062dba04fc57f0776166a038cc311882137c1c48cb704060a740558b7500da2c740b280a90e1901b619381eb0889011e05e84e500a5010e5cf825d167900f649984e50011009614f82910bc60fe41c4804700fa17aa00fc0ad04d6007a010c5e5076e1332001c02507d600f4001800b06a6001c04f86b10086008201ec003069a0cb402f840f018900960018105007a0d34196805f0262031414e83811a32103c2e680fb07ba009202fc003000d00f6001800b065a00f41a94003843a000c122403d813e001c09880c50086017c24c8d190142390c19140078016005c08280030146145c01e8bae8007002c00b829d020a02cc0018c2116222dc40148165053e31042c785770dce18dc30e806d000e048a001c017016202cc14e810500062c3c5438b6f086601c46a684270d261a54240847f01fa182c1c985ef065230c42c982990e123044142864480070a7414f80b51a9a1a7434a860b072600640b28002816b2be458e80370b1e0eec07a40b3853a) (q (ReplayFast.packedGroup 5 0x15c0998e2b001200b2002c007048a0a7c0aa83e907da000c043800f005a049400283791ec61b4435f8003010e0de400d800316ea0df47d6897502ee2602007c003010e003c092866b0be20022007c003010e12a47b783ed04ee17b4017800f004900be001808700120352015c02b00ed0046133801080471c5c011402d82f2008a015ce630045005e00b8ba08053023c3904017803600a400381ed054a005400b402985260a54005802b0006265c014402b804e000c48e81ed000e00d42d8800303e2193430e86fd0006001c0f6842516e22c446bd8c328053001c0f680a6804f000c05181e501ad009600d8140802300440018023004a022c09d83f103aa334c1f7802701820334094855101a9009e08e800986f2404c36a8008804b0fc40004023804600440ef8003017d008e001896e804302841f880030986005419283ed020a01dc04780491cc60dfc07f8455059d003e00781048037001c14e80a1002f1ac402f4005835a25fa000c0170036000400180870016019c03b80f1000a01fc00a80911a26109200bc01b02c604ec0ea800b002e00842e4807b000e2dbc61089bb08ce3f841f7828b1851008600d8003010e015c00e81d305ee002c07882c5003f154c156401b8006132c003801a803b000c08280c106f2021a00dc0030c8216fa00cc3770209004e043800b0b21003600180c8801313e433486fb0a6e147c0fe849d0486001e003821d008a0cac0018001020a05c41f583ef00260264047807718b2112c0a04007864e0cac003800d0466000c043800b00120a74020803700321634082807706be00aa00cc105000e00340018087001600ec28c8013064e0cac622823317d61644045807700e60d7c02c8153012e0aa415a4009820a000c00480868027000c0278086801b002c195800d0022000c48e80090209003600680118006021a006c105001a003e005804e801b0cac5d74009809e30f2003c10500020fbc0408171008a0cac0518003002e145c61e8141123a0a7c5d740038016004c0d080030026001c0cd800d060e005c7fa80150012348434e864f001e0edc5d68b65043a0004010400f96ba2de45b28671043a000457c4009802e0024082801307f6027400383a703363fd400a800d060e2e8c61e851703062f8c7e182010031002600980070336005c006800f07920edc310400780260684009819b000e00340018017001204c43888333060e1c6c00d871901ea2e8c13d8b7080130cac003800d06a600240088b5d16e22be44208b6e802300340088d3b1b5d004600681651a763f32004c105001a336c00b8003011a01fc0078147003a1882003c007002a) (ReplayFast.packedGroup 3 0x50002008400e800303a6002c0438007001200347d180f1003d00360018009003a0b5c0398fac80130014013400787e2001c0028003010e0074013800903be0032004c00b0006021c00e808905aa03c409040058012000c0028325002200ac0824009800a022c12283ef1f4a054400d8003053e00a4165841f1fe90016002800900362dbc00a8003010e087400b8c3118420dfc0038235064a2c3c2358be118463e9c3898ce909121a4c3048019063100260078005093a000c7158133010e015c0048f0f004613dc0ac400f804200160028003002500160018087000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22647 : (runProg 6 (evenMask 217) (s22647,get4 s22647 0) p22647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h48 h78 h88 h90 h92 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u78 Z1532 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1538 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1543 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1545 78) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s22647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4426 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z940,Z5970,Z940,Z940⟩,⟨Z2326,(R (R Z7405 u24 24) u88 88),Z2326,Z2326⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u100 Z182 100),Z4688,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1235,Z6348,Z1235,Z1235⟩,⟨(R u49 Z2596 49),(R Z7677 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3595⟩,⟨⟨(R u1 Z411 1),(R Z4944 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6754 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2834 127),Z3847⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R Z5367 u86 86) u96 96),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z2086,(R Z7128 u98 98),Z2086,Z2086⟩,(R u127 Z3056 127),Z4102⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4484 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,Z6040,Z973,Z973⟩,⟨(R u102 (R u78 Z2392 78) 102),(R (R (R (R Z7502 u24 24) u88 88) u92 92) u98 98),(R u102 (R u78 Z2392 78) 102),(R u102 (R u78 Z2392 78) 102)⟩,Z3372⟩,⟨⟨(R u65 Z232 65),Z4749,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z6392 u24 24) u88 88),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2665,Z7786,Z2665,Z2665⟩,Z3644⟩,⟨⟨Z463,(R Z5004 u96 96),Z463,Z463⟩,⟨(R u100 Z1798 100),Z6873,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2886,Z3881⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z5461 u96 96),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z2133,(R (R (R Z7203 u24 24) u88 88) u92 92),Z2133,Z2133⟩,Z3108,Z4224⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4536 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1020 u92 92),Z6164,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u113 Z2527 113),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3460⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4796 u86 86),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1389 u92 92),(R (R Z6468 u92 92) u104 104),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u100 Z2692 100),Z3721⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5206 u86 86),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u102 Z1905 102),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u113 Z2946 113),Z3992⟩,⟨⟨(R u79 Z752 79),Z5633,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 Z2165 108),(R (R Z7231 u92 92) u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R Z3200 u30 30),(R Z4284 u86 86)⟩⟩,⟨⟨⟨Z141,Z4638,Z141,Z141⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z6238 u24 24) u88 88),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u49 Z2544 49),(R (R Z7562 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3530⟩,⟨⟨Z360,(R Z4888 u126 126),Z360,Z360⟩,⟨(R Z1468 u30 30),Z6668,(R Z1468 u30 30),(R Z1468 u30 30)⟩,Z2755,Z3793⟩,⟨⟨(R u79 Z557 79),Z5296,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1978,Z7047,Z1978,Z1978⟩,(R Z2991 u26 26),(R Z4046 u126 126)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5820,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2219 108),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3257 127),Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4444,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z950,(R Z5984 u92 92),Z950,Z950⟩,⟨Z2343,(R (R Z7410 u24 24) u88 88),Z2343,Z2343⟩,Z3318⟩,⟨⟨(R u100 Z186 100),Z4704,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u90 Z1265 90),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2610 49),(R (R Z7741 u98 98) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩,⟨⟨(R u1 Z426 1),(R (R Z4951 u86 86) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6765 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2846 127),Z3858⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z5394 u86 86),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z2099,Z7146,Z2099,Z2099⟩,(R u127 Z3063 127),Z4116⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4496 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R Z6064 u98 98),Z980,Z980⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,Z3392⟩,⟨⟨(R u65 Z239 65),(R Z4773 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R (R Z6400 u24 24) u88 88),Z1343,Z1343⟩,⟨(R Z2672 u36 36),(R Z7819 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3668⟩,⟨⟨(R Z483 u26 26),(R (R Z5011 u96 96) u126 126),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u100 Z1854 100),Z6899,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R Z2908 u88 88) u104 104),Z3907⟩,⟨⟨(R u15 Z728 15),Z5489,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2141,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2141,Z2141⟩,(R Z3119 u92 92),Z4232⟩⟩,⟨⟨⟨Z88,(R Z4544 u96 96),Z88,Z88⟩,⟨Z1025,(R (R Z6178 u24 24) u88 88),Z1025,Z1025⟩,⟨(R u113 Z2531 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3489⟩,⟨⟨(R u15 Z320 15),(R Z4827 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1399,(R Z6540 u98 98),Z1399,Z1399⟩,(R u49 Z2706 49),Z3739⟩,⟨⟨(R u15 Z518 15),Z5240,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1923,(R (R Z6957 u24 24) u88 88),Z1923,Z1923⟩,(R u113 Z2955 113),(R Z4004 u93 93)⟩,⟨⟨(R u15 Z763 15),(R (R Z5661 u93 93) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2172,(R Z7255 u98 98),Z2172,Z2172⟩,(R u63 Z3237 63),(R Z4292 u86 86)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4646 u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1150 u24 24),(R Z6256 u98 98),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u49 Z2548 49),(R (R Z7566 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3542⟩,⟨⟨(R Z377 u24 24),(R Z4921 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6713,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2774 u38 38),Z3800⟩,⟨⟨(R Z590 u44 44),Z5310,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z2024 u104 104),(R (R Z7068 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u90 Z3007 90),(R Z4058 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5835,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z7314 u24 24) u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3261 127),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z5998,Z961,Z961⟩,⟨Z2348,(R (R (R Z7489 u24 24) u88 88) u92 92),Z2348,Z2348⟩,Z3326⟩,⟨⟨(R u1 Z200 1),(R Z4728 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z6368 u24 24) u88 88),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u113 Z2632 113),(R (R Z7750 u98 98) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩,⟨⟨(R u65 Z441 65),Z4964,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1736 u36 36),(R (R (R Z6796 u24 24) u88 88) u98 98),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u127 Z2852 127),Z3864⟩,⟨⟨(R u78 Z708 78),(R Z5415 u86 86),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z2115,Z7169,Z2115,Z2115⟩,(R Z3092 u44 44),Z4196⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4512 u93 93) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z6108,Z990,Z990⟩,⟨(R u49 Z2509 49),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3412⟩,⟨⟨Z259,Z4782,Z259,Z259⟩,⟨Z1356,Z6416,Z1356,Z1356⟩,(R u100 Z2681 100),Z3688⟩,⟨⟨(R u90 Z488 90),Z5040,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1885,Z6911,Z1885,Z1885⟩,Z2912,Z3955⟩,⟨⟨(R u79 Z743 79),(R (R Z5587 u93 93) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2145,(R (R Z7213 u24 24) u88 88),Z2145,Z2145⟩,(R u63 Z3136 63),Z4246⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4552 u96 96) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1071 u86 86) u93 93),(R Z6196 u98 98),(R (R Z1071 u86 86) u93 93),(R (R Z1071 u86 86) u93 93)⟩,⟨(R u113 Z2535 113),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3498⟩,⟨⟨(R u79 Z335 79),(R Z4856 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1403,(R Z6564 u98 98),Z1403,Z1403⟩,(R u113 Z2731 113),Z3760⟩,⟨⟨(R u79 Z539 79),(R Z5265 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u102 Z1970 102),(R Z6995 u98 98),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2966,Z4022⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5735 u96 96),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z2187 u98 98),Z7282,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3248 127),(R Z4306 u86 86)⟩⟩,⟨⟨⟨Z173,Z4656,Z173,Z173⟩,⟨Z1168,Z6284,Z1168,Z1168⟩,⟨(R u113 Z2568 113),(R Z7575 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3559⟩,⟨⟨Z390,Z4930,Z390,Z390⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6719 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u102 Z2791 102),Z3817⟩,⟨⟨(R u108 Z606 108),(R Z5319 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z2029,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2029,Z2029⟩,(R u63 Z3024 63),Z4072⟩,⟨⟨Z887,Z5850,Z887,Z887⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z7320 u92 92),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u63 Z3266 63),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4468 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,Z6022,Z967,Z967⟩,⟨(R u48 Z2360 48),(R (R Z7497 u24 24) u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3353⟩,⟨⟨(R u65 Z221 65),Z4738,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1323 90),(R (R Z6380 u24 24) u88 88),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2636 113),(R Z7766 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩,⟨⟨(R u65 Z450 65),Z4984,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1788 u36 36),(R (R Z6803 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2873,Z3874⟩,⟨⟨(R u94 (R u78 Z713 78) 94),Z5436,(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z2122,(R Z7192 u98 98),Z2122,Z2122⟩,(R Z3097 u44 44),(R Z4208 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4528 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1012,(R Z6122 u92 92),Z1012,Z1012⟩,⟨(R u49 Z2518 49),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3420⟩,⟨⟨(R u78 Z275 78),(R Z4791 u86 86),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1381,Z6448,Z1381,Z1381⟩,(R u100 Z2687 100),Z3710⟩,⟨⟨(R u78 Z496 78),(R Z5195 u86 86),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1896 u38 38),(R (R Z6932 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u49 Z2930 49),Z3984⟩,⟨⟨(R u79 Z747 79),(R Z5601 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2155,Z7221,Z2155,Z2155⟩,Z3185,(R Z4264 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4628,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1083,Z6212,Z1083,Z1083⟩,⟨(R u113 Z2540 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3517⟩,⟨⟨(R u79 Z344 79),(R Z4882 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1413,Z6600,Z1413,Z1413⟩,(R u113 Z2739 113),Z3764⟩,⟨⟨(R u79 Z550 79),Z5287,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z7026,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z2979,Z4032⟩,⟨⟨(R u79 Z789 79),(R Z5745 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7293 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u127 Z3252 127),(R Z4322 u93 93)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4672 u126 126),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1177 u88 88),(R (R Z6296 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2574 113),(R (R Z7646 u92 92) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3575⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4936 u126 126),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z6734 u24 24) u88 88),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u63 Z2815 63),Z3830⟩,⟨⟨(R u15 Z632 15),(R Z5350 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u48 Z2050 48),(R (R Z7092 u24 24) u88 88),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u63 Z3037 63),(R Z4080 u96 96)⟩,⟨⟨(R u90 Z905 90),Z5960,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2304,(R (R (R Z7399 u24 24) u88 88) u92 92),Z2304,Z2304⟩,(R u63 (R u48 Z3270 48) 63),(R Z4366 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4428 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R (R Z5974 u24 24) u88 88),Z941,Z941⟩,⟨Z2327,(R (R Z7407 u24 24) u88 88),Z2327,Z2327⟩,(R u127 Z3295 127)⟩,⟨⟨(R u100 Z183 100),(R Z4692 u126 126),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1259 u26 26),(R (R Z6350 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2597 49),(R Z7684 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3613⟩,⟨⟨(R u1 Z414 1),(R Z4945 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6758,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2837 127),Z3848⟩,⟨⟨(R u79 Z657 79),(R (R Z5370 u86 86) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2087,(R (R Z7130 u98 98) u104 104),Z2087,Z2087⟩,(R u127 Z3057 127),Z4104⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4488 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,(R (R Z6046 u24 24) u88 88),Z974,Z974⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3375⟩,⟨⟨(R u65 Z233 65),(R Z4750 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1334 90),(R (R Z6394 u24 24) u88 88),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2668 u36 36),Z7793,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3649⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5005 u96 96),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1817,Z6884,Z1817,Z1817⟩,Z2896,Z3884⟩,⟨⟨(R u78 Z719 78),(R Z5462 u96 96),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z2134,(R (R (R Z7205 u24 24) u88 88) u98 98),Z2134,Z2134⟩,(R u108 Z3109 108),Z4226⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4541 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z6168,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u113 Z2528 113),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3465⟩,⟨⟨Z300,(R Z4797 u86 86),Z300,Z300⟩,⟨(R Z1390 u92 92),(R Z6472 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u100 Z2693 100),Z3722⟩,⟨⟨(R u78 Z503 78),(R (R Z5207 u86 86) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u102 Z1906 102),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2947 113),Z3998⟩,⟨⟨(R u79 Z753 79),Z5636,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 Z2166 108),(R Z7232 u92 92),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3201 u30 30),(R Z4286 u86 86)⟩⟩,⟨⟨⟨Z146,Z4640,Z146,Z146⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z6240 u24 24) u88 88),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u49 Z2545 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3531⟩,⟨⟨Z366,(R Z4897 u126 126),Z366,Z366⟩,⟨(R Z1469 u30 30),Z6670,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2764,Z3794⟩,⟨⟨Z565,(R Z5297 u126 126),Z565,Z565⟩,⟨(R Z2001 u47 47),Z7051,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u90 Z2995 90),(R Z4048 u126 126)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5821,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2224 108),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3258 127),Z4341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4448,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z951,(R Z5992 u98 98),Z951,Z951⟩,⟨Z2344,(R Z7411 u92 92),Z2344,Z2344⟩,Z3320⟩,⟨⟨(R u100 Z187 100),(R Z4706 u126 126),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u90 Z1271 90),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2621 113),(R Z7744 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3617⟩,⟨⟨(R u65 Z434 65),Z4953,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6779 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u127 Z2847 127),Z3860⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z5395 u86 86),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z2102,(R Z7152 u104 104),Z2102,Z2102⟩,Z3068,(R Z4120 u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4502 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,Z6080,Z984,Z984⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,Z3395⟩,⟨⟨Z244,Z4776,Z244,Z244⟩,⟨Z1344,(R Z6402 u92 92),Z1344,Z1344⟩,⟨(R Z2673 u36 36),(R Z7822 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3680⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5033,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z6903 u24 24) u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R (R Z2909 u88 88) u104 104),Z3922⟩,⟨⟨(R u15 Z731 15),Z5491,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2142,(R (R Z7209 u24 24) u88 88),Z2142,Z2142⟩,Z3124,Z4236⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4546 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,(R (R Z6180 u24 24) u88 88),Z1038,Z1038⟩,⟨(R u113 Z2532 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3493⟩,⟨⟨(R u79 Z328 79),Z4836,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1400,(R (R Z6544 u98 98) u104 104),Z1400,Z1400⟩,(R u49 Z2707 49),Z3756⟩,⟨⟨(R u15 Z519 15),Z5245,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z1958 102),(R (R Z6958 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u113 Z2956 113),(R Z4006 u96 96)⟩,⟨⟨(R u15 Z764 15),(R Z5725 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 Z2174 108),(R Z7256 u98 98),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3238 63),(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4648 u126 126),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1153 u24 24),Z6260,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z7568 u92 92) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3543⟩,⟨⟨(R Z378 u24 24),Z4924,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6714,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2776 u38 38),Z3810⟩,⟨⟨(R u108 Z595 108),(R Z5311 u126 126),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z2025 u104 104),Z7080,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R Z3012 u126 126),(R Z4060 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5836 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z7317 u24 24) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u127 Z3263 127),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4460,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,Z6000,Z964,Z964⟩,⟨(R u48 Z2349 48),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3328⟩,⟨⟨(R u1 Z201 1),(R Z4732 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z6372 u24 24) u88 88),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2633 113),(R (R Z7753 u98 98) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩,⟨⟨(R u65 Z446 65),(R Z4979 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1737 u38 38),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2855,Z3866⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (R Z5416 u86 86) u126 126),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z2116,(R (R Z7174 u24 24) u88 88),Z2116,Z2116⟩,(R Z3094 u44 44),Z4202⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4522 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,(R (R Z6114 u24 24) u88 88),Z999,Z999⟩,⟨(R u49 Z2511 49),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3413⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4784 u86 86),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1357,Z6428,Z1357,Z1357⟩,(R u100 Z2683 100),Z3690⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5041 u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1886,(R (R Z6918 u24 24) u88 88),Z1886,Z1886⟩,(R u49 Z2920 49),(R Z3971 u126 126)⟩,⟨⟨(R u79 Z744 79),(R Z5591 u93 93),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2146,(R (R Z7214 u24 24) u88 88),Z2146,Z2146⟩,(R u63 Z3140 63),(R Z4250 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4622,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z6200,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u113 Z2536 113),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3500⟩,⟨⟨(R u79 Z340 79),(R Z4857 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1404,(R Z6566 u98 98),Z1404,Z1404⟩,(R u113 Z2732 113),Z3761⟩,⟨⟨(R u79 Z543 79),(R Z5266 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z6999 u98 98),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,Z2971,Z4024⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5736 u96 96),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2189,Z7290,Z2189,Z2189⟩,(R u127 Z3249 127),(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4662,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1171,Z6288,Z1171,Z1171⟩,⟨(R u113 Z2569 113),Z7620,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3560⟩,⟨⟨(R Z400 u88 88),Z4932,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6721 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2801 u86 86) u126 126),Z3823⟩,⟨⟨(R u108 Z609 108),(R Z5320 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u48 Z2038 48),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u63 Z3025 63),(R Z4074 u93 93)⟩,⟨⟨(R Z888 u26 26),(R Z5851 u126 126),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u108 Z2291 108) u112 112),Z7329,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,(R u63 (R u48 Z3267 48) 63),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4470 u93 93) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z6028,Z969,Z969⟩,⟨(R u102 Z2379 102),(R (R Z7498 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3355⟩,⟨⟨(R u65 Z225 65),(R Z4740 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1324 90),(R (R Z6386 u24 24) u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2645,(R Z7767 u98 98),Z2645,Z2645⟩,Z3639⟩,⟨⟨(R u65 Z452 65),Z4989,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1789 u36 36),(R (R Z6804 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2880,Z3875⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z5441,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z2125,Z7196,Z2125,Z2125⟩,Z3099,(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4530 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z6124 u92 92),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u49 Z2524 49),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩,⟨⟨(R u102 Z277 102),(R Z4792 u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1382,(R (R Z6456 u92 92) u98 98),Z1382,Z1382⟩,(R u100 Z2689 100),Z3716⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z5197 u86 86) u96 96),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u102 Z1899 102),(R Z6936 u98 98),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u49 Z2932 49),(R Z3986 u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z5606 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2156,Z7223,Z2156,Z2156⟩,Z3194,(R (R Z4268 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4630,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1086,Z6220,Z1086,Z1086⟩,⟨Z2541,(R (R Z7555 u24 24) u88 88),Z2541,Z2541⟩,Z3524⟩,⟨⟨(R u79 Z346 79),Z4884,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1414,Z6616,Z1414,Z1414⟩,(R u113 Z2744 113),Z3765⟩,⟨⟨(R u79 Z551 79),Z5289,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z7038,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,(R Z2988 u26 26),Z4038⟩,⟨⟨Z811,(R Z5750 u96 96),Z811,Z811⟩,⟨(R (R Z2214 u44 44) u47 47),Z7294,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u127 Z3253 127),(R Z4324 u93 93)⟩⟩,⟨⟨⟨Z179,Z4674,Z179,Z179⟩,⟨(R Z1179 u88 88),(R Z6304 u92 92),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2576 113),(R (R Z7648 u92 92) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3578⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4937 u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1659,(R Z6736 u92 92),Z1659,Z1659⟩,(R u63 Z2821 63),Z3831⟩,⟨⟨(R u15 Z634 15),(R (R Z5351 u86 86) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7093 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3045 127),Z4092⟩,⟨⟨(R Z913 u86 86),Z5962,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2313,(R (R (R Z7401 u24 24) u88 88) u98 98),Z2313,Z2313⟩,(R u63 Z3271 63),(R Z4368 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4438,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z948,(R (R Z5976 u24 24) u88 88),Z948,Z948⟩,⟨Z2328,(R (R Z7408 u24 24) u88 88),Z2328,Z2328⟩,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨Z184,Z4700,Z184,Z184⟩,⟨(R Z1260 u26 26),(R (R Z6352 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2598 49),(R Z7735 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3614⟩,⟨⟨(R u1 Z415 1),(R Z4949 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6760,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2840 127),Z3849⟩,⟨⟨(R u79 Z659 79),(R (R Z5371 u86 86) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2095,Z7139,Z2095,Z2095⟩,(R u127 Z3061 127),Z4110⟩⟩,⟨⟨⟨Z35,(R Z4492 u93 93),Z35,Z35⟩,⟨Z978,(R (R Z6048 u24 24) u88 88),Z978,Z978⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3378⟩,⟨⟨(R u65 Z237 65),(R Z4768 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z6396 u24 24) u88 88),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R Z2670 u36 36),Z7804,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3661⟩,⟨⟨(R Z481 u14 14),(R Z5009 u96 96),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6886,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R Z2906 u104 104),Z3885⟩,⟨⟨(R u15 Z726 15),Z5481,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2135,(R (R Z7206 u24 24) u88 88),Z2135,Z2135⟩,(R u108 Z3111 108),Z4228⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4542 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z6172,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u113 Z2529 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3467⟩,⟨⟨(R u15 Z308 15),(R (R Z4798 u86 86) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1392 u92 92),(R Z6488 u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2695,Z3733⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5215,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u102 Z1907 102),(R (R Z6955 u24 24) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u113 Z2952 113),Z4000⟩,⟨⟨(R u79 Z754 79),(R Z5637 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2168,(R Z7251 u98 98),Z2168,Z2168⟩,(R u63 Z3233 63),(R Z4288 u86 86)⟩⟩,⟨⟨⟨Z152,Z4642,Z152,Z152⟩,⟨(R (R Z1102 u24 24) u30 30),Z6244,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u49 Z2546 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3536⟩,⟨⟨(R Z374 u24 24),Z4901,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1470 u30 30),Z6672,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2768,Z3797⟩,⟨⟨Z579,Z5300,Z579,Z579⟩,⟨(R Z2002 u47 47),Z7052,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u90 Z3001 90),Z4054⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5822 u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2241,(R (R Z7311 u24 24) u88 88),Z2241,Z2241⟩,(R u127 Z3259 127),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4450,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z952,Z5994,Z952,Z952⟩,⟨Z2345,(R Z7449 u98 98),Z2345,Z2345⟩,Z3324⟩,⟨⟨Z188,(R Z4708 u126 126),Z188,Z188⟩,⟨Z1277,(R (R (R Z6362 u24 24) u88 88) u98 98),Z1277,Z1277⟩,⟨(R u113 Z2622 113),(R Z7747 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3618⟩,⟨⟨(R u65 Z437 65),(R Z4955 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6793 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u127 Z2849 127),Z3861⟩,⟨⟨(R u78 Z706 78),(R Z5400 u86 86),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z2108,(R Z7157 u104 104),Z2108,Z2108⟩,Z3071,(R Z4190 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4504 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z6100,Z985,Z985⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3397⟩,⟨⟨Z247,Z4777,Z247,Z247⟩,⟨Z1349,(R Z6404 u92 92),Z1349,Z1349⟩,⟨Z2678,Z7839,Z2678,Z2678⟩,Z3684⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5034,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R Z6905 u92 92),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,(R (R Z2910 u88 88) u104 104),(R Z3930 u96 96)⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5492,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z2143,(R (R Z7211 u24 24) u88 88),Z2143,Z2143⟩,(R u63 Z3127 63),Z4242⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4548 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1048,Z6184,Z1048,Z1048⟩,⟨(R u113 Z2533 113),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3495⟩,⟨⟨(R u79 Z331 79),(R Z4851 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1401,(R Z6548 u98 98),Z1401,Z1401⟩,(R u49 Z2719 49),Z3758⟩,⟨⟨(R u15 Z525 15),(R Z5260 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u102 Z1959 102),(R (R Z6972 u92 92) u98 98),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u113 Z2958 113),(R Z4008 u96 96)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5729 u96 96),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u108 Z2175 108),Z7264,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3241 63),(R Z4296 u86 86)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4652,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1154 u24 24),Z6264,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2550 49),(R Z7572 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3553⟩,⟨⟨(R Z379 u24 24),(R Z4926 u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6717 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2778 u38 38),Z3813⟩,⟨⟨(R u108 Z600 108),(R Z5312 u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z2027 u104 104),(R (R Z7082 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3018,Z4062⟩,⟨⟨Z864,Z5840,Z864,Z864⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z7318 u24 24) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3264,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4464,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z965,(R Z6002 u104 104),Z965,Z965⟩,⟨(R u48 Z2351 48),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3351⟩,⟨⟨(R u1 Z211 1),Z4734,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2634 113),(R Z7758 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3633⟩,⟨⟨(R u65 Z447 65),(R Z4980 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,(R (R Z6800 u24 24) u88 88),Z1765,Z1765⟩,Z2859,Z3868⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (R Z5417 u86 86) u126 126),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z2119,Z7175,Z2119,Z2119⟩,(R Z3095 u44 44),Z4204⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4524 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1000,(R (R Z6116 u24 24) u88 88),Z1000,Z1000⟩,⟨(R u49 Z2514 49),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3417⟩,⟨⟨(R Z270 u38 38),(R Z4786 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1364,Z6436,Z1364,Z1364⟩,Z2684,Z3691⟩,⟨⟨(R u78 Z492 78),Z5054,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1887,(R Z6920 u92 92),Z1887,Z1887⟩,(R u49 Z2921 49),Z3976⟩,⟨⟨(R u79 Z745 79),(R Z5596 u93 93),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2153,(R Z7215 u92 92),Z2153,Z2153⟩,(R u127 Z3162 127),(R Z4252 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4624,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1075 u93 93),Z6204,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u113 Z2537 113),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3505⟩,⟨⟨(R u79 Z341 79),Z4876,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1411,(R Z6568 u98 98),Z1411,Z1411⟩,(R u113 Z2733 113),Z3762⟩,⟨⟨(R u79 Z544 79),(R (R Z5267 u96 96) u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z7000 u98 98),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,Z2976,Z4028⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5737 u96 96) u126 126),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R (R Z2210 u44 44) u47 47),Z7291,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u127 Z3250 127),(R (R Z4310 u86 86) u126 126)⟩⟩,⟨⟨⟨Z175,Z4664,Z175,Z175⟩,⟨Z1174,Z6292,Z1174,Z1174⟩,⟨(R u113 Z2571 113),Z7627,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3561⟩,⟨⟨(R Z401 u104 104),Z4934,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6730,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,Z2806,Z3826⟩,⟨⟨(R Z612 u92 92),(R (R Z5341 u86 86) u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u48 Z2039 48),(R (R Z7089 u24 24) u88 88),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u63 Z3030 63),(R Z4076 u93 93)⟩,⟨⟨(R Z889 u26 26),(R Z5852 u126 126),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2300,Z7369,Z2300,Z2300⟩,(R u63 Z3268 63),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4472 u93 93) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z6032,Z970,Z970⟩,⟨(R u78 Z2381 78),(R (R Z7499 u24 24) u88 88),(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3357⟩,⟨⟨(R u65 Z226 65),Z4743,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z6388 u24 24) u88 88),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2647,(R Z7768 u98 98),Z2647,Z2647⟩,Z3641⟩,⟨⟨Z455,(R (R Z4991 u93 93) u96 96),Z455,Z455⟩,⟨(R u100 Z1796 100),(R (R Z6805 u24 24) u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2883 u24 24),Z3878⟩,⟨⟨(R u78 Z715 78),(R Z5457 u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z2130,Z7198,Z2130,Z2130⟩,(R u108 Z3100 108),(R Z4212 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4532 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z6132 u98 98),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u113 Z2525 113),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨(R u102 (R u78 Z282 78) 102),(R Z4793 u86 86),(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨Z1387,(R Z6460 u92 92),Z1387,Z1387⟩,(R u100 Z2690 100),Z3718⟩,⟨⟨(R u78 Z498 78),(R Z5200 u86 86),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u102 Z1900 102),(R (R Z6946 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u113 Z2940 113),(R Z3988 u86 86)⟩,⟨⟨(R u79 Z750 79),(R (R Z5607 u96 96) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2158 u44 44),Z7224,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3198,(R (R Z4270 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z6228,Z1095,Z1095⟩,⟨(R u49 Z2542 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3527⟩,⟨⟨Z349,Z4886,Z349,Z349⟩,⟨Z1464,Z6628,Z1464,Z1464⟩,(R u113 Z2745 113),Z3773⟩,⟨⟨(R u79 Z555 79),Z5290,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R Z7039 u24 24) u88 88),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,(R Z2989 u26 26),Z4040⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5752 u96 96) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2217 108),(R Z7295 u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3254 127),(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4676,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1180 u88 88),(R Z6312 u98 98),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2594,(R (R Z7651 u92 92) u98 98),Z2594,Z2594⟩,Z3589⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4939 u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6738 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2824 63),Z3832⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R Z5365 u86 86) u96 96),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z2083,(R (R Z7094 u24 24) u88 88),Z2083,Z2083⟩,(R u127 Z3049 127),Z4098⟩,⟨⟨Z917,Z5964,Z917,Z917⟩,⟨(R Z2318 u47 47),(R (R Z7402 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 (R u48 Z3272 48) 63),(R Z4422 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4440,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z949,Z5980,Z949,Z949⟩,⟨Z2342,(R (R Z7409 u24 24) u88 88),Z2342,Z2342⟩,Z3317⟩,⟨⟨(R u100 Z185 100),Z4702,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u90 Z1264 90),(R (R (R Z6353 u24 24) u88 88) u92 92),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2609 49),(R Z7740 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3615⟩,⟨⟨(R u1 Z424 1),(R Z4950 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6763,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2841 127),Z3854⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5372 u86 86) u96 96) u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z2096,Z7144,Z2096,Z2096⟩,(R u127 Z3062 127),Z4112⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4494 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,(R Z6056 u92 92),Z979,Z979⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3380⟩,⟨⟨(R u65 Z238 65),Z4771,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,(R (R Z6398 u24 24) u88 88),Z1341,Z1341⟩,⟨(R Z2671 u36 36),Z7814,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3663⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z5010 u96 96),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z6887 u24 24) u88 88),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R Z2907 u88 88),Z3886⟩,⟨⟨(R u15 Z727 15),Z5488,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2136,(R (R Z7207 u24 24) u88 88),Z2136,Z2136⟩,(R u108 Z3114 108),Z4230⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4543 u96 96),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1023,Z6176,Z1023,Z1023⟩,⟨(R u113 Z2530 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3488⟩,⟨⟨(R u15 Z309 15),Z4806,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,(R Z6536 u98 98),Z1393,Z1393⟩,Z2700,Z3735⟩,⟨⟨Z512,(R Z5236 u96 96),Z512,Z512⟩,⟨Z1913,(R (R Z6956 u24 24) u88 88),Z1913,Z1913⟩,(R u113 Z2953 113),(R Z4002 u93 93)⟩,⟨⟨(R u79 Z757 79),Z5640,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2169,(R Z7254 u98 98),Z2169,Z2169⟩,(R u63 Z3234 63),(R Z4290 u86 86)⟩⟩,⟨⟨⟨Z158,Z4644,Z158,Z158⟩,⟨Z1129,(R Z6248 u92 92),Z1129,Z1129⟩,⟨(R u49 Z2547 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3540⟩,⟨⟨(R Z376 u24 24),(R Z4902 u126 126),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1471 u30 30),Z6712,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2771,Z3799⟩,⟨⟨(R Z588 u44 44),Z5305,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z2016,(R (R Z7054 u24 24) u88 88),Z2016,Z2016⟩,(R u90 Z3006 90),Z4056⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5831 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u127 Z3260 127),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4452,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,Z5996,Z960,Z960⟩,⟨Z2347,(R Z7451 u98 98),Z2347,Z2347⟩,Z3325⟩,⟨⟨Z194,Z4724,Z194,Z194⟩,⟨(R Z1287 u93 93),(R (R (R Z6364 u24 24) u88 88) u98 98),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u113 Z2624 113),(R (R Z7748 u98 98) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3619⟩,⟨⟨(R u65 Z440 65),Z4959,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6794 u24 24) u88 88) u92 92),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z2850 127),Z3863⟩,⟨⟨(R u94 (R u78 Z707 78) 94),(R Z5405 u86 86),(R u94 (R u78 Z707 78) 94),(R u94 (R u78 Z707 78) 94)⟩,⟨Z2110,Z7162,Z2110,Z2110⟩,Z3086,(R Z4192 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4510 u93 93) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z6104,Z986,Z986⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,Z3399⟩,⟨⟨Z250,Z4781,Z250,Z250⟩,⟨Z1355,(R Z6412 u98 98),Z1355,Z1355⟩,(R u100 Z2679 100),Z3686⟩,⟨⟨(R u78 Z486 78),Z5039,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1871,(R Z6907 u98 98),Z1871,Z1871⟩,(R (R Z2911 u88 88) u104 104),Z3943⟩,⟨⟨(R u79 Z742 79),(R Z5493 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2144,(R (R Z7212 u24 24) u88 88),Z2144,Z2144⟩,(R u63 Z3128 63),Z4244⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4550 u96 96) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z6188 u92 92),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u113 Z2534 113),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3496⟩,⟨⟨(R u79 Z334 79),(R Z4852 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1402,(R Z6556 u98 98),Z1402,Z1402⟩,(R u113 Z2727 113),Z3759⟩,⟨⟨(R u15 Z531 15),(R Z5261 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1960 102),(R Z6979 u92 92),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2965,Z4018⟩,⟨⟨(R u15 Z766 15),(R Z5730 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 Z2178 108),Z7281,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 (R Z3247 u47 47) 63),(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4654,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1167,Z6272,Z1167,Z1167⟩,⟨(R u49 Z2551 49),(R Z7574 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3555⟩,⟨⟨Z380,Z4929,Z380,Z380⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6718,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u102 Z2782 102),Z3816⟩,⟨⟨(R u108 Z604 108),(R (R Z5316 u86 86) u96 96),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z2028 u104 104),(R (R (R Z7083 u24 24) u88 88) u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3019 63),Z4064⟩,⟨⟨(R Z886 u26 26),Z5844,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z7319 u24 24) u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R u63 Z3265 63),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4466 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z966,Z6008,Z966,Z966⟩,⟨Z2354,(R (R Z7495 u24 24) u88 88),Z2354,Z2354⟩,Z3352⟩,⟨⟨(R u1 Z213 1),(R Z4735 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1322 90),(R (R Z6378 u24 24) u88 88),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2635 113),(R Z7765 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩,⟨⟨(R u65 Z449 65),Z4983,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1782,(R (R Z6802 u24 24) u88 88),Z1782,Z1782⟩,Z2871,Z3873⟩,⟨⟨(R u78 Z712 78),(R Z5432 u96 96),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z2121,(R (R Z7188 u24 24) u88 88),Z2121,Z2121⟩,(R Z3096 u44 44),(R Z4206 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4526 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,Z6118,Z1006,Z1006⟩,⟨(R u49 Z2515 49),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3418⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4788 u86 86) u96 96),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1366,Z6444,Z1366,Z1366⟩,(R u100 Z2685 100),Z3697⟩,⟨⟨(R u90 Z495 90),(R Z5193 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1894 u38 38),Z6923,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u49 Z2927 49),Z3982⟩,⟨⟨(R u79 Z746 79),(R Z5600 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2154,Z7218,Z2154,Z2154⟩,(R u127 Z3164 127),(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4626,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1082,(R Z6208 u104 104),Z1082,Z1082⟩,⟨(R u113 Z2538 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3506⟩,⟨⟨(R u79 Z343 79),Z4881,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1412,Z6580,Z1412,Z1412⟩,(R u113 Z2738 113),Z3763⟩,⟨⟨(R u79 Z545 79),Z5285,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z7010,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,Z2977,Z4030⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5740 u96 96),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R Z2211 u44 44) u47 47),Z7292,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,(R u127 Z3251 127),Z4320⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4668,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1176 u88 88),(R (R Z6294 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2572 113),(R (R (R Z7645 u92 92) u98 98) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3572⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4935,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1629 u30 30),Z6731,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u63 Z2814 63),Z3829⟩,⟨⟨(R u15 Z630 15),(R Z5345 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2040,(R (R Z7091 u24 24) u88 88),Z2040,Z2040⟩,(R u63 Z3031 63),(R Z4078 u96 96)⟩,⟨⟨(R u90 Z904 90),(R Z5872 u126 126),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2303,(R (R Z7398 u24 24) u88 88),Z2303,Z2303⟩,(R u63 Z3269 63),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4482 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z972,Z6036,Z972,Z972⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z7500 u24 24) u88 88),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3359⟩,⟨⟨(R u65 Z227 65),Z4748,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z6390 u24 24) u88 88),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2652,Z7770,Z2652,Z2652⟩,Z3642⟩,⟨⟨Z459,(R Z5000 u93 93),Z459,Z459⟩,⟨(R u100 Z1797 100),Z6812,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2884 u24 24),Z3880⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R Z5458 u96 96),(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z2131,(R (R Z7202 u24 24) u88 88),Z2131,Z2131⟩,(R u108 Z3105 108),Z4222⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4534 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1019 u88 88),Z6136,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u113 Z2526 113),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3437⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4794 u86 86),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R Z1388 u92 92),(R Z6464 u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2691,Z3719⟩,⟨⟨(R u90 Z499 90),(R Z5205 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u102 Z1901 102),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u113 Z2943 113),Z3990⟩,⟨⟨(R u79 Z751 79),Z5630,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 Z2163 108),(R (R Z7228 u92 92) u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z3199 u30 30),(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4637,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z6232,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u49 Z2543 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3528⟩,⟨⟨Z353,Z4887,Z353,Z353⟩,⟨Z1465,(R Z6652 u104 104),Z1465,Z1465⟩,Z2753,Z3774⟩,⟨⟨(R u79 Z556 79),Z5295,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1977,(R Z7043 u98 98),Z1977,Z1977⟩,(R Z2990 u26 26),Z4044⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5818,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2218 108),(R (R Z7307 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3255 127),(R Z4328 u96 96)⟩⟩,⟨⟨⟨Z181,Z4684,Z181,Z181⟩,⟨Z1181,Z6328,Z1181,Z1181⟩,⟨(R u49 Z2595 49),(R Z7674 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3591⟩,⟨⟨Z406,(R (R Z4941 u86 86) u96 96),Z406,Z406⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6750 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2826 63),Z3842⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R Z5366 u86 86) u96 96),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z2084,(R Z7114 u92 92),Z2084,Z2084⟩,(R u127 Z3051 127),Z4100⟩,⟨⟨Z922,Z5968,Z922,Z922⟩,⟨(R Z2319 u47 47),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3273 63),(R Z4424 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22647 ok22647)
