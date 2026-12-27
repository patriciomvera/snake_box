import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s18791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150449844055423057960) (lf 57349) (lf 57349)) (node (lf 133053122240658) (lf 1004413780866187334) (lf 133053122240658) (lf 133053122240658)) (lf 6241820701) (lf 3211591)) (node (node (lf 9731956875) (lf 105565599039546) (lf 9731956875) (lf 9731956875)) (node (lf 138001260109979) (lf 91263491948556) (lf 138001260109979) (lf 138001260109979)) (lf 16175194343) (lf 117660831105048)) (node (node (lf 14429905047) (lf 945860934235734024) (lf 14429905047) (lf 14429905047)) (node (lf 13960265864) (lf 9002893894868871446548) (lf 13960265864) (lf 13960265864)) (lf 1153058410315284664) (lf 927820693310439440)) (node (node (lf 105563922071696) (lf 122606687420454) (lf 105563922071696) (lf 105563922071696)) (node (lf 64327672045651) (lf 882803388063383602) (lf 64327672045651) (lf 64327672045651)) (lf 3195139) (lf 1135012667535654936))) (node (node (node (lf 872488965) (lf 7822284274044454305838) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 1004418179583852624) (lf 1499191) (lf 1499191)) (lf 1827023) (lf 3293529)) (node (node (lf 44533509398537) (lf 119859653066816) (lf 44533509398537) (lf 44533509398537)) (node (lf 532543) (lf 1098979471933243404) (lf 532543) (lf 532543)) (lf 1990771) (lf 13087719478)) (node (node (lf 12550627467) (lf 12818284556) (lf 12550627467) (lf 12550627467)) (node (lf 5033730061) (lf 882796790993616934) (lf 5033730061) (lf 5033730061)) (lf 16846119099) (lf 8855391997673941401616)) (node (node (lf 819750800968704134) (lf 122609103093808) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 134705007206611) (lf 8117477220718175928376) (lf 134705007206611) (lf 134705007206611)) (lf 3522833) (lf 8855193845887406506012))) (node (node (node (lf 11208302727) (lf 136351119769646) (lf 11208302727) (lf 11208302727)) (node (lf 35737953558581) (lf 666607514862911496) (lf 35737953558581) (lf 35737953558581)) (lf 7852564549) (lf 3375473)) (node (node (lf 10403094675) (lf 131955623329876) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231119008) (lf 81367887331348) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 66528305913909) (lf 1135043458626453624)) (node (node (lf 990879889489084564) (lf 882810540257738772) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8781650092566125297806) (lf 882806686598234160) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 115457138689183988937637950) (lf 981870486713761816)) (node (node (lf 101716168335497) (lf 1099000916571226162) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839151175) (lf 1098989367538040892) (lf 5839151175) (lf 5839151175)) (lf 3211559) (lf 9150404801462079504412))) (node (node (node (lf 9731907717) (lf 1080980466318344244) (lf 9731907717) (lf 9731907717)) (node (lf 35737953443865) (lf 7674674271766769500168) (lf 35737953443865) (lf 35737953443865)) (lf 1925227) (lf 3359103)) (node (node (lf 83418980840616371454885892) (lf 860278797419986952) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12027736550504854511682) (lf 828743699323617300) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16712130775) (lf 9297861653864642740240)) (node (node (lf 1237135) (lf 122606686961702) (lf 1237135) (lf 1237135)) (node (lf 133605092925651) (lf 990899676335603760) (lf 133605092925651) (lf 133605092925651)) (lf 9445859000902036996286) (lf 100059182432280)) (node (node (lf 35737416622097) (lf 122608834625596) (lf 35737416622097) (lf 35737416622097)) (lf 104576584825608357357895706) (lf 3522871) (lf 9298275991627431346204)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119858042454056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638579221) (lf 1004423676470984774) (lf 31339638579221) (lf 31339638579221)) (lf 121510733455517) (lf 3375437)) (node (node (lf 11745222795) (lf 117660227125306) (lf 11745222795) (lf 11745222795)) (node (lf 137451705688218) (lf 107756703318028) (lf 137451705688218) (lf 137451705688218)) (lf 16040943791) (lf 1135014318951071772)) (node (node (lf 3825410069) (lf 105012488110088) (lf 3825410069) (lf 3825410069)) (node (lf 5302214667) (lf 9002947938064399990804) (lf 5302214667) (lf 5302214667)) (lf 2056315) (lf 1080943082922737680)) (node (node (lf 1384581) (lf 12818284586) (lf 1384581) (lf 1384581)) (node (lf 64327135158293) (lf 1098976173398392882) (lf 64327135158293) (lf 64327135158293)) (lf 3318163) (lf 14362001432))) (node (node (node (lf 4630618117) (lf 9150449847353957941294) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957927) (lf 122609505992784) (lf 101717107957927) (lf 101717107957927)) (lf 942183) (lf 3162467)) (node (node (lf 936836693155233928) (lf 9150666030031676768320) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1581247) (lf 115454224334860) (lf 1581247) (lf 1581247)) (lf 16577896691) (lf 1135014320964337722)) (node (node (lf 15944730714125) (lf 122608834625548) (lf 15944730714125) (lf 15944730714125)) (node (lf 6241787917) (lf 101158828245034) (lf 6241787917) (lf 6241787917)) (lf 14020102025499227619420) (lf 131951059927056)) (node (node (lf 1035927981531652230) (lf 122610311200816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 134704470319253) (lf 891820483057057852) (lf 134704470319253) (lf 134704470319253)) (lf 3326229) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 864791188308672564) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558569) (lf 747672308155727880) (lf 35737953558569) (lf 35737953558569)) (lf 6912794663) (lf 3195253)) (node (node (lf 14161207443) (lf 9150566962934502342742) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 81367887380500) (lf 581699) (lf 581699)) (lf 139104933028083) (lf 79168327057424)) (node (node (lf 270363) (lf 1004413777510744084) (lf 270363) (lf 270363)) (node (lf 7583965263) (lf 990893079265738800) (lf 7583965263) (lf 7583965263)) (lf 2105567) (lf 92362466721816)) (node (node (lf 10994520702000933650442) (lf 1004410481391730744) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 999917328870719638) (lf 120953259130940) (lf 999917328870719638) (lf 999917328870719638)) (lf 3244331) (lf 105563585773596))) (node (node (node (lf 2885787659) (lf 16107044916) (lf 2885787659) (lf 2885787659)) (node (lf 106115288719529) (lf 882780298319200264) (lf 106115288719529) (lf 106115288719529)) (lf 1925323) (lf 3539327)) (node (node (lf 85771907383428) (lf 860285394489851912) (lf 85771907383428) (lf 85771907383428)) (node (lf 15503843527) (lf 7748461254658811691028) (lf 15503843527) (lf 15503843527)) (lf 16577781975) (lf 92368640737296)) (node (node (lf 1826959) (lf 1004403883113906214) (lf 1826959) (lf 1826959)) (node (lf 133605361377491) (lf 990902974870536240) (lf 133605361377491) (lf 133605361377491)) (lf 8658067521) (lf 136347495333912)) (node (node (lf 62126769446953) (lf 122610311200828) (lf 62126769446953) (lf 62126769446953)) (lf 138003542139083) (lf 3350935) (lf 8855220874082240544808)))) (node (node (node (node (lf 1597573) (lf 819750793317351470) (lf 1597573) (lf 1597573)) (node (lf 64324987412501) (lf 936859785985917002) (lf 64324987412501) (lf 64324987412501)) (lf 121510666338460) (lf 3408207)) (node (node (lf 13892968591) (lf 9298276008120105762874) (lf 13892968591) (lf 13892968591)) (node (lf 33539064504349) (lf 6979715084) (lf 33539064504349) (lf 33539064504349)) (lf 8855513644349823500462) (lf 107214866432052)) (node (node (lf 6107144219) (lf 105013292728332) (lf 6107144219) (lf 6107144219)) (node (lf 1053962173398212802) (lf 1098959680724336660) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16980599027) (lf 7822284257551779889168)) (node (node (lf 88859811084653856798556166) (lf 134155384815658) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852433477) (lf 936849882932019256) (lf 7852433477) (lf 7852433477)) (lf 3227913) (lf 16643981336))) (node (node (node (lf 13221568645) (lf 116559910174766) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669479) (lf 1099000918718709842) (lf 135802102669479) (lf 135802102669479)) (lf 1990887) (lf 3309923)) (node (node (lf 114359947894920) (lf 117661569302606) (lf 114359947894920) (lf 114359947894920)) (node (lf 1581121) (lf 936856480001851404) (lf 1581121) (lf 1581121)) (lf 16577880275) (lf 14228676692)) (node (node (lf 51131384569877) (lf 122610311200780) (lf 51131384569877) (lf 51131384569877)) (node (lf 1695823) (lf 936849882931986474) (lf 1695823) (lf 1695823)) (lf 14020102025498824769596) (lf 9298239956233342550032)) (node (node (lf 57727649128487) (lf 860288695843356722) (lf 57727649128487) (lf 57727649128487)) (node (lf 134704470204565) (lf 990899676335603772) (lf 134704470204565) (lf 134704470204565)) (lf 3440925) (lf 837755296490618908))) (node (node (node (lf 9740061023700435124228) (lf 864793387331960884) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 66524279136297) (lf 828737101985349640) (lf 66524279136297) (lf 66524279136297)) (lf 16577781927) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 136354072559706) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630403) (lf 936830091722620948) (lf 1630403) (lf 1630403)) (lf 138555110105330) (lf 9663873040)) (node (node (lf 1319063) (lf 1004418175557320724) (lf 1319063) (lf 1319063)) (node (lf 14027448465) (lf 108856349261872) (lf 14027448465) (lf 14027448465)) (lf 2056415) (lf 1080956277062172696)) (node (node (lf 91277957943850287122137102) (lf 936853738202202168) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120885333) (lf 9002956971651933814852) (lf 8120885333) (lf 8120885333)) (lf 3227955) (lf 116558702215196))) (node (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (node (lf 105565532897448) (lf 74773770502152) (lf 105565532897448) (lf 105565532897448)) (lf 2072811) (lf 100059182293016)) (node (node (lf 1237015) (lf 105012487749640) (lf 1237015) (lf 1237015)) (node (lf 15503777927) (lf 909808493555843092) (lf 15503777927) (lf 15503777927)) (lf 2039929) (lf 7822203192758487072784)) (node (node (lf 2214830097) (lf 1004410480183771174) (lf 2214830097) (lf 2214830097)) (node (lf 8929188018558074372242) (lf 990906273405468720) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17249050873) (lf 864793387331960856)) (node (node (lf 32439284441139) (lf 1004413780731969604) (lf 32439284441139) (lf 32439284441139)) (lf 9224371956933029609626) (lf 3522881) (lf 11274715176)))) (node (node (node (node (lf 1204363) (lf 11677368366) (lf 1204363) (lf 1204363)) (node (lf 64325524299797) (lf 1004423676739420234) (lf 64325524299797) (lf 64325524299797)) (lf 778327) (lf 3195219)) (node (node (lf 26939175854089) (lf 9150539929242110165056) (lf 26939175854089) (lf 26939175854089)) (node (lf 68723839311925) (lf 882806686598234124) (lf 68723839311925) (lf 68723839311925)) (lf 13577380161132323012656) (lf 138551552344116)) (node (node (lf 12550643867) (lf 14965620748) (lf 12550643867) (lf 12550643867)) (node (lf 5436432453) (lf 936839987327270950) (lf 5436432453) (lf 5436432453)) (lf 16846315739) (lf 9150449830861283524624)) (node (node (lf 127005338443943) (lf 122608700391472) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995510293) (lf 7453367412465659838520) (lf 51132995510293) (lf 51132995510293)) (lf 3178765) (lf 756690502795198492))) (node (node (node (lf 1105927) (lf 8855401021365870575662) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 134153237332072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1990851) (lf 3260777)) (node (node (lf 3422724115) (lf 136353267253326) (lf 3422724115) (lf 3422724115)) (node (lf 96718788228421268019740704) (lf 1098999263142838284) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16309182643) (lf 16107724912)) (node (node (lf 85837127663781805736280076) (lf 860278798225293332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 131405666967755) (lf 828760191729549360) (lf 131405666967755) (lf 131405666967755)) (lf 17249050845) (lf 819740897712504856)) (node (node (lf 57728186064937) (lf 1004410480989077554) (lf 57728186064937) (lf 57728186064937)) (node (lf 1098995421161226388) (lf 990900775847247932) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3408159) (lf 1080949679992504348))) (node (node (node (lf 92918464454791) (lf 1080969471201902644) (lf 92918464454791) (lf 92918464454791)) (node (lf 66524816023605) (lf 936823494652854280) (lf 66524816023605) (lf 66524816023605)) (lf 13282196226605860044900) (lf 3391869)) (node (node (lf 46732801155093) (lf 138555109113976) (lf 46732801155093) (lf 46732801155093)) (node (lf 11953940565910645915652) (lf 6789203541226405904404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8121147447) (lf 7084252365015470014480)) (node (node (lf 1269911) (lf 1098983322371915796) (lf 1269911) (lf 1269911)) (node (lf 47834460741651) (lf 120952453562416) (lf 47834460741651) (lf 47834460741651)) (lf 2023615) (lf 963865983540641816)) (node (node (lf 1071961176664227982) (lf 1098983324787834936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248285167640) (lf 1098992666073170000) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3506485) (lf 119857237147676))) (node (node (node (lf 9887580933094851559428) (lf 119858981978166) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 136352328261800) (lf 81367081844748) (lf 136352328261800) (lf 136352328261800)) (lf 7584211023) (lf 107214866432024)) (node (node (lf 12282159251) (lf 891817738707189768) (lf 12282159251) (lf 12282159251)) (node (lf 14027382921) (lf 81370840268820) (lf 14027382921) (lf 14027382921)) (lf 8121032761) (lf 9150368766067990708240)) (node (node (lf 4362346513) (lf 1004418176765280294) (lf 4362346513) (lf 4362346513)) (node (lf 5704933445) (lf 134148204068912) (lf 5704933445) (lf 5704933445)) (lf 17248952513) (lf 1135009369000722456)) (node (node (lf 102816619585683) (lf 122608700686404) (lf 102816619585683) (lf 102816619585683)) (lf 8389369947) (lf 3260741) (lf 7822257249148155150376))))) (node (node (node (node (node (lf 155653) (lf 113260972589096) (lf 155653) (lf 155653)) (node (lf 133053390676114) (lf 945864786217418822) (lf 133053390676114) (lf 133053390676114)) (lf 68725718556701) (lf 3260743)) (node (node (lf 9731956871) (lf 9150449853951027707962) (lf 9731956871) (lf 9731956871)) (node (lf 104466155454618) (lf 97859890708492) (lf 104466155454618) (lf 104466155454618)) (lf 16175194319) (lf 1597464)) (node (node (lf 963870385950048390) (lf 1004418174752014344) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13960249480) (lf 9002902902068126203924) (lf 13960249480) (lf 13960249480)) (lf 136905708437688) (lf 954842291477315600)) (node (node (lf 319523) (lf 1098983323579875366) (lf 319523) (lf 319523)) (node (lf 51132995624981) (lf 909824986230259762) (lf 51132995624981) (lf 51132995624981)) (lf 3219847) (lf 13825064984))) (node (node (node (lf 1409359877) (lf 7896071250339426730030) (lf 1409359877) (lf 1409359877)) (node (lf 31339772796967) (lf 990906280049344592) (lf 31339772796967) (lf 31339772796967)) (lf 843877) (lf 3391835)) (node (node (lf 82209907429036952849072140) (lf 131954281152576) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516155) (lf 107756703416332) (lf 516155) (lf 516155)) (lf 7852679251) (lf 1116999922186387510)) (node (node (lf 14698111115) (lf 14965768204) (lf 14698111115) (lf 14698111115)) (node (lf 6241738765) (lf 891803990382575654) (lf 6241738765) (lf 6241738765)) (lf 9298289549712696230074) (lf 117657408552976)) (node (node (lf 1035927981531660455) (lf 114362027737136) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 121510330785941) (lf 8117504242315940200504) (lf 121510330785941) (lf 121510330785941)) (lf 3195157) (lf 783712100559470620))) (node (node (node (lf 13355786375) (lf 138550143057966) (lf 13355786375) (lf 13355786375)) (node (lf 31339772813353) (lf 6789068426640514777096) (lf 31339772813353) (lf 31339772813353)) (lf 1892455) (lf 3506545)) (node (node (lf 12013707411) (lf 136353669906516) (lf 12013707411) (lf 12013707411)) (node (lf 140750441922720) (lf 1098959680723828756) (lf 140750441922720) (lf 140750441922720)) (lf 68727329169461) (lf 702640708586242064)) (node (node (lf 120957017759898) (lf 1004410478975811604) (lf 120957017759898) (lf 120957017759898)) (node (lf 8781650092566125265038) (lf 909828284765110320) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2105595) (lf 10469212184)) (node (node (lf 12416524425) (lf 105015708975160) (lf 12416524425) (lf 12416524425)) (node (lf 135804116164807) (lf 990906273405468732) (lf 135804116164807) (lf 135804116164807)) (lf 3309863) (lf 102265050841116))) (node (node (node (lf 11342520453) (lf 1135023662652096564) (lf 11342520453) (lf 11342520453)) (node (lf 66524816023593) (lf 8117396129536604045320) (lf 66524816023593) (lf 66524816023593)) (lf 7181262891) (lf 3383707)) (node (node (lf 83418980840616371656237060) (lf 1004393985495842824) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12027736546106338197510) (lf 7231952420594004721684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712130743) (lf 6420223621556246741008)) (node (node (lf 1564823) (lf 860285396503117862) (lf 1564823) (lf 1564823)) (node (lf 118211795902611) (lf 107759119401008) (lf 118211795902611) (lf 118211795902611)) (lf 2105473) (lf 105557411659800)) (node (node (lf 62126769446959) (lf 122609103093820) (lf 62126769446959) (lf 62126769446959)) (lf 121510733439179) (lf 3359035) (lf 783718697629237288)))) (node (node (node (node (lf 1106053) (lf 131952670539816) (lf 1106053) (lf 1106053)) (node (lf 64325255864371) (lf 108864469794886) (lf 64325255864371) (lf 64325255864371)) (lf 139103053766813) (lf 3490125)) (node (node (lf 13892706443) (lf 119859250413626) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026805) (lf 111055640854540) (lf 35738222026805) (lf 35738222026805)) (lf 16040911055) (lf 13087604776)) (node (node (lf 3825410057) (lf 122604674154504) (lf 3825410057) (lf 3825410057)) (node (lf 58829979639883) (lf 8117513229723985657876) (lf 58829979639883) (lf 58829979639883)) (lf 8389615707) (lf 1134986279256490000)) (node (node (lf 1376388) (lf 14965768234) (lf 1376388) (lf 1376388)) (node (lf 6241820741) (lf 9002920932959310135346) (lf 6241820741) (lf 6241820741)) (lf 3326211) (lf 1117010363385823256))) (node (node (node (lf 4630683653) (lf 9298023799943902789678) (lf 4630683653) (lf 4630683653)) (node (lf 101717107957911) (lf 1004423677276291154) (lf 101717107957911) (lf 101717107957911)) (lf 843811) (lf 3195235)) (node (node (lf 114358941237384) (lf 9298239982621621616704) (lf 114358941237384) (lf 114358941237384)) (node (lf 1564859) (lf 120952453562380) (lf 1564859) (lf 1564859)) (lf 16846332147) (lf 13087801408)) (node (node (lf 18143888187405) (lf 122609103093772) (lf 18143888187405) (lf 18143888187405)) (node (lf 6241689613) (lf 4026925098) (lf 6241689613) (lf 6241689613)) (lf 14020102025499227619388) (lf 136349106503696)) (node (node (lf 1384489) (lf 12818645040) (lf 1384489) (lf 1384489)) (node (lf 134705007206597) (lf 909834881834975292) (lf 134705007206597) (lf 134705007206597)) (lf 3424537) (lf 8855220867485170778140))) (node (node (node (lf 7305658333200028598407) (lf 954863182198259764) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953558553) (lf 6789149491433807593480) (lf 35737953558553) (lf 35737953558553)) (lf 16040911047) (lf 3277173)) (node (node (lf 12013756563) (lf 131955757547606) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 882786895388868628) (lf 614467) (lf 614467)) (lf 136905641320661) (lf 819734300642705424)) (node (node (lf 221207) (lf 936853735786283028) (lf 221207) (lf 221207)) (node (lf 5436465169) (lf 101162049536048) (lf 5436465169) (lf 5436465169)) (lf 2105535) (lf 819747494782369816)) (node (node (lf 10994736874783047434250) (lf 891817741928415288) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568553951382) (lf 1098999263142838332) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326251) (lf 8855301932278463594524))) (node (node (node (lf 5033271307) (lf 16643981364) (lf 5033271307) (lf 5033271307)) (node (lf 136902151184567) (lf 909801896486076424) (lf 136902151184567) (lf 136902151184567)) (lf 16040943819) (lf 13087408144)) (node (node (lf 116558702747794) (lf 1004400582565707784) (lf 116558702747794) (lf 116558702747794)) (node (lf 13893165191) (lf 9002839851673342902292) (lf 13893165191) (lf 13893165191)) (lf 16577781943) (lf 8855193839290336739344)) (node (node (lf 8191210140627507527822) (lf 105014501015590) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605092909203) (lf 111057654333488) (lf 133605092909203) (lf 133605092909203)) (lf 8658034801) (lf 864791188308672536)) (node (node (lf 62125695639569) (lf 12818645052) (lf 62125695639569) (lf 62125695639569)) (lf 9224371956933029675210) (lf 3408193) (lf 819747494782468136)))) (node (node (node (node (lf 1138823) (lf 837765192095268910) (lf 1138823) (lf 1138823)) (node (lf 33538930286613) (lf 1004417079669555274) (lf 33538930286613) (lf 33538930286613)) (lf 138553297944732) (lf 3440975)) (node (node (lf 7600842263877932630150) (lf 113262583201856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860085) (lf 134148203610124) (lf 68723570860085) (lf 68723570860085)) (lf 1974385) (lf 113262784528436)) (node (node (lf 6107389979) (lf 122605478772748) (lf 6107389979) (lf 6107389979)) (node (lf 981897982089117834) (lf 828753594659766310) (lf 981897982089117834) (lf 981897982089117834)) (lf 16980599019) (lf 7896071233846752313360)) (node (node (lf 88859811120682653817520134) (lf 122607492284464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5704818709) (lf 990893079265771576) (lf 5704818709) (lf 5704818709)) (lf 3260681) (lf 16912449560))) (node (node (node (lf 1220741) (lf 8855392014166615818286) (lf 1220741) (lf 1220741)) (node (lf 135801968418983) (lf 120959097700444) (lf 135801968418983) (lf 135801968418983)) (lf 1892547) (lf 3342691)) (node (node (lf 1204243) (lf 9150548944137946316878) (lf 1204243) (lf 1204243)) (node (lf 35738222010417) (lf 936859778536783884) (lf 35738222010417) (lf 35738222010417)) (lf 16577880243) (lf 14362894422)) (node (node (lf 51131384569869) (lf 14966128652) (lf 51131384569869) (lf 51131384569869)) (node (lf 100949364644900102929465358) (lf 107756703416362) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980599029) (lf 9298275985030361579536)) (node (node (lf 57728185999399) (lf 1004403883919212594) (lf 57728185999399) (lf 57728185999399)) (node (lf 1098999269653364932) (lf 107759119401020) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3490077) (lf 864776894657495068))) (node (node (node (lf 9740061028098481635332) (lf 12482723892) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 66524279136281) (lf 74770817613832) (lf 66524279136281) (lf 66524279136281)) (lf 15503777959) (lf 3187075)) (node (node (lf 1220629) (lf 138553095848026) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 945837291111579668) (lf 1663171) (lf 1663171)) (lf 136355885498580) (lf 1080943082922508304)) (node (node (lf 1319055) (lf 1004423673115541524) (lf 1319055) (lf 1319055)) (node (lf 16174948497) (lf 111055640952880) (lf 16174948497) (lf 16174948497)) (lf 2056383) (lf 1116985074618007576)) (node (node (lf 104465350049934) (lf 945860937456959544) (lf 104465350049934) (lf 104465350049934)) (node (lf 5839167513) (lf 990899677141106756) (lf 5839167513) (lf 5839167513)) (lf 3375413) (lf 9150539909450900865052))) (node (node (node (lf 111061010333835) (lf 9150449851752004452406) (lf 111061010333835) (lf 111061010333835)) (node (lf 136352328261814) (lf 1098953083654209544) (lf 136352328261814) (lf 136352328261814)) (lf 2072817) (lf 100060054863896)) (node (node (lf 3691192343) (lf 122604673794056) (lf 3691192343) (lf 3691192343)) (node (lf 8486466157489704943750) (lf 936830091722719252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121147497) (lf 7895990169053459496976)) (node (node (lf 4362346525) (lf 1004411579695415334) (lf 4362346525) (lf 4362346525)) (node (lf 8929206032956583854226) (lf 114356189265968) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 17249050817) (lf 954865381221548056)) (node (node (lf 30240126951443) (lf 1004418178778546244) (lf 30240126951443) (lf 30240126951443)) (lf 9224371956382669815962) (lf 3547567) (lf 7084369471799921393704)))) (node (node (node (node (lf 1597587) (lf 1080959575597154350) (lf 1597587) (lf 1597587)) (node (lf 11363464596172608782356) (lf 111063493050442) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 778319) (lf 3277139)) (node (node (lf 26939175837705) (lf 9298113881832055013440) (lf 26939175837705) (lf 26939175837705)) (node (lf 68723839311901) (lf 909828284765110284) (lf 68723839311901) (lf 68723839311901)) (lf 16175194321) (lf 878304194132918326)) (node (node (lf 14698127515) (lf 14965669900) (lf 14698127515) (lf 14698127515)) (node (lf 6241787979) (lf 828753594928267302) (lf 6241787979) (lf 6241787979)) (lf 16846315707) (lf 9298023783451228373008)) (node (node (lf 100616656707719) (lf 108864469516336) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045589) (lf 7674728341350577111096) (lf 64327672045589) (lf 64327672045589)) (lf 3195149) (lf 6862945485923151052828))) (node (node (node (lf 2617319431) (lf 119858445107246) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651826838) (lf 828737101985054728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 133056612319426) (lf 3309929)) (node (node (lf 5570207763) (lf 138552290541646) (lf 5570207763) (lf 5570207763)) (node (lf 141300197695649) (lf 747678905225494548) (lf 141300197695649) (lf 141300197695649)) (lf 9224480056519836713138) (lf 16644595832)) (node (node (lf 85837127663780156267462668) (lf 1004393986301149204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 131405666967751) (lf 97860561813552) (lf 131405666967751) (lf 131405666967751)) (lf 16980549853) (lf 864776894657298456)) (node (node (lf 57727649128457) (lf 1004411580500721714) (lf 57727649128457) (lf 57727649128457)) (node (lf 9003002017000365523092) (lf 945866977925742652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440927) (lf 1134992876326256668))) (node (node (node (lf 9731907719) (lf 1116998268757737524) (lf 9731907719) (lf 9731907719)) (node (lf 31339638497305) (lf 945830694041813000) (lf 31339638497305) (lf 31339638497305)) (lf 108807751488355205487820840) (lf 3416479)) (node (node (lf 46732801187861) (lf 122604673400840) (lf 46732801187861) (lf 46732801187861)) (node (lf 14295801989) (lf 801722101559345172) (lf 14295801989) (lf 14295801989)) (lf 7986667575) (lf 7822122127965194256400)) (node (node (lf 1269903) (lf 1099000914557960212) (lf 1269903) (lf 1269903)) (node (lf 50033618214931) (lf 6979813424) (lf 50033618214931) (lf 50033618214931)) (lf 1958111) (lf 981880382318559256)) (node (node (lf 35737416622121) (lf 1099000916973879352) (lf 35737416622121) (lf 35737416622121)) (node (lf 189124053729304) (lf 9003002015344788996178) (lf 189124053729304) (lf 189124053729304)) (lf 3359031) (lf 9298140883638609985564))) (node (node (node (lf 3154255887) (lf 136351656640566) (lf 3154255887) (lf 3154255887)) (node (lf 33539064487979) (lf 828743699054886924) (lf 33539064487979) (lf 33539064487979)) (lf 7584210991) (lf 105557411520536)) (node (node (lf 14429642899) (lf 1004411577682149384) (lf 14429642899) (lf 14429642899)) (node (lf 14027366537) (lf 1098959680723976212) (lf 14027366537) (lf 14027366537)) (lf 136905775554745) (lf 9297942718657935556624)) (node (node (lf 10805813393) (lf 990896932522786854) (lf 10805813393) (lf 10805813393)) (node (lf 7852433491) (lf 828760191998033970) (lf 7852433491) (lf 7852433491)) (lf 1157563659344281792) (lf 12885426200)) (node (node (lf 133602945163411) (lf 1098986074036666436) (lf 133602945163411) (lf 133602945163411)) (lf 6241869853) (lf 3293509) (lf 102265856147496))))) (node (node (node (node (node (lf 286725) (lf 116559507521576) (lf 286725) (lf 286725)) (node (lf 1089973376620322962) (lf 1004418178912763974) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 8389369885) (lf 3293511)) (node (node (lf 11745239183) (lf 116560715481146) (lf 11745239183) (lf 11745239183)) (node (lf 137451705688242) (lf 101158828245004) (lf 137451705688242) (lf 137451705688242)) (lf 16175194287) (lf 138551552344088)) (node (node (lf 31337759285257) (lf 990896930509520904) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663051) (lf 9002920916466635718676) (lf 1663051) (lf 1663051)) (lf 140754200477880) (lf 981863889644191760)) (node (node (lf 352291) (lf 1099000915765919782) (lf 352291) (lf 352291)) (node (lf 64327135158341) (lf 936846584397135922) (lf 64327135158341) (lf 64327135158341)) (lf 3285391) (lf 14227767320))) (node (node (node (lf 4630585349) (lf 105564793733166) (lf 4630585349) (lf 4630585349)) (node (lf 93694038668630720082395158) (lf 1004423677142073424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 876645) (lf 3318163)) (node (node (lf 82209907429036952849072136) (lf 136352327729216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516151) (lf 108856349261836) (lf 516151) (lf 516151)) (lf 7852679219) (lf 1135014320695902262)) (node (node (lf 14698373275) (lf 107764957872140) (lf 14698373275) (lf 14698373275)) (node (lf 6241787973) (lf 990883183661121574) (lf 6241787973) (lf 6241787973)) (lf 2072701) (lf 8855401004873196158992)) (node (node (lf 1035923583082487942) (lf 115461539381296) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134704470319301) (lf 936849884542795832) (lf 134704470319301) (lf 134704470319301)) (lf 3277077) (lf 6862972507520915324956))) (node (node (node (lf 13355835527) (lf 9150666020136072118318) (lf 13355835527) (lf 13355835527)) (node (lf 31339772813337) (lf 666607515668217864) (lf 31339772813337) (lf 31339772813337)) (lf 7047274567) (lf 3539313)) (node (node (lf 14161191059) (lf 138552693194836) (lf 14161191059) (lf 14161191059)) (node (lf 1153027620231119008) (lf 801722100888240148) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 112434676557187077582389332) (lf 756683904919994384)) (node (node (lf 120956816408724) (lf 891817739512496148) (lf 120956816408724) (lf 120956816408724)) (node (lf 8781650092016033906830) (lf 936849882931986480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2105591) (lf 1116978477548142616)) (node (node (lf 101166412513416) (lf 122607895019576) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211661586583) (lf 1098992666072973372) (lf 118211661586583) (lf 118211661586583)) (lf 3162411) (lf 9150422815860589019164))) (node (node (node (lf 11342585993) (lf 14362001460) (lf 11342585993) (lf 11342585993)) (node (lf 66524816023577) (lf 828737105206640648) (lf 66524816023577) (lf 66524816023577)) (lf 1958123) (lf 3408255)) (node (node (lf 117108525670547) (lf 122604673646600) (lf 117108525670547) (lf 117108525670547)) (node (lf 12027736550504384708614) (lf 7453313349478921994260) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577880279) (lf 756683905725431824)) (node (node (lf 1826967) (lf 1004400584578973734) (lf 1826967) (lf 1826967)) (node (lf 133605361361107) (lf 1098986069003108400) (lf 133605361361107) (lf 133605361361107)) (lf 8658067577) (lf 426008)) (node (node (lf 62125695688721) (lf 122609640030268) (lf 62125695688721) (lf 62125695688721)) (lf 138003542139091) (lf 3391803) (lf 7084333443002902364200)))) (node (node (node (node (lf 1138821) (lf 136350717116456) (lf 1138821) (lf 1138821)) (node (lf 33538661834773) (lf 1098987173548294214) (lf 33538661834773) (lf 33538661834773)) (lf 139103053717661) (lf 3539277)) (node (node (lf 11745222791) (lf 136351925076026) (lf 11745222791) (lf 11745222791)) (node (lf 35738222026781) (lf 114354578391052) (lf 35738222026781) (lf 35738222026781)) (lf 16040911023) (lf 13087653934)) (node (node (lf 84626873552489231146975240) (lf 1098983321566609416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 120410416439435) (lf 9002956945263654748180) (lf 120410416439435) (lf 120410416439435)) (lf 8389615675) (lf 100065222246416)) (node (node (lf 1368103) (lf 107764957872170) (lf 1368103) (lf 1368103)) (node (lf 7852499029) (lf 9002947954557074407474) (lf 7852499029) (lf 7852499029)) (lf 3178761) (lf 14630469656))) (node (node (node (lf 10000343173) (lf 113261375242286) (lf 10000343173) (lf 10000343173)) (node (lf 135802102669491) (lf 115461539561554) (lf 135802102669491) (lf 135802102669491)) (lf 106994141370981130044981282) (lf 3228003)) (node (node (lf 114359947894926) (lf 9298276011418640646208) (lf 114359947894926) (lf 114359947894926)) (node (lf 1564855) (lf 6979813388) (lf 1564855) (lf 1564855)) (lf 16443662547) (lf 13826023502)) (node (node (lf 33537050976269) (lf 122609505796108) (lf 33537050976269) (lf 33537050976269)) (node (lf 1495245659191197764) (lf 114354578391082) (lf 1495245659191197764) (lf 1495245659191197764)) (lf 114852675792889672658288700) (lf 138548129792016)) (node (node (lf 31339370061863) (lf 134153237332016) (lf 31339370061863) (lf 31339370061863)) (node (lf 121510330671253) (lf 936856480001851452) (lf 121510330671253) (lf 121510330671253)) (lf 3375389) (lf 9297942725255005323292))) (node (node (node (lf 1122313) (lf 12214255668) (lf 1122313) (lf 1122313)) (node (lf 66524816023607) (lf 747672308961034248) (lf 66524816023607) (lf 66524816023607)) (lf 16040911015) (lf 3309941)) (node (node (lf 14161240211) (lf 136353804124246) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 891794094777827348) (lf 680003) (lf 680003)) (lf 139104664576213) (lf 864770297587499024)) (node (node (lf 86441664369572614215221262) (lf 1004417076045676564) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7583965201) (lf 1098979471933243440) (lf 7583965201) (lf 7583965201)) (lf 2056439) (lf 864783491727163416)) (node (node (lf 10994736881380117200906) (lf 1004411580903374904) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553853078) (lf 134148204068924) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359023) (lf 9150449837458353291292))) (node (node (node (lf 5033517067) (lf 16912449588) (lf 5033517067) (lf 5033517067)) (node (lf 136901614297257) (lf 936823494652952584) (lf 136901614297257) (lf 136901614297257)) (lf 16846250187) (lf 95660598911000)) (node (node (lf 116558232961156) (lf 860288693024784392) (lf 116558232961156) (lf 116558232961156)) (node (lf 15503909063) (lf 882786895388966932) (lf 15503909063) (lf 15503909063)) (lf 16577650871) (lf 783705503489703952)) (node (node (lf 1318945) (lf 122606687060006) (lf 1318945) (lf 1318945)) (node (lf 8929206034056162730178) (lf 1098989367538040880) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 8658034753) (lf 12214255640)) (node (node (lf 62126769446929) (lf 134155384815676) (lf 62126769446929) (lf 62126769446929)) (lf 8191345281055680184474) (lf 3440961) (lf 837761893560385576)))) (node (node (node (node (lf 1204359) (lf 864786790262145070) (lf 1204359) (lf 1204359)) (node (lf 64325524332597) (lf 945866985240674378) (lf 64325524332597) (lf 64325524332597)) (lf 138553297895580) (lf 3490127)) (node (node (lf 1187857) (lf 116561118134336) (lf 1187857) (lf 1187857)) (node (lf 68723570860061) (lf 97860561813516) (lf 68723570860061) (lf 68723570860061)) (lf 62129856913457) (lf 119859854393396)) (node (node (lf 10537361555) (lf 105014500835340) (lf 10537361555) (lf 10537361555)) (node (lf 1053955576127045770) (lf 91263492030502) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980599003) (lf 105562780467216)) (node (node (lf 100617059377319) (lf 12818284592) (lf 100617059377319) (lf 100617059377319)) (node (lf 7852433429) (lf 101162049568824) (lf 7852433429) (lf 7852433429)) (lf 3293449) (lf 1117024657037197336))) (node (node (node (lf 13221666949) (lf 8043744282121173909550) (lf 13221666949) (lf 13221666949)) (node (lf 7010591510958326464662) (lf 122610311299164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990891) (lf 3178857)) (node (node (lf 1543675923) (lf 119860592590926) (lf 1543675923) (lf 1543675923)) (node (lf 96718788228421268288241696) (lf 990906273405468684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846315731) (lf 14631329882)) (node (node (lf 85835946946058649289785356) (lf 134153237331980) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 100949364644900102929432590) (lf 120952453562410) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980599005) (lf 756690501989793816)) (node (node (lf 57727112241161) (lf 122607492366386) (lf 57727112241161) (lf 57727112241161)) (node (lf 990909030104334484) (lf 1098986069003108412) (lf 990909030104334484) (lf 990909030104334484)) (lf 3522845) (lf 954848888547082268))) (node (node (node (lf 9740061028098951421958) (lf 954868679756480564) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 35737953542185) (lf 882780298319101960) (lf 35737953542185) (lf 35737953542185)) (lf 1108016365720617126) (lf 3219847)) (node (node (lf 29139004497941) (lf 9298276025712291807322) (lf 29139004497941) (lf 29139004497941)) (node (lf 1728707) (lf 990873288056373268) (lf 1728707) (lf 1728707)) (lf 138554908754132) (lf 1116971880478343184)) (node (node (lf 1564833) (lf 105013293416468) (lf 1564833) (lf 1564833)) (node (lf 131955422773392) (lf 114354578489392) (lf 131955422773392) (lf 131955422773392)) (lf 2023663) (lf 95661001654296)) (node (node (lf 130854635823270) (lf 990896933730746424) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120885273) (lf 9003002007648207601732) (lf 8120885273) (lf 8120885273)) (lf 3391797) (lf 9298113862040845713436))) (node (node (node (lf 1946263563) (lf 9150539923744552026166) (lf 1946263563) (lf 1946263563)) (node (lf 136351858475176) (lf 8117504215927661133832) (lf 136351858475176) (lf 136351858475176)) (lf 16913400042) (lf 107214597963800)) (node (node (lf 5838675991) (lf 882810539452432392) (lf 5838675991) (lf 5838675991)) (node (lf 14027382981) (lf 945837291111677972) (lf 14027382981) (lf 14027382981)) (lf 8121131113) (lf 95667175669776)) (node (node (lf 2214797329) (lf 1004413778718703654) (lf 2214797329) (lf 2214797329)) (node (lf 8929206034056095482002) (lf 1098992666072973360) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17249018097) (lf 963872580610506776)) (node (node (lf 92487031301390908245950482) (lf 1004423676336767044) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1810525) (lf 3178821) (lf 100066832859176)))) (node (node (node (node (lf 873778601320824964) (lf 6863008546213539004462) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 11363716799950966136882) (lf 122609103339594) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1827035) (lf 3211609)) (node (node (lf 44531361882121) (lf 117660629778496) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723570810909) (lf 936849882931986444) (lf 68723570810909) (lf 68723570810909)) (lf 17248952529) (lf 927848737836482614)) (node (node (lf 12550627475) (lf 122607492284428) (lf 12550627475) (lf 12550627475)) (node (lf 5436432397) (lf 7674674288259443916838) (lf 5436432397) (lf 5436432397)) (lf 16846250203) (lf 113259361976336)) (node (node (lf 127005875314855) (lf 122608834625584) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135043605) (lf 7748515317645549535288) (lf 64327135043605) (lf 64327135043605)) (lf 3244301) (lf 7084306414808068325404))) (node (node (node (lf 4764803079) (lf 9150566940944269787182) (lf 4764803079) (lf 4764803079)) (node (lf 9076653868811560468630) (lf 74770817318920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852597349) (lf 3342697)) (node (node (lf 5570453523) (lf 117661971955796) (lf 5570453523) (lf 5570453523)) (node (lf 106115624272032) (lf 747678906030800916) (lf 106115624272032) (lf 106115624272032)) (lf 2007157) (lf 16913031292)) (node (node (lf 85837127663781805736230924) (lf 1004400583371014164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912858267791) (lf 936846584397054000) (lf 114912858267791) (lf 114912858267791)) (lf 1153060609606975708) (lf 927827290380009496)) (node (node (lf 12416524455) (lf 1004418177570586674) (lf 12416524455) (lf 12416524455)) (node (lf 1098999269653250196) (lf 990902974870536252) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3490079) (lf 7084369465202851627036))) (node (node (node (lf 11342520455) (lf 13825065012) (lf 11342520455) (lf 11342520455)) (node (lf 66524279119913) (lf 990866690986606600) (lf 66524279119913) (lf 66524279119913)) (lf 13282160193960349040680) (lf 3506557)) (node (node (lf 83418980732527781374738436) (lf 860268901815189512) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 116561454579844) (lf 7674647256766074994708) (lf 116561454579844) (lf 116561454579844)) (lf 16712130803) (lf 85771570872336)) (node (node (lf 1564827) (lf 105014500868134) (lf 1564827) (lf 1564827)) (node (lf 102158438002440724053245970) (lf 134148203708464) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1958079) (lf 11677319192)) (node (node (lf 26941189333009) (lf 107764957872188) (lf 26941189333009) (lf 26941189333009)) (lf 1794139) (lf 3408183) (lf 136349911810076))) (node (node (node (lf 5301739535) (lf 138550679928886) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124558541550665770) (lf 81367887151116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7449731119) (lf 113262784528408)) (node (node (lf 12282159239) (lf 909832137216704520) (lf 12282159239) (lf 12282159239)) (node (lf 13960265924) (lf 7748515297854340235284) (lf 13960265924) (lf 13960265924)) (lf 141303956283577) (lf 837748699420852240)) (node (node (lf 12953329821) (lf 1004423674323501094) (lf 12953329821) (lf 12953329821)) (node (lf 5704933397) (lf 7674674294856513683506) (lf 5704933397) (lf 5704933397)) (lf 3162371) (lf 1080969471201902616)) (node (node (lf 102266796662930) (lf 1099000917779185732) (lf 102266796662930) (lf 102266796662930)) (lf 68725718605853) (lf 3342661) (lf 105564391079976))))) (node (node (node (node (node (lf 548869) (lf 117659019165736) (lf 548869) (lf 548869)) (node (lf 33538930286643) (lf 990900782491205702) (lf 33538930286643) (lf 33538930286643)) (lf 139103053766869) (lf 3342663)) (node (node (lf 13892722831) (lf 9298113878533520130106) (lf 13892722831) (lf 13892722831)) (node (lf 1126004372998078618) (lf 4026925068) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040943823) (lf 13087506460)) (node (node (lf 1677893641) (lf 1004423672310235144) (lf 1677893641) (lf 1677893641)) (node (lf 6107553867) (lf 8117504222524730900500) (lf 6107553867) (lf 6107553867)) (lf 140754200461496) (lf 9664102416)) (node (node (lf 417827) (lf 105015708942378) (lf 417827) (lf 417827)) (node (lf 46734814781461) (lf 990889780730888242) (lf 46734814781461) (lf 46734814781461)) (lf 3293443) (lf 1117009263874179096))) (node (node (node (lf 1409392645) (lf 8855301942174068244526) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855638) (lf 114362027933776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 876647) (lf 3514795)) (node (node (lf 87970662170760) (lf 138551351017536) (lf 87970662170760) (lf 87970662170760)) (node (lf 516143) (lf 114354578489356) (lf 516143) (lf 516143)) (lf 7718199347) (lf 13087752250)) (node (node (lf 1286173) (lf 122608700391436) (lf 1286173) (lf 1286173)) (node (lf 5436383245) (lf 91266444918822) (lf 5436383245) (lf 5436383245)) (lf 68727329235005) (lf 119856431841296)) (node (node (lf 1035927981128999046) (lf 120959097602096) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117112149942421) (lf 9002947957855609290808) (lf 117112149942421) (lf 117112149942421)) (lf 3293461) (lf 7084333436405832597532))) (node (node (node (lf 13355901063) (lf 9298239972726016966702) (lf 13355901063) (lf 13355901063)) (node (lf 66524279136309) (lf 9002677715489687502856) (lf 66524279136309) (lf 66524279136309)) (lf 7047274535) (lf 3178869)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 828743699055116308) (lf 565315) (lf 565315)) (lf 112434528969722038816768052) (lf 783705503086870544)) (node (node (lf 120957017759892) (lf 1004411578487455764) (lf 120957017759892) (lf 120957017759892)) (node (lf 1712209) (lf 945857082320945200) (lf 1712209) (lf 1712209)) (lf 2105583) (lf 783718697226534936)) (node (node (lf 32438747488267) (lf 882810542673657912) (lf 32438747488267) (lf 32438747488267)) (node (lf 1108007568553951430) (lf 990907372917112892) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195179) (lf 7822284264148849655836))) (node (node (node (lf 756683911430455428) (lf 14630469684) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 66524279021593) (lf 9002839845076273135624) (lf 66524279021593) (lf 66524279021593)) (lf 2056427) (lf 3506559)) (node (node (lf 117108525670533) (lf 122604673695752) (lf 117108525670533) (lf 117108525670533)) (node (lf 14430101703) (lf 7674674278363839266836) (lf 14430101703) (lf 14430101703)) (lf 16577880247) (lf 7084306408210998558736)) (node (node (lf 1564815) (lf 860288695038050342) (lf 1564815) (lf 1564815)) (node (lf 120410819158163) (lf 936859778536783920) (lf 120410819158163) (lf 120410819158163)) (lf 8658067569) (lf 131948911951896)) (node (node (lf 35737416572945) (lf 120959097602108) (lf 35737416572945) (lf 35737416572945)) (lf 121510733439131) (lf 3506491) (lf 95668786282536)))) (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (node (lf 64325524299827) (lf 1099000917913403462) (lf 64325524299827) (lf 64325524299827)) (lf 138553297944788) (lf 3359055)) (node (node (lf 13892706439) (lf 138550948364346) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311931) (lf 120952453464076) (lf 68723839311931) (lf 68723839311931)) (lf 16040714415) (lf 107214597963828)) (node (node (lf 3959660571) (lf 1099000913752653832) (lf 3959660571) (lf 3959660571)) (node (lf 129207314768011) (lf 9003001981259928535060) (lf 129207314768011) (lf 129207314768011)) (lf 8255135803) (lf 102264245534736)) (node (node (lf 30239724216359) (lf 122608700391466) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241820693) (lf 882806686598266936) (lf 6241820693) (lf 6241820693)) (lf 3211529) (lf 16107044888))) (node (node (node (lf 1122437) (lf 9150512897748741242926) (lf 1122437) (lf 1122437)) (node (lf 101717107859607) (lf 1098993770618060882) (lf 101717107859607) (lf 101717107859607)) (lf 1925351) (lf 3260771)) (node (node (lf 936836693155233928) (lf 116562057658446) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1564847) (lf 134148203708428) (lf 1564847) (lf 1564847)) (lf 16443662515) (lf 1135020368882270286)) (node (node (lf 51129237020685) (lf 122609640030220) (lf 51129237020685) (lf 51129237020685)) (node (lf 1495245659191148556) (lf 101159096746026) (lf 1495245659191148556) (lf 1495245659191148556)) (lf 14020102025499227422780) (lf 9150666003643397701648)) (node (node (lf 26940786663433) (lf 134155384815664) (lf 26940786663433) (lf 26940786663433)) (node (lf 134705007206549) (lf 945863679390810172) (lf 134705007206549) (lf 134705007206549)) (lf 3391773) (lf 819740897712701468))) (node (node (node (lf 22541666230281) (lf 1116992771199516724) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772715033) (lf 801715503818473480) (lf 31339772715033) (lf 31339772715033)) (lf 16577781959) (lf 3252619)) (node (node (lf 14161436819) (lf 138552827412566) (lf 14161436819) (lf 14161436819)) (node (lf 1614019) (lf 909808493555744788) (lf 1614019) (lf 1614019)) (lf 139104933028053) (lf 954842291477086224)) (node (node (lf 1319067) (lf 945860935041040404) (lf 1319067) (lf 1319067)) (node (lf 16174948559) (lf 107756703416368) (lf 16174948559) (lf 16174948559)) (lf 2056431) (lf 11274616856)) (node (node (lf 26941189349415) (lf 909832140437930040) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 8117513256112264724548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162419) (lf 113260167282716))) (node (node (node (lf 13624270987) (lf 7822284278442500816950) (lf 13624270987) (lf 13624270987)) (node (lf 136902151184553) (lf 990866690986704904) (lf 136902151184553) (lf 136902151184553)) (lf 1974507) (lf 13086654488)) (node (node (lf 116558702747780) (lf 1004403881100640264) (lf 116558702747780) (lf 116558702747780)) (node (lf 14430036103) (lf 891794094777925652) (lf 14430036103) (lf 14430036103)) (lf 9150697582724241866934) (lf 7084333429808762830864)) (node (node (lf 2214830105) (lf 882810541465698342) (lf 2214830105) (lf 2214830105)) (node (lf 8043744303020015894674) (lf 945870276460675120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8657969217) (lf 1116992771199516696)) (node (node (lf 1466419) (lf 1004411581708681284) (lf 1466419) (lf 1466419)) (lf 9224371956933029675162) (lf 3506497) (lf 864783491727261736)))) (node (node (node (node (lf 1597575) (lf 954858784151732270) (lf 1597575) (lf 1597575)) (node (lf 64325255864341) (lf 1004418179181199434) (lf 64325255864341) (lf 64325255864341)) (lf 778331) (lf 3162451)) (node (node (lf 26939175854093) (lf 8855392024062220468288) (lf 26939175854093) (lf 26939175854093)) (node (lf 35738221977629) (lf 101159096745996) (lf 35738221977629) (lf 35738221977629)) (lf 62129454063665) (lf 1597492)) (node (node (lf 10537361547) (lf 122606686879756) (lf 10537361547) (lf 10537361547)) (node (lf 1053962173196812426) (lf 882796790993518630) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16980598971) (lf 8855301925681393827856)) (node (node (lf 96218610196615) (lf 107764957872176) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327672045637) (lf 1098979471933276216) (lf 64327672045637) (lf 64327672045637)) (lf 3326217) (lf 6420223628153316507676))) (node (node (node (lf 1613957) (lf 117659421818926) (lf 1613957) (lf 1613957)) (node (lf 9076653869361651925158) (lf 1099000919389798492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1925315) (lf 3211625)) (node (node (lf 1812111379) (lf 131955220676686) (lf 1812111379) (lf 1812111379)) (node (lf 96718788228421268288176160) (lf 120953259130892) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16846315699) (lf 1135026965952036954)) (node (node (lf 85837127663781805736280084) (lf 134155384815628) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912858300615) (lf 990902974870536234) (lf 114912858300615) (lf 114912858300615)) (lf 17249050869) (lf 85765396856856)) (node (node (lf 31339370061833) (lf 882810542271004722) (lf 31339370061833) (lf 31339370061833)) (node (lf 1098999269653364884) (lf 909835981346619452) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3359007) (lf 10469408796))) (node (node (node (lf 9740061028098951421956) (lf 12885426228) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 35737953542169) (lf 891787497708060680) (lf 35737953542169) (lf 35737953542169)) (lf 66528037642281) (lf 3375485)) (node (node (lf 46731190542357) (lf 136355548954736) (lf 46731190542357) (lf 46731190542357)) (node (lf 1613893) (lf 1098959680723877908) (lf 1613893) (lf 1613893)) (lf 138555110105300) (lf 702640710196887568)) (node (node (lf 1826977) (lf 122605479460884) (lf 1826977) (lf 1826977)) (node (lf 1728595) (lf 115454224334896) (lf 1728595) (lf 1728595)) (lf 2023647) (lf 864786790262095896)) (node (node (lf 130854635823246) (lf 105015709335608) (lf 130854635823246) (lf 130854635823246)) (node (lf 8120868889) (lf 990902975675990090) (lf 8120868889) (lf 8120868889)) (lf 3424565) (lf 117658213859356))) (node (node (node (lf 1946296333) (lf 117659958689846) (lf 1946296333) (lf 1946296333)) (node (lf 1116998273120780456) (lf 9003001974662858768392) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1957999) (lf 102259078152216)) (node (node (lf 5838921751) (lf 1004410478170505224) (lf 5838921751) (lf 5838921751)) (node (lf 13356277897) (lf 990873288056471572) (lf 13356277897) (lf 13356277897)) (lf 8121131065) (lf 8855220860888101011472)) (node (node (lf 4362346521) (lf 1004417077253636134) (lf 4362346521) (lf 4362346521)) (node (lf 1744981) (lf 1098999263142838320) (lf 1744981) (lf 1744981)) (lf 17249018049) (lf 12482723864)) (node (node (lf 92487031319405306755432466) (lf 107764958167108) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 6241869909) (lf 3195205) (lf 9150404808059149271080)))) (node (node (node (node (lf 1089541) (lf 102266258800686) (lf 1089541) (lf 1089541)) (node (lf 93091568025198314593337364) (lf 1099000918181838922) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1827031) (lf 3277145)) (node (node (lf 44533509398541) (lf 8855401031261475225664) (lf 44533509398541) (lf 44533509398541)) (node (lf 1564735) (lf 990893079265738764) (lf 1564735) (lf 1564735)) (lf 140753663541456) (lf 963877534855512118)) (node (node (lf 14698111123) (lf 122607894986764) (lf 14698111123) (lf 14698111123)) (node (lf 6241738821) (lf 828753597881057318) (lf 6241738821) (lf 6241738821)) (lf 16846250171) (lf 116557896908816)) (node (node (lf 127004935774343) (lf 111063492804656) (lf 127004935774343) (lf 127004935774343)) (node (lf 121510330785989) (lf 8117450199120411656248) (lf 121510330785989) (lf 121510330785989)) (lf 3375377) (lf 92369446043676))) (node (node (node (lf 4765048839) (lf 131953073193006) (lf 4765048839) (lf 4765048839)) (node (lf 1515577) (lf 990866690986311688) (lf 1515577) (lf 1515577)) (lf 7047258181) (lf 3285391)) (node (node (lf 10134659219) (lf 119860995244116) (lf 10134659219) (lf 10134659219)) (node (lf 140750441922744) (lf 9002758786880050085908) (lf 140750441922744) (lf 140750441922744)) (lf 68727597867061) (lf 1135039060579942512)) (node (node (lf 87971467575444) (lf 860288693830090772) (lf 87971467575444) (lf 87971467575444)) (node (lf 8781650092566125297862) (lf 101159096746032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1007711) (lf 963856087935844376)) (node (node (lf 11342766217) (lf 105015306682418) (lf 11342766217) (lf 11342766217)) (node (lf 1761367) (lf 111057654333500) (lf 1761367) (lf 1761367)) (lf 3162407) (lf 100066027552796))) (node (node (node (lf 92918464454789) (lf 14227767348) (lf 92918464454789) (lf 92918464454789)) (node (lf 66524279119897) (lf 828737102253850632) (lf 66524279119897) (lf 66524279119897)) (lf 13282196222757368004648) (lf 3539325)) (node (node (lf 83418980840614172431630340) (lf 1004384089891045384) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1630279) (lf 8117369114535909539860) (lf 1630279) (lf 1630279)) (lf 16712130791) (lf 8855139796094808195088)) (node (node (lf 1826971) (lf 105014500917286) (lf 1826971) (lf 1826971)) (node (lf 120410953392339) (lf 909834881834975280) (lf 120410953392339) (lf 120410953392339)) (lf 1827007) (lf 1080959575597105176)) (node (node (lf 62125695688745) (lf 122608700391484) (lf 62125695688745) (lf 62125695688745)) (lf 51133398278219) (lf 3506487) (lf 138548935098396))) (node (node (node (lf 5301985295) (lf 7822284280641524072506) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665754) (lf 1098959680723648524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175194347) (lf 117653515821080)) (node (node (lf 14429642887) (lf 1004413776705437704) (lf 14429642887) (lf 14429642887)) (node (lf 13289160840) (lf 8117450179329202356244) (lf 13289160840) (lf 13289160840)) (lf 140754200477940) (lf 864770297587728400)) (node (node (lf 12953329809) (lf 105014501376038) (lf 12953329809) (lf 12953329809)) (node (lf 51132995625029) (lf 9002839868166017318962) (lf 51132995625029) (lf 51132995625029)) (lf 3187075) (lf 1116998268757737496)) (node (node (lf 133053390700723) (lf 909835989198389318) (lf 133053390700723) (lf 133053390700723)) (lf 8389369941) (lf 3162439) (lf 8855301938875533361192))))))
set_option maxRecDepth 524288 in
private def p18791 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8415c42e185920b82172c2c905c9064e0c181928323060c0c84225854a089213ec2a304f907de0c381f6856b0a8415a435d859a0d72171c2c905c50f8620b83e08667106c19945f18be617c22f0c5f30bc116862f985a0829b189c0a645b38c4e16ca305c6270c1517a63138614801317a400445978bd2165a2c3c6250b0d188631286208baf19442eb464b8cb61962311c65b0c45179632d85e48bab196c2ea462f8cc618ba2c5c6630b15183e331860e8bc7198c2f145db8cc6176a31fc63f0c95187e31f861e8b3b193c2ce461d8caa1872314c6530c5115f6329857c8c2f194c30b45418cd21502319c6650a8118c633385408c5f19842a0442d8c5e10b2316c62d085918ae315842c8c5318a421645bd8c6610b22ddc631085905362de814c8b6f16ec0a6458b8b6e0532004c58b0011161e2c380088b031604004457d8afa002262fc035075a0b7213fc2a304fd0cd620d8334989f107462f45178556145a077c41d01dd019e0df806685830aa41604c4b859e313a623c2ab188d307e16a8c4a80db118c0364c158972307a01fc2c9007d300e20e8c148c930abc3244bf38556300a205c40b17e5075615781d4868b10841a243eb883a0faa16ec2cf05b90c4e169831286230b4c188433f88420cfa1a1c421068508de156823684770ab411d423d855a08f2142c2ab05090a0e155828286eb0b541ba436f85aa0dba1e7c41f079d0f3620f83cc8797107c1e54235855a08d211cc2ad04710bce16882f2862b0b4c18a431785a60c5a1b9c2d506e50f1e20f83c68793107c1e442bf85520afa15ec2a905790fce20e83f287df10741f743ed883a0fb21f8c41d07e12fa61698be8811b0b44046436d85aa0db2638c17d1855301e20f8c0698170ab46054bf9806a2fe22d5c6510b5531be5f882fe8b7316e40a64c6d88621342635c119027d31a60d08c678016062a632c4c705b217ec3264c6381723132630c17d0585169e2d3864c98bf048c0774c5d8082012417f408d8092114c1794089811a022400e42d9858e0b6256acad516b204b45474be182422f8262dc37b072a0e4457e4bcf82e60a34087813687130e245e745b58be616d228bc51705090f461eb83d10f113166240847f0875315e62b8c590e9a09343a54c5984ca094c3f94c5784ce0944131876a98ab2c041be8bd097b72c3c5ea838717b53136163802b01be30b416c480190023132629c117027d314620f84e905da0f32439c95b14620e1c4fe428785560a1a033c02f0082019a2e5c5e90b952006400826104961fda400c801049e21ca627c03705b931363b7875304921dfa625c0c506e5312602081a686db107420f836c88a31144226856083eb061c0fa482983ca20a2623c517050d0b062b982c086e30b541b84c45888a00f422f80530bff18ec2cac6250b2917362ff85cc83a301ec0e8428985560a22621c2ab0a2e0a22620c565097e14b20ecc2af03b130fe154817d057930f621f845e8393061403481c89877075461cc48d091210ea1ecc3c107b107360c28069039930de21f82d8947706f411c81a890b7216c528809d1509216e04f80a11475213e563810714a11da65f7876910b62124132884e90b7092c129885a8ed32fbc3b48761049a1d8a61ac03301d130ce2a685430a0930c615584ab095e0a12036c18500da07322fdc6250bf530be01b818a8b4f18942d34c2d8bfa16a62f485a897e3114c5f84c2b8ae60b0a614c5690569309e0bf82c2984b14442b8856098470b44210841f05e5173e083839501bd072e03681ca8163194c2e740ab8162054c0554c218066062a377c1df03d21bba60fc0cf06e9089e1528226983b141c2fb404585a2011404882f2983700745fa81fb047116be33185cc8a27196c2d745118a26144421d4c1988d6124260bc46d0622146421d42c585520b1260ac51906ca0fba609c2ab0a3e11fc2b04c11883a0aac2908560981f12e40678200981b02142c7c17f014d051e254843b09be134a0a2c145029e051a224c211073a02e4070403f889200fc17245078caa163a281c5070a8a140a605c4ed020208e2604c4b70a42080a603c4ed02020f2a2d2c63f0b4930160a9815103b2155411d4649890a0762077c51507dd03ae077800f01d50f6e27b838d07b5162660080e88b0710f42c785950b061624324863b098e10a422f4c038a3e0a12320c00500061902600c0c1017e05aa0ebc2af03ad190625281f4868310841a046058c4a18122ffc6630c8115fe2bf85fe97f30b3c5fc45c58ca617125ffc60508be162431d461b8c6a191c5fd45858b0a186a5fec44505c518de2c1863697f7117c21484c48c03160c30045c18caa17025fcc3b105b9074e15781d28b7f194c2df45d18ba2172632785c897ef111c22f40ff81f603fc00e4bf581fa03e400e42c385520b0a5f9c51502360fba5f8c049034d0ade15082b680bf030c100405980b2017c00e4bef97de2fc412f82470ed52fc65f78873048a1dfa5f7c2590482095c3b74a63953e026c5314bed81862fae2578200974305440ac814297332e645cf832117412e66191832b17312fa608b811b062d2f9e5f38be916fa083c5d34be9842a081c5c64be7970a2e441058bc497cb054c0ad814297c708a41394be18a96150c1444bdf8a96150c08c828697bb030c00e843904051be60f181ed0df1) (ReplayFast.packedGroup 6 0x4a62a582ad0ab20aa40958077025219c414f823f0a0a1da214fc1cd053e19b411286150856177a338c16702aa0ab405386ca8cdb06f44eb442b883601fc0a6412982ce055415780a70d8d01d62bf82c9004e0a7c15682af0552037406f812b025201d42be842b0cda19fc338867b05c601fc20c82410b6d19ce01380530b26169405c867300ea037233bc85902ce152c0aa8559141606f428289cb014e266c27c809b0da919ce05c818705560ab4029858d0b2615f42d286730cee07c406f4915855a0abc63448e189ea1d12409c34314461ec41918a108b8b041c029459b894a166a057cc4b068e21642e280af0f62204c40dc55302ba0e941d583ee815f206c057831b10b227fc50d834702c615742a58559079a204c1d28a15093e267c1e084971195216615682af10a3114c02481a890370d1c2e281630ab20eac1cf83cb011a204e1a3854b0b8a156427f8301008201940e08caf1023204427c84f7147120464eb84f513b102be1a382ad015e2fc40208300815f0d1c0b38155015e28cc2a583470b8a15644088905038214144ea84f9195d2046519854b068e157424f89a70142125c39447b1855a0abc1888313085e004c0d445c58aba059c15682af06860ba417581a88b3713d41ca84c688c30aac15682b3819e12e4102420788d211d20e6c54b055a15641548811039a257c1038915004223840e189670a0a2fba103c207039a204448a802112d6238415981c312cd081e15582ad055221441038cc9192e258a0e6c1cd040d109e42c81e11035081e103891512720aac0aa815d055225ac09f812d0f620aac1568426840f24e415582ad12d6081c213c219041a260c4b18425895e07fa103c915127225ac096815502ba04fc15487b3127205540ae82af12d6081c09f87a308e6257c0f187b8840f04b448a41cd839a260c15682ab192e258c408816702aa0abc154895d12d6257c107827b10a2204c15981e112ce1bf40e180a6839b073415682ab192e258c40882a912ba25ac4af891504f601a44b7897b075e03ac0938079013623840e18967040e0acc42841cd855a0aac64b89630b32166c2e2863712d6257448a827b039a10942138461122a20440d5896f12f60ebc29d84d708ea13c4249845b12fd339600c80ec92df0cac5fc896e99c70ab4670c2a904e51eee256853b09a91ec63d987b1051e1eea66fc4ff09ea21aa66ec445007a0b9266dc445187933662538cd5817a0d72665c0c501d9204666a82ad055e0aa44084cc992d609ec4ae4811999221243f58ccb1021335615682a904e2335266bc03105b9335666482a912ce334e6698249049e1d8a669c74904961fba668c2ad199f0aa41384ccd8a96156427f4cc99992258c15682a9184224e4104827112cd332e0ed895e99930aac15681fd001e062a020c2ad055e01040d04c9d88f63272317c2a30a1a18ba259c4b70965331e04481d6827301dc0b88138998b133461c4c7380fe31ca661c355060533060408083003932fe087850d04fd32f6275823c997705fc65cc26f0aee0b1265bc0ff079922f61ea83d71179033608083ce81930334064816a996b0d9c2094cb386be0f1a658c177053215a412b82b4995f1cac1a588b898fb023c2418c7c995b04641444cab8a86127a647c0f7191d02be03280ae994f329c3954ca98232311a653c34d11ad329625784d28acf05c42b380770ddd16de07b84db029a177c113409986be0f2a04bc10f054605c404c8135012e026c2db8ca38b56043204cc5b10b5a16ac2c580990219064e01d81929923123c6484ca18296043264fc0d502de04da64ec1e50931322e6458136993710143ee4c998406302425c83ee846b03e411a454181ee150264bc0c303f9178608083cc8a83106415184db03e2089c2f08540992b02240ec4c9385aa0b4c1f64c9181220762647c4db044d323600a80e88987130c06d8b0e990f09a416285450a8e321a645c5b30bcd322615185e30b1609fc07881ef047132160ca81d503a615546424c87832a0764642c1610475320e1af8c069477024451d4c818c6e17da054c14517ca050c054802d00b60452632c2ab18c931fe06180ec98fb0bac1a14c578b6617ba62acc570586053c0a98c5498f7054c1614115822a045c00e462382fe30aa308c6230c2131e608c8c4295172a3c544831f151531de272856098eb0c1c639c47d0665319628d8287096712cc2b04b6982fa2d862bc82c296bf2d84195832316bd2d865b0832116d1147e28f82888ddf01ec23d86ee98af150c2a3828902b6075a62ac1d70a9e0a2261dc579093d14be29785af8c9617aa2cfc5af0b3d0f86287830707c130de03f8334985314841f9465f87e60fc41af84148b73316424f45138a2616e22dac5b50cbd306e03280aa982f01040d24c058aaa0f3215bc56f056d191604281d6805f00bc0c545f18be219125fec57d0be92fee24281d69477123c0eb45cb8c9618ca2dec5cb0b7920060a686308ddf028c24c85a10c8919a62208c648ccf0b9c1e64665890a0752331c0cf0972080a298c64b0a61198651d81a48cb70ab460d4659887a2fea32ac2af1875186e21e861a8ca7316c62a45cf8046173a328c025186d074615381d08c9f315c400462783d61bba150c2a11851072e23181ca8c4b0554602461585922ff22f9c2d3182d112601584488573)) (q (ReplayFast.packedGroup 6 0xc8449947418ce628742108813060e1e0a39ec41d08421d04183873c8b5f16bc2954821883e107433d481b8f261d9425f8790902710743c647958e861e341fe87928eff0b145f747598ce62872336cc2d01b919362d7852c8bf724cc21f87590efe204c2fd84f9123e193416c85f50b7e308403a81c31236245c46d8919088e00ec0e781908c9b009446d81c3184117ee3ac88130f2a1dfc49982c70a92155c336863b0bf6194446d8673005e19340e189310a0a14ec1d784d690270ddc1bc867f125d1e563ac89330a92155c49b84ff072213d43ca4811818a0dd23d8c63f0c711e56163886b0efe19b431d85fb0ca2236c491802f042a070c48f477f835630823acc9330a92155c4898759126e13fc27a886b0432248a3acc91312660e4c3ac84f1005610fc16c85f70c6e19b40d5802f11b606ec48d4759922600ac21f839305b217f42d482d70efe1d64435477f922600ac21f839305b217f42d482d712261dd43ca87599246244c3bf87588f2b107c06f878b87aa21923bfc913083e1074106891d095e134429d83b5019e0dd23bac41f083a02cc05d80b9125e247425c83748eb3135c269853b095a12bc498892f123a04c405d820d01c119fe20f841d0cfd1cfe0618c348e470ddc1ce8387126e24bc1b6c4ad06d91b2e09f84108cff03141b7467b85aa30520fac22103e9161622e858500a119de494808d122d19ce20e84210ce311a4188466d887e107c2108cdb125202345fb89168c9b0c7c323c32b125519062908125051118c622086470c9a02c42fd864105b118865af8a8a8c3f29e45678321159518761a783428c3315d42824615887e13e40d9845e816f02dc39546058c66180e2f2827e8c0311a418a45cf82360fca2e6c445007a0b8a2dec4470325169e1148200819b13b4066459b85e6010c181459982420a0a215c42b0c6116160f281908abb0aac1568c968aa7042406f41cd83ca07b43ab4041804a0b6460e80508013002402081cc87b318142dd412b88c616f40364041808204aa172c42f08e90b860f28c9d0b9a07420e3c1ed03ca20820d1ccd30fd506861ce8c628257216417f4129886a1342071c09b0afa166403c40af801600540764075837a3082004c1cd10b2058c155854b055a156415782a9189601041e680750342068c6688039002a10c42218505040a193c4c389b11396275c47680af13a604ac2538008815f0e9c1d2893f13b202e410883d90b4e173a004c2c906ee0b9430386030b0a002449f83a719aa274a004c18505560abc01180b9020e00243ba81c70eb101d60e68c4b008201d42ac885902c60f341bb81ab015e038c09488dd1212154c48683a50756206c48088dd01760f044828445084a23a4253835d0c32180417083310f6223f41ef88c6884b0aac15684248aa7111421e84f508be18d431c86170c7e0f64474846112020f0405d84a306b90f6621e82110b3504a662580af0252154c488803d03560ddc15682a90046041c02985930b4a187c2ae82731472041c15682a91022275c1ec8bef145a173c23080b9137d15760d58023020e02d449a4553825206ac1bb83a51036154c011803d020e014c2c6857f0c2e157451683c101760b94214835c8abb111430a82e506620f043d88a15060e1e322a9c55910b2058c1e682ad055225544a783c1119a13e4139893e8253152c2ac812887b70b941ae82778b0a180a071c1cd10b2152c2ac8a0b11f225140718129837a1412071c859020e0ab4154879109f209cc4e540af989601041bb88590aa6152c0ae855917f2317c1d384ff07de02bc0718a0b141a281c501843d09ea128c09488590c9a18840de89cb02160f6a094c4c507f22342071c54b02ba154c1f7855909fe21640b183cd025228b41e088cd0a96156427f82ad0552038a094c03d0a96156427f81ab10b2058c1e682ad055204a451783c101c62332094c445087a13d422f86350afe1854172833107821ec450a830711a102be2a5855909fe058c1e6861c808306fc0204075839a02bc62588590aa615740b3815d00ea317c1d383ef02520bec409412998960e9c0ae855318be0fbc5fc854b055a156415782a909fe04a40d081a3002610bc18b864f04ee275419189ce82532fe462583a70a96156427f885902c60f34094861d91f22424486890109ea0a7e1e088cc825306ac094412b93960f044e9412990b2059c0aa80a70252026c4cd89ab134a26b401e8445078210f427a8bff05c904a62a5855909fe0ab4154872b01c709cc40840b787aa1c8a03ac1cd015e312c0e6885900ea25544a5894505f6237401080e3016e042c49f81bd19a1038e0d58c2e816f00f422280530b1a15fc17283c1129e0e944ac80b5887a13d46224075839a15742a58559055e0aa403a804105f601940e0849f1346289c4e88505021213e43bf86f90f2901d62ac81cd10b2058c1e682ad055201d447c80b5021223b41388109037a23b205ac909004e152c2ac80b5025e24141d5839f121a13fc48084f507821e2a05ac90902aa152c0ae8559016a24041cf83a50282243427f88e0816b0ddc0aa815d078202ec39f80dd0282168c1d5861d121a13d41ec407582c6009c2ac81cd10b20f341bb82ab0a960ab41548107122a06ac33b803d00a616342c9857f0b4a19cc03a80b3016e02d409480e303fa06f42828bef1361) (ReplayFast.packedGroup 6 0x7d408383ab06ee008c4be80dd0b46141c617897307be18ac14f810703ea008c0d5805705ea25dc050842883eb18a4210841f011a0c2c33985fb03e70c844ba40dd83e6037409881f481bf037c14f462987be0bfa2a9c29f01be0f7c3158445820e1e12214c41f0842267404689608617107c210830a83e702ec05c84450cee12e40f940df86ee0e541be80de87bf10a41ef4445883e107405980bb06ea19da214c41f0842023417c89770852125c4b044298842107c04682f712e20a7c1c9843f00560b642fb86370086243422e40b181760df42a940438886111c22280b10c56010c2238445016218ac1efc97306b706fc01740b1888a110c05881ab0376319c611899c816302c4222844706b607cc1ef829f041a25b21efc447088a0d6c0f983df0c0e108420f808d009a06f4211cc2f05fd0f7e0588209053d0d6e22284470a92155c1ad86070a0a042c33f435b853e111c22288210cee02ec083881308860d6c01180d302ae057c2fd813f025a1cd406e81bd0b4625cc283862c86b7111c22281f5883e108448541f3883e10843c540e1837a30ba06fc81106da19da058c447088a02c431488108163204c3c38445088e108c2148443083e107406f867705aa30541ef836d074a12b40f9835b06ea00ac059801505b2313461185f5020e25cc47d89bb016207d206fc787088e038406f829f006e062c0de81070386238a06fc0e110261e1c2228447088622cc315829f006e062c0de80bb004606ac4b980df0c5a238628385a291671e1c222844705ee25cc0e08c2e83eb07d42e440e19026108c214835b116623841d781f3017600ac62682d90bea17f430b85a906ba03841ea812711f1242e4f0808d12d923e620e886b099e104a470c8b306ae0ed446ac0d3053d22ce42f8813888a111c4598813102122ce1ca829e90270ddc222844706da19dc1be80030bf51e1e3c3829e8f1726ec04689648f0f111422386070212155c2a485050cff13e43c84677883e10844bc808d140918d62c180528c5b308c01c80528c57107c21088fb011a238a314c4bd0a92155c66f4607883e10844e6808d12d117ee20f84210ced17260e08c48898b16fc2c644a18b2e181a22dc41f085b1e2c3b243df875219fa1bdc5fb124d0a7e14f8003122617ec62f8926853f000c4898931053e0c7c1bd8bf9124d0dee14f831f0e8215442a48557083a14f44938923126e2384293892f09fe0f7c27a88d4853f19cc49540038ce6000a0e5c3a106d904ae6408c3c800f00640744005818603a2001c003053e18ac3a081cb000a001c0148c5f13e227cc1ad89df06f60ddc1d789fd087a128c27a898f08c604ac216863f098a0a4c263437b8c56317c4f987410a92155c47c84ff13fa13d41bd88130f0d072e001829f18be1d04459843d0c5615440b4815f08b612844f889f313320d6c16584a30066277c0398289131e0614231812b0c5a09ec2e489b90396030c5ee81fd039e062c0cd8970894305a40ab8421064e0c8450983550066029c032818a88b7000c24988b3053e1d043148321006618ac50b8385094210f40c584f50356116c64082d88c53124c62f8741087a18ac4f889f306b60b2c2518033131e06142318629031618d427a81ab08b5232619089fc9167000c14f88b311f2287a459c32118be23e44fe445988b217da0c8c447007606d40c8462b874619fa14fc003129218ac14f87410a92155c365895b11d213fc27a839f07b60f044a846cb87561b2a315c949128e18ac4a182f5063a2532315c32112910a7e19089428007000c48841f3883e10842238445127602344a340038006242c0f983230e82287c31584f5053d18ae2a4855709fd0a7e4708a170c56107c17a829f140118ae1948a128943107c2108447088a25d40468a0086b7107c2108447088a0c2e4b8808d13dd07ce001890b0e8215242ab84ff116627c44fe84f503e624644b888c9088e060c27a843d05960f7c4f9835b06161284315491993fa13d421e82cb083e1074210808d13de111446483df13e60b5460a835b13720c2c25081870c5718ac31b845f121b06ac01748c9883a23420f9c74113fa0e3403582cb0aae152427f841f084223dc01081f312e218e604682fe83e727f427a843d083e10740c18447036a00ec22f86350c7618e42df857d0b2a18fc2de805310260ecc16a8c1506b626e425081f3098d22ce19580029023107c2108985011a283a185c421061622e21adc41f083a2042001c90b0e82286451b806b123e000c4868741146e10f42a4855711c228ac27f84f512320b2c20f841d08420f6c1e08a09011a0bdc4be8907030600ec0da845f0c6a15f41ad88d087b7107c20e842111920c1c459400386ee24640008003005200844fa890711c20bdc5158a0909460f041ed491f9432243448ec03505b9246620f8421088e111448ac97d011a2822485c91117f2242c48683231217242c50c491192a60c8c4a444598c6e1162486c32113e9242e19589f0921312bc482c0c3040524060e1802e9027230c3acc41f11791b2e0ab815f083a2fe436547418e8227e4339881314391d063ac8a2912661d043398a1d064628d462f895705f6041c485475992660c743ac40438086308a47ec3a506d923e629d841d075e103a474c15702be107436548e1874e19fa46ec52509a1216625782029027))) (q (q (ReplayFast.packedGroup 6 0x225e139895c908f0d2c45b483398a2199c24841c7838e20cc44b48458e160784423483383c220ca41fc16f0e2303544ac46f18de21c42390cba509ea2e9a378c72103c61bc241cc46508e91c96392871a9057097c0e6482985ce1782411c3d50de51c6606783728d9b208c414871904be1b32414c25704b21b52411c86b0dfe0994364470b9156079441546e18dc20a6414d86d68dc31b8414b870a902b19ac62c47098e121bb2213c42703da079440a47098e12078c37f47319082079446b47258df6078c3984225897e0892389c0b70f1d1bce41187130de51b4e36987249047208c0f281e1113d1b4e36981ed1361208e41181ed10711c964d687288e271c4c0f187248e5f1dec0f0875c8df321040f088a48da7228c0f0883e8d8f1b1c36988a903c22112369c6f910511b1e4d5872e839b1b4c0e686cd03c61b1a4d8c1e510491b4e3be86d303c21d7a3c7c75d0f1e079436847ad936207843d6881893631c1c14b86dc935b1bd40f1871493571be438c483787aa20da4d3c0c507652696175804a9293153c2aa894892d32e9c573821917211ce639d824d0e7125660f8895890f31efc426887d12d221e24d1c565114d089606a850d04491136032844c88571edc40c886d10ba2134215885292d305bc4b44059824201624cfc1c3037e08ea4cec239038208f2215c16f054e043c28684d9083610aa4cdcc0704e525fe2b682b4889b151c613844d093602aa4b9c7c911020a54453497199362362226c0ab08ca153c2aa83510922112c226890d122e0a244b88663079e2592465c8d70f1e0f54465496592e625fc1ea8964931f112c17945bd8b7e16f24c3c3f307e20d9c20a491782a2245a4c1c20d16fd26065cb8ae104222dea4bfc78f0ef6078c3ae497d90ae229c3e4877b12d222824bdc955196d25e62fd888f0f860a74429497781aa25624bac77b02de1f224b8c273037a08f24b5c96b04e525964b88836826b05cc14b896518ae04d23d6c29705321eb24b9c8d7114a078c420495d889a25724b8c8cb03c62272226c44d038925be101823c92db0ed41de84ad09a125ae4a8823c92d303541fe45b585be0f3a1fec50b07fa04442da489587ae22524abc40912ad259e2cd82fc92cb05cc14b82b4844b03cc2a981f1044a174a4b1c431086a12422dac1370b6a31024b0c405179d03f611c823701fa069204bc291012d257e1b083ca92bb06a40e2495b80ca0712317c663180d14b6317850d052a195c29649598ca20a540878c8a890f122c24344c189822baa4abc3650cfd255616a82d1078d254e080823d180e254616a84b9087518961348c87032a18924a7c2f3008e08f24a6c2f305fd252e1b083c68c2310ec1b08c0687c30f84308807e92930fcc0ac83ce928f03543cf4531860a0fca13ec56519620a6425f8530844b176c2f18225039e09f24a2c1010479128601e8cdd0942014249fc31f1561160607982268a0f0144283858082073004081493b85ce1242298c5310bd50526092811d06e504f6080823a827704ec0a4813c927312fc49ac0d515f50116046804503a5016608e8058926724cc53281b1149524ce0dd81af163d24be331823c9183230446b491f80920692460c78f07ae23022a0c50d0a8124662a385550a09200626c80f31001245e0b080a6922b05fc16249138a8e155427f4911810a074a486c14f02b6029a262c025007606442628050921705ec09f48fd80560e7447dc4a50cd123e60bd80a68b0b00ec2fa85fd0bee16fc2cb86370b0923a661c81d68b6f10642db48e38a9e32aa377c1e50ddd196e21c865a85c311ec1704567869a159a261c403098522ce1c887868b470f442d14615888e185203fc07f18e90f8608983e08f770e843dd48138af20b120cdc0fd033516f60da85bc8c3b120c30e4651852a32fa163c2c70ca120461a78c7c8817107420541f383e626023c5c39305b11e1e22082d88e6b0f8c18b40a982f602a22f0c4ed0bc11a062048680844f1364113468186be19fe08d83ee8cef15542a784bb18b118b60ac81510281066e0cd823a8c5712cc10146298d0210ea303c17302f205dc36145fb85160a343db45a38f220f4c466455383e2087a243c487087510a62b884fe87b705f4162430b861623f41ed84290d9628aa214c3db01ba0c2c1e086cb083e107421088b1118e0c1c1efc67314310f6e06e830b083e055c0af841d07ea0f6c1e08bf902820f7c1fd88c687bf107c3eb43db87ea0c2c47e815702be24bc00180d3028204bc1ed83df12050f6e17d8329144104ae09582d886db12b41ba430b81ba0b7c17f835b03e507d625784d083e7245c0fa89710ce607ca0fac9170ce625d40ab815f0006034c0fa897d02820c2c09788e3020e1cf20fac00301a619cc4ba80dd0a92155c36588e909fe07d41cf836d07b50f7e083874286db0f044bc430b85f60c6c4bb41f589ea261206fc0df07260e544fe40df86fa037c1bb836d072627ca06fc3771895037606f81f5087e0c2c01b82dd03ea10f4408843f06160a7c1ef862b083e10841d58915020e008c06e85a3185e141c0d585fb00ae026c21441f583ea204414f83df0c5615242ab810709ea13fc3c841f583ea154c1bb83df0c560a7c0118043083e10841d581070c52023450480dd0b4618dc61781ab037a117c27c86068c530f7c315829f0aa6) (ReplayFast.packedGroup 6 0x12cc0ff41a7834e08c42b044b1896a12c42b046f989ca158425a83ce8de312ac25485608dd7137c26e843a8dcf11c421d466989da19a202bc4cf0851015626484288003015c00080548dc71b8c3f486eb03c21ffa0e3c1c70de1113e2278560884f109c38446e38dce07b40f186e28dcf1f940f286e686db0ef41b683b48deb0a4c14c887e8c9b0a642b4864d19611b7623683108c5f18bc60546698202178460385eb125d199e2a1854d09fd195e18587408ca715d424f464b8f2e1e840f1879c8c6705640b08072826704bc0998ac8837325e44b941ad835a06e4593461396c62a441908b6a8c0b008c3c5456783ca159a301c4e512bd17c6272894a8bdf11f461b45ed804a22ca09ec4ed027917ae229891e864b0cac1928a9c8bcb13dc27c8b788a6314c41c8839315ad1766406880707aa1d3a2ebc8b10f060f5445c45b78ca6316c1c98379161916d61fd88be8b030d4c055426384c61e422b7c085014d113622688a48adb0e7c625442b8ea21d340f18746857310ac15c456594a22d2c0da8b128923112c19d8490856f10ac15b454189ea23ea215c5f1085514fe6278600898b073c0da84c48a632d941ca8aca8a57077c3ab44d980560e74334446b89721c620b9c17312e90cd619a82650e710e16585838515fd0ae62b782b8889b22741ea877a885715bc24c43fd820e2b821e8c8bd07a21e1218cc319064a0c6c5d54319977a0c645d8436585a20b3c17f417382ee05cc3a14339819e0ee219ac7c104961d12199c2d500220b3c00d80e907690b1606284ba81330264209427f823e261a13ec36508290896225893a843f299c04d8aa0843711ac19c83108297089c0a5827e80ff21140f6870a808f151c0238c61044a1cbc112866708e6151c0238c610906120423f844d0a9e086c45188b70dea15b4412889308760d2c455821f097e0f54440889d05261434295865d0bd201fc63988a1060a0da42e7421b844a199c2398547008e318422688a30dea15b4455821f0435089622686d10a8e011c630844d0e2a199c2398547008e3184226854f11461cb4383881504fa0f5c1fc871f12ae1c9a10fc0470a9e32b210dc4bf03c232c414c881f0bd61434325852a808f199c2398046826b2a7404d8a6082231c6c14e86fe808f199c241844d0a9e151c02381350f221d9436887430f061e4c40d875d115205c414e841b054e086c15f82c3029e0a1c10f823f0221087e04f81f5155d086e3b287930e860a742a7854708ee15543bb810f0a1a086c3b68269058a32240a781510cae08e4620866307ea0fbc3ca421b8a1a159426c81f10c6617943284111854e106c3b2829d0aca153c2a38477057e0b0c134814f02a21db426c81110f12086c60782870eee043c28681f10c09086e2aa83ca82231db43b2854f08ee044414385410eed04463b6854f08ee07bc6078c8f0b6e177c08885e90f1a14c419941358cce120c112821f026a0d2c3e741358cce087c1128047026a120c454821b0696175a10fc667008e089424188a9026a086c10f8547090211fc2aa83d707aa1f443eb889f0d0e257c21d421f808e151c2da80470a8e180c3338047044a04d424188a9043605d42eb842b01aa12fc1ea829d0a8e153c2aa82c3029e054410f8287066a21e443b809901d6135c57d433582ea035414e83fd07aa0f5c29f888511120264445421f88ee15540f78c0f043e17642e985e90bb60cd42c082df079e21da215c5650a8e180c40c82a70836153c2a38477109a03cc21582c3029e0a1c0f78c0f0b02177c2f4814d0666044418283f310cd175e42e817501aa0a741fe88b507aa22c42a3855507ae22bc44f80988437120c3ee88b90bae0d2c10d45d78a8e16d611f82be8437151c435829d0c06120c45c841b10d603542a7854710f603cc04b888d0586053c0a8828703de303c2da85d3043516d623b85550bb6183c64783350b6a233209ac48311b21f7c45d841b026a21b406a825f0a9e151c2aa887d01e6025c44782c3029e05441438c0f07aa0f2c4674225808e1134395872d0e0e1b7412f80d5053a05bc1fe8727026a1c343208224826b151c3014047889a153c2eb872f0a9e113433384830bae1bd445586f90ada04d4449834b089a199c241854f0bae1be42b688ab0dea04d40ba825f0f9203541ea889d053a25f444988a90aaa2254659835f19060264023871301e2225c309804d194504d612f8175115207843d688d719621ea441685ed0bde0f5c06a85ab0bd220c41fe883b06be1c4c04f80a1194204d2389c477066a0ccc16f83051291175e36687150e561b4439687070dba181c370897f097e03542f685ef07fa175c2d98727043e07bc4b0870f024a0a1a37ac8a703c2210a301c269057d14fe06a80f304a607c408780970b0214fc30185dc844b1cb438786dd0dea089438346678cce1c4c22685470da60b0c0a887308e27062422685470aaa199c369878f0cd60b0c0a7815102a60f5c38f871307960f341b1844b05ce0bbc00e8c1900e5199e22685470d8e0b0c0a886668e631e3c23285550e62079441988ca8e6311942aa8833106d199e226873108ca1554389866718a21242333c6670e25220e14c82931105235e0f08836916f19ac34681e10d5516a62d4863c9157215c0f088188adb15b44d148a980fa01ec41648a38df21caa44fc1510585)) (q (ReplayFast.packedGroup 6 0x6c00882d30d2e03a416180d504e62b920b8c52505a225542aa82d305aa0f240b083450d5a15340ac83f30d6a222435d80cd0872006c18381710d2e080426884bf1715063e358814d0d66222435d83d70d0505d608986ba82e30b4416a83c902b225542a680f703de1a5c0f882870d4d02961908bc0809f1aec35e86970532005e00b86ab0d1a063c04b817d19722d8435086830cd61a2c35c8175069a013c05241398ad214a2089c3d50d05043608681390225053635883d30d0504e619082cf05a20b5409c413b859e0b4416982d50d6a147420386a70d7a0a540868113064204e65d783c1175104de1a6824a82270b4416a8aa507822aa2086c2d105a60b545db83c1177503de16882d5019a1a8205ec15f0ac101b605e827b03ee174403640f582320a0a079c6bd07f21ad204bc577184d02462bb82be80fb138c1ef4017802e01f404886ab0036004407486970d0e05fc16184390aee134462a80970d7a1aec49c8682812f0a7414886a88123005c31186aa80fb005c355801101e610cc0428c2711f230fc2a385c903b1005e355801700fa025c3438697044219ac04882d305aa31546388c610a8615dc2e781130d76052c353409796d21a1a03ec6ab029a1a8200bc6ab002e19ac1fa809105a20b540b8831918aa03dc04b810d029a1a74347869b083601f414980d50546043c28681370b5a16cc2c5865d01e203d4620869f0d4613841e7410d80221a94079c6250315025e07b8c550cd6024400d84390442081409380f30d5e1aa420d809681e703cc0b883f502721a4414e80d5048a043403b813a821b16c42d5810d009a0d92152c0f3054a144c64f413981e60a940b883f5021e0a543888693083601f42c585ad027103de335809101ee01f433e40f78cd603dc33a814d8c4a00440c540f78122053462a80f7021e19e20a6c41b0cf903de62a82a502e21a1433c80f7029a179c32881f10cdd03de21c843708660b4416a80f101ee0f2431444798aaa075218cc4730d56005c2b982c3029e19ac04882d305aa0d543448077156614d41f986ad060e1ad200bc66b0d56005c6388b690ab90b060be82c082271afc35486af0d6e1b0434286a508f215ac1518113083601f428781751001005e00b86aa834f150c16140178632024416782d3002e11cc1aa86890d0e01dc559893f1569005e2ae8579090a31541578439002e10dc2198b610b3e053c0a981571926192429181a68d130d2c356431986321a242ae8b610b3e054c0de86488d1311cc35c43198122315424983190ab9025e34c81f10d12006c008868501d203cc06a8245012e2b1218cc4930ae60b0c0a7835519261a1c35382cf05a60d3418c807705222acc34983070d29222e55c8a7701362dda048c48f05a20b4c0488344911313844aa487f8236324a43dcaab17620c845de487986422efa43bc5390a6a158204cc0990829219e19b860086e712c41b94845824201ca41dc80f0ff61e7c0f8816f080a25da3f9c257048a1fca232c46508ce15823f1c7ef0dca07843f148338c82104a418c2ed09da254a416c4ad09a90c6618c8bc3175a0cac55348278a6614d41de481f8a6e14e41de481d8ae21412402c74f101a0f5c402481b8dde20560678c0686c70d8c3cbc0fb0f2d1e06264843a8ee31e04149877090271b1c41181cc900f201c576839115f5201e1c9839517691ffe580838d15fd1fa62a2823c8fcb105420983e307711f3e65a84148e2f09fc20946f7886a1952308c2d105da1842313c6270dee07740ed87168def1bdc0f388268f83021c040831486d70b4417680fb07960dac21d47ad890a011a3d4c5450aaa127a3d2c483131d1e7627085048f2f13841e546ef89da25122ffc5ff08bd0fa61f486dc849705c403b86ee83c7092c0f182b88e7b07b4381471f883e31da2f1c4b30409174e1d582dc8b8f2ca459c827b167d1706016871e8b3f15e415f43db887e01020e8c43109a9052e149814a831f15dc1ed40a583d6063c03d847b03a2167c05240fd885e10d410180fc8207040c0b5455d886e11d2212c5e10bd604f21efc57504da1412111c115027d07264ee899702aa0574157898d07be24940e489b7084a15744fd8941027e086409687a28393249400482ab02aa057415682af04f6072440e85c7044617044e385d31842250409f812d0f49174e00481c311ea06444fb43df8012073c4c64133805a03b2098c13314f204c454340ad91aa0a7c3a083df068e156c0b4854902ae057c4d4849f092e02b4498814113d2027c09686de87bf28942e989f507be0c8449845db91c2014a2e9c15702be0bec483829f11aa041c49881410ce6286439e812d13d108761e08cdc8297091c0f8850d097e052c2e9821c8297176c2f1814a8f1f132c21d478d855e12342b0412382f6050a08fc123023d1e2e21a84d48f1305fc15e4757886a11d21edc26b07b51d460a98812824b049429082868e730bf466b83008a5f1bc425684a902c60f2a08fc11f0039001e0068006861f0d7c2f88cb307921534274815901fe10ec18783f2856b14bc15a473188d20c5a28ec1251851146628c851d08751cbe2418340883301c418b44178836105c20c88c705ce22d2393c3a3183d1c7e062801c8e3715cc15f41c984f6073c0e447198992121a389c2ad09c61582385c46f08751c2627483cc8463) (q (ReplayFast.packedGroup 6 0x10840538927013619c43828701060e27c206fc741053e23546178187087e09dc06f812f05b1061e3a080b50a92107c2ab88f7085a041c435874909fe06d432b412f990230bc20f8421025e18e40f9412f816a116c3a08043025e30f20b2c1b1092d057e20f841d11d619ec48140e38e820374021841f053e14bc1e885fe816b061c00180ad016a038c0e588211381038e05a8165030e000c05680e3138226f448088eb0e82195c0af86cb1371057e0da804311aa061c49e8023087e0e1c16385851325038e2a8815f05120c6c05a8003015a10742108741053e157c2be8193006e19c42e98a1f01c6243a0c9c29f004e15f43a088d5032628c44c8890f13fa21cc16680bb030a01a406e8bfd058d15f648081648abf15440af8289016a24dc0c9c165000602b42578192892f1614163437d8d9623da071c12d004e01ac51880bb059a059406e837d037a26144d7818301c50df661788c8863702d44f684af02ca000c056855102be0a240c9c85903fe003c0c5826d0a76134205ac29f0432248c20e841f02ca23540c9867b053e08644f280bb09460b343a0843d0086009c4c5818500d202d42dd858701ba240447940b5883a108423180b48327061c4da82191279059618d816513b6271410c829e82cb0c6c0c389b3095e155c0b28657031a08ec0ff855102be0a220c3c187041a0a7a0c3c1ef0636000c056855102be0a7c10889c5050e27b40e5890113ca23cc01187410cae010c0da803b030e0df4029858d0b2e16fc2fe8193058e07c44ef83ab0ee511760e28c2e88af010c2c28604886b1d044738999007610fc302842f983a14ba1ecc1cd01b2071a1bdc09b098a26421a9c00b19190c6e14f821704260c6c32b89ec863708fc2ab8165031a08ec2a481570a0a1dfa0d0c211034109de13b802b004a237a13bc943004623da01fc3c1007e09dc66c4309805a03a201fc3c1007d061e08388f2825f06c40da88e6816b19c44f140038ce602d4191837b0ce602d4191831b000604bc4964141883e107441e875b07aa20d2097c2f51251034e09785c2800719cc05a83230006034c17d88da81a70c8c18d892c80070b7c33980b506461d04001804d01a6195c14f8301004606d40c1803d059610841aa809500a216342bf85cd06121dd42be40d3853e19cc05a80030046034c3a0803d05960fd42a4841f0aae041c27f855311961e441db84f508ae208429789c10b1a061c05c857f0afa0c242e6412f8b2a14ba05ac0b50c8e27c205ac7410006108405a812f06aa0bec0b48157014d04be5098497134102d605a88ff05f6284c194892a816b000c14f88d5009a0fd40b4815702be268449580a70282026c09786de8007156c2a4849f016a108420e842f06220fd40ab815f13420f644f8835305f623fc49580030136034c097810702821b0a1ecc0b50842107421783110c8d037601d803d01b902d618f8323092610d405a83d905f6249a1ecc7410086157c2ad85510a92155c48d837b11b60bd40dd845512520f6401e8937087a117431d85950a5e0a7a05ac4350e820c8c21783f502ae057c20e891b06f60bec17a833311b624a40dd829f11aa312c0118107028202d43ca84cd126d10d62ad8549093d10be217843509b916ce27a89708b6317a42ef45ad855215e4258435d81760e1c1ae45ab874e24722c5c5f90bee18fc31b86588abb120c1a7849e8aa70f442d188c287b3063432b8450811f023c00e42e387b20b8a297c0230b89113e225844e802300443c0452980221b9a28ec0111929146600886f68a2700442e0451180221e3a287c0110a310c3e008830e823f004408f42238022088a285c0110b710456008811489c3004437544df80221c6226ec0110e1501660088058890f004424344a7802219da054c011015110ee0088cc488730044663443780223302219c01111d10f7e0088c3887bb004462c43d3802219521bcc0111849051e008814686cb0044288433580222fd207fc01101fd0076008801c8667004421d4319885a21aa05ec15d01790b5620f852e80ab137402a408980220222158c2b106690b4e273865a85a310042da42cf811e2692022ca3b00890a8e58e8b31039e2d1214ac54718f5069e141814f034e0a12125c24b06f20df4571424b95d20e4c5ce422789c609c2102c4a50c62131a0fbc49b093a1bc20b8c02b02e1063e26f845482eb00ac05d81718cda0b62098c13115a9053631386e282770fcc1f685150829044e0898299052e1f52089c86305361ed2086c011099623a207bc57509fd03ce2a7853c81e3138c11d40cd97322a7a027c54d0a79006e0bd856e802f096c133886a80230b4416a80170792013c0788889019a006c16780110d061aec35083d704a61ac41d983b5097a034c5f680f30d7a03a434b8ca90d4e07c411385dd0baa154c1458c710d5503ce02782d5059e005c34188890d760f5c35883b30872237200bc6b3009e005c199814c802f05d40a68017009e21fc16782d5076612f426786830d6a1a5c35e850b01e61932036c4a700d9013e0b880f70d66043409d86870226013a09dc18f01ee1acc0b8812702760f742094171831e006c16782d5081a14ec61a83b881ef063c16882d305aa03344aa83c9111203dc2a2854d0aaa05640a881610d761a0c12983f3068a1ad43568171060e1af420686870d06) (ReplayFast.packedGroup 6 0xb322eac4690f810a96031805d003903760c680dc82df05bc15241e388f6078a2e6c8310bc10f7626e83dd08a90d2e1a58caf0f060f5445845bb8b761f4208ec11d05110e761c5839c8aa30e44587438f871e1ffa1cec3910aa10a6e5cd8ae7073a2e9a14bc2970b9a0a6414d87b68ba3098c2e8439987e60fc41cf841487070e0c1cc8bd08ba31ff440682650e9d173642b829d0f910a5e3ef88a7052e21b22e4c89b053a1f1a1f3c41508260f9c1dc45c18c0219c400c8c088b130fcc1cf831a86530c942e083291531160e2c487648acb160c2b245898f221ddc2c487928b8b032c029458188de03622b2c02f0b0106ce4998564835b06b458a81b316b5170e5a08327150917061928b9e8b7f16fc2e08857052222022e0c5fb052e214a2dfc7c90bf61f0a2ddc401080a23122dcc177056b0a6415a45b590ae1d94436885302ee0a3c15a45af8fbe1efc0a587c28a1b1e4c3bd87770a1a0ad2261c4c30e850ad62b482b489871e4c3b284c30f090a862b485af054116b620983a30a1e12ea258c0ff07950e265ed84b107120a7a244c489015916a6270805688531384214451b89c2148c29980ac8237046c28d45158a2a02b228dc15d017a046428d40dd801203722d3c603131d00b60a18145005a04522d2c15900e60cd2081c223022a040a2d1c289023a0d5c14244ff823e1062113c22709fd055e0ab87090665098e00b826288db13a42364325864a2e8c1938a9e8b2b0aac029403b807a00ec591426384c61dea2c5c8d1117222341f088408b13052c3b6458781ca161621b88f88b0701942c0457d86562d222b0c109021629022afc45b0471156e22d823c84fb09f420945578eba20dc4204551871e2c3a2a4c12b025e0ee2246c815181502ee15580ad01761232297c55902c60f32291c4e109fd032606483748a37064429140f789c203da280c1a109a911fe09584d0889f11fc22744eb98ba06a20b3c15502ce029a273c45b015913661388918898f1c5c00e44b3890a0abc2ba84e101590e661cc829e89630a7c1ce8bda8947034400e449788ce123628d833289131c7c274833288db0bb422a446585fe0c0c1a7808c88bf28ec661439585ce0bfa000c09b00010e3e1c98395071e2f5222dc4eb09ce0cca05bc0b70da1115e287811f07e111462468489089f144448944498ae213ec0af8010886b13ec27e80ac885b10b427c84f7179910be4788989098a27aa02cc059051110b65cb84f51729108622a8364883f070c181441d921a242a1fec3fd154d008e27a802285970b241658bb687fb027c04d8a6c87a30ff452f4233831a0024071823303220cca09dc13b08210e5e51d835481a7138406943858a6e04aa1c0c34506a90dfe27a83910b1617b21bec8e30511036e06e81a881b3138430c40d7874a20b206ac0d501ae1b2406d86c281af035c06c86d681ab1b3c38180d50db50dee08f83ee86f301cc00e43738a1e0faa1aec0d1051207fa1abc0e304010c6e28783f082430484189c11d0039033e06784b90b4d0c2e21e8bf6860f06ec2238584859b0e742248c2d0f0d03ee1e580fb01d90a7e14f82cd161a0e5c57e42cd86fe0e04580429f870a2c3a13bc17d18d508c618a831308da0fba0fbc053022a02d20f9c3a91059000e00185ac8397000c22741a1800607da0c9c003046106460018464830f000c1b9416b800621da081c003020505a600185e282bf000c3c6415780061be20a0c0030c5504be00184b08257000c378410580061c4a071c0030965032600180c881bf000c63240dd80061142069c00306f102ee0018c12816b000c2c440b180063002056c0030ac1014e001816a808713842804023887a131c3d8845e8007000c48080b50a92155c22d850510d5000e001841f016a10b2001c557008615240018501016a21aa001c741000602b40e58043016a0c2c14f88d50176008c1d589c904ee23dc4f98109016206cc06e85da8047010c14f80bb000602b401186cb1391008e021829f0176034c00180ad0396008c62589f280470c2c0da829f020a037401180530b26169405a80b081a7010c14f80bb00060df405640bb8616000c05681cb01a602ec21f81b501c5034e1858003015a072c1bb80bb01ba0b1c0da842e817700ac05a88ef120618542d480b0808702d420f80df03561d0414f804301a600ac21f80bb06ee10b409540bb800602b405d81cb01be06ac14f81bd03e6034c097874102d2156c0ec80b50282240c1c38817039e23920a0c43f0056115a05dc0df03560a7c0de81f301a604bc3a0843f0056010c0a080bb02ca0e741bd87228177243c1ce80bb121e10fc05a815f094a06843ac84d88283037c0d5829f037a07cc069812f0e8210fc01582d70086235405a837702ca243c1dc835709ea23f40af40bb894602ec21f802b016a0b6462684d90bea185c1ea835c825f0b5c21a40d3800602b409786cb025e034c06f829f035626bc3a088e701ba02d42a4841f0aae13fc2d184f50b0614ba069c15701be06f40f981cf01a600dc06f81690ab606f40ec8741000602b42a48557083a108433885d311fe13fc48784f502820c1c41740d381be06f40f981cf0e820a7c0d580dd01a606420abc0df053e1d040d588e5006e000c05685d3132203740118037016a0b741bb810709ea18d2097c99911ee05a405a8157083a))))) (q (q (q (ReplayFast.packedGroup 6 0x191223cc0550b0a11e43ab84330adf056c0a9813e88f306042b741fb84f209cc0c481bd08f207ea2c2c0751072075219ec303067a0bfa2b7c56f0605114622881d489230394073858487fb0c0c17f83fd06a9112e2488302858b2c945378bb1166a13145e441f783aa0f4c0e985550a9e022406182c480ab11c40fb827300aa16040b3844a80df01bc30041f78cae06f4136818903ee0ce630c855283f70f4c0e9816103f602220fbc47108b60ce40fb890d122e310c11e86630b4a0ee429d83b48b4b198c48485f5000907de0fb881f104e192418141f786060ab41aa82ff066e0cf417585a503ee0de40c0433988e2116c21d81d302c2022419c823c8caf11c415682790897112c17f4649855a116c248c49105fd15be2b78396850330c42684053845608b414080bd00a5176e2ed84d08c6f0aa415581b8853b0a74324430b8c6e0c2a145c77105160a643bc465585260a2c4534651850a06e2325cbed181e0ed2324c2930f35191e5f8861101190de607380e5022a0de2312c08b06890d26312871d06921ca231dc16304790ff63e78378811f21b4383886907fa2062045c08b011d12460c88491015903ce2a380f28c6b1e7c374880b0fce04dc40646338a8e1152027c545009d181e30382b88a7f14fc338463181ba14a2314c329079502960528aae8c331bbc2cac567180d14f63348149180d05e63818861069a05e225bc00d19c903fe03980fe896b0b941c8c20704810de6175833d066e0de20bcc70310aa205c43081790c310e2e1c58390884316041b2853c80bf325c02f84b719590a0602982810485100619a823c87ff14f42a784208707153c1c143f787fe10041fb87da871b1bd444d828b110d0a3e147862905320a2c447438b87160e345da446b8a8a1652147c28f10ad0526320846b02910e465e58391176105261428283096a052230cc47b057116b65e98ab706422f5a2d1c3f708021f622c0c3030b020bfa2cac54d0aaa12222c0c2e906a9159e23586410cc5156653e832115e1109621281ff12c6064a212c2890b46056c4b18424887711c421d85c488330a443ef82930f850a4614e8291111d0ff62b387b6865315342aa855909110c7e234841885ab1654100428d83960cca12cc72b00ee1f72123c7ed0f320a343f742418a1e0fca105c247041609641208874848f082c437824711310ac6478899501362482126cb3f14be026c54b420b90d62154126884a8413082410b820b15b5082657d820917110996534809b1545098e1fe809f014228f212fca8716aa027452940df81be0ca212ac0c30281094e1b484dc82231b8408886d884a30ac43de873b04a61f320b1c1610b4904f60b18251027a1dea128c25f04ae2292122ccad0c821b720b4c20f04322b620b1c86b10ae09943b2413d84b21e4200bc245002e094205dc5810176071412a846f04c6116c2cf864e8177071418182ff0366127424d85d9100a11bc239846d027a137427282d506c2180c1b580bb07720ecc0b181690b5a039c0c542558bb20c7c12a43c5899a0cca04cc3b9078a0262131c6190366167c131462b8d8a1d340f08746848b091412845c981ca10e2242c4850a3909261b083b8834709240d1424f879a18cc4bd41a3849e068a2b0c561109d10960638200826b216c09a8b448787116c11d43298a3e0cca04cc3b9077a0f0c04c431f827a19243a8864e84c302b40e584ee84bb116c11b425b918a0f5c46c42558bb21fc42128245848a1d4c123874a848b097c122424f84b60c7a124c255049e1d8c1248760849f098412788488487031c1014017802e0974121432586520c945cd435786ae303c06183b687770a4414e88908193104c06483ba851f214c147886c8227044c2e48854873b0e741c7462991020a4c45346278a1e061a312c34d108d0d2e1a580b685a30b443e8444b80aa112c28d461788e2146a30ac11b027d171629b8533098d15c62bd819083c705640f1452b8e2e0ed2215c6670e2d0946435825110d61fac129874887372b245ae821116750e26568821916e907a621581e90ebe076c3be40c7818e17121c1c46d06c90b365648b4f16ba0b3459d429f87120a7c1cd838283d307a4295431f8e9609043a6426788a210e2066cb99019a15c418f8a9a84a3099c128425b84b61fca2beca850afa2d022a8c1910aa1165606580c70b2a07fa302c45909ea184a1b6c41306d9090e121876e848b005c12287f684ab096c12a82430ed5178e40782990ff914562b985148aa3133c23a412b92c604aa1c9c3930aa107ee0fd823c86df0f8c1b740298bc600ac0148a788bff04a423a45fb8f1611d22fcc4cf0a050ce6061833884a309443b045f5881a0eca2f4c2ad09c606422edc4fd0bb5055e60281568bcf02dc1a688ca8bbf2a345b3832316e115c65cc8a988a5f0be41c0416b88b605aa273c52f0911131e15684e680ab015429443f1823e0fc403984c683bf15c40ef81e90c9504de2b581368ae3177c3e5438796822b1c1c38b468a3715c428d45e58bca2d2c27a8b4c87bf121c1a141d987be07622f1ca89004e2b2a2efc64b03b61eaa0efc64b03be1e9a2eec22901c60f7222ccb6516da0c8454942d9887e116416c45db89f60644288446396862a141908b4085c7118c17141e382a204fa0bac38702e905de0bb81e2889f120422742cd8056) (ReplayFast.packedGroup 6 0x139407d414184c6050423a84670eae00d41a18263028211d45f98c5f0b56081c41c833b057206e45f2838100db0d041a4806d16e90ae65438b5906462d4a110c36517ca06e45ad8b5d0b662d62036cb3d16ce2dbc596820f00d90506131803505ba11c42d48c5f01e6149419d83770b5606ac11f8273057608841568c0705d60014061851d03862f9463c81410ac60d945f4814302da0e541a388cb0aae11ec15c844c872b02dc4658557069a0b8452c8b7516e613d42de861a86cb0d941c0c2f507010d961a083490bbd06a621c81a886870014656890486770cec23a81bd0a321b4a19dc263006a0b7423885a918be03cc2d58273180e0aec17580c30a3a2592175c2ad009e08f40ac815102c2050c05a42bb84e62f8c0ce8129809e04a214ec0f3107109c605f80e504e10a5604583428523047c12041e58aae02dc0f288ca84ef0d2417385e682ef05dc3dc427184e600144ce406580ca00ba131c029005e070c01441778f461ecc39b81770f5d01fe03f872483a7074c14a81d484bf0fec469425b87aa12fc467414b82961caa108c419063107ae131825e8057105407584d70b7600ac1eb84c282eb026c535416b934e0ef20a4c83b0fe9035658383f701a903260a48af3178a08445c2408f87761f8414987c480571f7420188d8805300a40478c270a861514311875705ca025c15482cb181a163c48b890d040e020c144802b019209d40c581a5001e25ba064c41d184e150c48682890b1e158c04b8623012a06f40c484370e2e09fc17f896d082e0a7c06488c106ca18842d684950f0a217c0b583bb0fa505ae27a84f30fa2096c2968884805700a4047890d0c460aa4165803300560b8c0ba40c9858a1882052c7171869023e047802905520b2c1818029011e0aa41aa82ff0b020cec1c28528811f0c0c0b5802906aa0324047826b1842062c00780a50c8209dc414836d0aa5029617283551476062c00581a5001e1d5c10186ef014a31840f187e8814b062c007875704060d5451d82070bb2232c18c80b7053a07ac148839a811f03241aa816b0eae0b9401482ff066e2fc415d802904ea15dc630835519221d5c0ff8c21011e0294138429184320a4422c40a5883202941088b83152a0c845c0427184e20a7630f82910ab20992148c291076607ac14e880e84e3187c20c827081930d541ca80c88207040c4458af7041e2b7a0a5c72d0e1a052c38740c982d600a406483548577125c0d3811d0401040e445821904222e1a064c2e504d209bc3ab84ef05520bfc19e833705d6062423a846703220aec08183f1016a03242a9416b82d60c0a1fbcb71156a026c53a416b88be00a42b982a902d615542a7844a87671eac0ee87a0872715ac24c416b80520aa42388573058605441aa83b30726148c210816b04e90ece1738156872700a4137835508be15cc63882a9016e232c18c82ff0b020cdc29480e30aae079418384590c0a083c12c8a82826f21ac40c87b710d204dc383438f809e0ffa1c6c0a509ea2ab443c8bb286cb0fdc1c9838e814b02945da4307950e2d3c1908b52858f0c1c1634339877a0ecc185c0c518690b8e486849112150b4607385c8859b218439e885485971d5c17285db0bf50ac61398047098d0a7e2d182d084e32b045768af9148a131455e4165955e28f45568aa3150210f4012816482f329540da8b1680eb00cc03a81f68293052456e821917190526106820f1611044e08981b902920a7a01dc2cb007504a62948365097500ee5ae8b5b14a62cac59d8b1516a22d4c21e803b030a129422382e2819f1664200403988b600e202ac40d028901061c48b5480731cfc61a80bf047900a601480550bf604a402a890d005200ac20e82cd0cce0a240dc8807082a081c2dd887a805700cc07580ed0246031425a840e805304a40b38055085605e41dc8129083a0ef402a841306be243423a851f08ce1f3c1038377122e059c04a84790cc606e4014896509e2033c0d58189037a10dc1f8803904e200ac5398bcd07b62ed2015c02b166629a45908b81020e073c1088754805700ac2208787008217dc526830b14e109c657d8aed15f2291421e8040819f09c427180cf047900a60148b5d07362d6c5a78541167505e6094890d02ce01540198587085605d607480c5076612d4209412980aa04a42fd812908f2015411f82b10672199c2178127195a1b4c2988179071a0e6c5648b5d16b6294c5a78567087a041c0ba8b56885f10bc0e388070b6e05240dc442f8a62044c564844514a50ce609482cd84f209cc0de8338856304a423c8055006603b406080c50da6081c25a840f0c41081637785528253015410282cd056204a426584fb09fa20e421581550c290ff60fa83fc88570b943ab85da859b081423c8055056211d42338cad0da60ee40938663051e0b321bcc39b06310ac6102830305fe0d541758378840b0154102812909f613f42a881c98c6e0722094c1f5025209e4139820708b606240de863a839300240e48995056210ba1fec129045f156c1394205885611e402a820503120ee41de83e707f908161dc83bd06ee053413c827109e2088441981b90cc62d6c5a78b5d16760e6c21e8204819f062c00583b9019e08bc17286608857015401980750e7e03a405f80c50766081c2c2842b04e5161611e854d0e2d11e602a84791072)) (q (ReplayFast.packedGroup 6 0x14e40214225804a0b1a0a0c4e902810856287858883ff095c2dc41f78c7207120f6c0670605074e0b183c282fb125c65640ff82b2058407f412d88b60222076c19d08a9032e08a81428193022c061c0e701ca007204fc0a1013e28fa051c6d3168902260b1823880e70704181403b840207fc0658c42806f02242194017802e01cc051826308ea119c6568839004605f401d8c530552081c3ab890101c2312c01b81450ade078c630822306860e7c1218545059e12c41a480c90631028e00b807308ea119c6568c3f0eae03b448280c3025a028a061c0730eae005c23a8467195a03b44828033187e01ec51d80c303ed04b661f86d3027a083a07ec20f060e085422c40ed987e1d5c2b7843301da028e213813d014503b661f829a81470a3c59f4073802e01cc638802280e701cc51d801718f20b0403d80a3184200cc64281f7192e030e0338355069204d45c88b3116fa2f9c13d86fc81470b0402a8c4b04b101ee2e88c850ed101ce00b82c100e6329c36985e480ef15141944073802e31e4160847100ee30bc625840d00aa0394079804f17420e9c20583cb06321b4c5d08be506ca2fa4338814302aa01cc5f7855f047607b4071818d0ac60892039c20f192e080c0718557119602dc039823a80ef005c16080a3002e0b04238807700661b4c160807b18f20b0420685a5174215f42af8bee80f703b406180bf0abe1da41074077858201d402a807b00ed01ce0c6856305c101062b087550ece0b8436440298fba0fec468401780e604b402082e50eae11d42338c2f031600bc014800b001e0af415f814f02a61514144843301fa069400b81b30c69010609680410e3501ce096807304c600ec0208269040e1d5c41c847508ce04740d381c3031203840e9813704fe0c0413b80c884ff0ae4175814b04fe040c052c31712e101ce09682bd029e0afc2a182890e36081c0c482d30a8e15140a9815100e604dc03a831d047202941a083b2863b1d5c08e8203091a0792052c3550a5e0d1442881c480e70af40a9814f00e60afc2a385430a8a1c6c07580e9014a031419c84b106610b4e09682bf0a8e0af40a981d6825b008c0968c2f005e308422f814d00ea04da110c2210e4108d6320831f1885088627b84f917b107b622d8333090e06741748454825b07b4011812d190a0a6c0c48181004604b464282ad06a6001461a80b5046a006406080bf0126019c0ce82d30506157c19e8529090e06e42348c5f085a1b1c11042cd892e0a220f6c023025a3214051412d80460624096813703da0a6e369807483db04dc3b480050da6083a096c76914760d541a48a9d025a2f9c39f8968825b1da45c88b4505362b9c09687c90dae07b43dc429b96622e440028c3516fa030413d828310a5028e43584270bc901d6051807484b30d541a4829b12d20b345a242258aae232c17080b6833f067c02542098412260208ec201023a07fa107cb3f169a083c59c42178b2a302a109cb05063a29fa051c0a315ae084c5ae40a3842a085c564407b90561b1a03bc6c7038e0f642604075967e2d3410c8ac68083008c01d826301c230ac0a8816d03a615cc23882a900ea179c020407582ae0e0c112848880830c640f2807500820fd417a838e80eb0b5c46580b70aae079403d847b01460cbc03b80748147183430585a10c86028c1c9825880eb1f5c3a183d504b100ee011826318be16ac01d8c71040e20e403a8c6117422f942a283cb066307941b243178b5e097e202825e82830bb41e3403b84c6008c01a800501d2006405f814108ea2fcc61780e1038601d4134803b026e052c20c81ea83f707ac05b403b806a001423a8bf301d216ac10380bf05ea0d541e483310422079401d414184c6008c62f85ab055211c402780f30ae6145418b86290586054c1b281d703c9045e174848b067d022e08b807280db0ab411681908047098c1bc8475040e008c0fd8141028a30bc07081c3189609b428c83b7181e2fcc0dc806d03d61b4c098839b0dad01b61aa82f506621b4c01d402384c60de423a84670eae20e410383bb06ce07ec0a08037185e03840e18c4b0ada09b41bb80230ade32b41a081ff069201b45aa402387021c5c045820100450eee131837908ea119c3ab8839040e0d9c0fd8141006e30bc070826d0a32109c1c0856f195a0d040ff83b3869203221c0c71701160804064437983f611c4214436784c607ec0a089130cce333430b820706870e042b7834281171c5c0458348869b295c52d8a49007e293a1a1c03705d71c5c15c42bb803203441b38316850b2cf45b98ad116ea2d545468b2d04f604b427a87c480472cf45b98b1916ea29642528447036a008a045c08b090e0d020fdc279047e098c0a0833b03f606f4139803703860d0c3ab84751072081c156834d05760c041428c0710361bbc27682ef0766198a142c26302820cec0fd81bd04e6070c11f8037068611d43ab834d08ea119c15682eb045a0de4142828e857708fc15d82f506aa0e542b78344869b0ab436381cd069a0c041ea86f310361bbc27682ef04060ece0c8838997c200721a6c2bb10450d0e23880550b9a0d0c1ca8319119602dc1a6838903d50e561a388cb0aae11ec303844c868711c42e688128677312c13142eb8ae211d204eca5d013a2a3a15dc2f50bc105060a08c2085730bd4312835481f7) (q (ReplayFast.packedGroup 6 0x175a001c57905520bfc18183390772026424d841307ca000c130408f857e00e42bc855d0b3e09a45b08151029e2da4015837708de008c1a98007062a30d439f81bd018a069c25386291876023c1d682f507da0c64052809d8422019a047c37705fe0bcc22183190296023c108838c811f023c183816504ca0c840ba40758a42104a01cc039005e00e401582bf08de008c13c8075011730bc1814075869e108c17a86470175017e05684550a1d012603a886a80730afc04588e30f52027c01c802b00be008c02482f7013a070c15c886b037e0f7425c8651041102763d483b7078e104c0e182b910d601d40df86410cca06e409e81248093022c04f80390056017c15f846f00460c04024839f013a09cc30880b7052e07aa04ec46f038a0ae4229886b12e2254404e81110411012604582bf0602027c01c802b00be0b6c2378023076e104c02482730c2219040dc81fa8093071415c804910d6047c1be80c103d604f41e886d48117027c01c802b00be0b6c15f846f0046127424d834f05f60bd405884130ce20edc0458273055a116c09784dd033a0f72045c46f011601dc12740b1893612742378023061e022c139845b098e03b4287409f80be00ac01c8145073e078c15f809f0f5215bc01180b105ee18740e183cb0632267c3b4834b12d102c602f802b007205141cf81e3057e027c3d480f4813f00ac01c814500be0e7c0f182db057e11bc011849d09360bec17a8629017e022e2378023038a022c3b4831900ea027c05b408b833a044a01cc05f00560eb415f8039074e0b6c04588e30f520d4c00380e9000a06041bd8731094e12ec24f84dd0a96045c058809303321992045c05f00560eb415f803911c60e9c072867f17ca03f417b82a50c3a19c404540fd8056017c1d382bf00721ea41d68ba101eb0f2c4718023195a0a3c0fd40c18516220c39988ad04ae04d2033cb87178e2ee401f8b248073008c15f802b00be0b6c1a782fb05ea019c237800701d2001418a80c100720a0c07a403984e6038401c40f5837204b42168769049a1caa033c49b093a0eb41d3846f174218a407283ad17422f9403382450232037c422819f0039019e1d68ba101ca11bc03380bf84e60ab422d85dd01c208f2033c1c5031a002421c82550abe1da418c820f016e155c126821f03c2298c29388a680bf0afc015805f05fa02fc07a82bf004600ac05f896d0772019c02f830300ba0bf43d2849f0f9e0a945f081b90cc6070c07e40bf80ce0afc02f830300c6017447187a905fa00ac011800701d2144c00280c1017e09c425d8287133a13740dc876905720ba46578b9080cf0afc02f830300ba0bf4015802300ce25b41dc840902d603d612480f482d71ea43d2867b093e2f7c0f1899d04e60c64147820880cf0afc02f830300ba238c3d482fd005611bc061806705da0b9c308868109ba19c41b08603097605844228c9680cf00ac15f805f0606017406182fd00461e9424f82d117c224040df8067027a170c147812596362cbc0e7855680cf0884420813d0545017e02f82bf09361274015846f0046019c4b683b908261f3c1f2827d06be131c1008273024a06e407ec2090631019e1a78007062a019c17f80fd02c701dc1b58c3480cf0d4c003806305f20c24289816b0e2e104c2a6829100ce115207ec46503ee039e01c827280bf00ac15f846f00be078c073807704920f3407ac2ed09b9039e15f846f069e00ac011805f12da10242b781e30772126c24e867b01ce0174031822302aa152426e843301ea070465e827281eb0c6403a8209016e155c32a80f503c22202073c465045e07da02fc2bf069e00ac237802301ce058c02e82f900be01dc2f883c7061e0f343938ba080bf126c23781c301ce045416880e5037e08640e9805f063206a407e42198ce209142048c9904ba1da42be81a9816e08cc2ab41638056039c07282bf093611bc01182ff02c6184417682ef04e606a40e241638056039c07282bf069e126c24e846f004611940fb848504e6116c2638163047a170418c80b70aae0864119c1e1089908663028307114a0a6446c416382c60fa45d041db83b60a6437d42178dca1bfc0ed86ec8227127424d834f098e08cc2f9812c813f093410f82191486026c53d409d87ee027c04e40f781ee29ba015c2bf0056008c089827916c2054c5fd82750a7a154a089c02b057e11bc01189011896107c17f849d0936044c1548b6102a2154c03b836b05da1224313862882270afc01581bd08de008c13985cd0aa500ae15f802b005e312c05d8c6f042e1192015c2bf0046062462581130b3e094c075802a84a71ce43d4829b028a078c207855305da094c1e5429b8582154a089cc4b0312167c237849d09360d3c167805d05f20a6c169802b80561054089838b15ee2e4c084878485a7078c111815502ae154a14dc4b719960c5414d8552859f02ec17f81f718ba114c03b821706d606a2163c76917250b0625b8ccb09610afe011801681ef026c555402381ee008c28182bd985e098a011c50304de008c07bc46f01ed034e23880d2857713842824171887e05c215cc29708590a6e07f83c8852b14fc27f8487052a0f7c0b082ba83f307e41c4427f8ade022a13dc16301e109de2ac8aec84b3133429985370c6108ee14081b8822703ac089423980d201ac59b404388e2) (ReplayFast.packedGroup 6 0x78c0a2817d003e047442c84e30bd209ec4cf80b30ac606340f6834700821b4c2b08b5b169e05c4564404180c61584145804080c7109c03f829305322202025c00b0312000c00685ff08ea119c3ab8207002a012c08e84e30bd2066c0fc88590cc614aa025c5ff01220b9423a820717e606e402584eb038a0174031845700e7005c038cb9316b22bdc08481cc80c717fc1728207003f012c27581c500ba007a025c4e3011100b600685ff0005002e006802f185e117c001818b001e002c6178c21005e005400682e5034a081c2ff85fb01220534016809103c603c40d18462805b02442b0830305fe0d54173836d0c8206e43a781ad167d008e0d985c7070e1fe200fc3a10522104c0f1827f003d00762a28632802b003400182630bf6035c10383ab07620b941658373055205740aa82ab027e008a006c015001a11bc00180d909ad0056025846f005a0b6c00183a50756003406c84d1095600545fc859f003a13442cf81c5031a0a040a28009037201d40d081eb0d99012e617802d801a11bc001804b00e2017403180d909a212b42558073075e005426884a903ea167c0df802d046e1da2016c4d10b3e01d4016815503420c9203ac01704762e4a039c00d08de01c4001804b037e03642cf84d1095207d411b8769050201cc1478b8f17220c9c54b407389a212ac254849d0936068417c84e7017a05544e1813f042101c6001800d005e012e05d818d0012012c26e81a10605012e22982fe803f0454251401d89a212a40fa81bf0502051411b81b9002e0b1a006c003003a07cc5fc804b0aea1574006865306060bf4240844f02661e5c2cd400d809615d42ae8003003a07cc237800d09aa03ac25b850109560c540ae81550b9e103c0a1400d8006012c00e81f308de14440a083af06ee126c1a3800d00fa2fb42ba855d04de2fe411f84bd120200cc0de845105fe0b7c178802b00e2032c0b68155086a1424039828f003e01d4543832b169d01d6132832b147a2ab4540843f0449007e00f82a10e5901ce1478b5901ee0b12038c0070302072404980b48097000c00e8bf9001a11bc20f84d10956127424d81a1098e3382011c1b9002e279a00ec00d0006007401184fb0aea012c625841e80971354255849b0a0202f40aa8901189604fc0e44023803a135c001401d803a008c22786528047003400e846f0006134463684ad0046266c237800d003a238c00187a909a231b4011804b075612b416d8015037a01c400b862d07f901c616d800307560ddc00184d1095a07d413983fd019e18b40dc80b700ce2f0c5ac82f7014229ba025c4d1095a07d4636830305fa01cc03183fd04e60cd40a88161020203e40388c5306da0c343974023895a2d845b485791876053c0a8855d0f5a18a44b383ab1806005c1a58b70803b003411f846f000612f41a3849d09360d3c011804b0a2201f4137818f08da0b7c17c82f505e20624228801d0c96051401581c902e606e421a8509003e0a843ef88430e5a0784098401f9102215c43881f1011d007628882f105be132c27d823f097a0fd43dd801f0622104c20b811b0c2a078c13f816d02aa007421a80d10a1207bc0478075117621f4467808b108501d615a8074811f209444e889310e2022e2f785b1191d01d640c885710ba219442682a70ad204e423e84db0b95007e1fa84fb047e12f42048c11039205cc0dc84350a1216d4286801f115201d445d887d111e1f7c20d810f02dd01d615088810f9220fc438404b99c611fa011c1bd0019007e36887150c9a1cb2006cc2108de000c0068b69003e135c26a882d03a2051c2ba84ab095e12cc011804b093e1ce424184d900e3301c4a7402383a2305c2f5804b0601007e001846f001a2da413c85750996142c1a784fb089e14440178cd1086a01d41ee81d505ea0514284846f0a22110c278837707ea0fa45b484930316007c0118071060e1f8c31587fd03fe203a038c5e30fe1008e017802300e2022c04781e703ba2092047c1db0e29022e40c81dd042d01d622982ff07560512006c02f001a000c045804b89aa12ac26b8575093614040828cce801b2404617830300ea000c0c5801f001e0034617890103920ddc237849d09360d3c0d0847f062a137422182ff076a191c176837508a219042788493009609ac0dc830700e21f8c13b89470e9d01d6001818b003e00346178901039211bc209864106060bfc24e849b069e0684433864708fe137422884350886142427883f506ee124c25e804b04d606e418380710e9e1fc43fe864d101d012e249804b0e9e05243f8404b80960c1c038c07114e206bc593407185b206c4590404b88321c1c40c81dd0047184c16c8178802f097c3ef83f90fb1000e011800308e6005a01cc2b3033a2542015c2830b320c4a00ac3ef06f60fac03888110629000e15f80390b3e240415f80390af22da42cf802b08de008c0018275184230bc181896d0772126c20983e5098d000e15f80390b3e2d840a8814f0af22da4015846f004609a42ae808f031206f4001804b1876238c180850b0f5a169c1448603002a07f41a5828480970b5c5b0815317f605442bc8b6905520d1c24d82f502ae012c04c80e303260d5c03a811c81330aa40d380990632052c081841912e2160c2d7825b126902661fa841300be15341f883050aae0cb4304860f18e6)))) (q (q (ReplayFast.packedGroup 6 0x2c040128035162229fc561809b030a01a4262804d157e0c841958b05161e081c01685350a721c6c06e852900922c0c01e84a100820f6c1df80b306b20ddc1b78b0c809311a419b80490005012e0258057148d012e56b8a7f1622016c582821306462c24587804b013600840dd84a1078215b4586405b9622026c01081bb006a081c234804d05ea2c0c25083bf1896000c2d48623000e17544b2829d03ad0136026805a80970bd4581401988d20f8c39a821b0032061c29c849d040d00160028278809315943b485d1098e06544b14007800e14d429c80dd081a019423885290062012462e82ff006e058c1244049800e018c02480310a6a14e406e85290bf22454206806505b60eb417a85f1185e15944b28197032a1da4030804b0b7e10b2025c7910b7e0f42024c0630bf214e4003853501ba019429485e50156245c1a88603011a0bfc1d680488013019402540078012019418083470a72019c03184710576188c20383f500ca0d4448b890d12220f0c621864f0366001a035c6230a72012a033c06500a7256c015c16700090026031895b184214e403189150bf21744206806500560bd41dc8067055600244eb88ed138611840da8053048d019e23883b90a7214d40e5852912a2092402a831880c714e40328623009500fe071803e80c30484621405f88d60f1a02ec56501d6006c2fd405b8156000a02bc06500050156104805382d2260c575401b8006006c013c41d02f6018402d82228037000c0328003003614e4013401b80aa02bc001801b02f611cc029826308e2029c48b816717ca14d40198c2118fe07142af80da80ab0b8c00140538006014c62f80a902460bec4864053800615bc02a8cd711f1012e0258005044e09e2025c2ad199a09ca021c311019900fe02982d4806b15940014031983600ae01780aa803b0e8c6654011815a08b40c9400f88e6098a003c7fb10061f9c1f08808800b02ac2b2800505c60cea002c01d000a159465d800701d60d4c1bb81bd006630d439f890d04c600ac62f80c506a20bd4489800f031e034c008402782f624340a14011802e06e40334005815600742b2890d122e098c62f891d0b5600d417a83c906ee048c1a98005037a00ac008862308e2039a008c5650022027200fc22905a900760de81ab0aca0254055890d122e00c4171801f05ea00fc103847505ca147c00e8215076e005c3318027037205fc65c82c30a8a0f34108402795ee29bc5928aab170e2ee40138183047202e4020403f8156007c17a8031122e06f4311803f009e03cc1db805708aa06f4238896a807f02ac171862305ea0d4448b890d037a06ac2b280950a6a14e4203867108e2010c2d48911051209cc22d84c7047a258c10185bf01662a1c58a8a5316a62d4401f818300d60102021c5390a6a06f423885a912220ac200fc56504c50076209839f042a0e6400e854d003d0106164803d0a0d00fe0108027148100de1a8894c8063159419d402d8a76010a00fc3f30a9e017a00ac077079d0046172820706e6005a007c23107d900360c8828c80170c4407f40038006002c00680151896003c001800b08e214cc29b800d00221c6c03d801509a614ec1578385091e11cc1aa8324802b096426683d280230044270815e801f002c001847304c614cc00684710892003c00a8273087606546528204802b000c0058bf9001a0abc29b853308e614ec63882c3029e054c21984cd095a0e1416e83ef072e123c018829f06920352007c47304c6003c21d8c4a801f14cc238844904e90036001800b08e211cc29d800d0312003c38d801517f2312c26783c504b213341d281c5006e017417b82fb0ed200ec14a801f01450056005800f08e20054011c4e110390056005800f0e3600340c4800308e211cc00a835b006e00b426984ad095e1da401180fb0aa5008e125885f038e008a01bc18908e2116c4cf823703a603e411a8858805b13341e2871b0a7600ec3b4802d075205040f2857c805b1da40a281370046011c23681e480472ce459f820d158d007e08b8348802b14dc299847108e607140c682590012051c225400f801a000c00585370a6611c4239853b047e098c4808bf91896051426783c5074a05040078273055a17140e58047072a0c02007c00b08e2000c239826318960f141d28141099a133c1bb8bf9001a06f448085370a6614ec1548269039600ec0a281e502620d343a1810715a62b3455d803f15890036005847108e6000c61082bd0e3605340c5800f185e14ec38d802f0a6e14cc00684cf0022132406e879d06e200542e284df1985005638d802f03462fac28b8022801b17442be400b800600dc06b800d001600b400a801f190a06242fd810d0996099c1d8815b02c230cc1ae4037801600b400a801f001a000c0c48a3b0eae17ec1e98037037e0d8c0fb401f8006007c5fc8003001a17ec001802d0996007c1d7803303e6002c00a800d05ca081c23a804109c6066c04480630e7d01061b98c33012204740208bf300ba012c031cbe50191012e00b81b90da62d62020c4eb0389007e001801f001606242e98145001a005406b82070eae0b9423a85ff06e6119c048804109c617a40cd8089002e07e40dc80708083024408e8bf3037201ca00fc00d000617ec001800d0bfe0054005809108ea119c3ab82e5040e0ddc0c4804b024e) (ReplayFast.packedGroup 5 0xc00d862300ca015c0038347003a0bd416d8023003e013c07983b70c8a002c4868917004a310c01080530072157c128805502ed002e1e68069001500964b281308043077c2b085e50e89007e12c845c803b0ef400c83c4802711c4001801b0c46019402b8007068e1cfc4868c4700260bd45fc85ab00be03cc07786450a0625942f280290b15004e0018065122e11c400380130a52314400c802300360ce42a9401980ca01ac299804a802711c42188013078a0172009c43100361cfc1858128800f000c00e80130032001c075401980060194009801d082a0e8c20982e5121a0e42009c01d00060194009853b040e104c1728415074224341204013800601941a8801f0a7214d400384711896012c01080190c02245c0098629006d008600f800300ca14e429a80071896012c294801d08220d44486813b004a0da402282fe803f000c032801d08260b9420a801f006a243410a401f803a104c01380030c820d4400f878907ce1f9432f875700ca00b40fb81b900420c1c0f4810907a1009e2338474803f0074001806504c6007c1d58010803f010420a401d8006006c172817b06a20194053890d01060204037801f0186103c019801d0481007e0138002802b11d423380651072098c0288011805630ba007c9510abd003600f8151029e05b4311801b0aca12bc29b8533007600b4144822d00da198c008800d002a11dc0188347001e09b40238048803f1594257801f0a6e14cc01f8067009a08b4036800d007a00bc1448663002a00c42998289068e11dc311801b0aca098c625800f099e011c0b98049919611342df82b6805f056c031890d00b200ba00fc049010a007a01fc487010e00fa025c04b05fd01ae29b849d08e901a618782dc80af0d44001404d80ae013200cc0570031001602b800480bf015c02f401180ae004201fc057007d003602b800c80cf015c212406380ae090a030c0570255016e02b851a80a3015c21a404b80ae072a01ec0570159009602b8963025d0086001856500ca29140108ac9036e06bc5708abd01c2098a010c00300ca291402d8aef007a29f40108ac100d20254028858d0b2616442cb857f0c7e16742fe863d00f2012c625837715f2087457a839f074a2bdc012840509ea1962025c00314fa0194522856515da09dc19585ed040e012c012405b800601940558a7d148a159456482f515f22bb413b81bb0656081c292804b06fe009202bc00300ca059a01ac035040d003e617800e809b05640a88161018e08ac62181fc800f14ec003404b8a762bda024c08503b1010629d806a805b02142194025806a012c1318057148e2b5c57581b70096)) (q (ReplayFast.packedGroup 3 0x1940038005001615ec1728757005a243441c82070246037c18d81b9002e2d645c987690c5e2592005c0090f12000a004c0030012025c001826300ca004400285fe80130014005857b0bfe0024001400b80060054002c471001a001402d80131225001600580030c4601940028013001b002c23880030c460194007800d04b2133c13989170ab5003e005826300060194008400b8016003c009c471000601ac0328057122e312c17f80190a5212b403084a907960112007c00b1896006c0018007009e11c4011800b0026188c0328057073a0bfc1768529122e0f2c00783690416010a00dc4710046154c005c01308e2) (q (ReplayFast.packedGroup 1 0xb940328007121a081c166831b024606e400b8b5914de2ef45558b93036e042c19080011762140c2c682f501ae2f242bf8bb9043a2f1a006c0090006) (ReplayFast.packedGroup 0 0x601942b280ab001a002c0048003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18791 : (runProg 6 (evenMask 217) (s18791,get4 s18791 0) p18791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h38 h44 h48 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s18791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5266,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6572,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u38 Z2366 38),Z3644⟩,⟨⟨(R u79 Z328 79),(R (R Z5659 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1492,(R (R Z6921 u70 70) u94 94),Z1492,Z1492⟩,(R u127 Z2837 127),(R Z4100 u76 76)⟩,⟨⟨(R u79 Z557 79),Z6006,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z7136,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,(R Z3120 u108 108),(R Z4818 u90 90)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6284 u116 116),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2142,(R Z7578 u94 94),Z2142,Z2142⟩,Z3319,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5457,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,Z6632,Z1341,Z1341⟩,(R u127 (R u79 Z2447 79) 127),Z3730⟩,⟨⟨Z372,(R (R Z5743 u48 48) u112 112),Z372,Z372⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6981 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2912,(R (R Z4456 u48 48) u112 112)⟩,⟨⟨(R u79 Z658 79),(R (R Z6058 u70 70) u94 94),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1931 38),(R Z7343 u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u127 Z3166 127),Z4886⟩,⟨⟨(R Z964 u81 81),(R Z6372 u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2168,Z7663,Z2168,Z2168⟩,Z3399,Z5070⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5504 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1395,(R Z6734 u88 88),Z1395,Z1395⟩,(R u49 Z2549 49),Z3826⟩,⟨⟨(R u65 Z437 65),(R (R Z5847 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1655 u94 94),(R (R Z7071 u85 85) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2981,Z4732⟩,⟨⟨(R Z719 u70 70),Z6130,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2027,(R Z7502 u88 88),Z2027,Z2027⟩,(R u63 Z3247 63),(R Z4916 u76 76)⟩,⟨⟨Z1004,Z6448,Z1004,Z1004⟩,⟨(R u44 Z2191 44),(R Z7711 u94 94),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3500,Z5125⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5569 u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1411,Z6822,Z1411,Z1411⟩,Z2700,Z3880⟩,⟨⟨Z484,Z5966,Z484,Z484⟩,⟨(R Z1786 u36 36),(R Z7107 u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z3050 127),Z4767⟩,⟨⟨(R u79 Z751 79),(R Z6240 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2112,(R Z7527 u88 88),Z2112,Z2112⟩,(R u127 Z3263 127),(R (R Z4966 u76 76) u90 90)⟩,⟨⟨Z1190,(R Z6500 u94 94),Z1190,Z1190⟩,Z2319,Z3579,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5303 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1291,Z6588,Z1291,Z1291⟩,Z2381,Z3671⟩,⟨⟨(R u79 Z340 79),(R (R Z5694 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z6949 u70 70) u88 88),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u127 Z2847 127),Z4188⟩,⟨⟨(R u44 Z581 44),(R Z6018 u116 116),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u38 Z1875 38),Z7157,(R u38 Z1875 38),(R u38 Z1875 38)⟩,Z3124,(R Z4823 u90 90)⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R (R Z6306 u85 85) u94 94),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2146,(R Z7587 u94 94),Z2146,Z2146⟩,Z3326,(R (R (R Z5043 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,(R Z6644 u116 116),Z1369,Z1369⟩,(R u49 Z2515 49),Z3765⟩,⟨⟨(R Z401 u70 70),Z5750,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6986 u70 70) u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2940 113),Z4512⟩,⟨⟨Z676,(R Z6068 u70 70),Z676,Z676⟩,⟨(R u38 Z1939 38),(R (R Z7399 u85 85) u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R Z3198 u54 54),(R (R Z4898 u48 48) u112 112)⟩,⟨⟨(R Z969 u81 81),(R Z6388 u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2172,(R Z7688 u94 94),Z2172,Z2172⟩,Z3420,(R (R Z5098 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5510 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1399,(R Z6765 u88 88),Z1399,Z1399⟩,(R u49 Z2610 49),Z3843⟩,⟨⟨(R u65 Z447 65),Z5855,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7084 u88 88) u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2992,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨(R u15 Z726 15),Z6140,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z2033 38),(R Z7508 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z3251 127),(R (R Z4923 u76 76) u90 90)⟩,⟨⟨(R Z1044 u22 22),Z6456,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2237 u108 108),(R (R Z7727 u94 94) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3521,(R (R Z5144 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5581 u48 48) u90 90) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1425,(R Z6829 u94 94),Z1425,Z1425⟩,(R u118 (R u113 Z2732 113) 118),Z3886⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5978,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u100 Z1797 100),Z7112,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u127 Z3061 127),(R (R Z4780 u48 48) u112 112)⟩,⟨⟨(R u79 Z755 79),Z6248,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2121,(R Z7542 u88 88),Z2121,Z2121⟩,(R u63 Z3268 63),(R (R Z4977 u76 76) u90 90)⟩,⟨⟨Z1200,(R Z6520 u94 94),Z1200,Z1200⟩,Z2329,Z3613,Z5219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5418 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1298,Z6602,Z1298,Z1298⟩,(R (R Z2396 u102 102) u112 112),Z3682⟩,⟨⟨(R u79 Z346 79),Z5707,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1506,(R (R (R Z6956 u70 70) u88 88) u116 116),Z1506,Z1506⟩,Z2855,(R Z4376 u90 90)⟩,⟨⟨(R u15 Z622 15),(R Z6030 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1918 u102 102),(R Z7171 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3151 127),Z4852⟩,⟨⟨Z940,(R Z6348 u85 85),Z940,Z940⟩,⟨(R u44 Z2150 44),(R Z7636 u94 94),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3353,(R (R (R Z5052 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5490 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1376,Z6672,Z1376,Z1376⟩,(R u113 Z2531 113),Z3773⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z5824 u48 48) u112 112),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1606,(R Z6994 u70 70),Z1606,Z1606⟩,(R u113 Z2952 113),(R (R Z4660 u48 48) u112 112)⟩,⟨⟨Z690,(R Z6088 u70 70),Z690,Z690⟩,⟨Z1977,(R Z7427 u85 85),Z1977,Z1977⟩,(R Z3203 u54 54),Z4902⟩,⟨⟨Z977,Z6402,Z977,Z977⟩,⟨Z2182,(R Z7693 u94 94),Z2182,Z2182⟩,Z3454,(R Z5103 u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5521 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1403,(R Z6794 u88 88),Z1403,Z1403⟩,(R u113 Z2635 113),Z3861⟩,⟨⟨Z455,(R (R Z5864 u48 48) u112 112),Z455,Z455⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7088 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z3013 u90 90) u114 114),(R (R (R Z4747 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z743 79),Z6148,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z2063 100),(R (R Z7513 u88 88) u94 94),(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u127 Z3255 127),(R Z4934 u76 76)⟩,⟨⟨Z1154,Z6466,Z1154,Z1154⟩,⟨(R u44 Z2245 44),Z7758,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3557,(R (R Z5174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5604 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z6836 u94 94) u116 116),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u118 (R u86 Z2788 86) 118),(R Z4069 u76 76)⟩,⟨⟨Z512,(R Z5986 u94 94),Z512,Z512⟩,⟨(R u100 Z1801 100),(R Z7120 u94 94),(R u100 Z1801 100),(R u100 Z1801 100)⟩,Z3071,Z4806⟩,⟨⟨(R u15 Z760 15),Z6256,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2133,(R Z7548 u88 88),Z2133,Z2133⟩,(R u127 Z3291 127),(R Z4991 u76 76)⟩,⟨⟨Z1236,Z6540,Z1236,Z1236⟩,Z2345,Z3619,(R (R (R Z5231 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5427 u48 48) u90 90) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z6616,Z1307,Z1307⟩,(R u63 (R u15 Z2420 15) 63),Z3699⟩,⟨⟨Z359,Z5736,Z359,Z359⟩,⟨Z1513,(R Z6972 u70 70),Z1513,Z1513⟩,(R Z2883 u54 54),(R Z4420 u90 90)⟩,⟨⟨(R u79 Z647 79),(R (R Z6044 u70 70) u85 85),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1925 38),(R Z7313 u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u127 Z3162 127),Z4857⟩,⟨⟨Z950,(R Z6364 u88 88),Z950,Z950⟩,⟨Z2154,Z7644,Z2154,Z2154⟩,Z3372,(R Z5059 u90 90)⟩⟩,⟨⟨⟨Z88,Z5496,Z88,Z88⟩,⟨Z1390,(R Z6706 u116 116),Z1390,Z1390⟩,(R u113 Z2537 113),Z3797⟩,⟨⟨(R u1 Z414 1),(R (R Z5833 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1631,(R Z7033 u70 70),Z1631,Z1631⟩,(R u113 Z2958 113),(R (R Z4712 u48 48) u112 112)⟩,⟨⟨Z695,Z6106,Z695,Z695⟩,⟨Z2006,(R Z7489 u88 88),Z2006,Z2006⟩,(R u118 Z3217 118),(R Z4908 u76 76)⟩,⟨⟨Z988,Z6412,Z988,Z988⟩,⟨(R Z2186 u108 108),(R Z7701 u94 94),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3462,(R Z5112 u90 90)⟩⟩,⟨⟨⟨Z173,(R Z5539 u90 90),Z173,Z173⟩,⟨Z1407,(R Z6799 u88 88),Z1407,Z1407⟩,(R Z2668 u36 36),Z3874⟩,⟨⟨Z475,(R (R Z5871 u48 48) u112 112),Z475,Z475⟩,⟨(R Z1736 u36 36),Z7095,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u63 Z3025 63),Z4757⟩,⟨⟨(R u79 Z747 79),Z6166,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2087,(R (R Z7518 u88 88) u94 94),Z2087,Z2087⟩,(R u127 Z3259 127),(R Z4960 u76 76)⟩,⟨⟨(R Z1180 u88 88),Z6490,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z7831 u116 116),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3569,(R (R Z5183 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5643 u48 48) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z6887 u70 70) u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,(R u63 Z2814 63),(R Z4076 u76 76)⟩,⟨⟨(R u79 Z550 79),Z5994,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1851 100),(R (R Z7125 u94 94) u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u44 Z3091 44),Z4811⟩,⟨⟨(R u15 Z766 15),Z6272,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z2138 44),(R (R Z7565 u88 88) u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3299 127),(R Z5001 u76 76)⟩,⟨⟨Z1273,(R Z6560 u116 116),Z1273,Z1273⟩,(R u38 Z2356 38),Z3637,Z5251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5288 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6578,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2367,Z3647⟩,⟨⟨(R u79 Z331 79),Z5661,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z6946 u70 70) u88 88),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u127 Z2840 127),(R (R (R Z4108 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z562 u76 76),Z6008,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z7144,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,(R (R Z3121 u108 108) u116 116),(R Z4819 u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6290,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2143,(R Z7580 u94 94),Z2143,Z2143⟩,Z3320,(R (R (R Z5032 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5458,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1343,Z6638,Z1343,Z1343⟩,(R u49 Z2509 49),Z3735⟩,⟨⟨Z377,(R (R Z5747 u48 48) u112 112),Z377,Z377⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6982 u70 70) u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2920 49),Z4464⟩,⟨⟨(R u79 Z659 79),(R (R Z6060 u70 70) u94 94),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1933 38),(R Z7344 u94 94),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3175,(R (R Z4890 u48 48) u112 112)⟩,⟨⟨(R Z965 u81 81),(R Z6374 u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2169,Z7669,Z2169,Z2169⟩,Z3413,(R Z5088 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5505 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1396,Z6736,Z1396,Z1396⟩,Z2594,Z3831⟩,⟨⟨(R u65 Z440 65),(R (R Z5848 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z7081 u85 85),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z2984,(R Z4733 u76 76)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z6132,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2028,(R Z7504 u88 88),Z2028,Z2028⟩,(R u127 Z3248 127),(R (R (R Z4917 u48 48) u76 76) u112 112)⟩,⟨⟨(R u82 Z1010 82),(R Z6450 u94 94),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2229,(R Z7714 u94 94),Z2229,Z2229⟩,Z3505,(R (R Z5134 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5571 u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1412,Z6825,Z1412,Z1412⟩,(R u49 Z2719 49),Z3881⟩,⟨⟨Z485,Z5968,Z485,Z485⟩,⟨(R Z1788 u36 36),Z7108,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3051 127),Z4769⟩,⟨⟨(R u79 Z752 79),Z6242,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2113,(R (R Z7528 u88 88) u116 116),Z2113,Z2113⟩,Z3264,(R (R Z4968 u76 76) u90 90)⟩,⟨⟨Z1191,(R Z6504 u94 94),Z1191,Z1191⟩,Z2326,Z3589,(R Z5208 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5307 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1292,(R Z6590 u116 116),Z1292,Z1292⟩,Z2384,Z3677⟩,⟨⟨(R u79 Z341 79),(R (R Z5698 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1501,(R (R Z6951 u70 70) u88 88),Z1501,Z1501⟩,(R u127 Z2849 127),(R (R Z4240 u48 48) u112 112)⟩,⟨⟨(R u44 Z585 44),(R Z6020 u116 116),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1885,Z7159,Z1885,Z1885⟩,(R u63 Z3127 63),(R Z4825 u90 90)⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R Z6308 u85 85) u94 94),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R u44 Z2147 44),Z7611,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3327,(R Z5045 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5463,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1370,Z6660,Z1370,Z1370⟩,(R u49 Z2517 49),Z3767⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z5751,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6988 u70 70) u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2943 113),(R (R Z4540 u48 48) u112 112)⟩,⟨⟨Z682,(R Z6072 u70 70),Z682,Z682⟩,⟨(R u38 Z1942 38),(R (R (R Z7400 u85 85) u88 88) u94 94),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R Z3199 u54 54),(R (R Z4899 u48 48) u112 112)⟩,⟨⟨Z970,(R (R Z6390 u88 88) u116 116),Z970,Z970⟩,⟨Z2179,(R Z7689 u94 94),Z2179,Z2179⟩,Z3434,Z5099⟩⟩,⟨⟨⟨Z139,(R Z5514 u90 90),Z139,Z139⟩,⟨Z1400,Z6767,Z1400,Z1400⟩,(R u113 Z2632 113),Z3847⟩,⟨⟨(R u65 Z449 65),(R (R Z5857 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7085 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2994,(R Z4738 u76 76)⟩,⟨⟨(R u15 Z731 15),Z6142,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z2034 38),(R (R Z7509 u88 88) u116 116),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u127 Z3252 127),(R Z4924 u76 76)⟩,⟨⟨(R Z1046 u22 22),Z6458,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2238 u108 108),(R Z7729 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3525,Z5145⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1427,(R Z6831 u94 94),Z1427,Z1427⟩,(R u113 Z2738 113),(R (R Z4036 u48 48) u112 112)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5980,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u100 Z1798 100),Z7117,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u127 Z3062 127),Z4781⟩,⟨⟨(R u79 Z757 79),(R Z6250 u94 94),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2125,(R (R Z7543 u88 88) u116 116),Z2125,Z2125⟩,(R u63 Z3269 63),(R Z4980 u76 76)⟩,⟨⟨Z1201,(R (R Z6522 u94 94) u116 116),Z1201,Z1201⟩,Z2342,Z3615,(R Z5222 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5419 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1300,Z6604,Z1300,Z1300⟩,(R (R Z2398 u102 102) u112 112),Z3683⟩,⟨⟨Z349,(R (R Z5728 u48 48) u112 112),Z349,Z349⟩,⟨Z1507,(R (R Z6958 u70 70) u88 88),Z1507,Z1507⟩,Z2859,(R Z4392 u90 90)⟩,⟨⟨(R u15 Z634 15),(R Z6032 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1919 u102 102),(R Z7308 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3152 127),Z4853⟩,⟨⟨Z941,(R Z6352 u88 88),Z941,Z941⟩,⟨(R u44 Z2151 44),(R Z7639 u94 94),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3355,(R (R (R Z5053 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5491,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1382,(R Z6690 u116 116),Z1382,Z1382⟩,(R u113 Z2532 113),Z3774⟩,⟨⟨Z406,Z5826,Z406,Z406⟩,⟨Z1617,(R Z7009 u70 70),Z1617,Z1617⟩,(R u113 Z2953 113),(R (R Z4680 u48 48) u112 112)⟩,⟨⟨Z691,(R (R Z6092 u70 70) u116 116),Z691,Z691⟩,⟨Z2001,(R (R Z7434 u85 85) u94 94),Z2001,Z2001⟩,(R u118 Z3208 118),Z4903⟩,⟨⟨Z979,Z6404,Z979,Z979⟩,⟨(R Z2183 u108 108),(R (R Z7694 u94 94) u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3456,(R Z5104 u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5528 u48 48) u90 90) u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1404,(R (R Z6795 u88 88) u94 94),Z1404,Z1404⟩,(R u113 Z2636 113),Z3866⟩,⟨⟨Z459,(R (R Z5865 u48 48) u112 112),Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7089 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3015 u90 90) u114 114),(R Z4748 u76 76)⟩,⟨⟨(R u79 Z744 79),Z6156,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z2075 100),(R (R Z7514 u88 88) u94 94),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u127 Z3256 127),(R Z4935 u76 76)⟩,⟨⟨(R (R Z1176 u85 85) u88 88),Z6470,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R u44 Z2246 44),(R Z7763 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3563,Z5176⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z5606,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6838 u94 94),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u118 (R u86 Z2794 86) 118),(R Z4071 u76 76)⟩,⟨⟨(R u15 Z518 15),(R Z5988 u94 94),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1817,(R Z7121 u94 94),Z1817,Z1817⟩,(R u44 Z3079 44),Z4807⟩,⟨⟨(R u15 Z761 15),Z6260,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2134,(R (R Z7549 u88 88) u116 116),Z2134,Z2134⟩,(R u127 Z3294 127),(R Z4995 u76 76)⟩,⟨⟨Z1238,Z6548,Z1238,Z1238⟩,Z2347,Z3620,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5428 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1309 u18 18),(R Z6618 u116 116),(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R u63 (R u15 Z2421 15) 63),Z3703⟩,⟨⟨Z365,Z5737,Z365,Z365⟩,⟨Z1516,(R Z6974 u70 70),Z1516,Z1516⟩,(R u118 Z2888 118),Z4424⟩,⟨⟨(R u79 Z648 79),(R (R Z6048 u70 70) u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1926 38),(R Z7332 u94 94),(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u127 Z3163 127),Z4858⟩,⟨⟨Z951,(R Z6366 u88 88),Z951,Z951⟩,⟨Z2155,Z7645,Z2155,Z2155⟩,Z3373,Z5061⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5499 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1392,(R Z6719 u70 70),Z1392,Z1392⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3799⟩,⟨⟨(R u1 Z415 1),(R (R Z5834 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1651,(R Z7054 u88 88),Z1651,Z1651⟩,Z2961,(R (R Z4716 u48 48) u112 112)⟩,⟨⟨Z696,Z6108,Z696,Z696⟩,⟨Z2009,(R (R Z7490 u88 88) u94 94),Z2009,Z2009⟩,(R u118 Z3220 118),(R Z4910 u76 76)⟩,⟨⟨Z989,Z6416,Z989,Z989⟩,⟨Z2187,(R Z7706 u94 94),Z2187,Z2187⟩,Z3463,(R Z5114 u90 90)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5540 u90 90),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1408,(R Z6800 u88 88),Z1408,Z1408⟩,Z2669,Z3875⟩,⟨⟨Z478,(R Z5956 u70 70),Z478,Z478⟩,⟨(R u100 Z1753 100),(R Z7096 u94 94),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u63 Z3037 63),Z4761⟩,⟨⟨(R u79 Z748 79),Z6168,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2096,(R (R (R Z7519 u88 88) u94 94) u116 116),Z2096,Z2096⟩,(R u127 Z3260 127),(R Z4961 u76 76)⟩,⟨⟨Z1187,Z6492,Z1187,Z1187⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z7839,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,Z3572,Z5186⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5648 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1452,(R Z6889 u70 70),Z1452,Z1452⟩,(R u63 Z2815 63),(R Z4077 u76 76)⟩,⟨⟨(R u79 Z551 79),Z5996,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1857 100),(R Z7127 u94 94),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3101,Z4812⟩,⟨⟨(R u79 Z786 79),Z6278,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u44 Z2139 44),(R Z7567 u94 94),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R Z3316 u112 112),(R (R (R Z5008 u48 48) u76 76) u112 112)⟩,⟨⟨Z1277,Z6566,Z1277,Z1277⟩,(R u38 Z2357 38),Z3639,(R (R Z5254 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5294 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1287 u81 81),Z6580,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u38 Z2368 38),Z3649⟩,⟨⟨(R u79 Z334 79),(R (R Z5689 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z6947 u70 70) u88 88),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u127 Z2841 127),(R Z4120 u76 76)⟩,⟨⟨Z579,Z6014,Z579,Z579⟩,⟨Z1871,Z7151,Z1871,Z1871⟩,(R (R Z3122 u108 108) u116 116),(R Z4821 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6292,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2144,(R Z7581 u94 94),Z2144,Z2144⟩,Z3324,(R (R (R Z5038 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5460 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1362,Z6640,Z1362,Z1362⟩,(R u49 Z2510 49),Z3756⟩,⟨⟨Z378,(R (R Z5748 u48 48) u112 112),Z378,Z378⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6983 u70 70) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2921 49),Z4468⟩,⟨⟨(R u79 Z660 79),(R Z6062 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1935 38),(R Z7349 u94 94),(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z3177,Z4891⟩,⟨⟨(R Z966 u81 81),(R Z6378 u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2170,(R Z7670 u116 116),Z2170,Z2170⟩,Z3417,Z5090⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5506,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1397,(R Z6737 u94 94),Z1397,Z1397⟩,(R u49 Z2597 49),Z3832⟩,⟨⟨(R u65 Z441 65),(R (R Z5849 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1657 u88 88),(R Z7082 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2986,(R Z4734 u76 76)⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z6134,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2029,(R Z7505 u88 88),Z2029,Z2029⟩,(R u127 Z3249 127),(R Z4919 u76 76)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z6452 u94 94),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2230,(R Z7717 u94 94),Z2230,Z2230⟩,Z3517,Z5136⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R (R Z5573 u48 48) u90 90) u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1413,(R Z6826 u116 116),Z1413,Z1413⟩,(R u118 (R u113 Z2727 113) 118),Z3882⟩,⟨⟨Z492,(R Z5972 u85 85),Z492,Z492⟩,⟨(R Z1789 u36 36),Z7110,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3056 127),(R Z4770 u90 90)⟩,⟨⟨(R u79 Z753 79),Z6244,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2115,(R Z7530 u88 88),Z2115,Z2115⟩,(R u63 Z3265 63),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112)⟩,⟨⟨Z1192,(R Z6512 u94 94),Z1192,Z1192⟩,Z2327,Z3591,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5308 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1294,Z6598,Z1294,Z1294⟩,Z2393,Z3679⟩,⟨⟨(R u79 Z343 79),(R (R Z5703 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1503,(R (R Z6952 u70 70) u88 88),Z1503,Z1503⟩,(R u127 Z2850 127),(R (R Z4356 u48 48) u112 112)⟩,⟨⟨Z586,Z6026,Z586,Z586⟩,⟨Z1912,Z7162,Z1912,Z1912⟩,(R u63 Z3128 63),(R (R Z4834 u48 48) u112 112)⟩,⟨⟨Z917,(R Z6310 u85 85),Z917,Z917⟩,⟨(R u44 Z2148 44),Z7617,(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3351,(R (R (R Z5047 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5484 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1371,(R Z6662 u116 116),Z1371,Z1371⟩,(R u49 Z2524 49),Z3769⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z5752,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2946 113),(R (R Z4636 u48 48) u112 112)⟩,⟨⟨Z688,(R Z6076 u70 70),Z688,Z688⟩,⟨(R (R u38 Z1945 38) u54 54),(R (R Z7404 u85 85) u88 88),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,Z3200,(R (R Z4900 u48 48) u112 112)⟩,⟨⟨Z975,(R Z6398 u88 88),Z975,Z975⟩,⟨Z2180,(R Z7690 u94 94),Z2180,Z2180⟩,Z3451,Z5101⟩⟩,⟨⟨⟨Z141,(R (R (R Z5517 u48 48) u90 90) u112 112),Z141,Z141⟩,⟨Z1401,(R Z6768 u94 94),Z1401,Z1401⟩,(R u113 Z2633 113),Z3848⟩,⟨⟨(R u65 Z450 65),(R (R Z5858 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7086 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2997,(R Z4740 u76 76)⟩,⟨⟨(R u15 Z741 15),Z6144,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z2046 38),(R Z7511 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u127 Z3253 127),(R Z4926 u76 76)⟩,⟨⟨(R Z1048 u22 22),Z6460,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2240 u108 108),(R (R Z7731 u94 94) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3536,Z5146⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1429,(R Z6832 u94 94),Z1429,Z1429⟩,(R u113 Z2743 113),(R Z4061 u76 76)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5982,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u100 Z1799 100),(R Z7118 u94 94),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z3063 127),(R Z4799 u90 90)⟩,⟨⟨Z758,(R Z6252 u94 94),Z758,Z758⟩,⟨Z2130,(R Z7545 u88 88),Z2130,Z2130⟩,(R u63 Z3271 63),(R (R (R Z4987 u48 48) u76 76) u112 112)⟩,⟨⟨Z1202,(R Z6532 u94 94),Z1202,Z1202⟩,Z2343,Z3616,(R Z5223 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5420 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1301,Z6606,Z1301,Z1301⟩,(R (R Z2400 u102 102) u112 112),Z3686⟩,⟨⟨Z353,(R (R Z5734 u48 48) u112 112),Z353,Z353⟩,⟨Z1510,(R (R Z6960 u70 70) u94 94),Z1510,Z1510⟩,Z2866,(R Z4404 u90 90)⟩,⟨⟨(R u79 Z645 79),(R Z6038 u70 70),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1920 u102 102),(R (R Z7309 u88 88) u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3153 127),(R (R Z4855 u48 48) u112 112)⟩,⟨⟨Z948,(R (R Z6358 u88 88) u94 94),Z948,Z948⟩,⟨(R u44 Z2152 44),(R (R Z7640 u94 94) u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3357,(R Z5054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5494,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1388,(R Z6692 u116 116),Z1388,Z1388⟩,(R u113 Z2534 113),Z3793⟩,⟨⟨(R u1 Z408 1),(R (R Z5828 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1629,(R Z7018 u70 70),Z1629,Z1629⟩,(R u113 Z2955 113),(R (R Z4696 u48 48) u112 112)⟩,⟨⟨Z692,(R Z6098 u70 70),Z692,Z692⟩,⟨Z2002,(R (R Z7440 u85 85) u94 94),Z2002,Z2002⟩,(R u118 Z3211 118),(R Z4904 u76 76)⟩,⟨⟨Z980,(R Z6408 u94 94),Z980,Z980⟩,⟨(R Z2184 u108 108),(R Z7696 u94 94),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3458,(R Z5108 u90 90)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5535 u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1405,(R Z6796 u88 88),Z1405,Z1405⟩,(R Z2645 u116 116),Z3868⟩,⟨⟨Z471,Z5868,Z471,Z471⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7091 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z3016 u90 90) u114 114),(R Z4749 u76 76)⟩,⟨⟨(R u79 Z745 79),(R Z6158 u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z7515 u88 88) u94 94),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u127 Z3257 127),(R (R Z4952 u76 76) u90 90)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),Z6478,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨(R u44 Z2252 44),Z7765,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3564,Z5177⟩⟩,⟨⟨⟨(R u38 Z256 38),Z5636,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6865,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R Z4072 u76 76)⟩,⟨⟨(R u15 Z519 15),Z5990,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1845 100),(R Z7122 u94 94),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u44 Z3085 44),(R (R Z4809 u48 48) u112 112)⟩,⟨⟨(R u15 Z763 15),Z6264,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2135,(R Z7551 u88 88),Z2135,Z2135⟩,(R u127 Z3295 127),(R Z4996 u76 76)⟩,⟨⟨Z1259,Z6556,Z1259,Z1259⟩,Z2348,Z3632,(R (R Z5243 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5431,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1310 u18 18),(R Z6620 u116 116),(R Z1310 u18 18),(R Z1310 u18 18)⟩,(R u127 (R u79 Z2443 79) 127),Z3726⟩,⟨⟨Z366,(R (R Z5739 u48 48) u112 112),Z366,Z366⟩,⟨Z1519,(R Z6975 u70 70),Z1519,Z1519⟩,(R u118 Z2899 118),Z4440⟩,⟨⟨(R u79 Z656 79),(R Z6052 u70 70),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1928 38),Z7336,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u127 Z3164 127),(R (R Z4879 u48 48) u112 112)⟩,⟨⟨Z952,(R Z6368 u88 88),Z952,Z952⟩,⟨Z2156,Z7646,Z2156,Z2156⟩,Z3375,Z5062⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5501,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1393,(R (R Z6720 u70 70) u94 94),Z1393,Z1393⟩,(R u49 Z2543 49),Z3800⟩,⟨⟨(R u1 Z426 1),(R (R Z5839 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z7057 u94 94),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,Z2965,(R (R Z4720 u48 48) u112 112)⟩,⟨⟨Z697,Z6120,Z697,Z697⟩,⟨Z2010,(R Z7494 u88 88),Z2010,Z2010⟩,(R Z3226 u94 94),(R Z4913 u76 76)⟩,⟨⟨(R u82 Z998 82),Z6428,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2188 u108 108),(R Z7708 u94 94),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3465,Z5116⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R (R Z5562 u48 48) u90 90) u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1409,(R Z6802 u88 88),Z1409,Z1409⟩,(R Z2670 u36 36),Z3878⟩,⟨⟨Z481,Z5958,Z481,Z481⟩,⟨(R (R Z1763 u102 102) u114 114),Z7100,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u127 Z3045 127),(R (R Z4764 u48 48) u112 112)⟩,⟨⟨(R u79 Z749 79),(R Z6234 u85 85),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2107,(R (R Z7521 u88 88) u94 94),Z2107,Z2107⟩,(R u127 Z3261 127),(R (R (R Z4962 u48 48) u76 76) u112 112)⟩,⟨⟨Z1188,(R Z6494 u94 94),Z1188,Z1188⟩,Z2295,Z3574,(R (R Z5188 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5649 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1469,(R (R Z6890 u70 70) u94 94),Z1469,Z1469⟩,(R u63 Z2826 63),(R Z4092 u76 76)⟩,⟨⟨(R u79 Z555 79),Z5998,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z7131,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,Z3110,(R Z4814 u90 90)⟩,⟨⟨(R u79 Z787 79),Z6280,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 Z2140 44),Z7571,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3317,(R Z5009 u76 76)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),Z6568,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2358,Z3641,(R (R Z5264 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5299 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1289,Z6586,Z1289,Z1289⟩,Z2380,Z3651⟩,⟨⟨(R u79 Z335 79),Z5692,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1496 u94 94),(R (R (R Z6948 u70 70) u88 88) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u127 Z2846 127),(R (R Z4176 u48 48) u112 112)⟩,⟨⟨(R u44 Z580 44),Z6016,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u38 Z1873 38),Z7154,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R (R Z3123 u108 108) u116 116),(R (R (R Z4822 u48 48) u90 90) u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6302 u85 85),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2145,(R Z7584 u94 94),Z2145,Z2145⟩,Z3325,(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5461,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1364,(R Z6642 u116 116),Z1364,Z1364⟩,(R u49 Z2514 49),Z3763⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5749 u48 48) u112 112),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6985 u70 70) u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2932 49),(R (R Z4500 u48 48) u112 112)⟩,⟨⟨Z671,(R Z6064 u70 70),Z671,Z671⟩,⟨(R u38 Z1937 38),(R (R Z7350 u94 94) u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3196,(R (R Z4894 u48 48) u112 112)⟩,⟨⟨(R Z967 u81 81),(R Z6386 u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2171,Z7672,Z2171,Z2171⟩,Z3418,Z5091⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5507,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1398,Z6747,Z1398,Z1398⟩,(R u49 Z2598 49),Z3842⟩,⟨⟨(R u65 Z446 65),(R (R Z5853 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7083 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2989,(R Z4736 u76 76)⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z6136,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2030,(R Z7506 u88 88),Z2030,Z2030⟩,(R u127 Z3250 127),(R Z4922 u76 76)⟩,⟨⟨Z1037,Z6454,Z1037,Z1037⟩,⟨(R Z2236 u108 108),(R Z7719 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3519,Z5141⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z5577 u48 48) u90 90) u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1414,Z6828,Z1414,Z1414⟩,(R u118 (R u113 Z2731 113) 118),Z3885⟩,⟨⟨Z503,(R Z5976 u88 88),Z503,Z503⟩,⟨(R u100 Z1796 100),Z7111,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z3057 127),Z4773⟩,⟨⟨(R u79 Z754 79),Z6246,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2116,(R Z7539 u88 88),Z2116,Z2116⟩,(R u63 Z3266 63),(R (R Z4976 u76 76) u90 90)⟩,⟨⟨Z1199,(R Z6518 u94 94),Z1199,Z1199⟩,Z2328,Z3595,(R (R Z5218 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5309 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1295,Z6600,Z1295,Z1295⟩,(R (R Z2395 u102 102) u112 112),Z3680⟩,⟨⟨(R u79 Z344 79),(R (R Z5704 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1504,(R (R Z6955 u70 70) u88 88),Z1504,Z1504⟩,(R u127 Z2852 127),(R Z4372 u90 90)⟩,⟨⟨(R u15 Z621 15),Z6028,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1917,Z7169,Z1917,Z1917⟩,(R u63 Z3140 63),(R (R Z4845 u48 48) u112 112)⟩,⟨⟨Z922,(R Z6312 u85 85),Z922,Z922⟩,⟨(R u44 Z2149 44),(R Z7633 u94 94),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3352,(R (R (R Z5051 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5486,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1375,Z6670,Z1375,Z1375⟩,(R u113 Z2530 113),Z3771⟩,⟨⟨(R Z404 u88 88),(R (R Z5819 u48 48) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6991 u70 70) u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2947 113),Z4648⟩,⟨⟨Z689,(R Z6080 u70 70),Z689,Z689⟩,⟨(R (R u38 Z1950 38) u54 54),(R (R Z7423 u85 85) u94 94),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,(R Z3201 u54 54),Z4901⟩,⟨⟨Z976,(R Z6400 u88 88),Z976,Z976⟩,⟨Z2181,(R Z7691 u94 94),Z2181,Z2181⟩,Z3452,(R Z5102 u90 90)⟩⟩,⟨⟨⟨Z158,(R Z5519 u90 90),Z158,Z158⟩,⟨Z1402,(R Z6793 u88 88),Z1402,Z1402⟩,(R u113 Z2634 113),Z3854⟩,⟨⟨(R u65 Z452 65),(R (R Z5859 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7087 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3003,(R Z4744 u76 76)⟩,⟨⟨(R u79 Z742 79),Z6146,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z2062 100),(R (R Z7512 u88 88) u94 94),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u127 Z3254 127),(R (R (R Z4933 u48 48) u76 76) u112 112)⟩,⟨⟨Z1130,Z6462,Z1130,Z1130⟩,⟨Z2241,Z7755,Z2241,Z2241⟩,Z3553,(R (R Z5168 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5601,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1438,(R Z6835 u94 94),Z1438,Z1438⟩,(R u118 (R u86 Z2783 86) 118),(R (R Z4068 u76 76) u90 90)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5984,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u100 Z1800 100),(R Z7119 u94 94),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3068,Z4802⟩,⟨⟨(R u15 Z759 15),Z6254,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2131,(R Z7546 u88 88),Z2131,Z2131⟩,(R u63 Z3273 63),(R Z4989 u76 76)⟩,⟨⟨Z1235,Z6536,Z1235,Z1235⟩,Z2344,Z3618,(R Z5224 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5424 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1304,Z6608,Z1304,Z1304⟩,(R u63 (R u15 Z2417 15) 63),Z3697⟩,⟨⟨Z356,Z5735,Z356,Z356⟩,⟨Z1512,(R (R Z6971 u70 70) u94 94),Z1512,Z1512⟩,Z2878,(R (R (R Z4408 u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z646 79),(R Z6040 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1922 u102 102),(R Z7310 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3154 127),Z4856⟩,⟨⟨Z949,(R Z6362 u88 88),Z949,Z949⟩,⟨Z2153,(R Z7642 u94 94),Z2153,Z2153⟩,Z3359,Z5058⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5495 u48 48) u112 112),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1389,Z6700,Z1389,Z1389⟩,(R u113 Z2535 113),Z3794⟩,⟨⟨(R u1 Z411 1),(R (R Z5832 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1630,(R (R Z7031 u70 70) u116 116),Z1630,Z1630⟩,(R u113 Z2956 113),Z4708⟩,⟨⟨Z694,(R Z6100 u70 70),Z694,Z694⟩,⟨Z2004,(R Z7464 u85 85),Z2004,Z2004⟩,(R u118 Z3214 118),(R (R Z4907 u76 76) u90 90)⟩,⟨⟨Z987,Z6410,Z987,Z987⟩,⟨(R Z2185 u108 108),(R Z7697 u94 94),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3460,(R (R (R Z5111 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z5538 u48 48) u90 90) u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1406,(R Z6797 u88 88),Z1406,Z1406⟩,Z2665,Z3873⟩,⟨⟨Z472,(R (R Z5869 u48 48) u112 112),Z472,Z472⟩,⟨Z1712,(R Z7094 u88 88),Z1712,Z1712⟩,(R (R Z3017 u90 90) u114 114),(R Z4754 u90 90)⟩,⟨⟨(R u79 Z746 79),(R Z6160 u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2083,(R (R Z7516 u88 88) u94 94),Z2083,Z2083⟩,(R u127 Z3258 127),(R Z4955 u76 76)⟩,⟨⟨(R (R Z1179 u85 85) u88 88),(R Z6482 u116 116),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R u44 Z2258 44),(R Z7812 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3566,(R (R Z5179 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z5639 u48 48) u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1445 u76 76),Z6880,(R Z1445 u76 76),(R Z1445 u76 76)⟩,Z2806,(R Z4075 u76 76)⟩,⟨⟨(R u15 Z531 15),Z5992,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1848 100),(R Z7124 u94 94),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u44 Z3087 44),Z4810⟩,⟨⟨(R u15 Z764 15),Z6268,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2136,(R Z7563 u88 88),Z2136,Z2136⟩,(R u127 Z3297 127),(R (R (R Z4998 u48 48) u76 76) u112 112)⟩,⟨⟨Z1260,(R Z6558 u116 116),Z1260,Z1260⟩,(R u38 Z2353 38),Z3633,Z5245⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5450 u48 48) u112 112),Z35,Z35⟩,⟨Z1311,Z6628,Z1311,Z1311⟩,(R u127 (R u79 Z2446 79) 127),Z3729⟩,⟨⟨Z369,Z5740,Z369,Z369⟩,⟨Z1553,(R Z6978 u70 70),Z1553,Z1553⟩,(R (R Z2910 u88 88) u116 116),Z4448⟩,⟨⟨(R u79 Z657 79),(R Z6056 u70 70),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1929 38),(R Z7340 u116 116),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u127 Z3165 127),(R (R Z4885 u48 48) u112 112)⟩,⟨⟨Z953,(R Z6370 u88 88),Z953,Z953⟩,⟨Z2167,Z7648,Z2167,Z2167⟩,Z3392,(R (R Z5069 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5503 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1394,(R Z6727 u70 70),Z1394,Z1394⟩,(R u49 Z2544 49),Z3823⟩,⟨⟨(R u65 Z434 65),(R (R Z5843 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1654 u88 88) u94 94),Z7067,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,Z2978,Z4728⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z6122,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2024,(R (R Z7501 u88 88) u94 94),Z2024,Z2024⟩,(R u63 Z3239 63),(R Z4915 u76 76)⟩,⟨⟨(R u82 Z999 82),(R Z6438 u116 116),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2189,(R (R Z7709 u94 94) u116 116),Z2189,Z2189⟩,Z3498,(R (R Z5123 u48 48) u112 112)⟩⟩,⟨⟨⟨Z179,(R (R (R Z5568 u48 48) u90 90) u112 112),Z179,Z179⟩,⟨Z1410,(R Z6818 u94 94),Z1410,Z1410⟩,(R Z2671 u36 36),Z3879⟩,⟨⟨Z483,Z5960,Z483,Z483⟩,⟨Z1765,Z7103,Z1765,Z1765⟩,(R u127 Z3049 127),Z4765⟩,⟨⟨(R u79 Z750 79),(R Z6238 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2110,(R Z7523 u88 88),Z2110,Z2110⟩,(R u127 Z3262 127),(R Z4963 u76 76)⟩,⟨⟨Z1189,(R Z6496 u94 94),Z1189,Z1189⟩,Z2300,Z3578,(R (R Z5189 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5656,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1470,(R Z6900 u70 70),Z1470,Z1470⟩,(R u127 Z2834 127),(R Z4097 u76 76)⟩,⟨⟨(R u79 Z556 79),Z6000,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z7133,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,(R (R Z3118 u108 108) u116 116),(R Z4815 u90 90)⟩,⟨⟨(R u79 Z792 79),(R Z6282 u116 116),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2141,Z7577,Z2141,Z2141⟩,Z3318,(R Z5010 u76 76)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),Z6570,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u38 Z2365 38),Z3642,Z5265⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18791 ok18791)
