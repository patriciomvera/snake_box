import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s26339 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527082313574408159256) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 1004396185324437524) (lf 4362346513) (lf 4362346513)) (node (lf 44535120453641) (lf 6789203551122010554406) (lf 44535120453641) (lf 44535120453641)) (lf 16712122552)) (node (node (lf 7379382255801213173892) (lf 837769590141796392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053937981793255562) (lf 105015306682418) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998018190) (lf 101161244426296) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3162407)) (node (node (lf 10805715085) (lf 9150566940944269787182) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 14966128720) (lf 101717107957927) (lf 101717107957927)) (lf 778331) (lf 3309929)) (node (node (lf 101715094462613) (lf 1008926177123582030) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581237) (lf 747674509326467084) (lf 1581237) (lf 1581237)) (lf 15772246187) (lf 123157383241780))) (node (node (node (lf 7158066364012550996100) (lf 1008918476918194200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778363945) (lf 1004396186532397094) (lf 6778363945) (lf 6778363945)) (node (lf 110514207752328) (lf 6789203553321033809962) (lf 110514207752328) (lf 110514207752328)) (lf 8658034801)) (node (node (lf 11476885643) (lf 1117002666804314152) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 101161445818424) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 107758314192964) (lf 63228026216531) (lf 63228026216531)) (lf 3522871)) (node (node (lf 12013723795) (lf 1080987067951743028) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 14966227048) (lf 31339772813337) (lf 31339772813337)) (lf 942147) (lf 3449251)) (node (node (lf 10537361555) (lf 860278797419986952) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 828739305035202572) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16175194287) (lf 9150287701274697891856))) (node (node (node (lf 13221666949) (lf 123155771654172) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192706764806) (lf 105014501277734) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 120410416439435) (lf 93465468436522) (lf 120410416439435) (lf 120410416439435)) (lf 3293449)) (node (node (lf 112709673787525) (lf 918829986595848236) (lf 112709673787525) (lf 112709673787525)) (node (lf 63225878454323) (lf 107764958036036) (lf 63225878454323) (lf 63225878454323)) (node (lf 14094467220) (lf 7785480280) (lf 14094467220) (lf 14094467220)) (lf 3342661)) (node (node (lf 99516339658901) (lf 7527172407557188288576) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524816023577) (lf 7231889363602151653384) (lf 66524816023577) (lf 66524816023577)) (lf 7852597349) (lf 878307490654584856)) (node (node (lf 88521223348365) (lf 1004418174752014344) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 76973599424524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990771) (lf 9150503874056812068880))) (node (node (node (lf 22541666230281) (lf 109955994976296) (lf 22541666230281) (lf 22541666230281)) (node (lf 7046766601) (lf 122606955724842) (lf 7046766601) (lf 7046766601)) (node (lf 51132458639373) (lf 7305793459875714990136) (lf 51132458639373) (lf 51132458639373)) (lf 3490073)) (node (node (lf 13892706443) (lf 963882476215304236) (lf 13892706443) (lf 13892706443)) (node (lf 3557187605) (lf 122608835002438) (lf 3557187605) (lf 3557187605)) (lf 66526426882121) (lf 3359063)) (node (node (lf 14429642899) (lf 1008923977697640520) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 74772696924168) (lf 1531963) (lf 1531963)) (lf 1108016365720617126) (lf 15033720872)) (node (node (lf 1269911) (lf 1004410478438940684) (lf 1269911) (lf 1269911)) (node (lf 127007486189767) (lf 828743703081713684) (lf 127007486189767) (lf 127007486189767)) (lf 16712130775) (lf 123155503185944)))) (node (node (node (node (lf 9518817189505810874372) (lf 7084369463003828371480) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 10805780625) (lf 1004411578487455764) (lf 10805780625) (lf 10805780625)) (node (lf 57729796874309) (lf 7453313359374526644262) (lf 57729796874309) (lf 57729796874309)) (lf 8255135803)) (node (node (lf 900803498022609028) (lf 1116992771199516712) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 164929764409356) (lf 97864320278578) (lf 164929764409356) (lf 164929764409356)) (node (lf 44535523155985) (lf 101161244491832) (lf 44535523155985) (lf 44535523155985)) (lf 3162411)) (node (node (lf 1543675923) (lf 1008906384169156660) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 122609640112210) (lf 135802102669463) (lf 135802102669463)) (lf 1827035) (lf 3441009)) (node (node (lf 101715094446217) (lf 1008926177660452950) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 6789167508031340363788) (lf 1564735) (lf 1564735)) (lf 16175112397) (lf 1116999922857476160))) (node (node (node (lf 4630585349) (lf 1008926173499703320) (lf 4630585349) (lf 4630585349)) (node (lf 1315106070263595048) (lf 1004403883113906214) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 13490487432) (lf 7453313361573549899818) (lf 13490487432) (lf 13490487432)) (lf 3187075)) (node (node (lf 1155085) (lf 1117004865827602472) (lf 1155085) (lf 1155085)) (node (lf 16174669969) (lf 105015709335608) (lf 16174669969) (lf 16174669969)) (node (lf 14698602707) (lf 108858631127110) (lf 14698602707) (lf 14698602707)) (lf 3375425)) (node (node (lf 14161436819) (lf 9150449851752004452406) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 630578719991365640) (lf 66524816023607) (lf 66524816023607)) (lf 1990885) (lf 3219847)) (node (node (lf 12550627475) (lf 860285394489851912) (lf 12550627475) (lf 12550627475)) (node (lf 12953526433) (lf 882782498953134092) (lf 12953526433) (lf 12953526433)) (lf 16040911023) (lf 123154966315024))) (node (node (node (lf 4765048839) (lf 1008916278163341340) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652258) (lf 105014501474342) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058123378647646346) (lf 828760193340211250) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3293453)) (node (node (lf 918820095555379338) (lf 837769590141796396) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 100617462112403) (lf 122608700686404) (lf 100617462112403) (lf 100617462112403)) (lf 48934106587207) (lf 3260743)) (node (node (lf 10537312389) (lf 1008919579114192960) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297269) (lf 801715508247674888) (lf 136901614297269) (lf 136901614297269)) (lf 958565) (lf 89620666974236)) (node (node (lf 720662262378037388) (lf 105012488110088) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713432342661) (lf 6789167512429386874900) (lf 112713432342661) (lf 112713432342661)) (lf 16577880275) (lf 1117015862554853392))) (node (node (node (lf 79791760605864921497911300) (lf 136347495268392) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 25841543503883) (lf 122606955954218) (lf 25841543503883) (lf 25841543503883)) (node (lf 13758931085) (lf 882806688208945208) (lf 13758931085) (lf 13758931085)) (lf 3473693)) (node (node (lf 1187857) (lf 123159127375916) (lf 1187857) (lf 1187857)) (node (lf 7852204085) (lf 111063492919370) (lf 7852204085) (lf 7852204085)) (lf 1794139) (lf 3490139)) (node (node (lf 7896026202252887867526) (lf 1117015866312949832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824107) (lf 74773770764296) (lf 12550824107) (lf 12550824107)) (lf 66527500509225) (lf 98966985670700)) (node (node (lf 1237135) (lf 1004413776973873164) (lf 1237135) (lf 1237135)) (node (lf 8486466157489772093634) (lf 909808496374530068) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16577781975) (lf 819738698689380376)))) (node (node (node (node (lf 1335429) (lf 9150404799263056248856) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 1004418175557320724) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 828753597881057318) (lf 57729259970569) (lf 57729259970569)) (lf 974959)) (node (node (lf 5033271307) (lf 900825483422728232) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 1004411580903374904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843418185) (lf 101162855235640) (lf 62127843418185) (lf 62127843418185)) (lf 3457325)) (node (node (lf 3422740499) (lf 1008911881727377460) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 14966030424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101313184) (lf 3539313)) (node (node (lf 828750302635278484) (lf 1080987070501879898) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516143) (lf 801717707270930444) (lf 516143) (lf 516143)) (lf 1957999) (lf 1080976071694614604))) (node (node (node (lf 172037) (lf 900805692213231644) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 909832139229970470) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 828755796904312874) (lf 58829979623499) (lf 58829979623499)) (lf 3285391)) (node (node (lf 42334217805837) (lf 123159932780584) (lf 42334217805837) (lf 42334217805837)) (node (lf 16107552912) (lf 891820491177246788) (lf 16107552912) (lf 16107552912)) (node (lf 14698569875) (lf 111057654382666) (lf 14698569875) (lf 14698569875)) (lf 3506497)) (node (node (lf 10182836931263069331474) (lf 9150485880549023481910) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953542185) (lf 666607519426314248) (lf 35737953542185) (lf 35737953542185)) (lf 1990887) (lf 10939293740)) (node (node (lf 14698373275) (lf 882810539452432392) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 909804095912099852) (lf 680003) (lf 680003)) (lf 70926084153425) (lf 1116971880478507024))) (node (node (node (lf 13355786375) (lf 1008923974744850460) (lf 13355786375) (lf 13355786375)) (node (lf 3825541159) (lf 1004403883382341674) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140427) (lf 882803391284674610) (lf 51132727140427) (lf 51132727140427)) (lf 3178773)) (node (node (lf 3154255887) (lf 1116992771199516716) (lf 3154255887) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 108864469598278) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 135804116164807) (lf 3195211)) (node (node (lf 3691192343) (lf 1117015865776078912) (lf 3691192343) (lf 3691192343)) (node (lf 136901614280857) (lf 828737105206640648) (lf 136901614280857) (lf 136901614280857)) (lf 7047274567) (lf 10939105320)) (node (node (lf 221199) (lf 1004384090159480844) (lf 221199) (lf 221199)) (node (lf 13758931077) (lf 801722102901522452) (lf 13758931077) (lf 13758931077)) (lf 13724918087124272316468) (lf 783709901133512728))) (node (node (node (lf 84122371432583) (lf 1116988373152940072) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994520702001000833034) (lf 1004410480989077554) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 61028331806795) (lf 891813887195267128) (lf 61028331806795) (lf 61028331806795)) (lf 3490079)) (node (node (lf 10035172900632860393480) (lf 6715425586424339398702) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101716973740181) (lf 122609103339594) (lf 101716973740181) (lf 101716973740181)) (lf 120410684874907) (lf 3162467)) (node (node (lf 48932092846101) (lf 9150548943038434689100) (lf 48932092846101) (lf 48932092846101)) (node (lf 855786745484361882) (lf 6789068428839538032652) (lf 855786745484361882) (lf 855786745484361882)) (lf 108807751488355205353373736) (lf 102265520603180)) (node (node (lf 1826959) (lf 105012756414476) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 81371645804564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2039929) (lf 123155503218712)))) (node (node (node (node (lf 1335431) (lf 9150449835259330035736) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 122605479460884) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 91265639776294) (lf 57730333745161) (lf 57730333745161)) (lf 2023615)) (node (node (lf 11476770955) (lf 918844280247222312) (lf 11476770955) (lf 11476770955)) (node (lf 11745452175) (lf 122607895183416) (lf 11745452175) (lf 11745452175)) (node (lf 12396576851988690042896) (lf 909834882237677636) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3359031)) (node (node (lf 10134659219) (lf 1008918478797242420) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 14966227032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 876647) (lf 3342709)) (node (node (lf 1269787) (lf 860264503768612872) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 828739302619283468) (lf 1564847) (lf 1564847)) (lf 7449731119) (lf 684626311150501904))) (node (node (node (lf 10000343173) (lf 123155771621404) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 945860936248999974) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416455883) (lf 93464394596394) (lf 120410416455883) (lf 120410416455883)) (lf 3350935)) (node (node (lf 86321394720907) (lf 1117024657037197352) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 107764957970500) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 7785349200) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3195205)) (node (node (lf 86321931657363) (lf 1080987068085960758) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524279119913) (lf 747672310840082440) (lf 66524279119913) (lf 66524279119913)) (lf 1925283) (lf 89620398538776)) (node (node (lf 51129237020685) (lf 909832137216704520) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 76971988615180) (lf 1728707) (lf 1728707)) (lf 1657395039200723024) (lf 7527172381168909221904))) (node (node (node (lf 13355901063) (lf 98959536521256) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 1004411579963850794) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688525) (lf 97863514914866) (lf 51132458688525) (lf 51132458688525)) (lf 3326229)) (node (node (lf 9731956871) (lf 927851479636181036) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 122608834773062) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 999917328870719638) (lf 3211601)) (node (node (lf 10268893319) (lf 1008918480139419720) (lf 10268893319) (lf 10268893319)) (node (lf 9150449853405433594008) (lf 882780300735184904) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16040911015) (lf 105564055535656)) (node (node (lf 1319063) (lf 1004400582834143244) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 7453313349478921994260) (lf 47834058006599) (lf 47834058006599)) (lf 8121147447) (lf 864774695634141208))) (node (node (node (lf 110510650499205) (lf 900818886352863272) (lf 110510650499205) (lf 110510650499205)) (node (lf 129205167055019) (lf 122607492530226) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 909828285973217336) (lf 113813078204559) (lf 113813078204559)) (lf 3227941)) (node (node (lf 9731956877) (lf 7527172397661583638574) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 14965997648) (lf 1499191) (lf 1499191)) (lf 122060489179290) (lf 3342691)) (node (node (lf 84628054252196339615170568) (lf 1117015866581385292) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550840477) (lf 666609718449569804) (lf 12550840477) (lf 12550840477)) (lf 1925323) (lf 15033720876)) (node (node (lf 2214830097) (lf 122604942589964) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 6789167522324991524902) (lf 57729259987013) (lf 57729259987013)) (lf 66527500640313) (lf 6715425574329711493144))))) (node (node (node (node (node (lf 155653) (lf 1008905282778464280) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 1004400583371014164) (lf 10805813401) (lf 10805813401)) (node (lf 57730333745223) (lf 801732000922091558) (lf 57730333745223) (lf 57730333745223)) (lf 16712122552)) (node (node (lf 900799099506311300) (lf 864791188308672552) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053944578863022218) (lf 122607492726834) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 101162049732664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3211559)) (node (node (lf 10805715081) (lf 6863008549512073887796) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 12818743376) (lf 101717107957911) (lf 101717107957911)) (lf 778327) (lf 3342697)) (node (node (lf 101715094462601) (lf 9150566958536455831630) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581213) (lf 747674509863337996) (lf 1581213) (lf 1581213)) (lf 1974507) (lf 123157517459510))) (node (node (node (lf 872488965) (lf 9150503878454858579992) (lf 872488965) (lf 872488965)) (node (lf 3557105669) (lf 860285396503117862) (lf 3557105669) (lf 3557105669)) (node (lf 110514207752328) (lf 801734199945347114) (lf 110514207752328) (lf 110514207752328)) (lf 8658034753)) (node (node (lf 13624369291) (lf 927853678659469352) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 122607895248952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 107759119499332) (lf 50033618214931) (lf 50033618214931)) (lf 3359035)) (node (node (lf 14161207443) (lf 1117015864970772532) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 5460866824533992112136) (lf 66524279136309) (lf 66524279136309)) (lf 13060808272824844976194) (lf 3506553)) (node (node (lf 10537361547) (lf 1004393985495842824) (lf 10537361547) (lf 10537361547)) (node (lf 1441222253865320480) (lf 7453367388276404027404) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16040943823) (lf 79167790317584))) (node (node (node (lf 1105927) (lf 1008905283046899740) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 122606687322150) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478226456770) (lf 7231952437086679138354) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 3326217)) (node (node (lf 112710479126669) (lf 819754091852234796) (lf 112710479126669) (lf 112710479126669)) (node (lf 32439284424723) (lf 122608700555332) (lf 32439284424723) (lf 32439284424723)) (lf 14094467220) (lf 3162439)) (node (node (lf 10537345173) (lf 1008916280579260480) (lf 10537345173) (lf 10537345173)) (node (lf 66524279021593) (lf 765686708812726280) (lf 66524279021593) (lf 66524279021593)) (lf 7047258181) (lf 900809545872900120)) (node (node (lf 10805813397) (lf 105012487979016) (lf 10805813397) (lf 10805813397)) (node (lf 11953940559313576148996) (lf 6272640663966070390804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7852679251) (lf 1008919575892967440))) (node (node (node (lf 40133852274697) (lf 112155286667304) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999369) (lf 122606955757610) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980293) (lf 7453367412465659838520) (lf 13758980293) (lf 13758980293)) (lf 3522841)) (node (node (lf 11745222791) (lf 123158993141804) (lf 11745222791) (lf 11745222791)) (node (lf 7852171315) (lf 111063492853834) (lf 7852171315) (lf 7852171315)) (lf 48934106505241) (lf 3424599)) (node (node (lf 12282159239) (lf 9150548940839411433544) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 74773770665992) (lf 32439015923739) (lf 32439015923739)) (lf 66528037642313) (lf 136350381572136)) (node (node (lf 1269903) (lf 891817738975625228) (lf 1269903) (lf 1269903)) (node (lf 113812943986823) (lf 882786898610257940) (lf 113812943986823) (lf 113812943986823)) (lf 16712130743) (lf 1080947480969150488)))) (node (node (node (node (lf 1106053) (lf 7379517368183718068248) (lf 1106053) (lf 1106053)) (node (lf 12953329817) (lf 1004413777510744084) (lf 12953329817) (lf 12953329817)) (node (lf 44535120437257) (lf 828753596270444582) (lf 44535120437257) (lf 44535120437257)) (lf 1056891)) (node (node (lf 1138699) (lf 900822184887795752) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 122607492825138) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 101162049798200) (lf 62127843434569) (lf 62127843434569)) (lf 3195179)) (node (node (lf 1812111379) (lf 9150404814656219037748) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 122609640210514) (lf 100617327796375) (lf 100617327796375)) (lf 1827031) (lf 3457393)) (node (node (lf 101715631349897) (lf 9150566962934502342742) (lf 101715631349897) (lf 101715631349897)) (node (lf 532543) (lf 765688909446594572) (lf 532543) (lf 532543)) (lf 1974477) (lf 123158725419080))) (node (node (node (lf 1409392645) (lf 1080987066072694808) (lf 1409392645) (lf 1409392645)) (node (lf 1315106069726691332) (lf 882810541465698342) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1663051) (lf 828755795293700138) (lf 1663051) (lf 1663051)) (lf 3195139)) (node (node (lf 24740957921293) (lf 123159127375912) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174817425) (lf 122607895380024) (lf 16174817425) (lf 16174817425)) (node (lf 16309215443) (lf 108858631192646) (lf 16309215443) (lf 16309215443)) (lf 3408193)) (node (node (lf 1220629) (lf 7527172402059630149686) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 630578720528236552) (lf 31339772715033) (lf 31339772715033)) (lf 1876163) (lf 3416479)) (node (node (lf 14698111123) (lf 1004400582565707784) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 882782499758440460) (lf 565315) (lf 565315)) (lf 16040714415) (lf 1116971880478474256))) (node (node (node (lf 9597689991) (lf 9150485866255372320796) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 122606687518758) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 828760193877082162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3326221)) (node (node (lf 918820095354028164) (lf 864791188308672556) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133602945179827) (lf 107764958265412) (lf 133602945179827) (lf 133602945179827)) (lf 103366625961301253300994070) (lf 3342663)) (node (node (lf 12147990677) (lf 1008923977160769600) (lf 12147990677) (lf 12147990677)) (node (lf 106115288719513) (lf 7231952413996934955016) (lf 106115288719513) (lf 106115288719513)) (lf 827461) (lf 89620667007004)) (node (node (lf 270363) (lf 122604674154504) (lf 270363) (lf 270363)) (node (lf 15369576645) (lf 765693307493105684) (lf 15369576645) (lf 15369576645)) (lf 16577880243) (lf 702645107438092312))) (node (node (node (lf 79791760605869319544422404) (lf 864786790262095912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 58827026571307) (lf 860288695843356722) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713499443340) (lf 882806689014251576) (lf 112713499443340) (lf 112713499443340)) (lf 3490077)) (node (node (lf 9346855575561) (lf 123159664312364) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 122609103208522) (lf 64325255864341) (lf 64325255864341)) (lf 51133398278219) (lf 3195229)) (node (node (lf 1253401) (lf 1008919579919499340) (lf 1253401) (lf 1253401)) (node (lf 12550824091) (lf 74774576168968) (lf 12550824091) (lf 12550824091)) (lf 108807456308923179341512744) (lf 98960543219756)) (node (node (lf 1564823) (lf 105012756348940) (lf 1564823) (lf 1564823)) (node (lf 7896134315035445444742) (lf 81370840432660) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16577781943) (lf 864774695634173976)))) (node (node (node (node (lf 1597573) (lf 7379562404179991855128) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 105013293285396) (lf 15101075617) (lf 15101075617)) (node (lf 57730333810761) (lf 828753598686363686) (lf 57730333810761) (lf 57730333810761)) (lf 115457138689183988937637950)) (node (node (lf 5033517067) (lf 123158187737128) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 909832140437930040) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388905489) (lf 891820483728162884) (lf 44535388905489) (lf 44535388905489)) (lf 3359023)) (node (node (lf 3422773267) (lf 9150449850652492824628) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 12818645080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101313184) (lf 3178869)) (node (node (lf 828746454143238280) (lf 1117015867520909402) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581247) (lf 7231952416195958210572) (lf 1581247) (lf 1581247)) (lf 7584211047) (lf 123159128072270))) (node (node (node (lf 4630683653) (lf 918820090991149084) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 1004413778718703654) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 828755797709619242) (lf 58829979639883) (lf 58829979639883)) (lf 3293443)) (node (node (lf 81000833945388945089052676) (lf 1117012562409111592) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131954281660560) (lf 1004411581708681284) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309182611) (lf 111057654448202) (lf 16309182611) (lf 16309182611)) (lf 3522881)) (node (node (lf 10182836929063844724740) (lf 1008918478931460150) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953542169) (lf 6272640657369000624136) (lf 35737953542169) (lf 35737953542169)) (lf 1892547) (lf 89619861667856)) (node (node (lf 8043618171440365453450) (lf 1004410478170505224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 909804096717406220) (lf 1614019) (lf 1614019)) (lf 13577380161132323209296) (lf 7527082309176361648144))) (node (node (node (lf 11208351879) (lf 1080987066341130268) (lf 11208351879) (lf 11208351879)) (node (lf 2751782921) (lf 882810541734133802) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921869) (lf 891810590539431986) (lf 44535388921869) (lf 44535388921869)) (lf 3227925)) (node (node (lf 5301739535) (lf 918839882200645676) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 122608834707526) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 118211661586583) (lf 3293515)) (node (node (lf 5838675991) (lf 9150666030031676768320) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184537) (lf 7305793433487435923464) (lf 136902151184537) (lf 136902151184537)) (lf 7047274535) (lf 98966985670696)) (node (node (lf 188431) (lf 860278797688422412) (lf 188431) (lf 188431)) (node (lf 15369543813) (lf 801722103438393364) (lf 15369543813) (lf 15369543813)) (lf 1675403390463279156) (lf 810731499300388888))) (node (node (node (lf 110510650499207) (lf 819754091852234792) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736874783114616842) (lf 891817741525762098) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 43435743043599) (lf 891813888269008952) (lf 43435743043599) (lf 43435743043599)) (lf 3522847)) (node (node (lf 10035389081661512728588) (lf 1008905284254859310) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12148170901) (lf 122609103437898) (lf 12148170901) (lf 12148170901)) (lf 122060489244874) (lf 3195235)) (node (node (lf 48932092846089) (lf 1008926176989364300) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953542837) (lf 666609716033650700) (lf 12953542837) (lf 12953542837)) (lf 1925227) (lf 105564055535660)) (node (node (lf 8191210140627507527822) (lf 122604942458892) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646665) (lf 81371645837332) (lf 1646665) (lf 1646665)) (lf 66528306077785) (lf 1116976278525018136)))) (node (node (node (node (lf 1204363) (lf 7527172385566955733016) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 105013293514772) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877768) (lf 91266445082662) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1958111)) (node (node (lf 13624254603) (lf 927851479636181032) (lf 13624254603) (lf 13624254603)) (node (lf 16040452267) (lf 945860937456959544) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 909834883042984004) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3408183)) (node (node (lf 10403094675) (lf 1008919578308886580) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 14966128732) (lf 1515577) (lf 1515577)) (lf 942183) (lf 3252619)) (node (node (lf 3959660571) (lf 1004379691844468744) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 828739303156154380) (lf 1581121) (lf 1581121)) (lf 16175194347) (lf 702640709391581200))) (node (node (node (lf 13221568645) (lf 1116978477548240924) (lf 13221568645) (lf 13221568645)) (node (lf 56628540137479) (lf 1004418176765280294) (lf 56628540137479) (lf 56628540137479)) (node (lf 129206509478091) (lf 93465468338218) (lf 129206509478091) (lf 129206509478091)) (lf 3383707)) (node (node (lf 112709673787531) (lf 810743593928343596) (lf 112709673787531) (lf 112709673787531)) (node (lf 32439284441139) (lf 122608700489796) (lf 32439284441139) (lf 32439284441139)) (node (lf 14161584277) (lf 6980075600) (lf 14161584277) (lf 14161584277)) (lf 3227973)) (node (node (lf 10268876947) (lf 9150449853951027707962) (lf 10268876947) (lf 10268876947)) (node (lf 66524279119897) (lf 747672311108517896) (lf 66524279119897) (lf 66524279119897)) (lf 1990819) (lf 107212584583192)) (node (node (lf 10477894764999764770828) (lf 1004413776705437704) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1613893) (lf 76972793921548) (lf 1613893) (lf 1613893)) (lf 13577380161132323209296) (lf 1008916277358034960))) (node (node (node (lf 13356032135) (lf 100059182366760) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 105014769614890) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132727140421) (lf 97864320221234) (lf 51132727140421) (lf 51132727140421)) (lf 3375385)) (node (node (lf 11745239183) (lf 123158724673580) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 122608834805830) (lf 1482805) (lf 1482805)) (lf 1108007568553951382) (lf 3244369)) (node (node (lf 12282175639) (lf 8855355999663247949896) (lf 12282175639) (lf 12282175639)) (node (lf 1116994424628740248) (lf 891787498379329544) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 16577781959) (lf 107215269134376)) (node (node (lf 1319055) (lf 860288693293219852) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 828743700665794580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7986667575) (lf 900803493189976088))) (node (node (node (lf 110511187370117) (lf 918833285130780712) (lf 110511187370117) (lf 110511187370117)) (node (lf 129205167022219) (lf 105015306551346) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998051014) (lf 909828286778523704) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3260709)) (node (node (lf 9731956873) (lf 8855337970971087274030) (lf 9731956873) (lf 9731956873)) (node (lf 31339772796967) (lf 12818546768) (lf 31339772796967) (lf 31339772796967)) (lf 51133398229021) (lf 3178857)) (node (node (lf 84628054252200188107210760) (lf 9150666036628746534988) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1532085) (lf 6272640659568023879692) (lf 1532085) (lf 1532085)) (lf 1925291) (lf 131952334995500)) (node (node (lf 4362346525) (lf 122604942688268) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 765703202292449318) (lf 40136939708425) (lf 40136939708425)) (lf 113643749955258445950812216) (lf 6862999526919656341528))))) (node (node (node (node (node (lf 155655) (lf 8855247886883911794712) (lf 155655) (lf 155655)) (node (lf 10805813393) (lf 882810540257738772) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 7231952430489609371686) (lf 57729259986953) (lf 57729259986953)) (lf 16712122552)) (node (node (lf 900803497552822404) (lf 900819985864507432) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8633913991695749628042) (lf 97864320016434) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523156041) (lf 101162855039032) (lf 44535523156041) (lf 44535523156041)) (lf 3309863)) (node (node (lf 720655664502898824) (lf 7084369478396991160372) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 14966227024) (lf 101717107859607) (lf 101717107859607)) (lf 778319) (lf 3285391)) (node (node (lf 88520954912905) (lf 1080987069696573518) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482909) (lf 747674510937079820) (lf 1482909) (lf 1482909)) (lf 1925325) (lf 123157785894970))) (node (node (node (lf 1409359877) (lf 1008919576429838360) (lf 1409359877) (lf 1409359877)) (node (lf 6778429481) (lf 1004400584578973734) (lf 6778429481) (lf 6778429481)) (node (lf 110514207752328) (lf 7231952432688632627242) (lf 110514207752328) (lf 110514207752328)) (lf 8657969217)) (node (node (lf 13624500363) (lf 123158993141800) (lf 13624500363) (lf 13624500363)) (node (lf 12953444497) (lf 105015709237304) (lf 12953444497) (lf 12953444497)) (node (lf 12470512451469747699730) (lf 107759119564868) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3391803)) (node (node (lf 12013756563) (lf 7379562420672666271798) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 6124949611188743929864) (lf 35737953558569) (lf 35737953558569)) (lf 1892581) (lf 3539321)) (node (node (lf 12550643867) (lf 860280996443275272) (lf 12550643867) (lf 12550643867)) (node (lf 1581241) (lf 882782498147827724) (lf 1581241) (lf 1581241)) (lf 16040943791) (lf 900799095143464976))) (node (node (node (lf 2617319431) (lf 1008911880116764700) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 105014501376038) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 7305739413381651562546) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3178765)) (node (node (lf 702640716170477700) (lf 864790088797028396) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920813158069854226) (lf 122608700588100) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1605780) (lf 3211591)) (node (node (lf 10268876933) (lf 9150485886046581620800) (lf 10268876933) (lf 10268876933)) (node (lf 106115288719541) (lf 765686709349597192) (lf 106115288719541) (lf 106115288719541)) (lf 860261) (lf 123156242300952)) (node (node (lf 10805813389) (lf 122604674023432) (lf 10805813389) (lf 10805813389)) (node (lf 11953940561512599404548) (lf 747678907372978196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7852679219) (lf 1008923973939544080))) (node (node (node (lf 40134926016521) (lf 15032746024) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 105014769811498) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 882806687403638840) (lf 112713566560397) (lf 112713566560397)) (lf 3375389)) (node (node (lf 13892706439) (lf 1080976068271767596) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 122609103142986) (lf 64324987412501) (lf 64324987412501)) (lf 66526426882073) (lf 3490135)) (node (node (lf 14429642887) (lf 1008926176720928840) (lf 14429642887) (lf 14429642887)) (node (lf 11584834533905444192282) (lf 74773770731528) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 66528037642281) (lf 136347495456808)) (node (node (lf 1564827) (lf 1004411577950584844) (lf 1564827) (lf 1564827)) (node (lf 127008023060679) (lf 891794097059708948) (lf 127008023060679) (lf 127008023060679)) (lf 16577880279) (lf 1116976278524985368)))) (node (node (node (node (lf 1138821) (lf 7527091320773662916632) (lf 1138821) (lf 1138821)) (node (lf 15100813465) (lf 105013293219860) (lf 15100813465) (lf 15100813465)) (node (lf 57730333745221) (lf 828753596807315494) (lf 57730333745221) (lf 57730333745221)) (lf 1056887)) (node (node (lf 1812045835) (lf 123157785034792) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 882810542673657912) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523123217) (lf 101162855104568) (lf 44535523123217) (lf 44535523123217)) (lf 3309867)) (node (node (lf 3422724115) (lf 1008908583192444980) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 122609640308818) (lf 135801968418983) (lf 135801968418983)) (lf 1827023) (lf 3482023)) (node (node (lf 6789122479188201341064) (lf 1080987070233444438) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516155) (lf 6789203536828359393292) (lf 516155) (lf 516155)) (lf 1876173) (lf 1117002669690388552))) (node (node (node (lf 106501) (lf 1117015863091724312) (lf 106501) (lf 106501)) (node (lf 1315106070263562244) (lf 1004410480183771174) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 50033081294923) (lf 828755795830571050) (lf 50033081294923) (lf 50033081294923)) (lf 3219847)) (node (node (lf 42333143965709) (lf 123159664312360) (lf 42333143965709) (lf 42333143965709)) (node (lf 12886327440) (lf 105015709433912) (lf 12886327440) (lf 12886327440)) (node (lf 14430134419) (lf 108858631225414) (lf 14430134419) (lf 14430134419)) (lf 3440961)) (node (node (lf 29139004497941) (lf 1008916279908171830) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136297) (lf 630578721601978376) (lf 66524279136297) (lf 66524279136297)) (lf 1876131) (lf 3359103)) (node (node (lf 12550627467) (lf 860288693024784392) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 891789697402585100) (lf 581699) (lf 581699)) (lf 8855513644349823500462) (lf 900799095143497744))) (node (node (node (lf 10134560903) (lf 1008918477186629660) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 860285396771553322) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 828760194950823986) (lf 1679437) (lf 1679437)) (lf 3457297)) (node (node (lf 918820095555379332) (lf 918834384642424876) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133603213615283) (lf 122608700784708) (lf 133603213615283) (lf 133603213615283)) (lf 103367511432038939215151126) (lf 3490121)) (node (node (lf 6641530511650192507012) (lf 1008926176184057920) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 136902151184567) (lf 828737103596027912) (lf 136902151184567) (lf 136902151184567)) (lf 1876165) (lf 819744752848519196)) (node (node (lf 270359) (lf 105012488208392) (lf 270359) (lf 270359)) (node (lf 13490495621) (lf 765693308298412052) (lf 13490495621) (lf 13490495621)) (lf 16309182643) (lf 1008892088638734360))) (node (node (node (lf 79791760605869320014209030) (lf 900815587817930792) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 32438747488267) (lf 1004403883919212594) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 882806689819557944) (lf 1695823) (lf 1695823)) (lf 3359007)) (node (node (lf 18143082815497) (lf 131956428636204) (lf 18143082815497) (lf 18143082815497)) (node (lf 7852171285) (lf 122609103241290) (lf 7852171285) (lf 7852171285)) (lf 67626206978123) (lf 3318163)) (node (node (lf 31337759285257) (lf 9150512914241415659596) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550758555) (lf 6124985642184786214924) (lf 12550758555) (lf 12550758555)) (lf 108807751456828358694338600) (lf 100066497314860)) (node (node (lf 1826967) (lf 122604942393356) (lf 1826967) (lf 1826967)) (node (lf 8486430125394151096454) (lf 81371645739028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577650871) (lf 900803493190008856)))) (node (node (node (node (lf 1138823) (lf 1008911879848329240) (lf 1138823) (lf 1138823)) (node (lf 8265006124671490523280) (lf 122605479329812) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 48933703852041) (lf 909818389563260966) (lf 48933703852041) (lf 48933703852041)) (lf 2023663)) (node (node (lf 9597722763) (lf 1080969471201902632) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 1004413779926663224) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418129) (lf 891820484265033796) (lf 62127843418129) (lf 62127843418129)) (lf 3408175)) (node (node (lf 5570256915) (lf 1008916279773954100) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 14966128728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 843877) (lf 3277173)) (node (node (lf 828750302635278472) (lf 1117024664016584816) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564859) (lf 7305739392490930634764) (lf 1564859) (lf 1564859)) (lf 7584211023) (lf 123159664943190))) (node (node (node (lf 565253) (lf 927827290380107804) (lf 565253) (lf 565253)) (node (lf 25841275035655) (lf 105014501179430) (lf 25841275035655) (lf 25841275035655)) (node (lf 99740291179273090748661770) (lf 882798992432857130) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3318163)) (node (node (lf 81000834017446539126980612) (lf 131956428636200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131954281660560) (lf 909834889686761540) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361377491) (lf 6174736464) (lf 133605361377491) (lf 133605361377491)) (lf 3547567)) (node (node (lf 10182836931262867980292) (lf 9150503894947532996662) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 6789149491433807593480) (lf 66524816023605) (lf 66524816023605)) (lf 1892515) (lf 89619861700624)) (node (node (lf 1286173) (lf 891817738707189768) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 909804097522712588) (lf 1630403) (lf 1630403)) (lf 1657395039200723048) (lf 1008905282241593360))) (node (node (node (lf 13355835527) (lf 1117015863360159772) (lf 13355835527) (lf 13355835527)) (node (lf 7046766631) (lf 1004410480452206634) (lf 7046766631) (lf 7046766631)) (node (lf 51132458688581) (lf 909824989048946738) (lf 51132458688581) (lf 51132458688581)) (lf 3277077)) (node (node (lf 5301985295) (lf 1116998268757737516) (lf 5301985295) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 1004418178912763974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804116066455) (lf 3359055)) (node (node (lf 5838921751) (lf 7600977402648716738632) (lf 5838921751) (lf 5838921751)) (node (lf 864792845495992472) (lf 882780299124572168) (lf 864792845495992472) (lf 864792845495992472)) (lf 6912794663) (lf 100066497314856)) (node (node (lf 86441664369572614215221262) (lf 1004393985764278284) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8412634141899923931268) (lf 801722104512135188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1675405039932047412) (lf 819738698689347608))) (node (node (node (lf 110511187370119) (lf 837768490630152232) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736881380184383498) (lf 1004411580500721714) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 61028197556239) (lf 891813889074315320) (lf 61028197556239) (lf 61028197556239)) (lf 3178789)) (node (node (lf 10035389081661512728584) (lf 1008906383766503470) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12416622741) (lf 122609640030288) (lf 12416622741) (lf 12416622741)) (lf 999919527894007962) (lf 3260771)) (node (node (lf 84626873552489231146975240) (lf 9150566957436944203852) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953542813) (lf 666609716570521612) (lf 12953542813) (lf 12953542813)) (lf 7181262891) (lf 112155286855724)) (node (node (lf 1318945) (lf 122604942491660) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 81371645935636) (lf 44535120453701) (lf 44535120453701)) (lf 66528306077753) (lf 6641611576436974796824)))) (node (node (node (node (lf 1335435) (lf 1008916277894905880) (lf 1335435) (lf 1335435)) (node (lf 3557138473) (lf 122605479559188) (lf 3557138473) (lf 3557138473)) (node (lf 110514274869385) (lf 91266445148198) (lf 110514274869385) (lf 110514274869385)) (lf 1958079)) (node (node (lf 11476787339) (lf 123158724673576) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 1004418177973239864) (lf 11745419407) (lf 11745419407)) (node (lf 12396716465226540187664) (lf 909834883848290372) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3424567)) (node (node (lf 12013707411) (lf 1008923976355463220) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 14966227036) (lf 35737953558581) (lf 35737953558581)) (lf 843843) (lf 3375481)) (node (node (lf 6107144219) (lf 860268901815189512) (lf 6107144219) (lf 6107144219)) (node (lf 1441187619047669792) (lf 828739303424589836) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16175194343) (lf 7379400270195359711248))) (node (node (node (lf 10000375941) (lf 819740897712635932) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109426215) (lf 105014501244966) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 113813212455051) (lf 93466273644586) (lf 113813212455051) (lf 113813212455051)) (lf 3178761)) (node (node (lf 112710479093899) (lf 819750793317302316) (lf 112710479093899) (lf 112710479093899)) (node (lf 30240126951443) (lf 945863686705791044) (lf 30240126951443) (lf 30240126951443)) (node (lf 1720516) (lf 7785381968) (lf 1720516) (lf 1720516)) (lf 3260741)) (node (node (lf 10537312403) (lf 1008918479199895610) (lf 10537312403) (lf 10537312403)) (node (lf 35737953443865) (lf 747672311913824264) (lf 35737953443865) (lf 35737953443865)) (lf 8929278100447367282850) (lf 89620398571544)) (node (node (lf 10537361557) (lf 105012487913480) (lf 10537361557) (lf 10537361557)) (node (lf 11953940561512800755778) (lf 76973599227916) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1657395039200673872) (lf 9150485859658302554128))) (node (node (node (lf 7305658333200028598407) (lf 102258474057768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825541129) (lf 122606955659306) (lf 3825541129) (lf 3825541129)) (node (lf 44535388872717) (lf 97864320254002) (lf 44535388872717) (lf 44535388872717)) (lf 3408153)) (node (node (lf 13892722831) (lf 1117002666804314156) (lf 13892722831) (lf 13892722831)) (node (lf 3825639475) (lf 108864469794886) (lf 3825639475) (lf 3825639475)) (lf 1108007568553853078) (lf 3162451)) (node (node (lf 14429659287) (lf 9150503904843137646664) (lf 14429659287) (lf 14429659287)) (node (lf 1116998273120780440) (lf 891787498916200456) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16577781927) (lf 112161125400616)) (node (node (lf 1564833) (lf 1004403881369075724) (lf 1564833) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 828743701202665492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16712130803) (lf 918817891967893528))) (node (node (node (lf 110511187435657) (lf 123157382332456) (lf 110511187435657) (lf 110511187435657)) (node (lf 837765199679471754) (lf 122607492595762) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 999912930287337614) (lf 909828287583830072) (lf 999912930287337614) (lf 999912930287337614)) (lf 3309861)) (node (node (lf 88520417976457) (lf 1008918478394589230) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 14966030416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 191321265094684) (lf 3211625)) (node (node (lf 84628054252200188107194376) (lf 1008923978100293710) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1532061) (lf 6567788564747913576460) (lf 1532061) (lf 1532061)) (lf 16040943819) (lf 136350381572140)) (node (node (lf 2214797329) (lf 860278798225293332) (lf 2214797329) (lf 2214797329)) (node (lf 48933703852103) (lf 765703203097755686) (lf 48933703852103) (lf 48933703852103)) (lf 113643749955258445145505848) (lf 7084360455804573614104))))) (node (node (node (node (node (lf 155659) (lf 9150395792063801491480) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 1004410478975811604) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852101) (lf 7305739406784581795878) (lf 48933703852101) (lf 48933703852101)) (lf 2039992)) (node (node (lf 900803498022609030) (lf 123157516566568) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3020251149) (lf 105015306780722) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434573) (lf 945857082723811384) (lf 62127843434573) (lf 62127843434573)) (lf 3326247)) (node (node (lf 1204243) (lf 7379517383576880857140) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 122609640079442) (lf 135802102669479) (lf 135802102669479)) (lf 1843423) (lf 3375473)) (node (node (lf 101715631349909) (lf 1117015866715603022) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565599989916) (lf 747674511742386188) (lf 105565599989916) (lf 105565599989916)) (lf 1974501) (lf 123158188548160))) (node (node (node (lf 73733) (lf 1008923974476415000) (lf 73733) (lf 73733)) (node (lf 1315079681447624708) (lf 860288695038050342) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 13490503816) (lf 7305739408983605051434) (lf 13490503816) (lf 13490503816)) (lf 3162371)) (node (node (lf 7453250302387237781643) (lf 1080976068271767592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817455) (lf 122607895281720) (lf 16174817455) (lf 16174817455)) (node (lf 12470512453668770955282) (lf 108857557385286) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3350935)) (node (node (lf 14161240211) (lf 1008911881861595190) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558553) (lf 6789032397843495747592) (lf 35737953558553) (lf 35737953558553)) (lf 1925349) (lf 3187075)) (node (node (lf 14698127515) (lf 1004396184519131144) (lf 14698127515) (lf 14698127515)) (node (lf 1581217) (lf 882782498684698636) (lf 1581217) (lf 1581217)) (lf 16040911055) (lf 918813493921382416))) (node (node (node (lf 4764803079) (lf 7527172387765978988572) (lf 4764803079) (lf 4764803079)) (node (lf 819750800901554310) (lf 122606687420454) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 7453313365971596410930) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3244301)) (node (node (lf 918813498284261508) (lf 123157382332460) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289920815357093109778) (lf 107764958167108) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 1761367) (lf 3227975)) (node (node (lf 12147957909) (lf 1008918479602548800) (lf 12147957909) (lf 12147957909)) (node (lf 101717107974297) (lf 765686710423339016) (lf 101717107974297) (lf 101717107974297)) (lf 7852564549) (lf 1116999920173121560)) (node (node (lf 10537312397) (lf 122604674056200) (lf 10537312397) (lf 10537312397)) (node (lf 13758963909) (lf 747678909788897300) (lf 13758963909) (lf 13758963909)) (lf 7718199347) (lf 1080987065535823888))) (node (node (node (lf 40134926082057) (lf 131948911886376) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747504683) (lf 122606955855914) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 882806687940509752) (lf 13758980237) (lf 13758980237)) (lf 3391773)) (node (node (lf 13892968591) (lf 1117004865827602476) (lf 13892968591) (lf 13892968591)) (node (lf 3825639445) (lf 1004418179181199434) (lf 3825639445) (lf 3825639445)) (lf 66526426767385) (lf 3539287)) (node (node (lf 14429905047) (lf 1080987069293920328) (lf 14429905047) (lf 14429905047)) (node (lf 11585104751532957843482) (lf 74774576037896) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 62129453998121) (lf 136352529055784)) (node (node (lf 1826971) (lf 909832137485139980) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 891794097865015316) (lf 127008023109831) (lf 127008023109831)) (lf 16577880247) (lf 810731499300421656)))) (node (node (node (node (lf 1204357) (lf 1008906382290108440) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 122605479264276) (lf 12953329809) (lf 12953329809)) (node (lf 48933166948361) (lf 828753597075750950) (lf 48933166948361) (lf 48933166948361)) (lf 1056879)) (node (node (lf 2885787659) (lf 1116994970222805032) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 1004410481391730744) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 101162049830968) (lf 62127843434513) (lf 62127843434513)) (lf 3391789)) (node (node (lf 5570207763) (lf 7379562419573154644020) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 12818546776) (lf 135801968320663) (lf 135801968320663)) (lf 1843422) (lf 3506545)) (node (node (lf 720660063086346376) (lf 1117015867252473942) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516151) (lf 801717706465624076) (lf 516151) (lf 516151)) (lf 131957100675276) (lf 123158993854540))) (node (node (node (lf 4630618117) (lf 9150666008041444212760) (lf 4630618117) (lf 4630618117)) (node (lf 1315106070263595012) (lf 1004411579695415334) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 58829174317131) (lf 828755796099006506) (lf 58829174317131) (lf 58829174317131)) (lf 3252619)) (node (node (lf 42334217707533) (lf 1117010363385823272) (lf 42334217707533) (lf 42334217707533)) (node (lf 16107700398) (lf 122607895478328) (lf 16107700398) (lf 16107700398)) (node (lf 16309248211) (lf 111056849076298) (lf 16309248211) (lf 16309248211)) (lf 3473729)) (node (node (lf 10182728842672787832836) (lf 8855337975369133785142) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 666607518621007880) (lf 66524279136281) (lf 66524279136281)) (lf 1925351) (lf 3383707)) (node (node (lf 14698111115) (lf 1004403881100640264) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 891789699013197836) (lf 614467) (lf 614467)) (lf 1974385) (lf 123154966347792))) (node (node (node (lf 11208302727) (lf 1008919576698273820) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 860288695306485802) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 828760195756130354) (lf 44535388921925) (lf 44535388921925)) (lf 3490065)) (node (node (lf 1171471) (lf 927841584031383596) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 1004413780866187334) (lf 133603213631667) (lf 133603213631667)) (lf 103367511432038939215052822) (lf 3162443)) (node (node (lf 1237015) (lf 1080987068757049408) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 828737104132898824) (lf 106115288703129) (lf 106115288703129)) (lf 1892455) (lf 123156242333724)) (node (node (lf 270351) (lf 122604674252808) (lf 270351) (lf 270351)) (node (lf 15369609413) (lf 6789203541226405904404) (lf 15369609413) (lf 15369609413)) (lf 1675405039932162148) (lf 83565836828696))) (node (node (node (lf 79791760605869320014209028) (lf 123156979630120) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 58827831894059) (lf 882810542271004722) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523139655) (lf 891813886658396216) (lf 44535523139655) (lf 44535523139655)) (lf 3440927)) (node (node (lf 44531361882121) (lf 136354475212844) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622771) (lf 111063493050442) (lf 12416622771) (lf 12416622771)) (lf 104576584825607806998102042) (lf 3514795)) (node (node (lf 48929945329673) (lf 1008923977966075980) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 6272559594774731063308) (lf 102816351084699) (lf 102816351084699)) (lf 108807751488355205487591464) (lf 100060054863916)) (node (node (lf 1564815) (lf 1004418175020449804) (lf 1564815) (lf 1564815)) (node (lf 8486466154191170060422) (lf 81370840498196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150697582724241866934) (lf 918817891967926296)))) (node (node (node (node (lf 1204359) (lf 8855301930079440338968) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 122605479362580) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 91265371340838) (lf 57729796874249) (lf 57729796874249)) (lf 2023647)) (node (node (lf 10403029131) (lf 1116998268757737512) (lf 10403029131) (lf 10403029131)) (node (lf 11745452199) (lf 105015709139000) (lf 11745452199) (lf 11745452199)) (node (lf 62127843385361) (lf 891820485338775620) (lf 62127843385361) (lf 62127843385361)) (lf 3162419)) (node (node (lf 5570453523) (lf 8855337974269622157364) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 12818743384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 876645) (lf 3309941)) (node (node (lf 828750302635262088) (lf 107764958093380) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564855) (lf 7453313345080875483148) (lf 1564855) (lf 1564855)) (lf 7584210991) (lf 136354475565176))) (node (node (node (lf 9463472261) (lf 963856087935942684) (lf 9463472261) (lf 9463472261)) (node (lf 56628003282983) (lf 122606687223846) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233316286277107722) (lf 909820589391822890) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 3326211)) (node (node (lf 81000834017453136196747268) (lf 136354475212840) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16107700368) (lf 1004413780731969604) (lf 16107700368) (lf 16107700368)) (node (lf 133605361344659) (lf 6980042832) (lf 133605361344659) (lf 133605361344659)) (lf 3178821)) (node (node (lf 10182836931263069331460) (lf 1008919578443104310) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339638497305) (lf 747672310303211528) (lf 31339638497305) (lf 31339638497305)) (lf 1990891) (lf 123156242235408)) (node (node (lf 51129505521685) (lf 1004411577682149384) (lf 51129505521685) (lf 51129505521685)) (node (lf 1663171) (lf 76971720179724) (lf 1663171) (lf 1663171)) (lf 1657386792662138960) (lf 1008911879311458320))) (node (node (node (lf 11208417415) (lf 95660598984744) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 891817740988891178) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 97864320155698) (lf 42336231399437) (lf 42336231399437)) (lf 3293461)) (node (node (lf 9731956875) (lf 918844280247222316) (lf 9731956875) (lf 9731956875)) (node (lf 8929061900174174208146) (lf 108864469663814) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1108007568553951430) (lf 3490127)) (node (node (lf 10268893331) (lf 7896125307828606435400) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780468) (lf 882780299661443080) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 16040911047) (lf 102265520603176)) (node (node (lf 1319067) (lf 860280996711710732) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 801722105317441556) (lf 1630279) (lf 1630279)) (lf 8121147479) (lf 837753097467265048))) (node (node (node (lf 84122371432581) (lf 864790088797028392) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816082649227) (lf 105015306485810) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 909828285704781880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3195173)) (node (node (lf 79724190736521) (lf 9150449847353957941294) (lf 79724190736521) (lf 79724190736521)) (node (lf 101167217918100) (lf 12818514000) (lf 101167217918100) (lf 101167217918100)) (lf 122060489244826) (lf 3309923)) (node (node (lf 84628054252200188107210772) (lf 1080987069562355788) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1581243) (lf 666609717644263436) (lf 1581243) (lf 1581243)) (lf 1958123) (lf 117658683621420)) (node (node (lf 2214830105) (lf 105012756545548) (lf 2214830105) (lf 2214830105)) (node (lf 48933166964805) (lf 6567806593440074252326) (lf 48933166964805) (lf 48933166964805)) (lf 66528305946681) (lf 8043564126041450856472)))) (node (node (node (node (lf 1335443) (lf 9150485864056349065240) (lf 1335443) (lf 1335443)) (node (lf 3020234757) (lf 860280998456541222) (lf 3020234757) (lf 3020234757)) (node (lf 13490503876) (lf 91266445180966) (lf 13490503876) (lf 13490503876)) (lf 135255903944894)) (node (node (lf 13624270987) (lf 1080973869248479272) (lf 13624270987) (lf 13624270987)) (node (lf 16040452263) (lf 105015709204536) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 107758045757508) (lf 1728595) (lf 1728595)) (lf 3506487)) (node (node (lf 14161191059) (lf 1008926175378751540) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 12818743400) (lf 31339772813353) (lf 31339772813353)) (lf 942187) (lf 3424633)) (node (node (lf 6107389979) (lf 1004384089891045384) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253865320504) (lf 828739304229896204) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16175194319) (lf 1008892088101863440))) (node (node (node (lf 13221601413) (lf 900805692213264412) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794660253702) (lf 122606687289382) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120410282221707) (lf 93465468403754) (lf 120410282221707) (lf 120410282221707)) (lf 3211529)) (node (node (lf 86321394720901) (lf 837765192095219756) (lf 86321394720901) (lf 86321394720901)) (node (lf 32439150206995) (lf 1004418178778546244) (lf 32439150206995) (lf 32439150206995)) (node (lf 1720468) (lf 7785480272) (lf 1720468) (lf 1720468)) (lf 3293509)) (node (node (lf 86321931657349) (lf 1008926175781404730) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023593) (lf 6789167505832317108232) (lf 66524816023593) (lf 66524816023593)) (lf 1876069) (lf 107212584615960)) (node (node (lf 10537361549) (lf 122604673957896) (lf 10537361549) (lf 10537361549)) (node (lf 11953832472922519257092) (lf 76972793987084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1974511) (lf 1008918476381323280))) (node (node (node (lf 1122313) (lf 105557411594280) (lf 1122313) (lf 1122313)) (node (lf 7046897705) (lf 105014769680426) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 97864320352306) (lf 51132727140365) (lf 51132727140365)) (lf 3424537)) (node (node (lf 11745222795) (lf 927853678659469356) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 122608834904134) (lf 31339638579221) (lf 31339638579221)) (lf 9076798001593970114710) (lf 3277139)) (node (node (lf 12282159251) (lf 1008919579651063880) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120764056) (lf 891787499989942280) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 15503777959) (lf 117658683621416)) (node (node (lf 1826977) (lf 882810539720867852) (lf 1826977) (lf 1826977)) (node (lf 118211393167559) (lf 828743702276407316) (lf 118211393167559) (lf 118211393167559)) (lf 16712130791) (lf 927825091356852248))) (node (node (node (lf 684626317392527492) (lf 1080962874132037672) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053944579064422562) (lf 122607492628530) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998050958) (lf 101160975990840) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3326245)) (node (node (lf 9731940489) (lf 8043744282121173909550) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 12818645072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1826911) (lf 3260777)) (node (node (lf 84122774184073) (lf 9150548944137946316878) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953493661) (lf 6789149493632830849036) (lf 12953493661) (lf 12953493661)) (lf 16040943787) (lf 123156980588590)) (node (node (lf 4362346521) (lf 1004393986301149204) (lf 4362346521) (lf 4362346521)) (node (lf 57729796874311) (lf 765703203903062054) (lf 57729796874311) (lf 57729796874311)) (lf 2040054) (lf 7379508360984463310872))))))
set_option maxRecDepth 524288 in
private def p26339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5231dc5cd02520b5231ac2e5021a04d2316c545045918a62aa804907b914fe129852b8456149e03485218cee07d6394863e81ef322c29f852d0a52323407b8b4f004e07d463b83af04c2149c6068553008a153463384110d8618a4340824105f2148411682db05da0b8c5ee8cd71895148620886770c5a18fc37e85208a4f153407b8b4f04c2009c646853f0a5a14a463385270a5608b416d82ed05c62f74625811d05ae0b541b48167185a346c5cd803d038e05340ca82090b1a0332295c0f7169e319c208802703ea31dc1d7853f0c69149e07b852b0a4a149c31d46358cfa18d435f83c28c7703dc5a78c670822009c0fa8c77075e14fc36186290c751b0e35b83c28c7703dc5a78c71008e319c208802703ea31dc1d786c319d611bc63f462f893e12f2293c05b08520fba290c55304b6011411f80691a6e15aa0fac1f5075634ca0facd330a4203dc5a7852b0a4e104431786bf0c6a19f40fa844901ee2d3c646853f0a5a14a4130822d08ce0b6c17682e317362f746258d1b023a0b5c1b48c2c83eb07d421c80f7169e104431786b90c5a18fc1dd86cf01ee2d3c2338b9b18fe10a4077863b00d11b3e07b86bb84c22d3a32ac6e10e5e196a31dc52b0a4a010c0238d1c83eb322429080f7169e10441dd852b0a4e14942238c7f0852116c25e84c5093e13c4254812b12ae07d402180471a7107d61dd80f7169e104431786b70c521b0c214846d0d7218b431f852b0a4a33ac63881f507de054c02d806b04b630320fac0f7169e14ac2928a9f15462a8463884cb07de11e4370805900b618ec0f98c0d0cb607d412d817700d518be29f83c28a4303dc5a7853f01362e6c011854d18ce0eac20883c301ee2d3c04d8b9b0046029461682870a7e1afc31a867d077b098411540f79a66323432a85c51896170c64385210a3e03dc045801b001a14fc2958529153e2a8c1dd8c890d76349c1de86b70c521b3c3178b9b0136025c04a8c77086e13a425c84c5038e0bcc08d815d1a6118be63f845d0c5d1aee23084551a5d195632a854d18ce03dc35d8d1f9736117463f46bb81361a2663b8455191119562a68c67075603dc0458015001a14fc2958525153e2a8c6938d210d6e18a436786f10c5e2e6c04d8097012a026463b8c2d0aea148c21a846d0aa231c41f8854d01fe01fc0ae81f3030a1312317c53f191a03dc2a68c671a4e348435f86350cfa1aec31786471a6a006c00a852d0a5234ec63b8655185a347c11682db05c634a462546558d7e18d433e86b70c521a242a68c670116005429685251a360a1c2ba825504e619546064d3b8116006c0068a9f15460294051809f185a0a1c05b8d13045e06d45ee82db1a320532698c18503e534861d583bc8cab0a2c12540f7991a34c432a80f71a651956296852b05da0b8c5ee8c4b0072047401040f781ee19f431a86bf006a0eac29f8d21078503de07b844d006a34c429f822d045e347c6168287173618c601b80ff018d03de01a83ab1a62323429f80f7006e00e45cd8bdd05da345c35f86350cfa344c11682871a3e30b207bc0351a62323429f852d0a5600841e286bd0d7e18c431a86550cfa03dc6168d1f045a0bb469d40f7806a34f40838a9f15460a1c5cd80f701fe2f7406282ed1a7f06d409a4d3d845e344c69dc2e317ba047462543c587560f1269cc3ef18e103de07e81c7023203dc0624d319a6234d62a6803518cd34c6698854d1a6a319a69bc28b01d216bc15840fd838a03f40624d35809e3034026804b002e002c646853f0a5a14a454f8aa304aa08b416d82ed05c62f7462582d706d20dac61681f31a3606140e1811b173534c60288c711a6234ce2a68c669a6319f431a86bf075a14fc1fc83c29a3f14b429282551a3d34be63b809b173534b631887150ba534ae2f68167062934a61b482d69a4f34846454d258812322a691c6cf0e4e1ada690c40918fd347e6068297049534761f68c709a3700bc143854b045534660c2817f03e5345e2a380330789345608781349a271524176822e9a2317b40b384da9a1f04d4686c67b1a171c1432a4d098d9e1c9c3224d07807e0f52682c1530bae05ec2fe87238cc21bbc3914d038d321cbc38e408981320312043c0890016021a680c5070a2533fe1db8cfe830f34040c3814c9a0304640f98181029933fe2c080a5088d33f604c82970501046e0a6801b023204040624119823604640f94cfb8d2e1c9c3894cf199e21a0223fc5ab08fd33e602c80208d0f143423f46398c721a1a67bc72f0e0d33d639386ce99e718a43614cf18e4e1bea677c7270d111b1636286d099db05740f946df8c621b7a675c55107b533a631686fc8da715b428d85ce8d8b18b4362468d886a1b4c34646838e521a0a369c6350da51a2e34187290d15339e1d2838699cb1c9c340464d8e1a1932671c16102ca0082670c16302be008266fc15902ae008266ec1a709ed336e02d824c87470e2c1d14cd985e2335e08e82d481e302ac0784cd599aa0cd418e83311111335666a8929063e225a66ac3230672220a669ccd319aa0cec191880899ab334c49483211031334e19a831d06662042668ccd118d2115c63c4cd188b211846314ccf8346069c2244ccd87f210442068b5c99970c041ac4cc9891625aa663c493090a1f0a662c491090e257a661c05300ae07ca1dfc3ab077d) (q (ReplayFast.packedGroup 6 0x16f621e80a6887310e423f45b78b7a183c2db4cf783f633ae31283a28c9f193c3584cdd8a1612a466e4b3f80fa24a61e384288f131bc42dd47678136032a333c6b30e211976333865c8423084468046618cc21ac220dc3d908351d1e39680828e831b7c35e473b83d20652397c09d014a1a1a396c04b009a07ca31bc5050c6d1cae2cf84808e53005403f4727840635e207ac0d301e91c8609485cd05ad1a0610b8680823700f408d46d38a821b4a38dc2170ecd1c561cb8cf68e1b10146aa470b842e357a382c3b71a6914fe013853e83f313946824025804a34da078c1f901e11be62848d648def00a459f4275812609d237ac73b0e8d1bce10b8928852b0e4414a46ef8e821e22376c3ab1a6118d601986348d2f15d434b46e9875a33aa35ac0311a2503f601b80fc886b177c2ff43dd843233f2149c39105250e3e1d683dc85ff0e3c17f43a1875e10d2148c39105210e2e1c583a0873f0e2c1cf439d87160e721e0c3ab078112961d884a487b70eb41ed46338d6a18ca359c6b50d651a8635a86a08cc71ad433141d58dde0752335c6ef0cd51b5e37786d68d9b1bbc374464f8dde193a353c6ef0d991986377866080131a9c004467f8d4e19fa325c6a70c95190e35386428a0b1bb428246498dda1922378c70d0e151a4638686908dc71c8437146a58e561a92347c72b0d1d184e39786128c4f1cbc31346e18e5e1b8236ac72f0da91a8e39786a28d331cbc34c46dd8e0a1c5236dc71b0db5191e38d86468db31ca436c466f8e4e19ba280c7270a0119ce39386dc8c271cb430945238dea148a338c6f30a4519be37885228cdb1be429146378dee148a0eac67103a918ce33981d48c5719bc0ea46278cda0752004c6370011141631980088a0718ac00445018c4e00221b2c38d06c90d9e1c6836689df140427744cd8a061332265c5030995133e28184ce88ef141423b4cc98922332221bc3af086d129e1d884a69adf08646b74d698a1235a2288c5070a21356e10b8d5a8d1b142c3464d29876e34a2699c5cd1a651bf61db86fc9a2f0eac68b4207840e3402550c3b7154118a61d686288c7f0ecc31f4d078766341a367c5090d9d0a8e1cc82a289071434241427d843209f2140c219050109fe10c827e87ab0ecc1ea44f38a1213ca225c3b7089511161db844488870edc2214cd98436336223ec50d08f911ee286847a890314342404313872e0c4a18bc397062d0c661cb831886e30e541b8424d842e0932124c2170491093e10b824e8507086414142d184360b4216ac21b05a912e61dc84b8848f085c12343ef876a0fba26fc50b09bd137628584dc89b7142c26d4311872e0c4218ac39706290b6610d82d885a7086c16942d784360b5a142c21905090fc61da83f087db0ed41f643e9876a0fa21f5c3b507d5111e1db844688930edc22444d78a16135a26cc50b09b113de28484f689eb142427a44f98a1213e2667c3b7199d143e283850e81c70ed40714d4d84323532688c50b1a2118ee10d863a9a570e5c6954d7b807235740a6465f8e42197a6bcc143031d092e2af824a8ecf05743b3818e8dcb1bbc372469d8e421a726bbc05303e535c66b885d09aeb00cc6b9c5d1078635c635f87169adf0a6404e82809adb195c38b4d6b8b06161c29e4d69835e13da6b3c04f00b61092071c05b0abe0fc206fc0e301be00821e1c3ab0785355e6b38d570fb60c9c4424d57867a355a6b3c813124a0cac4484d65835e035c0f9459b8b3a166c29e475b872e056c188471f8e421c7a3a0c7410eb61f6419487d48eb70d0419788828e830d0c196833f10111cee3a0873b06821d6a3a0c343067e1d026b0c04f007201fa494c29704fd1e264948d608ecf142c4ab8d5b0bd21372340c6811ab214f23a3c7670f120cf43a34511841a1442494c929067a0c9c4444929912e0cac4944d6383be07b40c64d6190221f9419288189abf35646ad4d5d802e01fa6adc04f049935662ae85590c3d355e4058325102535562a880471aa715b40358d518e02190637686409a9f08240ca4cf7862e056c0b180848d2733dc349429581a20a526a6c581014a0a0a6a5c5430ad909c60478270908f16a42d2853c8f731ee442380ab11ad35266a48ca5080a32526a4c41107f632aa669c7c90156215264dc4e712c12f2627284e312d12dd65ba817302de2dc25bacb9b02da2dd259fc4110a860f0a489c45f08ba114c64d490b967e2f240b78c2c900f334c4038913120a0d044854913864e0cbc489480799a6201c3fc83290ff91a360ae84da84eb0ebc2ba868d04e9351e0eb81e1031d09d604982748d7f1bb435f4d4583ae07840ca46578dda195a31ac3ab08c206e468b86350d821966353865892af157c4ab4d438b2e16e26a0ccef0ce934f62e2810d02660b1469dc5130ca134e61da850d0a160fc269bc16f026534d6151809f01ce111a34bc09304e5144e39386968427141c1098512832f082406e81048327064c0ec81969a6704a425c42fd871e0bf20fac1f50d7134c601483c09a5f0ed402a80e707e1092e10b805b053e092a694c09b0889347639786929a3707740f781048ccf1cac3334cdb841603360ae81948193032400680cc99af085c1254aa18136111a4abc21719b511fe28680e708fd1bf604d84488d9f12bc27b46c382b6082c1a581948d03166c30f463f8082) (ReplayFast.packedGroup 6 0x26e422383f908da1ba2720ca1f072e0e642a78551049e013c4da4e3f9bf226d271ecdf913490ad603482b50ad538ee1ca83991c73160405282849c6f009c171862c8dbf21ac36f8399072e14941244dab9b5615b271acd890ad538ae518896e95f7002c1ea4a358aea0e82518c97909ca2082506cafb037228324e9c4270c7d1b7e4358a3513a51b262a082e5146112961c784a50dbe1b22710c5451b1618b2703c5410ada1bfc686c6dd0b9d292627287c48a4314841154a41872e18641c98a3c8e1b15042f9870c947b17fc1ae4a39821a0b846864a35872e0e6400582469463171447b45058a0a19f2515ccc712be12243dd49d393a60f5250fc3970732157c02d824e93fb27f450f8b170bea2c4a50fc5f90bee2c7a4feca9f155217cc55649d3872e255c6fc8426927714bc00a824e91e315e437e486b83ca24ec4fe8a4110d628ac51a8a1f11e2117c22889d31462026c2bc8449097613da478c93b13fa21ac5158a1f03ba340447881eb0c32051c25d8a3d09b6289e4b78a23904213942ff8978943f21ac5158a1f005a11a44e94a1f889a21ac5158395073211a423189d31462288c51385730aea09fc50f4a2393a6288c47882db1c0e08ba513c09110d628ac520893b13fa19d467a843709d612ec51c4a239c3a0a1c50f486b948221ac22d8a3490d700d42a5893b13fa21ac47882db078a1b0435e867f0dba08b417a8a2714920cfc5114a4580a20fba49dc03111e20b6c1cc83931492152471086b5045a387450f8287055a274c07f893b148938865248e2b0a9223c416d89a19a5a19ea47bc5f30ba121ae5248a450a8a23c416d886b11ee00c4117867b0dba38ac2e948f793fa23c417a88f6927709844d048f790d629141c98a2704be217a435ca4511e20e5430c83990726387450f886b13fa0bd45138a490c0217d449d826711ed21ae70e8a1f050e274c1cc83931c4621aa511ce2b0ba121ae71a80311c3a287c522854511e20b6c1cc83931342098411686750a2638841778a49144638ac163826710d5388652289a104c204ac0f581dd0726289c0c68e209c5717147158a229c6b043c0868a391c62288a719c16b06b938c61ca83971c5f04a42e682d89c5b00ec1ea4e2b872a0e5c2e085c305b204a451c4e29844e389e33c80b49c4b11a41ea4e2381fe0ab270bc3950732385a710c16d0fb1387e46a832711a138761ca83991b09386e0e38386816f023c05b46798c8e19e270cc5f31245385e04c827c9a1b04cc686862c9c2b10142a88047071d383e1fc85511a95377e01a8dde9c0705c40994dff9c1e08b2478ce03144637fc4784e11845e383e2e88e0d8dba19ea701c395072e0e641c988f105c20b744fe8a2706aa06241c381c71a360ab2478c3970732380c47883951206230c1338d85143d382e70283569c07380c703c5451489380e1cb83931c160d54706818913fa383c018816b1c0e17c470181330cae1c5c7088a231492384e2e285d09c230e541cb82d30b8217445244e0f872a0e5c083810d05a2288a706c9a1148a009c51e83970726382c1aa816b1c0e17c470183990a8a1064130862d0cfa19dc3208ce900de15c415ac0e90b5e0ad2705ce070c32180a704ce09064a0cac3fe4e098fa60c9c43b4e079c060e5c1c9892306ae289c194832d10ed381630c85fe9c0737fc51182e3149138062ff83569bff0e541cb8dbb13fa0bb45244dfd86a237ee0a381909bf30e5c1cc8df7809e091a6f0c4e51bc137d634c86a881e708040794df392ce257c24787ba9be300d46908d81045537be5ed82ed190937b60ae818e9bd710346a54de9804e09742a482e91bcf01ac290822c9bcb0114014806b03ea0efa67cc1f3024633e26f1c1b109ed068e06b80d9004106860d181a10c9f01dc038802081e303c4327838a8bb7176c0aa82fe9bc3054c2eb84cc9bbf152c1e142c999c2008416483149bbb0cbc0a885d905fd326e4c7882d103a1384413498f9792326c4c74ddb91de236c27387f089bf059c26f4dd98bae17ea091c127024607ca6ebcd7902b60bcc0c84dd58f9212244c341a5872a06940f94d9b81ca167c6cd4da18502168c6d04dd3932a1f2424789869ba316ac07384808b7b03842de4db382aa36ca6afc2671abd02f605e843d08d5373e1b383a30d4a1aaa6e6c0991b95369e6d383c09b9715ec1404dc9827605140104dc7806e03126e2c4a909b537066e081ab05a1370e02282409b8318ec27b4dbf82be0c426dec1a1027a07226ddc11d05a136e60b384dc9b6f057426e4db5895213da6d9c5db05f936c600b814c8cbb19740dd4daf835607ca6d6c03d018936ae67486709b5302d432586c09b4f15b46d2cce90d71368e01c872d004136862c086869247143c4914d9f92ae109a6cec4bb0851366e1f184809b33162c15b4b3796c6095459b4d978b1603226cacd810785364e0d081a3004136460f9830b0545363e2f2861e9b1b172c30f45998b320a4a6c5c56d1b1333a433b4d878c2a0a8a6c2c57b04fd33b62858cec9b0704fc09c80209acb18946b24d818cfe1b026bfc38b0cc205ea6becce1062d35e60ad831481e70e8c32780f29acb33dc33385b89abf067c30483669aab076c0f4818e9a6f056c18b4d35809e335a698c1cb06cd344e0a9817a9a0b069c27c4cfd83c604120cbc07d032d183e10181430391))) (q (q (ReplayFast.packedGroup 6 0x393416d82290cea19f467986490d7e27dc14a89bd009e093c298872313722ae41fc83c09373113423489eb141a02da14ac9b512be1514435811314ee393416d82290cea33cc4fb867719d219f435f864119de287c5688551134a1b7c20280471cc615ac2b683db00d22ae4310859508c60a5434b8ae2936b257c2a289b51372009c11586750cfa19dc679864119d2275a4dcc95f0a8a21ac4dc89f70d9619fc72b82289373257c4da83ff0aa2151436f844d10d608ac33e86770d7e33a41e0856b0b5e391436f886b07320e4c2348df91a360aca4dac11310d6287c53949a592be15144358a1f1372009c11586750cfa19dc679864119d226944da89d7882e1544023856b00d2123c1ed49a5934a21aa4dcc86b02263964727886a936b201c52b49a5900e296a089c6df022611a44358df91a36350a4ccc63300be21ac403895f0dbe113450f89e313ae39bc736846313d6279c23780931cd124ee0348d510ad518ce36f89a508d22a02089c86b1276044c3198999134b21ac40382871c7918ce49d811310d6201c1c7895f0a8a2bbc731438f93be0a1c5294113927629944af854510d6287c1c489a500be098411586750cfa19dc67986410d7e33a473189971562277c7358e67075a15447328e4b071e01a42b681fd02a614040758113022e18cc3738de0934b29944d28a6512be151436f844d10d6287c33e86bf136a391443549b59c7e0f024d2c95f0a8a21ac72b822e927721ac6fc8a6515ba21ac403895f0a8a1b7c2268a1f12760f0435b8cf515de26d44d28467137226f4049857508de0e82577c6c10cfe21ac532895f04c2395c3164add90d6201c4af86df089a287c5588a531bf226c42338e5704c22ad455c862d012615d42378e710ce929964358035005a009c5408a651c892a064cc886a94cb11a436f49f790d6257c0138e41005a00d400086df143e299455889df08ce2ad44fb8ab894cb21ac4af80271c8200b400086df143e11a423189e313d627dc4f349999bf226624fbc3ff08de0f6a4afc86b1bf221ac50f8add0dbe18740f781dd139227dc2348467158e34042418aef1ca62bfc211846f12bd27de4e489f714ca145c73b4a6593ee39e44e480270dbe21ac5408e7314ca15d457784631cae2b1c1178d811cc539e64358287100e299273bc86b143e2b7402386df089a14544aa846315fe2bbc200846f01221b141ed4a8193ee2724013886b1cee08bc7278a8105c62c7a73bc86b143e2b7436f844d0cea19f467a86bf1cc62b1c2318aff15de11bc04883a09cc7009c36f844d1cc60f0273ac5510ad539ce403886a9ce333d41d04e6f933210144f14e6d9332011c4f14e6b9362011c5584e698aea1ba4362c6c50741399e4d884051561398e4358a1f1ca539762f8835c933b00c4013899c9cb708b472acd810781394e1fd840b15a1392e047809114a638ec55a4e498be235ca721c26300521b0435c864319d201ac1978d4a9c67190c0354d8b865e0d04465493b87f210444da4807872a0e5c1cc827f127609f236fc6df100e25562a2854b158d201e36f886b100e37e44aa4d4387320e4c1564955943e2b7456389c907f607bc1cb83990726091c12480150a5e0abc395844715fe108c577846f089e2552403c86b0dbe201c72b8d4310d61b7c6c585f1143e0e5c1cc8df90492153c72d8e5d006a390a6c5c5f1143e0e5c1cc8df90492393c2a78e33156226c45378261080a362c71b4e33943e00d47198e43845a394c33b89b519d210446a54d4390d61b7c4038e571c92350c1d580351c6608b433e86bf0dee395c4038e331bf200d4116867d0d7e287c4da83f9078538ce01a83ab072a0e5c1cc8261048e09246fc8e4f1c82002c00a852f13520a142e289a51c6619d4679866f0aea390a719c39507320a144d2822f050e26641c280ca9a871b7c4358e5510d61b7c7198d43045938ce4358a1f0dbe2ac42a8867719d238cc725856a9c6719dc674886b143e1b7c5588551072e0e642d78e330ada10144d8804f049e3986292852f0b1d38ce33e864110d6287c5588397072617d42b18a8d1bf226c40138e331cc9392643586df143e39244358e571cb600d41e186c10cfe08b41308df91399396e36f8aca9cab09847224d43804e3912391c395072e047416c469382a637643918176852b350c3498294954315e45504e099c1221ca403ce57143e201c56e8ab1075600d46fc8e611369201e1cb83990726396c7318b1f1caa201c0b582471bf20d5c02189c915520fec6f44807872e0e4c40383591551395630c8e550c01398e30c8e630bfe399a729c0351ca608b2733c39707260d5a732c04700d5398e01a83ad0c3218044918df91cc227342fa89ac9cc30984116867d0d7e1bda72fc03102da09746f34e5b958e39142a88397072609840138405008e08b433e86770c8233a4035856d02d617c440383591519395e16d8e571cb60b7472a8aac9cbb09844e64e5b9c9a2a1a72ccdf91351395e16d8e4d05c60ba45358e55872e0e4c7054e538cee33a47074a739c9e29ca728c0351b29393e1ca83970732393c1234d959b2a08b2727c01705b214c41244e4d872a0e5c1cc82d305a214c400b824e9c9339245588e4b880a3912724ca1f1c7f0fe42088e3e9c8f023c05a4e459bf226c2721ca1f072e0e6412382491bf2010c00a852f136a) (ReplayFast.packedGroup 6 0x12ec58584eb0e2e114458041338c6a11145788e630a0e0eec22a8133028e24644038b208c6b2c8409789f9089a11a45648547006a0f1435e86dd0c6a201e1718a830cb339c425e46358c6a2a0c7388807161504ce5648b210a16142450c84c30066345c1dc8d330d822a0c32c810d05ca04ca73bc051083a0faa097c12f16352aae22b83c4825f04bc015802f14322aac564412f9642142c284812f15562b242a38e6d0d7a1b743178b0b077234cc5418d0b8b8a0b8c2e94aab888a2bc422c882709762c2c27587178a0e185c2848b150bfe25cc4c98437878e13844b2412f888a2bc42858509143206e40978ac9076615241768437026e2c2c32b8d330e2e2a0c31ac5c50ba504be0dc844515e2116431a8d1715061b0473886591616043c0974a67878a36044fb44458a0e142c284850d1cde299c5558b0b088a342c50c84bb023e2b2425c8b150a6214dc2258015013634e44fc8adf07ee0a1c20f88da888b142c284850d088a110c00d85370971342e68589f90a1614241db8aab161634cc541846315922c6c31a8b209a17142436f4aab8a122aac36f89f89557398c6858aab143139be284850d014a16042254aab8a0e185c284850d1c4615e4231844d1602112c564808b014a00bc5338e6f077e1b04325867f050e02d407789cb03122aac302854b13ee08ac19c88ee9cdf388c2318ac91cde2c02685c10f0056388c231844d16022b2458d81b9025e342c35e83bf1cdf0fcc1fa8e6f15bd39ce00a80c49447141c30b8a23162939c628585091c8939be28585090a1a0fa41f5852f002a112a731ce630a0e200c3f8821d0fc139b623083c49cd7094c6f24e639cc60b6c17782f515062c8450c8e69821a17142a480311ccf04cc6b6cd6d0ba5398e30b8aab0c02398c1c08507105a205419f87e09cc72c84555850705d2200a2ccce2315e1035606a8598967f39142614827967e162c4134b3f8a0e142c4b785070a1614344be8e2315e2141c2858509085a26223e2c5070a161f14283850b0a1a25f4244896e904f209c59f85070a1614344be896f090e2c0259fc5070a162632413c8271602141c285850d12fa2634245848f12c22cfc3e248278a0e142c41347898f121aba727c5070a16393c72cc4e11159393e58a89c5082e2be24c7c5f10a0e142c4c74d43809e038c01c8189083e0212665ce4f13e627e46a185430c2e27ec2ff85f319960b6c72b80351ae5395e28585090b82170c4f78d2d823e12e2665cd430a86248c6658d2d0e021afc01a83c29997097c4ee825504c20b8c4ea899b13b20e940c48cca9c9f27cc4fc8d430a86185c4e8803307861af436e89fb0bfe17cc7278e5385da248a727c5f305b61752726c4e5123939161dc8d329c830be41624e3f874a0d6271ec9e501c62752711c5090a1a383e2bc84429a87142c28683f308220fe44cd89e51a7701441f54d2d8a86142c2868e0f13ca038c4ea85530ada0fcc20883eb00a2266a67ec07d056d2c0e08685c505ca04cc69d82c695ff36942b54aef881a150c571c5f904b215b2524c1d719f91f2652487c895bb150447b4ad186c20a0a563c049047d2ae62f985ce8c67024422c8632886f024408781b908b213ac09a865119ea19cc21b851f094d2ad62bd8a809563378c2254a8186d20a0a53bc57b0b1d29ce14b8dca94cb15e422341158b021122046c3b1022a02342804a5b8aa2101402383da94af0c041264a4d8aa6370a341c551080a15b2281c6830a05137e2f684de941b0fa41f88051085127de01a822e8e831d041e249eb93ce2c4c2048af693cf10342038afe91e3152c01a88f093c7095456345c7822e171c25348f182260e641c9822d04aa23c415649d78d661c924dec623071526e60da8386936b34b435e49b199ca08fa4d2c5d11ada04d2142c95505092686007801b018d266600a80c692bf19f435f83c4852b003c00d80ca850b0a1414a47238e4608b2478c11304a603fc4e447238b862682142c285158e0e5c1ca8dbb05e20b6c0898399072600d439187190cfe08b412888f11c46276a391c397072a36ec3918b1f0b820b6c2e948f18226094412989ac850b044c1ca839704aa0a1401a82950e4636ec2e082db05e218b433e867b0d7e1b741e1840916062a5c435c5f50ba1201e2e185d2852b38c42614285872a0e5c14282db1b762b2c1768a04850b38c455e83b113be044c2a98255072a0e5c1cc829505a236ec1698107003628142e0853700620a143168a530cea19cc33784a70aea13a455a86df88ce23c214ac11304aa0a543168031056b0bcc502429593be0a544d883990726388a14ac67719d219f432081130aa609541cc8393008a009c55c84170569044e08982948c6713ac21b41138226257c43582611bf2393c4d4429590d60a5436f8035004e18cc72246df90d60a54403811312be151436f844d143e26944cc8a57149a0ffc72682db0c5a19d433e867719e6190435f8ce90782275c3198a529333269414a82870dbe26d42348998936b257c2a286df089a21ac72b862d0cea19f433b8cf30c821afc67489b51c8a10241e049b592be15144358a1f13ae398c55849a590d60a54403811312be151436f844d14ee296c726828705b627ac31684691bf219f455c89bd0d7e10441e042958226257c2a286df089a21ac50f8397073226944da8ad114ee)) (q (ReplayFast.packedGroup 6 0x11a450085230dba2ae450a4a018a120edc4e886df141615cc2ba8a0101320a042c78d998552031a4ffcd2d0a121b7c50583af0a8a10dc01a844f07821adc360866f0cfe15cc2ba8a0101320a0c4ff822d05c60da450149ff84aa0f744ff444b8a12143404d844a9a87142428684651a5134b628585090b8617145088e4514052bc6679862894ab0ccc0bb8a518cc20e2a504cda51a9514fe2068deb1b4a0f02219c0450a7d10b621983f914110ede016812f0a8a10b473785090a1a388c2bc844d08c6112c006808b002a34b41438a0114aa297457886c10c9619fc1db81b5016603a407789a71616151452843b7825e388c226854508c639bc52a8af10d8219fc1db8a5194a2097c11682e914d10ede2848e2308c639bc1db850b03ce0bd41d28387097a34cc1b84d2d885a388c231844d005a04bc2a28d430d822bc46968aba9a871424216850d0af2112c00a808b001a388c231844d005a04bc2a2864b0cfe02d411583bd01d2097c12a8d43074a36626a1c50b0a1a28a44d780e3083e020a696c509085a14342bc844b0116388c231802d025e15142858a071a5a192433e822b077a097c12a89b3151e350c5164d2d889a00b405a8dab0b1634b26d5c5070a1a357624788e89a5b141c4764d17823a05322ccc46f0b3134366d283c2979310443764b218aa6011412d823e877b15141de4b1b8a8a08aa58ac4111c852c2e0c4807e960315ec1414af187822b26206840915f12afe2ba866e950710346b9499f874a0ada4c4c50b0a1a2bec1f548278be636aa219c50b0a1a0fcc20883eb00a2267a216c42d142e282c21984c4886f142c28685530aa227fc0718a088867116450e812f0a0e185c50a85ff0be62afc20c8403133e04cc504442d885a10cc564843708b212ec09786170bfe262425d8507104e13ac5788a830b9d2bc620c8403138204cc56a49898a0e142458384eb132510de21684331592116425d812f086e17cc58384eb025e141c28585090a1a26244b98981078e25941ec856915b204cc72744378a0e142c2848b19161a13ac4c4843712e52b7e56f85f50be62a8a56fcb190bf22aba564c12f15e62b7c56485f315d52b7e30b85fe959304bc575850715ca117c2098abf92d22a0e1e38978931f142c28685530aa228cc0718ace92ff142c28685530aa219c651680e3156510ce216812f0a16185c28685ff08662adc5668ac30be6263c516882709d619c455f83f3080625c4559853107d119c62a985f30a820ebc2758abf12e225fc2e0867119d2283612a856c931f2b3456185f30a820ebc28585090a1a038c5598551104e13ac55f83b91a6625c4538897f0b8219bc38982e30ba1209e28385091325173e28389688867185c2ff842d025e150c0178e6d0d6e1b04679867f0866173c2fa85f31546209c12a862d05c6196453e4827825e142c2868a3f01c6107c3198a3f15d6288c4e28a5b08de2be22e7c8270b9d18ce285850d147e038c56c4433825e10cc2a9855112e910ce0978b19081a00bc2a18e6d0d6e33d457986330d82190c67983ab0c2e17fc2e785f9155e12f44b88531141a0f5c33784331496107c4c78a23139e09847324a238072062450cc04f010910ce1eb85070a1218a42cc84e5086620a44b2818908492836285850d141a2b82413c5430a36154c2a88975005e209c73649f985c628924bac50b0a1a292c0718ae08b9f11840178543075602a428485cf15e639b435b8cf50c6619bc4bf846b12e925fe283850d0866261a4b8c50b0a1234b2319c50b0a12147c2e086331a5a2c322e7c02f0a8639b435e86dd0b9e12f2317c11d05ad173e2a1850b0a12047c25c84a58b82173a216c12f0a1614245768b1d01221504252842d158a18bc58483b91a6629fc58885c5081a17cc4b1c2e31ae518be5768091025e2c74252862f085b04bc58e85410c2e12ec58485ff162217cc21684190806128e4e3813315b510b64fb83af0a0e142c284850d085a132456d80e30266290c4e3804504b615b437d85010946264a216c50b0a1214344c5896312fe0f1c2168970894b27dc0008003005e008c56289c7097604cc5848b1115b6170c2648403094927de285850d0aa6154452180e315b5272e2a2802d045d171e27585c6900f06246b047c98a9627da38bc00f1ab9194e2bc844a8943128433743bf806a0efa323c1b910a11666024855507b504be580812f089a191c4fc84530b31191e097844d0a1214346948af108a22c6a097cb150c8e201c564812f08d2194a097c6170bfe201c564812f02d6141c38b4647900e2b24097816b0a0e185c58a85ff0c8e1c5e51183c71791191e5908807159227e43e487170c8e2bc423186538a0e142c4b74647963602440998adf075a00ec1d9812f02d6142c28484eb161634cc25d8a8314320b94086802b037204d432886530a02191c02180b301d201fa3e4c617162a17fc4e589f9025e07c4283850b03be2c0408280ef0f91201e01a8807093e0eec25e48279a1a1af2403cb210a8e0f1435e86dd0a16142458583b91a662a0c6858b208e2f04bc28386170a122c542ff89930a0e142c28484e5131118d60288d38888b38cc33641338a16143473b412f963604bc4fc844515e2398c0f6850703be143431a8133159215346838717031e10745808adf08a211bc4b5471782662b242228af1104e) (ReplayFast.packedGroup 6 0x288231ac50b0a12170c2e287651a66201a28dca2f12ea150425385310a5e010c31a851b076e10b4178897108961d9456783b10cde1c362ba83dd14b1146e4ba854100620bb428d84450bea097c6ff451b945e013c4ba86350a260bb428d82470a82129c29780430c2e0a5c52c870d156618cc2ff85f311ee248c38c867f104e0a1c17880ff08d20e14064470d8062142428683ab0cde15d4567844b08860bc42268287078a360435a46358a821c4c31a82ed0e1918d638986fb145e15042538531085a18d418088b310d61112459c5410086288c31983f30be615b2413ca2f0a82129c29886b5085a18d4114830185c60ba440384450602336231ac3b705e210b4517825f086e1112253c4a7100e209c222863505d225d231ac4a7100e209c22286170c6a10b44ba86010bea0bcc4914635894e201c7388765104e1114018825f0a8a08b433e86570c66043c70144a78c6a28bc02781ed0c2e0ae42538315049922be289866f058e15cc56844a78c6a28bc6ad84a71a691c3647b86328a3f00dc07f8082894f129c01882e10a8a0a2c517870d05e20a5c52c8287011e08bc33a8cef0a2609cc28f851a8e1b00dc01882e105f228bc02780ff00fe05ac69e8974894f28bc1db842d086e0bc2021c5530aa2129c021880705c625d2021c54f0aa61544021866d104e11143868974904f18d4459404384c2209c02f85510aa607b428381df0c2e010c22281950c0a05cc2fc882c8087209c02f85510aa607b40ef8617008604ac0b7818f12ea17fc2f987e48087209c20c8042904f15442a98632900f142c28688ae8e1b0ba4253c5510aa6129c31946738076286228ec2610459146e17c830114ea043416244a78aa2154c4ba84a70a3625fa253c6730aa2154c4ba85f30a3a185c2ff84a7085a051c40344a78ce615442a989750be6147430b85ff094e153c095880703da077c0c783470266356c5174673894e15442a9854f0e1a209c095816f0ce613043368133116728bc0278a56904f154c2a889750a3a129c17a842c8a3717cc28a851b11651c362a8855312ea17cc28a851b0a1614241dc8d330ce610b425d89a28ce715442a989750be6145428d85d10e26144c2a7816f0cda19cc4bf8133145e29d46ad810d1c8119ce2f985150a3610346ba44a78aa615444d38765088a209c12f83b705e218cc28a851b136e25fc6a1898f12ea1c3438987190ce619fc1168003094e13ac4fb49b7806a10346ca49a7904e10b42a98551088a18cc2fc85150a3612ec4ba89a392fe22ce01a8a82915f29d40718a24904f07b40ef812b032215442a98633088a05c430b86050bf2201e283882c8ecb142c2868a3b01c62b52386c5150a3621aa336c50b0a1a26dc07189a28a3b15442a986170bfe386431944a5885a0edc178861705b60ba422284a5145e0c041d28e00894b00f4285850d07d234e400a8051038e1292222c50b0a1a2a440718a28822f142436f842d007a010c135812f03da142c30b850d12ea150408b857b01320bd40e380cb08d211140718319144a27e451685c5074a00d47248356888b0f745174117825e25d42a0842d0a16143422280e3022e2b3c53a8a59075e17142ba866d0cfe022407f89b6888b04bc4ba842d0c2e289417185ff0c660bd470c41178a82142c28680e3159e29d452c83af0b8a15d4336867f0112201c4db408984c238da021c26b085a0edc09785090a9e147428a85530aa225d417886df131e1c345178a251a72010c02884451346009c71b86750cfa190435f806901d2022451080930a02045c51d84bb078625fa044c03d038e0222386cccb03ce0dc417a81c719cd0bc6285850d1c7909ae1db812f0a16143413585530aa238f4097826b0aa615444ba854f085a0bc408e850b0c2e143401e81c7029a06242ff870d145e0fa469c8015094b24a4065426b825e10b4178811d076e09ac4fd803d094a292c69682550a121b7c5798e71161a0ec42a2816b0312273c013804500d618f4672823f149a0a2c17c8cd91b9a170455f8a68894b142436f8af31ce22c341d8803d025e1514178811d04620c04252897519b229a429885c10aea071c6ad866f029a273c31e816b04c2009c732426b885a185c135830119b214c46ad85ff0e1b10b41808cd90a52143428580e31ce21c3425e846913a51c3621683b7025e266c4f28261004e1d940b5870c8ecb0bc471f470d8e1a27ca252c30119b214dc1ee426b885a0edc09786171b5605ac0c485ff15721114135857b01322a02250cce50c79111612a8261134509ae28486df025e1514738826b147628cc5108a3f0762170c2ba882684d7142436f818902d604bc2a28e7104d617cc5308aeb160e27141d785750b86009c022844484d70624738812f0a1614242b686fb0dfe339436e84a505f2293411e8869115e22cc3b289a7138209ac25044a5894a336255cc54513aa27cc4cd82550be62ae26d5c42d05e210b46d2842d076e04bc72b89d504aa27cc2f98e069b4b04746a9c03d1a5b071c0a64ccb8af60f7255cc027008a354a507c50b0a1a34ea505c0ff00fd281e32186ca940301146f349ff9c9a200a4c5c4c91315274666589e0886f062407f8d60885b0edc09789d1086e0fcc2168a070a47153401f8e24886f28746968509076e274436f8a0b075e04bc2a28437141e27fc503854d007e)))) (q (q (ReplayFast.packedGroup 6 0x101465b4e7b96c2327c2088cb69cf327dc64d4df58aae0fa2671cdf519c5211640a81f7108939de4a78949090e251a739c6a306c915f62be8446899f025c04a81f283a7175c1ec81d3099d39b62bf82809cc702840f94e5f801600540654e579be61302727c411165539362bf827e8bf705442ec85fa9c9318540b38e4909be0ed4423821704360c62724c5a50b5218541dc8df3108e085c18c4e4388d2108a720c5310a6e16b271fc33312451a0630e861b0c2a166c3408219043638fa5eac3150626058c66b462b97aa18aa71fce33063138f625584da9c6f0f1c2624e3383c20dc2712c03d0299387e10b821b062538662bb858e9c0f009c29383bc9c070f7c6eb45a38b4e168a700cdf50a7937fe26d84d702ca0fb26fac3b9076a135a6c5cd8b1c3d37ce10d83b90b9a14f239fc73d0e7e14f26f5c2cb062929361948a4c9bcf23bc27088ea90cf158c2b4886699c7338c26e4ddd89561a326ebc4ab09ad371e2558d109b7302741404daf996e327c1fc8ca696a7054c5a94dad91b623a424288e29b57320c63783f918c936561b4827e907f02b441f4d7f82ce0c626bbc189085135d630a85fe9ae70d343004d5183fa1ea2503c0471c2a281c0344d49977617d45de4d4196522eec2088ba49a7b04b40bb4d3980a211f2353c37707020b5a32ac96709ce26522d9c65502f5106e24586210ac613842d986a7083534ce0a882fc9a5b04b423b465d8bae133a23bc1f70cba05da0e9c1d308ed2b466a48ad09a1f154471043c5806a0f12530c04714c239d2678c11902d12946245894882f307fc0968a5102f1339e09281f299b3009c1de8405008e149a666c167062d331e01a822c936326c433a46a78d4e1c3a563c555158d2aae55588ee957f049455f4679805a391c33c822a839b04b40ba417d86d20bda0bcc17d039a05e25eac69d05f92f2657f805b0b56269a5afc62316a5205e1a1881696b7015c1264b5383fe35fa541c09715052c1e390831895ff016c66b4a4b808a292a577c553164233c42b5471d8c4607fc38e4ad583fe275e1c589d70bf92b465b28ccd16ad2afe1b582d68bf7197c34e871f05fa05dc17285fa9573003400a80849567013c026831894eb002c73948d194ea234418e88d490b30cec42c4aab89ca23aa541c1bf0189296601e8a588d171a2c11f4725812e06fc065471d9bba37d41c5469986521fa217fc71d0e4a1a6435982ff039a0e2a540c36d050529d61918335119529a61ec84ce94cf04640a64a619aa201a252cc1c7029a006c0624a57824612e2526c5d90bf9292e014806903eb07d43764a478d7e27e2250c0290822011459084a100d128fe02883ec94772bfc1e04a39821a173a51bc015050114fe2a1853e81e30804078469389ca1a4a435c54110d526de2a189b6946700c451c4a2f85ce397a516c3471bad1c2e6fc870a8e0b0e643824719824a1c6228ec5450a3928a607f8dc6889700c42254a25805e2aaa510c3950c3d1bde2a98aee877b009c1de43ab87561bda395c0dd0e55282e1788a4693f3150c5e44767807e11943b3466d8a9619b24fbc5ed1b710bf62ec82fc938327046f949e5834e13da4eac05907d5274e0f081d9039127064e0848d092e26124e0c7c309161f1a4d3c55707d9268e30e86150a16059426e805580aa07ca4c7ccc70f7e12344b548f791ee1f1c24887be91ef125c24989769167081406c81f2904f263c41388f7080a22ca413c98f104e2d541ff8b58931f268c47b898f1165268e4138b52931f23dc20b8c92916722cc65148f7881623da4c4c553047d25fe4bf82e105da315a4bfcbed05c62f424b1c96318be0bb45ea496385c60b845fa48f788220fec65448b3882e100464b4827904e2d8c1fc8b5a904f10241fa8b5e900f044c12a825115511d966ac824d02b235da38cc1e703ca1c366c682d68ce3143406e81f28b47168c29e40d381a6123c2ca84768cdb00d4533463581320a0a319c2090df2193c2848dae8b9f171416245338062343c11644a785ce2162252c6e10e39112e173822c860300dc0278a0a85e328fc180803307ae107c521844b14660bc4019444b80660f5c25289d508960eda252cd43083d112e01983d7083e04ac521850703be079c6a189d5039206e451b845f078e2132180c0331496100c30b85f30bfe173a178c5070a1a28dc2378451078e25aa08bc6b51a821a5a044c487115500ce019866d04c215142858509094e10b40448765077234cc25d880712ea18cc28d82e3136d022625383b705e210b4019866d004e151402183b112ea170c08b8a2f089619bc33a851d01120c0440385310949112e2b9844b0e1a2b3a08bc9750b860ec4253842d076e0bc401e8545006619b4021850b0a12143407186df1466045c33785730aea288404c82830a6619f435f86f70a3611a41be80ca8a6700cc336808906d2201a08bc3b705e200cc33680270a8a19d435b851d0dee0ba428d84450a9a11a408b83f31311146e285850d0ce1129e31980330cda05bc130812b03be07b40c785070fc10f0e0e38dac8067129c29a85330a5e010c285850d12ea150431a851b01c604cc0288a0f0c6628b41f985f3006604ac1e18807006a258a019c9750c6a142c284842d098200cc6998d7305ca201a1e1c3ab076e10b41788039023a112c01a802114660f0c04c86b7157e) (q (ReplayFast.packedGroup 6 0x3032423c5a90aee00e417b8c931cad1c566628e8b1139004e20d86150e2a3334189801319360b2c07b8846926324c41928944995315942b48966992714a417b837b19cd303e12f825118392bc664182551815164635b8c2715e22fe2278c5bf022e3a9c1088edd018201cc1c0837b070a164415785ab09e20f1c20f8e8309a612f237ac6150dde1bd470f83130596211a278c0c1078e16ac039861508d6107c27884db1d052da66068b9b191630b44d3c02d04aa38a22c8c1170702030403e8385108a0dec76e80730b22185470c854d1d7a0abc769841f0b563a0c66686ef16d212f426984f1181e268c4d389790aca25da607c865164a2f965cc828718552ebe2948e1896d3320c5cf8c31050e39da559c46108b62e624d3ccd1172e11445cc49a3981e0954647400f801e005c04249438f2e21463a284e50f29045e2df81168f1309545dd46478c8e324c2018ca28c8f10341fb8ca8822f0e0408b441b8022006404241179d82185406089a3134e2acc6db818907023b841c282110bfe017c2c8811712862cdc26284690c8e106c4a88eb11329106e2708569083621443c4898c8c8f3a6c20983fd09c22f945d786471959045e060861b15660d1c38581890702268c77083850422113430a85ff0b22131423484631dca2da415780e905163b4c6648e9b0ad233045df8cb3187e045c5f74ee58c2a268c1c08385042217fc4a1c59112862272559c3811565269e02889a6956718544d185ff06ba030417782f51566021401d84c4982f305c12a8cb69dc712146d74ee19c32153475f4edf87ee10342038ca893470e044d14aab95561fc2767c8b7115a13943f04cc9982e2edc61c8cb70a8a095433c4a3d87be27da4d1c0c100fa185451e80c100fa3af403985770c2a0d244d182af0b563a0c767841e890b332424289768923124445a4e0d9c1a1752242ccc9090a26120bdc17b0cc319841ce4bb1809e3b0a30ec455176113c606d861d0c36040c09181f30367028c27881b29cb7152c01a8e5a8167151c6904007837204d400380b297832e1c12a8bc0822f0a1c08b4edd81fe030276dc09b08ce032a662ccc511393b6619f882c818316fc0604b3b967609841298c1e924f249c19588149297252c4a84ed7912222841948884965b224445083410fb5199e3338eb4964b22d4044c08911490966596825916493b560a3819290bf217c3e7834110d13b4e14d82ae96732d9412a8b389cef39dc75288ec9da331fc5a784171915030610883851daa0e0430a8ed10bfe03042c881d91d7a0abc6a78ed30b563b5c76c8b3d19893b666068b4f1916096c5b44ed7967a227276ac6150bfe0e04060861503b23af415780db020a08241ae82ef06313b4e0ec82af062e036c377820902093abe3338cea96d32da445a848b11552da65b488b48ccf199c7574ed18aee10a4767c54d078e163a51ac09314693b362a48df49d9735a45324b69907235944494b3b967609545b44ec984a62e12763c54d1c3118de02486369d3b2c9412a8b2c818316fc06047c98f9236041df4b3d9d8a3a7412f825116793a7674e8b509d8b0974130825318213b0e2ac8cd69d8316ac1574b478ab20a7c66b40c1968e030470c846908513afe17a84c49d3b095459a4e598aa6095471044a184b612826fac2531d392d1e2a6842901812cce5a382551665348e69183a094a329444ac4b6184c22d8259bce59116d268e1ae82ef1afd1e367558b368e8731945a684111905030608086150aee16fc6808df50b1a02ec060846907020abc2d4829f1346209c2ff84bd098a37cc0a382f506261bbc75f8ce30f1a3a1c3a14ebf913a3aee6068c8b04b62d3a4a1c94312d2259c75f8848934716fc6fa8381055e02ec2c683850202268a6fac6150bfe16fc2bb858f0a9a0e1472f8ebb0b56269c41382a5020234042c88df511393afe0fd85651d4937d64a1896912ce21242b28df49d7716fc75d4cc58fc2139c45b49a38b5616a41da83e9134e331400c80171346211c25a837b03653af614f8ebb87020aba4bdc5690ace25ea75cc26104a62ff2755c25304c2306a61ac41718693a760228527804e149c1164e29811e0a1c7144dff8a9619e2422ce9d1089362e6c587ea9beb3aac3c4c6250f1233da34ccd8b0d321fca630cdab08120ffc6304cc58c2a155c6ff8df494a333144b3494f928629444a74eb78a8a19e275ac6250715252e4a584e510293ace2a58df09d63359442a4eaf8c4a16e2756c939064e20aa755ccc9198a2562148c267052130d62058c348837253c4a1894b08362522754c4e712853a9e30a86029d4b18942da8ea38cce33aa33cc2870cf13a8620b8b2a83b307640f481049d3f0bcc2624e9d83fe07ec3e64ce799ce0b6274dc995130e122c4b44e019bba380274cc1e103d2029c66f44df8e42137a74bc0490481338e6718c9a9d2b12244c24e93990617cc6424cb998fe32e42fa8cb6842b071410a45218a4201aa701c6151c06168a748c11f097901761f1805c9d1f36241144e8d87f239d2745cc7119160fe46334e89903a122c4124ce78c3a186c0908ce69d0f139c3c54e85932a20ac272898c9d07155c1f84e8181ba11f273fc623129d39f6243884e93af188c4eb452b804e14aa56ac62315a9329e25684da96bb329c73e841707fe2d7273ecb65080232aa653cb61194e) (ReplayFast.packedGroup 6 0x143407f841d15b604bc58885ff08de17cc6ea896c858f142c286844f1cb60fcc1fa840b15b634ec4e34025963a395c2a48e6f15da39dc176802513ea02441638ac5136a2892163c57b05da00c43458e57058e1c4c0978add16210f7612a812e858f39bc57683af0a26140416386f31486012402284a2858f0d841b482c714fd009658e8e7705da1a2c7378aed075e395c2a480990ae629fc0128e8b115d009604c82ed006215243288675045a009451483dd148500962a482ed006219d4116865101321a2c2978a2914860a5c69a89c7004a2c42514c0310d16094c4e38d3f145115ce04c82ed006239bc57683af1cae1524738836916120a0c13e8573052e290c745866f0ca219d468a822d036a094c73f4e8b808604ba73bcb1d1cee04ba391c5490e4539de50b83b713ea026401e81c70196113404c8b0108d20da45628e7714fe0b8c72d82611cff28a44e34e7787e62b242918ac48d17043c086868a8cbb04bc12f826104aa2a9c4e382f1163a395c21b82ed0cba17cc5884437942e0edc21b89f49caf17142e1868b94fe39c458445179cae145c28a868b04e5395e11589b10cea146467782729b13151413083bd1b121a0a4d8c9b10455083610681909b8b24940738850835f06bc6e24e4d8f52125445a4dc5835600826dacdc503c236d271ec579089138e625784f29c53167c3434e119cbe29226f5c0dd0901377614b89249baf15e42794dcf883a38b26d5c5bf0c3d1b66175886a8da31b643684d9180a210740424d87807610740e54b07807a2c1a699c46719f3026c0634ceb812a026c3434ccf840e2292225c25f0895330e23480c8962b047c0104b1399e63852583c1c71db52b060388d4e8047008c034472f8aa6011435b8b1519ca370a315c59f0e5e372a085c48f123504260858109021a18aa515ca2b12b12a8e7268e390d0d2a7e1cb85e30c3d0456052811490a3016c428487f80220074063424f9986093a41fc0af107d21462af83ec8dfb17a426e42d39b1a0b4a32ec5491c2117262e4861e8c6b15341ea4625827a052406f460d95462a7c0f945fd8bbe177429e45a98af618d2274c595091e16e224ec5d709ca17f221ac4350bfe17746b5448382a6139432e44418c1a0e2a1dac4410905065e1ef8dd08283162c06e84e905561cac24e8051032e0ed42cf86870a1a160c66786f5007216a40428619072e0e540c481390282181416889fd0c4a248a37ac205039116a601c80851a32068429c8cce89d303fc24ec19701ba081408285230e11065e39583e107be366c1da859f01ba1a1c2868211040a162c2c185870556065c24e80ff083a01f4274853d0dea187c1cb85ff06ba1bbc7158a9713b6117454644fd872e0d7440344e9893a01f40cb858b0b3e03743438583199e1cac1f083df1b3614341088205003a007c224887f03e6214430f449d8b3e0814154872b124a162c06e86870b06333c1f083f30a1a11b410881b50b5e03a408280b9017e1b7c27489e510fe16a424e8760832f167c10285870b06162c39583e107be366c1da80dd0d0e143427e853d032e1bf408280b9017e1b7c01084b713c91bf610280e901fe107403e86f50c3e38ec4aa8ac115ee297c4f8845d0cf11bd666786190b92179c0f989e502d2006c22441978e560ed41f0858709fa160c29e859f040a162c06e8687199e0f7c6cd850d0dea279422486fd0036065c58381f30c3e179c0b44b078226095458946f58e560ed41f0858709fa160c29e859f055224942c580dd0d0e14342e4861f10fe1bf40cb8a41181e2a7a27ec59f040a0aa439589250b1603743438583199e0f841ef8d9b0a1a08440748219003a007c10d844910fe07cc30f876109fa03fc20e807d181e05a418486f5143f312c375c2e3191913f629d801f167a0c240b485ef06a21e0410e8778893b1e3459d84fd093a1b64375485182d221442f1879690ff1cac6cd8d05088227941dc8211034e07ac50f887f01fe12bc3938d6b14822cf43b0487f872e18641c980dd0772081408281c9032e01e41c2811f0bfe0d6401088070ec11c260e384c480df178426e406d80de00040364179866605e236bc55b0c3d189666a8aad05c629aa0e9c4e103a516ee2b1887e86cf085c15142939b0e0c620e9c5950c42158c2dd87090e1e1b8c0e9418d82b606320e9c6d703a507462ca8eae839f020c02580510901072e0288082826f059c4fb8d11124a2c1a098c2670c4a165c0988293039e07446e741318d2a347435286a906ce072c6754003826e000c0984ce784a60114282c505044d203e19e8325101d3336632840d190531866d58c6118d60fd46394cbf8bca38f2659c6211cfd32b62f38dea97930cbc6994b378bca375a28ec0270a392bfe2f28ddc926317b466649258abe2bfa2d4c3b519f115661cc8d9089e316ac2cf82ae822f3b5c498832d067e2492060c5591791004e108811709e203041c080e901fe03ec08185bf055e3b4c75e85a900262cdc4234b698bee17e465f4b378aee15340a384bf1be60bda423c14709891c5659b889c8deb31fc6338b9b08ba2da2009c5ab0b5228fc753861500261bbc37a8ccd0b1a153464d8ee3181e2272009c41b157216ac2d48a3f1d4e0b6c30a80130a9a00ec7168ce3089a2da2009cea70026106c55c85ab0b5228fc30a8715108e338c649cc8b04aa))) (q (q (ReplayFast.packedGroup 6 0x104c64b495f98660a1c5d0474183ce187a2e3c0350a9611543a085c692ab152c66349538bc60c4a4a4cce50aa9240e4da8d2087eb36bc1fa8409195523d61298c1c91e3097c5b241f583ea01aa2aac5551d2d232e183824c9193098476448bf82ba136245ec59f08f522ee1a685e3072e0c5418981ed02c62d1c30f48af922a139c40148839a320722440c3330642220a2bbc5770c3d21ee19d887690af2fc41718bd2907f178c30141298252344241ec2e70ed520be2f085ed06b50f0622e802f078120960178da8902f119c55047ed812202d23d6c48912911e6624488aa8eeb037406b84468edf320c22e8b9e8ed7152c72845b389ca054c2d984828e23167c74146f38bc21812374c0dd1c511ad619689048d43056c5ad40658d4201943d180670f31019603280630f9d1a8643087ad00c21fb234cc5ed1afd1a2e2088a0913f119b61ef8dea8cbb154c571465384aa2b1a2e7c83f0f59160605285810501137e26f8d2a847709f40708aa283df098466c4025962e07bc01281dd1a02194c4638b1703de152470e8a5f047600940898395072e173c1338a13120608cc25f85331c62043453d4653804a0774680839911e508ee0128395072626e20f7c025072a0e5c3294025804a29ec71882f3097d00960ee81e503d607bc11d82f50c1a2c5c2a482db004a173e70e8a5f0b9e043c089828713e2071c2918cc307e603a407f8df51385009630c8603072e0e4c0a380248477173c087865d13e2387452f828704760ebc57484630eea2bdc22f8b0e847719744f88e1d14be0a1c04785cf021e1534509810d00620b6c0898ce7138600ec58b86b50a9219d4280823b009215d456b8ae9083a118c1ea465d8572173c08785230cda186417b85ff0cb919b61cc8393086601f4156465d872e0e4c1ae45cf962e19b458b85cf14f60b8c70e8a5f050e1972336c5cf14f60b8c01a854b077627c42628b07161e2ba4478845512bd19961ca83931c35173e71883bb072a0e5c2e78dbb0981173e17985ce8cbb19b422e8af68b9f38c41dd84c08477144c2e2810d0cde140411d85ce8ca70bb41718a131b7629ea328c50b1b1d189e6c682d889eb06ac25884f48ba70a7466b457389aa0fc2282c36b05b1140e01c8b14886f20ac4108487104910ce0ee81eb031d0b2e2f3831706320b2c1af438984fa09fc00d838887bb0924123852f146d0ec63508710871f09f404e8e62871314bc29b82d717a90d9e1b38923068621ea1b3c337067622a21b1c61517620c5a161ccf103e50ad66688b931732113c5cb428d8ca611aa012c0251b150a162a5854518d508e619f8816846b20bc19e8952845f08641b3422993ee249449842278a0608fa088c2551465043e1cb8433044e04441148e4b005a08e4502822f14de2b2c176810f118508be089839705c208bc11a88c2847308a40168e4b044e04442198113072a0e5c6dd8a6f045e08d41ee88c2846b0b0c15d823304721dac282422f872e0e6445d82bb117908a61138111072a0e4c4ef8e1b0989089e21981dd072e0e641c789df098a385c21b8a5304ce340447a411185b610cc4cb811307120e5c1cc8393044e29bc14288bd119608bc4ef84c51c2e04ac5298363051a0bd40e38a8d159620f412885490b8a07ec11481bb0cea1994289862702220b12117c2db005a08d44aa822e846b089c5378235021a28141cb828502260bd4546825110b508d633a802d1c960e5c142876f073222f40898501046a216a142c22714de044c17d8ebf1519089e15a839705b6043c42d89e30225043e08989e3072e0e547178abd0762044c142802d1c96043c1cc82270cea140411c8856886713142198113072a0e6421b88bf0466217221bc113072a0e4c1c789df050a071c537838705f60bd45464433872a0e5c464838f050a13142198a6e871f02a470e838e88670e5c1ca811308660bd45468251110110ce1cb839512060f761718aca858f154c2b5402587361a62000cafd025e00941638ac50ae62b6c09989c70066151421b83dd0a0e143420b80010866123c24a846912d515ce1ee82c7158a350c57680250a0e143457e846f11d1128e237889a80030f741638ac51a862bb401280430ad61bec3818cf30cfe08ac1de8001138e04cc56d86e908de2bf221bc025025e1974130825504be00c44e38a43086e2a9a163c3dd058e15cc57e42c78946271c163854b006a009432e8df08ae71424286844d089e34a457644a38a9600d41ee80250a121434097865d045619f435f84a3078211346948afd089e2bb2251c3f307f2283c56d43dd804a27d4016865d07b910064b884bc87bb0f742a2812e87bb27d41db8b1d1cae0094016822b0cf61b7417685d2858f10440974025963a0094531828713ea2bf416382db05da0b8c1748a1714fe2a9c0e3811d1c4a06244e38b11082a09aa163ca630a121b7c576857501262bf458e850b0a1a0b1c52180e315b611bc1ee803701fe013c04183f308022b1423484a28803113c69183be87bb2bf428486df15da11bc2a489c708020f74562844f1a4634821eecafd0802011c28486df15da0ebc2a4846907ba098409743dd804e08b4293867501d21404064868b038e285a163ca630a121b7c5768575075e2bf458e8e570a920f741638ac50a4611a425189c7004e08b433a8e8b0cdd128e58e85070c2e) (ReplayFast.packedGroup 6 0x39401045d9817202fc1174571924a11fc428456f891e1ea22abc0991b9a366453b42ff89ae27dc2f282d48137026c01f8465018e1d9c2a685790282163a15fc0190eb104fe31182bf0652176417f4139827204fa28ac5710a2a15ba281c5570dad0ece1d98502835f0ecc0d746258766189234fc3b31b2517f61d985fc8d370ecc6be4435876610d2327c3b31d3118de1d98e028b470ecc2d14633876618ca2cdc3b30c9d06861d981a083470ecc0d142c987660b2229ec3b31b9114ee1d98da28a6b0ecc6b5449d8766166a137c3b319c108be1d98cde80430ecc0104225876614f2111c69f0d3619ac35281bb050e0d920fccaab043a05ee4ff892280c313940bd401980c200640a7c53501e90186340877880331a0407a828b138e00643408769063e053c10d8217074a300415d83770ee100660a786810436006410b80110eda088c3b489d70f0a1d6c4a9873d066e07e4112873500fe0182111c681042e086c3b686990eee053c07a828b0032004424e874d04de1df41a181f904460ab439a807f074a01860308b3484471a0427285d702a60aac3b9863704c226d20fcc6810efa053c07a828b042e1dec1578565074a30420a7c1f9044621fc07a82330d02086c10b849d0a760aac3b687830ee609bc11783110efa053c0ec805f136914ee07a82230a6b0a2c1c082ac893b14ec29685390a6a1db43a6873e83f3088c07a82330d020a2c10d82170eda1e0c3bd82af0d321d34137837f0eee1cf43be874b03ee0d0c31085651d8a07e2137c21b042e0d244a942378f161e5c2708794844721fc07a82330d02086c00c821700221db43b486990eee275c3ad89530f0a1cf43be83b909ca088c112807f1d7508961128a24844703d4119876d0f0a1dc410b821b12a61df43ad873d0d321ddc398823704321dec2b28621186231345cf849d04de023c1114a258d021cf41dc877d0ed2007c008814d070e1d2c155812d0ef615945ef49d78d0203d414583a5138f0ab43bcc2110ef121fe07a828b003a004443f83a5055e08942c580ca90ff03d4145801d002221fc1588225018921fe10b80ff16791e0e3408217043603d4119876d0d321ddc3a6873d02a60a2c18d83a506920ab43b9877d045e07fc4da85d704b6275a3a6c21b042e0d1c3ad468181ea0a2c43f83a5055e089400e80110d02032c51282f508d21312340c0f510fe1a045128347138e1d3411982110f051d3607a887f144a271c17a868102d6087c51582670e9928ae10d8217043228ac1438bf717862c0c5ff4a2b8436085c5b68b7d16062e1a4e3c01d0022289407a828b055a0dfc06283a5145521fe07a828b138e0ac443f8a2a938f29ec10b8b3c845f084411747858436085c10c8a628e9f271c25c468181ea0a2c3a782670d0229fc1d282ad04220dec3c24a7f8032085c0088a7e8d03006410b80110d0229fe59e807f14f703fc515474f8032004453d807f01fe1d3c515868181ea0a2c1d28681044a0aba3a7c011003229ec03f874d94f6040c07f80f50516085c10c8d0114fe28ac1d282f5055e08943a68b7b178606e43a7474d81ea08641198255187e2f2c5c5822f03721d3253fc2170432310412a8bfa94f7085c10c8eb916651a061d980f505160e94157853b043614b410b8a6f06be0e1c2f18681063207b4510417b83fe05ea537c3a506a9298e719831094a301f47164a4d8d320d72515c217043228ac12f8251170a0a1c5fe4a2b842e08644c78a07850e2fe412a8c30931f2dfc12a8b9e8e8307943a0479383b21c9a397c2570e5d1e1e4c78a2a8ae7156c2b94505824a1412225c54508951c760ac8ac081bf17742ff402b87660a2c07a80de800f00ac00345fb864617ea242c48514a118de1a08ad48c17098470343a3880a281a02ec0e500b90b06193871c857f188c526422581ea089415f82110582099c3bc42c1857e08441be8784857f0e0c3c74225870603d414582ad06fa0e141c1821102821e0407a87850f0e1e4c19880d50d2a347435286a907460e743058d308447089411182c1057e18da06ec0dd0d0d297e10d821702a2054c3aa86990ebd21fe2c5887e94a70a2c159478f81ea0a2c156477f834e183a1d1c21b042e0e8c1cf81ff06361d843bf87448eaf099c3ab477f864a1d6c3c14737981e324a326c7390eb61d52117c21b042e1a6411783470692250a117c21b042e1a643ad8953128503d607a850f0ec103d6287877f1412086c10b8219045e168415182a703d21e3c39b87930f0e080407a864d0d5e0e7418d832506221e0a07ac2171d5603d2521c0af0f131e245c047378efe08bc154850f0e6d1e3e3bf822f0552143c3c7873694530dc41c3478f8efe2824287879309121e3c2c5822f845e143c5148778946f0f1c20f4a298702289610e850f0f0108be11782b6942f16543334a13897212fa117c50f0ef2143c3bf80db045e004c10e87809193232474e4a0d8a5a14e42c74a0981ce16ac117477f8a1e1dfa502c21b13eb051c17b49c78362271a2d2c5a5054504fe1d98209027e360c0d180b9020915f62ff86070bc60d52252c5ab0af9127624e84a5090527c614b82ae93c7154c2a28a0c93bf00ec04149c78436270e10c8370937307fc75a49b586822d7a17ecdd91a060bf24cbc28717350ee619b834312450ece1d983b9097925c60f0819092db)) (q (ReplayFast.packedGroup 6 0x342a002c14f006204ac0978a0b04aa00142a280f3089a07b430b8469098639c418c878f07b208b45668a710cf604442e286dd02d617441d28e5c829f04bc5058255000a03cc226842d029e071c2348391159a2b240b581891bca273a0a7c12f0a8a282c002842d025e282c12a80f308d2110c171814f15922aec20b81c7072206244d9414f81e611a42168a0b025e11341358a71038e0e440b58189029e37944e2444381e611a40978a0b04aa1134283850d07b22aec0e383910b1606246bb89c1136603a402284170a4d0f661e28d8112a90e461d282f5007a07b430b8d1706320d52084c0f3078e148a002c12f0a8a001422140d187fe2122002c12f0a16077c0f3850d04aa00144fd83b7037204ac0e4810901a2273c0998ae1106a0f6441b410981e60f1c41840d1882e2c12002c12f04aa03cc1e3831b0a0e142c30b8005000e10b42ff89f3193617cc0c489690832266a003c12b05da00c4116867b0dba12fc73889d90d9227ca002c12f04aa010c079844d09fe0edc0dc802d05da14cc11680050cea19f433d8ce50cae192436e89890482000c003839101a207f408485d4888704bc2a2825508862b344f083b7037204ac17684c30a6639c43c54443825e1514079844d0a1614241e286c10cfe255422189fb076e04ac59f875688870bb41db89d0885f283c56c416d8c1a27140b68a14873b1cbc4fc438d8a8e35c41e2419d963229f42a48031021a17144d2413183fe1dda079c42f03da141c0ef86170a1204c447189730cde246423b849f1ce20dec1c28381033a24f4426894701e60c6c265831512f224cc6fe8327104103ce0fd85070a1225cc304838d0c2e03cc4bc86010a0e14244b9850d12d6142c4b784ff06a220840a9844308e60e72079c1fb0a0e14244b98609071a14344b5850b12de13fc2eb8623137a1ac435486cd0d46184c2778d5f08e211d447e80f30c35132e0f685070c2e0c6c1948315126511ce35686b10dc61b340ea84cb08e613ba23bc507085e19bc48c850912e6142c4b781ed0c2e06741c28381109a251c25f812b028e0bd417983b710420c540a9844308ee0c9c49944ed89da2c620cfc21d11c506760ce819f109a0df449e466f8a0e10bc3fb88e28c370aa43df444382d6110a275c6170c05132607f82e5806e266404141b7802a020a098c42f02620b94275812b0a0e185c4bb861b036e25e4264812e8c37141c2848973033a25dc4a38cf703f6186a275c2e5026204ac21785070a1225cc4bb8821033a07dc275894719ee186e358866b076e06ea275c42f0a0e238c1c087f70f890b961728131028610bc09882e5029613ac09e8b1908aa0df43c282d709db0b8c53e44eb885e110e283850b0c2e289a172c42f0a0e21320dbc3530c0504c60f381df0cde07242168443085e186c0f885070a16142428688e312e625dc4268595036e06e4707845513d227ec27584ed13de39c425c89d900360b9448c838106f6251c580893d02623abc75288fd08de0a8c11880328fef087445247c5885e1e12337c509085e142c33783850f0a1e3c72284be8f2b0bb4586478f8eae28741718a028f0b141c48c475785da0b84545466f88aa142c2848295142513262b288a488ab14dc294858e888710bc283850d12d5100620084c488630e0c661442f9c46132422884551576388c264845908a204bc221861b03e207b4283850b0c2e1424286854d085e00cc11889ed15a604cc57c8a7714ba0a8c2c785ff0a5e14dc1f880171cbe12e41be872715ea2aac275843104ce24fa218c50b0a1224043fb84e511fd10be71184c908a20ebc09780430c2e14242868af9160a17fc2a085f30b862bd425d8e71085a29e42e286c90e2619bc21784311305170e285850909d6262a264c4c9156e116c57244c989922b94291845f13d113262e1853715ca117c4f48757083a2b3c07f84c88eaf110c4dd8ae5025e141c286842707ae00cc12d8b248b87110c2a6858e888704bc02185c30a1a14243ab84430b5e2b9422f845b13d22adc29183f30f1e03a407f89bb04c2009c2a287848f1f14342848443025e141c30b8aeb0bfe37542f98af28f0b15ac380864100d2011402380328b87170c22a845908a21e1455d478b821a29c23c2c52313d9170e22a845908a20ebc2d78abb13da153401f855714ba15d43c2812f00860fcc28585090a8a15ac37d866f160a17142e18a791c8a2bd23c2c12f0c2e098412a825f137e282c54c80ff06022c142ff818919862be42f983851ca610b23abc52f0a6e14e429a44c98a1614243e289a109722b9c2648aea8ea3002c4cc47499ce229c2399c5850b1a17f2369c2ab0ddd193649289f686eb0384072853c85ff0bfc0b084d8829f17cc2068d210d7a1ae436e8ce90da5004600c8011029e1d4a008c0110636006410d821706ea0cec190876312a61d521bac01100320c6c32683230c0e1d8a008c011003203d43c783a506ea1d443ab87728023007400880c5003203d4145821b0e661d443a482ad01560e943c1cba105c62e323bec2ed179d1dee00c864d8436085c32647798436086416e8c228eef054c52a47738436086461082e318651dc62728b528edb080c307814312e11da600c875c8e9b16bc529474b80321d4239fc22f031d015602c805481e702ac079473d8a76072239ac20501861cc634f81c88daf) (ReplayFast.packedGroup 6 0x17ac2f38224909f0a2c07a839904ee0db411781de906f06bc27c48358a6e17ba3c7c78f173d1fde2bd82248fdb006c0b446578766195a3e2c36d01422c023cec36d03bd1e561cc822f0a4d1e3e5cc8409172504d66b681348f173094618840918551e1602d82c88c0317f43004777816202bc3ce47659a922e623abcbbf1c9e2e9a062c0a314c9025e04b80c48e9317bc21747478aba232a39ec23102260bac186842f04491cd66158c2908a230ba397cceb01c50b262f6816708060b2204dc09b102d1cb62d78e748e2705a40ef470d8bfa079a385c03f08d2031a37fc54314751b660c5818308051b36022855312751b2620180c68d53113c72d46a3820203e40ef404b809634e2194c8d1118623141948922891b12343d7466f915e248a32cc12102d1195e71782f6891b236c24688e88c8f15ec6ca4627805a1fb2304c6091245187e17582d48c37122c4274617922a246c24589208c270eac25f4609922a138448e443f8346008425c80bb035e10fc05346058c6606722eac1430e69174642b82ed05c2316a2e4c5c905ce0b745e845c997b60b8462445c39bce236a2e0c1ad035200822bbc7a9091a22aa2acc0a3089114ee3238dae8a670e5c0ad81de8523165c14845278412036c0ef451b916a227424587a91bd622aa289c3690e4114360ae8190878b152c1e2450b80560a8a284c2970b01015e02b805303bd0dbe1b781de8a0f121c47445038072111227fc0a103bd13be2f18d72839b07ec19981cc89db077c34f844489d724441bb890c899f18542ad80dd07d9015666a887312460ca443b40018002015223bc0010a0511ce000873c88e300046d542d380020b4a222c00114cd110e0008882885f00042bb42c380020b0a1c7c001071d10b600086268823000438644038002133a200c0010b91093e000824e87b300043a343b780022a7a1d5c0011a310e86000876485f7000445942f180022882175c0011b19069600081a48247000409142c5800214ea135c0010ab107ce000872c83e300046ac41ed80021c2a0c3c001030d046600081188237000408d41e78002187a0efc00103e5067600085c914ad04ce01c8b0a800714641d0400180060002097cdd512f1047e4c6848b12f9042671389ca80d7104403540f38cee33a473a40d1874a0d72035c2610ed5010e0138253140100ce3cc88a4800f009c022825300d500160058db080070674001816b01e6141c2858043000a001c25e83c719360ba458c40078066010c00282dd05b604ac1db800302d639c408f8d5313b10016021800501a22abc25e82e3000d010e002812f15be03cc226804301a22abc54784010b820e32021c19d000a04bc56f89230a8a000c0b5804303da141c2858109080211cc29885c1195a326c1f9813315c60bc46b3824c826704bc2a280f3089a1c0437f86bf0dba34844358acc82130674001816b025e03cc283850b078e326c21789688067000c0b5812f000a03cc216810902e212fc73884c5163200cc71b8a7d07a20bac08685c50db21c4c28982c505f628641784109898a034607983c7000605ac00281f103da141c28581df03ce185c3028c9b0c19000e097854501e6113400180d104be042409582e71466130c1ec874882130344001850b0a1210b408482e905ba11c45454109825e034412f80030c2e0014300854501e6113428383d9159a17d4491814710590346001812f0a8a0014079844d151e2abc1e286bd0dba196453682e30b8a2b7c2e8402985e63692003ce7114d9000e00280f303be079c1e3802902660eac2168003152204240684003875610b407983c7025e151412f82e7089619f432b8003037209ac2918006875703cc1e380290266185c0028601025e141c2858adf0756248c0a38c9b085e207a1d5c617000a180425d812b076e04bc56f83ab05d209aa1d5c00501e607c40f681df03ce2a444ee8a9d0c1a11942e18a948053185c0028601005204bc4d789cf05d217d449183ab028e358a1d5c0050a0e142c30b860519362712135c0f3078e148c4fd40d193ba07240dc8a99025e141c0684029805203cc13583c707e6009c1d58443008a100a221c51b008e100e6f48acc875704bc014826304d60fcc02180f3089a0eac3458de50d8217d4221402981e609ac1e383f3025e00142268a8f075600a41308e6b0d82100c222444392ea100e3218e6484d704bc2a2819d00be00140f881ed0a0e142c0ef81e7032a2b7c64d860d16320ba4706851c833b0014275416d82da0cdc198881282db1f6c1998890806707c40f681df03ce05b2002c00504620674019812e833b03cc0ce83c70a16143400280e3083d06760ce80050a0e142c30b84030256288c09785ff08ee13bc276826b0886098438a44ed825609ac27644ef8a0e2452221c9cf05c626aa201c19d01e6141c30b812f0bfe12fc201849f088621e4491858b1951100e09783ff08062be20cec6170bfe0bd426280f31c6e148c2c582ef05b6141c285812f033a100c38a84cb995225a20cec12f0a8a10b40798e370a0e29f44f9819d021a06e4654853288ef100c20289c4822328e467d811088eb14bc69a442f95f2105c1ff842f138911ce20085c101e6113458c838d158511c672284bc88871424285878f1c8a1e5450843918b1627020cec4bf1ce228544f981b90339053e36e81118a92))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c3b18357070a0bd40098709007e03e43b3853b09f212fc2198ded03391c2610487088ec7353c0f081eb03b211c42138193128a2c1c374475f822e161c1fe8209003a26bc291870983b2063a08bc01d0852045a000c00b0a76000208bc1171d7e0d5a08bc1170e121ba43aecb0709891c2600e82110552271c1fe82090c0a1d7408b87091cbe009443b475d904e227208bc2a90422160c1fe8209003a16fc68d8a49020a079c1d080d90eea13e421484cf104e045c1ab8385113a2cec4b288490d9f13ec4ac4117938e133c4138117056a2262340c8b109f620e2302c0cd0e2915862138e7887fb08441fe444399ae002c29d805687fb110c1fe4541924a109a221c6570d021d8432b43fd8556084400e835d0552271c3b0801d06ba084415489c70da616bc07483fd07e6110c08989ad15522ab401385490d99110e00e821106ba0aa42df89c707fa161c2c186d30b5e03a423888cb1d9e110a29dc7251491110e1f98427169e323464589570a82009c3668c0c87fb0d74662889d0da63b4200ec01d07d70fac32b401d8b1600721fac53b07fa0fd464a83ff19490ff676f83fd12d9007600e83eb8d0208443b0401d8552007403e82cb07d6160403880fb01fe040c2df82ab0b0e15844c1872b14ca006c0518443108e25c22b0c2cb021e27ac1f8c10f0226045c1f884b50967062426243f19132274447c43eb8b0e160c00e80ff00ee0aa42df810301f61ba4367864f00e2091c03e83f107d612f4302861903ca15840538225096600821f8c64f07e233b40538619194e00821f8c5870b0616fc0f283f10e83194437e82248d9f38742bd87ab0ce30eac262401d8552007410b804f0cae091a306cb8d050e30822f2cc31050e2e7a25bc3b9096e0cc419c8818896f12dc491401d8b16007224dc03b1b210ece4cb8c2c8283101c69240618bd2158200ec1030b7e0504030854d083a340439584f5003a15e45328e0f0766028c36786570fda089437c86190ac105860b0879c803b0aac0a0810300c2153403c8d01083a13d403980fb01fe16fc15485af01d2160c00e8dcb0cae0d74369849a89eb1a043b0449b87e60ecc010849b09ea1cd42f284fd033a046425f401d8b060504030841d0206153468083f301fe16fc15582a90b5e03a400e865706ba1b4c1d987ed1356126c39a85e515e2268c228845f172d17967678996893738ac6648c7718e230b424d8b9a87672cdc11282bf8bd22312030c2ab00be0ecc32b821b057e1a042f286990e72297c3b180610ebd179615f86810e720d043b145c7980a095463544b786860cfc3fe44b59566320422e8b9c87671b4c155835d028201e403980fb01fe040c2df85830422206c48183b30cda1ba439583e1096a112425b875d1286347a25bc535004206bc25b84f6896b006c3f680a30b8e179433843b386ba240c20f83b314ca383c051801b003a35a425a81690b8e077c2f2caa508b62a5a25ac3e5096a14d22e3c1691c5618321d9c903056a1d741f880a700420ecc26243f18b7e07943a084770a6a17941f843b38766046408e8a9b154a2a4c2e38a6a920730941438b928a97152c481481b8b7e0aa43158e1d1356262c0f3414182820b2e2a68e2c8283106c165800b0282195e1cb85bf1275050636982ab06ba0aa455c8dcb083603fc2df85830422206c4ac82b514ca11243958141133607941ca84f70cae0e1a40dcc610f16266c14389da85972ae420d82ab010a0144026872b14ca206c48a82cb0bd614d240dc0ff05560aa41ae86d3056a318447c892b12ba206c44c89f9128127ce2d08bb080ab335402a47438e8627cc20b840b18d527ee2a28df493f308cc16049f3969610245a849ef8232048c26049ed850202846768ab8857b155415e862c93d300d42a982550dfd27762a2802713b91b3612d86cc8937114c24d4915943224524f0c11700fa1bba4eec26114c1276661a8b41080e2d124ebc2db1cb51d76340875c84a7152c1298a4a8da30f1c715449b88de126c3688a34928b040435180010ae51b161a1833d128915d62ba809308de1b142cc4915957209bc48a49d1846624aa3aac3270ea9273e11780210232064240aced910290cd63e987d9066a1f9235ac249048e149457d405580aa248c19f86b4938f2cf440381f1049127161218020937f2054754895093770b9c1748bec936b215c18a49b390ae35e2457c1e903b60642441c8af110526be2c5863e8f57028454040638f56018c450479d895a1362259c4b3097904a60948d2a871f1e741c749ab9b961f1470e80d703bd26962fe85fe933701444c1c98303cd26662278bb2931715cc20f40cb8806032a4c4c58d0b0a215a3f6c0150fd9260e23b83ef0bca14d24bac43d0d0d25ce1c28d9692e30e1c435858310ae0bc24aac00107dd093e0f8824e927f07b449ec5a1051603d41cc893b8b06161c499c85703cd246e009838691670e640f385ed1165245618b831905de0d7a3cac28b01ea06fc05f87948693178c1a48602921b0a5471249018b420a2c07a83990e1923fe0f8824c91fb079c0f888570499234618381e685ff18ec17f48cb8ca217a411248c587ca1582461c5a1051603d41cc85870e1922ce1cc84771a5d20d6141852f106922be5ba8b2302e22caa441cb75164d21fe5cd85f3173d21de23b83ec90d70e1c30f837090af) (q (ReplayFast.packedGroup 6 0x16fc38b87290ebe00ec03f802b009e0a8c141c57b06f60a0a1f8c3f107fa118432848c182660ada386ccbb04aa3062184c5e10f2d04ce08180fb000204cc157828b01ea23042bd829b0e1a0c241ae48c180020abc08180fb118201cc07d8d7511a51c3620f854d0e1923ae2a6841e91ab2f1412a8bea91a70a8c3a385fe8ebf04cc20f44c180020aba21ac45d0ebd04ce099849b086a000407d8103055e2314537895705ea35d415187c503be27bc26084d307d510d615b8133002210d2466c5ab1d0513c62788e82826704cc15782b7020603ec460c35f06ba1876009830983ce0c2418381df0f8a0a8a230c4610c3922a605882888e8b11fc071413380020144099849b098910de21b8e2a837f07140df81de886f3a1421b84870e8a261a444c397024a36fa439c9231112248c439832f0fa5229e16b8e410821225e010812582420492269c4d3083d1f661b387dc863b1f5418e87d88deb069c37a488986862302440c87906761f6a2ddc337110115a6491856910f2159448b45698ad216ea40dc81b12f6229c2b188a890f70c7c408480987720c844444331866e0cc418f880890b321a442c87ce904b3a2441546bb976237aa328cba508b23262085c92102161ed222bcca308ae32c225bc825078105b6328816d0d76243a19ac4b7066a21ec1a08e3e90f721ec44b48cb876e0d52461c3b711fd230619687f8912b23042c048218aca261a40ac3971265115e22b8bba847317ac69a4235846a1f8c40a8894846b08e411a44f389e62082460cdd119fd123e3df896b091e25da45cc3c711c5186e424861b10a515be45a856f1155217e2d18480908f01244d8481b913225742b2895a902b0d0445c46c58d8a2cb2409c54d08c638b23f7c8570bb11fae4c487978026079a0e8c48703a11e5620289dc8ee3160c461457381721e520e9c48b03a5149e1cc852680b301642b9476f8b0e160c00080110449036611880d88b6716cc67144fd872613f209bc5ed026d1d9e12d8aee8d131a24633474589ca25f23a1c76f18d51d0669582451be51ca6006872885f70bec42f472b813a02841d54713937637ba282c50505ed06de00681b68d770cf43ff46b58d761ad2374c9b5042e0c421fec3f1195e2ee422b8ca087e30ff41f846d38a5e005466b46bb902a0cf41a189508d6b224c45b83410fc11a6e4bc896f128e1dc4410465182da21e22ecce1f0d3514ee25a853b08be2e4a2d9c7971d0e1d12092c12503bd16760ae8db70c321d0229dc4b518d114d65ce845318f113ce271896e8887100427943f19036244c4cc43cb8ca214d2194c8cb03cd0b560d18cec85571a8410480570a4e335a154c2f705030dec16c41f1842e215c0f641d780ae335a0d0c0b9017e00820c6c8db0fe2138c475413f9672098447a41398c460e7a066c1a90b35007606685c28003000400e821110c901862998abf0eb50006030800103ae04e42c58b3d100e082400e874b055204fc221815b031a149429785310b3a17ac4da82f10c5d04e60d0858b03ae01f403080ff0bb2000415582a9003a0ca46fb898f15e204e416585c68273117442388d71182234c47388cd081204e20ebc58b03e20074155806100021d2c1548657167a091c124813f002a005c297853103ae081414082d5145107c62c580ff003a0aac2ec80010e960aa432b82fb1bee07c44c78af108be268a030c1a100c10cfe35d8c8a821300b408442fb85f6235419e87f285f70cfc1a187ea827f2cf44038247049e002c29d40618b1604fc10885d900020aa400e806107961ad417d43cb884e249417dcb3d10c9018610882db055200740818df7007601841ea852505f6051c0c8815d0b86291407b872b181e36b465c886885f7084400e86d31bb603da030c2a91bee03fc108801d0e960aac2d783f300fa10744f082fb1556018459b83cb09390bee6458b9b181a15144e5855304aa38d2030c211003a1d2c5558b3700c214d209fc58b042217640008013027e10a41f882091a9e351406681eb10ee0bea1f8c01d0da61d0c46d413f8b0e160c00e874b027e11c446583f113360bea1f8c0ff00be0aac00e83f3083e01f44f083d7102616cc25a8c6685f7084400e83f511b507c646088d311ce23344fc87ee827f201c4fe8868827308cc09f40d9822607c2000c01d0e960aac21a800105f5035e06b80d90a79000647c834705ea004c155801d0e9604e421a820904220aa42c585830b0e1ba41f881e70002232c2e188db16ba29441fa43f18866009407f8a5107e2279c0874001803a1d2c4cd800113051ba603e87090852109c2198d470ece1ba438948f9855600743a585d90cae0d722ecc01d0e9610d209cc01d0e960aac1c2813905f7195c1ab41a1803a1d2c32b4139870a23145378205003a1d2c09c80ff034206240e441398bb2071c0de81390302346c17d48c58bc617fa458c1bf0d451766104818f0bb2274a43bc47712a9211e22e840711ad19363268698902700741088aaa8b671fbc46988e111ce07fc2d946c58d8a204c19f881e903732844898ba89033079427c479d83c2029c13747758b0e160c3004763835e15623afc44f17691c4e4a2847089eb1f844498327110d0ff622f845108b62e8a1f5c1f30e2500761088587003a160c27a89a4803b162c00e41178a9a10a200ec2ab07d60ff4104801d022e) (ReplayFast.packedGroup 6 0x24ea098c02900ce181c2a38957084a331441382150262134210ac957000205ec1c082ad1ba217ea069c0670c0e1584069803f055e0004008802906f208a412182c9054e08521bcc2af00ce0004282855d08e1034e0008029167a24c466283c70192052c17b837901a515863038067000200a42ca84d70b7e10a466284a90dbe15c423d85610bee1bbc0bd85fb8b161e1a2fbc00106fe0a9c53a82468b2b181c2a3cb3d08523312282c24d16b6092414e81bf14e9136644e87e109c622b2044c5f70bf202221eec29707b91346405832d103d120e0f384770bdd10de42b831288430a640ef4411855a0adc06d82a287bf3744158406593ee0192160cb9f164e096c5bf40b392be02cc48185470d7a1b74709860c80cf181c014806702c30e0435a413182e605c4098408984ba2daa033c08900ce2cf4157802902730bdc1bd8381097e0adc717830d0f2d019e0448b3d00ce20ac303882d0aca2d44014813918d6103c214881c82731534647814b09761f3426b8c9b078e1b442c784fb1bae20a2033c089167a0abc014806705ee0e0406c89f1056e242c0098797050e0bac186888316b614143514067805202243038b3d027208c40a584291936019c4b486551092135c254856512ca323c36783810b0a16344df82ad0e820b0449641398a9a00640a584bb09ae326c74283c70b1e11542bc838112960adc42289b900de1abc21b86f10cce16dc2ca88208263097c59740d39c5e12fa059c9030166257a044c607116e1f8404485f70bf205cc5b54089916a1f8430388b71d9e33140148929114a034c1c08013112619b40ff88ab0112285a069c7a9056e02bc1c180c9027100a6303813104d600a419f813110c900a6303813110ca2aac13580d3000200a42148161078e05ec178c8e303f31ebc24488e8827321fc5d04131826204e43f0417b990609845a64139843a200a098c60702620ee409c8177867621f209cc60702620ee445b41318052181c069813102f62d3c6458261000231fc214842707ae35443d4887d027222b41ef88ab09120f1c452413982a6120c37386b30cc605dc096813910720e0c449417b969e322c13088b68263034c303817b03f2181c014842702622cf426b89570496134469582f10e4107e60fc80d30c0e00a400087a91d9e10a40b083c7115622942448e9283f3181c491821d0c0e22da0bdc33507723b3c43e8513054e08a20b0c0010022366c2cf83df0902058421080e1079a0082098c1f91d9d034e06987f101a623b430380d304d604c419f88648263181c069826b00522aac4328b3d09ae23bc2b2841116a1034e09888030262248430381311246034c2b283b90052322c59e8b5102f6135c208c16f1b3a2f7a111c1c7121904c610e80d2823703e408d40d381a621f2094c37710e9034e30384d910fa034c0948607055a009445b87e1116a224c310813903fe1ab438f85fb110e04c445685ed12620a7c0f3413182620bb46ec412981a6181c0944137991a287c17683771b762f72094c0f7004a21f445b87e1116a18841c18839025a0ddc44682230c3a22b409b8d2b0252371c72484108c3b066c0fb812d02a61a4c0bb8d2d05c6196c1438e7284472f7443e8dbb143d034e3038ecf0052088c51e822913ee0f5c06987e1116a224c45581ff03a224a445240d3854a034a2ddc3831075034e45b88b5115618843d480d30daa1c1c27442238446181c76780290fc222d444981ff055a24a445281d1032e22aa111c60710fa22dc3f08887070620e409681f706ee223415d819b04462f22289c5130fca0c8c3ea45138676202218ec5bb06390cf616e82e918b50cc614d8e6c864b0b8c642418d866206343fe83250ff1063619e832b120901be2d180dc80cb255c5ad806e80c7367c59e40298052019401488650052231c0318029067e20fc3e7406380521bcc0c640298052181c28980628053181c01485138c0e0874337833f0cde130218fc87b0fd20c7c19b880a80cb376c1358b4f067e019226cc61d0fc1059e0b383b9103e0ce43ff44d79a22255c26b84d90aba2d6a157c393055d130612e88f0818308a412389250492059437e40678caa019c2b38b50805333145a78c8d00ca03040008c7f1da213043d282ed143e03bc5ee80291735030664680250f6e0bb450f8bdd023a00a45cd8287185a191c1b4829b08210196032886910c200044338c8a80c721f43f9801102ce030428980630fca0c8c3ea86570fca1f8c2b187e68fe7059c060887d0fce000430e87e50ac61f8a3f3c2e91981187619d88b680c70cec031451385d22d9a135c85907721fcc19c87e682cf220445040c1866a326c662866f0c3a0ee418f8339102239e469581671a2224c46e28cbf0a26030455f83a704d51fa63ed832111091f3e3e78337063e1fa23e7c7cf0642216a460c0db1b7121ee48387ff065621e23dbc66f0ad2322a328c12505ad13ce27989588c3b326c662866f045214ee1dc833910f512d629d84b518c913063378ed1067e21e21ccc4950f6904ce09982af87320ab626082ac826719441af835d0266021c00082af020603ec30e47ad9a9a11fa328c8c50ca11d7e01c84c48ca304cc0438001055e03ec55c865106a91bd637a828c8ca3004c1bd8b0103da0a8a099c1330afb15f41af4461892a3a521fec7ad0f6d04ce09988c1055a))) (q (q (ReplayFast.packedGroup 6 0xca21b9c5790ab10dbe6e8895704f90d161a3834502650d9e48c839912410cae53283f0864b255c20f41c183821b22190c0d904910aae15588a4863b1efc055884c862725e4270896e813b027427f42fb8f721ddc2e742f397ae2f8c16e8e5a859f221c43e83210fc10b26179883301561e9a155c4930f5109fe2bb889c84ef0c4c188885703d215e43ce424583d21e72114c1db0c4a072204fc09f03bd08561b387d910020ce441141d78cb20dba0cac4b113c904de09b853b10e5017602e88a4831b396c63241378a2621ca080c3fd128d018e0c6831d1c1101763cc87a880ab31ec2f98c7c80670cb4406402981b2075a00ec50f0039009642882c8803b181c0148025020200740c98d45028e00cc6a7820902b6057402a80630e2a21dc5a78c8b18e2101444e4033805200940c98143028e0e1c0088033056e160c2c38137059e26ca019c029056e009400881010b06161c2c581950b5e00940c98147005201540088143070e04ec0a28101003a351415685bf0516187c43583dd04ee0de429e822f0f521c5443e805d006607761928c48832b2bfc24e8328826f160c24e881482631dbc15b4029803a21940128193028600a430380250702082c66d86c3020200746a280630c0a21dc5ae88a1110a21e4191813680c700044948455085215342c7852f0e9100a63038029004a082c1588101032a056436188ff19b6018c00e8d450262077422a833f0a4a15342f781e70b562334214856f15a232e445041dd925221dc5ae889c82630094080820b032a056436188ff19b6018c00e860503ba045c19f4029804a1b0c00e82a70052365c2c1837704fe04c41d98887116e0c8c43e413190fa22dc098895f03d717cc2f241dd92521c520b0c4f1082104c61918886820307740f581948183090c156406383b61cea00ec01d055e00940318ea7167a030415b871d1185030600c877480c70abc0128d4504161b0c1d08b3c803b00741568b3d053e0064157802500c6056c6a7893b056d018e00e82ad167a0a7c14b82af004a064c6a28143028e04ec435401d80c600941058cdb032608a400e8147016708743044063967a0abc0128d4500c60aac2af842680c7018c1568b3d053e0abc09882b680c70094361806280533b54012c1010452181c0598029004a376c555886511da0adc49488e3055a009417d8b3d053e19b4283817a8167181c0128865016600945558865167a030415287af005223b46ed8429078e238c24a817a8203009443240298052009411488648053181c15780251bb6219401482ad0b4204c459e4029804a376c49488e300021ebc4328aab00520a9c1bf80c1019209140568840816723bc1a187f0804b181c01240679ba215ba012c067004a00a4059821502c20eca059c067020202cc01482c101d2004c195854d05b608642bd8381102a1bbc5a78c8b181a3b444fd42bf90ae0c5a080c06704c600a40338101004a085421483b3057e1b12080c06704c60402164c93107d227542ad83168203109401480670166009408082c900260caa164c2c90af60a941b9827e884b00a405982c0867f29dc70c82a285e702c4057879a82032d3c6458b9b181a319c080828b02730e0415641019642128434280af148d00960598067004a00a4114833f042e0bcc01f854d0a4611a404d845502721094080838100de109c377878501c5109621882b68273009416d8b4f191a009c3918c87097604e219fc0b300520bcc01f854d08d238642ab832b87021042179c06704c610a4114889c859310a436242c187020ada13ec5ab07c902ce30380b284c739ec1318b6508122d5a131c4170816329212cc2c10fb502ce0008067004a00a412c8215016616fc098822904c60afc21286c484c72d3c7688c7f173603bc3d2422989820cfa098c001002208a2059c02900ce0b6c05982c90a461ad46338ed1067e1daa059c2590002004413182ad0b4210a42a6870b026202ca131c2a70a8109662d780670052098c19582f304b20ab414584d11da21bbc5ae85a104fa0a8c00080110a9a15ec40a44d18d8a0de212cc2db06fe096415383731b0a10962128bb7050e30e2212c425050e2d1420b8c3e884b3a845df4259827e00042d787a5106202ac5df8b8304b22caa179c32b04c6019c21282ad05160bca212c2a7027e22743ab80011cf615dc143862b13b10cae131852306550f9607382a286f32d3c6068ed1191615143b3432b85920ab4145806705e716bc35a8b4f181a3b4464582850ecd0b26014800106fe365a160c885065e2282131c02905b6019c13186b5057f0e04014427d926207a469785eb062d098e1f985af169e303475d8c8b04b3151428e85531c69095e2cc8c76848b0b0412c826304ae2e12044c32b1269019e30380670002004415780891d9e326c59e85bf0453109c49d8956842b0a5c156837304fe1b4c13e40b3802a109c388872e8113019c00080110052022405984d70b7e153425d82f7042a08a4122873c842b022405984d700ce16fc25d8029095a0abc20082a88263109c1f289570e7a34aa069c535190102ce59e8607198a0abc0338001002216fc15f83ca8113034c157860700ce0004008854702620854303802907ba255c2128cc5104e02cc044896881670b6c2f2895f096a0bcc2f980b28263019c1578001002204c410ac2290b42) (ReplayFast.packedGroup 6 0x68e2688cb4833f1614194418f89f6214a0c0c6510631057618882391af1056623b83ee828b0564452413b8f5a0dba093c8311136227c44881fb1131044610b805b0041037e1188113085e035e0f3829f076501f614f88d0803f01f407f801f0eda044403ec01f0286035c1a98192803f007c07f807c819739f4429407d80fa056c06585390a5a086c07a83950dd1032e03e8209019604ec0a281a30a661b0c06f406186961d6c69b85cb00c1037e0a2814702b602cc15640cb80fa08240ad818e80fb007c07f801d074a007c10480df0302051c3328145019616342c28357055a0a2c07a89a4803f035c03e801f01f60abc33840d781ae0072066c4cb113901f628880d702ba033406b82a5149201f40f281e303c2007c1048001024e398469a819f0c6614e429685fa833f07940f0809f07e2181c40d88a507a6067c1a7412786ee11ac09384bc819b035c066815d83c208246fd40cd94920e1c15680cd051603d206bc0d70223062406fc01f0989035e1d280de81670e1c1b681a9035a0dac4e2829280ef08bc29e8190803f035c03e801f059501c63ad84750dd1007e06b807d0a220f3c03b817f0976007c16a83fc803f035c03b8147003e000403e86070a220f3c03880fb08c6136c059821b046e0442059c0d700e201f407d84db003e00040bf8209055e077c0a380cd016636ec31785370b960afc0abcb4703cd02ce30381110e2a02cc2e141118c0e04442b48617196d044619e8a1e80ef144400080d700fa01dc038801f0412064425f815702ba056c0888a0505ee38bc166817d087d04460ad863b02ba181c0b5848b0c120442245c60709c10f4e26789a281af007400fc0d701fe035c03b8209003e050c038807d07a638b4296873088670abc0ef43d38baa03d41cac3a505160ab206bc01f01ae0d4e2b98281874a0ab20c3c2af037d035e3c9801f874a007c14083c7028e062409d8145030208241c38395030e032c06b434f8cb22462140c3a5003e062409d8145028e0e1c1408187872a086c1b581a3030d0a0629180d781ae29244e141f39272074e245893682b3124444e40df841202ee08280db0559026622a8280803f00040e98159069e082400f818f013207cc01f801306a602ec06f822e86a7000468385250d4210420f9c01f0e11026610482190e1200fc04c873e82c3153453b415983a60d3c00f8209031e05646aa8d470a6637b40f98001084e255c0b041f3879a08246aa821903e61cfa13cc8e30a0e23b20f9c0990209074e104801f031e05646aa8d470a6610cc00083a506ae0e1c47f82ad051603d46ba85ff0822213c13c83d30bf9028647088e711ae23940e988de803f007c1a3834f097e082405084ad0e36144400981f305ab00643b041f3855e01dc0d1859b041200041a98cec8143007c0008347069e12fc0c18013055e028410c80df842e1042050c0df00ee01c410480fb055a048c0ef859b09720284298824d0a15007e1d2801e822317442b48cc117de39a462c401f803e12fc03b818306ae07cc17c8111095612b416a864d0d32149c10b859b035a0e1a16ac20904360b5c1b582d48223082468084bf00fa00042f486670ad218246608bef02223162333c5e900fa0004270c5d109c2258a2f4c21b01be39121a9c0a10821007e1a9801e81bf082425886f90b35007e2a684bf14a217fc06f85850bc217f41c3801f0e9d133e1288c1e819b06b406643fd8d1a22fc26783fc89c31c5427085650bd113864b3898d09c226522f4c56712d1133e2f48a3f00a210ec26744fb89f6264232cc84309f6247a32ac4fb129a26040fdc1fb03a118ae05587b28c4b11fc15642ff93ee0bfa176c46b08a907065de82ed16e500f6064803d038104c606f85ff0bbe04c20a6c1bd029912ce21484b30c3f0e94099461d855e0ca2241c4010905115e395853c886b203c49341b3856a115c12f8435036505ee0bd825d04be2d8a22bc2b504be115a1f0c3e110bd18662a28e8f0ad918361cb893a8c0b0de470045fb8002163a2bfc39303cd0a862bf82a08bef08643fb45ef802200043c845eb9b7227b22f2c21b0e79173e3688c9a8b7300044b945ad86ee36121f1c5ab09420f8c26045a791da16566ae87ae8aef0cc40f34149829204f401043e58af635ba08ac11507c9158605688628ab31564471455b8ed62e4a150c2a11b71027e1b9809f1c7915663d7849511d90f967078e3d0b560f9400a824c8a8f1c4c29d89228a83215427d89928a7732e45b48e928a6b103c389405580aa31da289cbe908a62de2282c12505a113fe69780e30545110e40c844289b71a1c23e85a707dd10c6218840e89af013c4ef44d1997a17cc65d441988fe249420c44318862168c343442591ee10920f9c3971c15070e0e181bd03e513062188480894300842188974893b12f425c8e91098910962128967092a1eea247c6210b7111863a28422883311f423d80e51d85103e230848e87d307841b5831884c7098c1f4840f081a10645aa440f87d2328c2078b6288c311843e184870f8d124e72688a487670ecc0f3443181c21b5a212c8f712b1105624080e11c79035e0ec8209020a035c0c7413f993604fa203cecb1c1d0ff61bc84da87d31054203841316b10ece06c85ac874317cc72c439992ae092c40a41b3993a114c5d54127824e06ca1bcc6150c32)) (q (ReplayFast.packedGroup 6 0x3ec039800102aa0abc41f86f300c6180c00985dd11860464208812503ae0b6208cc01f055e040c07d807300f200040098309082204e4010811905ed055618d82170436006439c875912a61d5209cc7ed013903b606c81a881d73a9c461403d83d200f436480371aa9023620a8e0e80cf0adc158821300cd01b62a4802705d20974116404380860ac2035c4170a8a017c01182b101d237d416e80430502257a021c57b1b72041410782ac804701b46018c5718be151412a80eb011a2d240138417008a010c5c880ef0046182c366863d050e16bc6728c2316420a2c2d682b28087010c0b580ed17ae317c046806b1691010e62b8c5f00da300c12a8553011a2d2420b80eb0a8a001c021863d0c8633943818dc3164215ac2b6828b0b5e0c8c15983a5189d03b662b8c5f00da300c12a8553011a2d2420b804501d615145178c4f074a03b4003863d0c8633943818b210e9a15aa076c08d01da2d22046cc5f18ae02342098c5a811b023401a802d18a205545c8408180a21074040408d82722e4401b8c5718be01b4601825501d615141f78d3318aa055462886a9089e3954046415587de313c01b80eb1a66317c62b8cc30a4611a43858207083a025423e8c5b0c0e17e4097414d8a9a118c2c7413998be315c1f78c4f00da300c2a2813918a20f040a686b88273317c1f78c4f02720b9c5eb806d1806095416d80eb00222a1c2a6815516360a1c611857b0f5635bc21b83ab0c0204da0aacc5f0a8a01b46018677029b33a432e8c5a82730fbc627806d1806317c2a9825508423882075c06d1806317c2a982550a8a315c07480eb18a601241ff8139029a055431686750cfa19dc07f8cf30d7e33a45c883db0b320f042b5846d18aa31442438463134e33fc611415582aa04e20a6c139029a055601680ff1721053616d813918be315c0758c5307fe01b46018049003e03a412a8545150e03ec07f810317220fbc62782e707662f5c2cc80390a0604640a68c5518ba117c33c8c230ef20294239413998be315c0758c5307fe01b4601804901d2154c12a8545169204e401380691bea1b341d1863d0c8616c467287031b861a0c0aa832305f903ae075816f18a103ae074806d1806317c62b840903aa2d24075825283ab315c62f806d180609542a984090a8a03fc5c883c10d7233a41f78d4b0842313a0b7c01f18ae317c0b7841709362d220b7c01f18b6126c09cc01f01d201b46018c5f0aa609542a28b49004e01140348df50c7a190c16d8ce50e06370c2b6865d05f217c41ad8c4e81db05bc62d408d806e0b6c5438c4f08962a0c5eb8a59078602541d54071809e147a036cc5f00da00740368071053e2a1c0468b9118ba04e407641c78e8e079a09ccc57169209841eb84051ba2205c62a845108de226c72188a281d7116c62e408d80da2d24130854500e20a5c611829f05162a1c5448a85087e0a1c11786750cee33bc67482730a3203ac2b5808d01db314c468895681d7105c62b406d809e1514038829718460a741458a8707de313c12f80eb01060fcc03682e717ae03b45c8843f050e08bc33a867719de33a41398519084215b2036c04f00e20a5c61183ef189e097c075808307e6151414e828b150e01b417b80ed172210fc143822f0cea33bc139851908421862076c30101fe2a0c1d5406d989e316c303806c81d7313c01b803917222f5c17b8287094d02361de867519e6009c02381ef1b1204e452d8e1501da03ac31085d709ca054c046870f09d1023637281d5011a1332079c54504c20ef420280f2827315141308405008e0822038c071042e0ab40e38b491a6a37dc292852f069626ca038c139038e2d246fb82ad00e213bc13583ef189d071e62f892518a601c41de81ef0cee03a40e34071855a01c45c88a87050e11d4611836d074e00a20e3cce9038d11d61438d851845071e62f82610a8a249462982b1080a1cb2036c5f9124501ae54381c702360b6c28e806b0cfa3144320806d1985046e0e3811b14b101c6140801d1a6a0c046fb82810a4a056c038406d84c2071c54380e90236315c17a8417189e11d4036443f8122023c21f8c548107020c00f808488eb05cc62d443f8a12308a210c5f918b50ff636c872887df0ff41ec83ef084206241408c570a2212346e88d8709890ff6210818b03060fbc1ec8a8707fa03f45c843fd950e0a1c61183fd050110861f783d9010d0fbe1ec84b300762a1c30f818303160fbc23486c887df187c0c5818903060f64259841d18a6317c5438b91074a0adc15683ef050e308c1fec7c508410fbe156828b17ae00c42a2855107ce300c12a884687cf24fc15643d9803e187a1e9c4651a0d03f601b8a83036e03f41ec43b38aa61b2c67986390cfe1bec120822d0646278a194c32902b10e56498892509bd0dae1bd835e86a7000411b433d9346097c1e94327850e30c218cc01f0af90c1e2a0897885ab18ec6f18dc0834b105c3b34181834a0602166c50f108104d62e2810d02690b0e02f801c82f3007c000894f104a3a6c30d8617196605e215fc4d309790a4e08c814d058509261c182ac821f043c4ed8dff149d074e000894f003e000441283271d5a074c4964239874a2f8211bc0870039027e23d848103d2027a117c02d04550826013852083f71ef4055884a835b0f9c30241a9860e092208dc01f0235) (ReplayFast.packedGroup 6 0x3541f9802118ce1bac72d4021812203541f9802118da01ce17183a08043024412a8553003e035408180fb00e601e41f980211cb614fc16d82e10be20abc5f087730a1e13b415f8ece8123002400f808b0166035407f8b7f1822302c6008c0709363034602845d182600862e282e30be60e32004c0b301aa002407f83d7011601e41f98021003204e46008c0b18222dfc1eb800101d22fe404782870092153409282771d023024229846f0212233c15d827480932fe4143808f18221514051845d1809008607f80d5016600245bf802d182215440458c0107e6304c1718e210be63032004c3d70166035407f810301f601cc03c83f300122e644ed898f009200845cb85990d9618e4563828b0b5a0ab2024c0ff01aa022c0048b8d00920b8c5d0404981aa02cc07f8009131e022c03c807317122e345cf8049075a0f5c0538b7100620434316867519ca1404563826904da1d2c04840a781fe0354059898f171202d407a874b0ea6099c094837b014d02d606a80b301fe263c5cc83f30ab60f1c0aa40a7800210440a5891a812321742e0837080130f5c04580d5020603ec039807907e60024626825501223124535800101d204940108c431842117475b4091989203a462384530b3211bc36386db093100261eb808b0166035407f810301f601cc03c800107e6029c1578021021e007c15a800915e207740c64009805a01241d680b5077e31ac2e38c630122166436586390cfe0af400440b5805a1adc3608cf319ca19fc3148599098e31ec12a862d0aaa0b6c17082f905262f62010c57b043202942c08d4d004237440918ab0814f0f5c05980d501d2029c04780cb01a6035c12a80b4824b15e40a640b5803202cc06a80e907e6063c05a8c6a81af032c1f980a701d2035405980d30aea035c63d82870cf2218c231828481af032c05380e91d6d034e6418af11d6d032e06a801f055e022c05980ff020603ec03980790002113425a8d010a9a163c70c833f0a7215e4208824901a620dc1c0844508be17241a740a787ae035461580a708be30ba053c0d5186209541088a371149028e25b85c702ed022e051808b016601cc03c82af043603ec08181250042029c04e864708fe0a6c02c81e6814f007c07d80ff0436040c0928021014e126c00081d505da1a9a053c21b0b820da405340a382de007c045849b043602cc06a80ff020603ec0398079000203a40ab80d7024a008405181df035216f4065837708220afc27840cb824a075474f80ca83ab0494000841109e224c400982d08353007c08180fb01d203fc06a816f0116126c03c807302ae035c10d81250042028c0ef80b30af2007c0008e6108aa163c10886a70c0e03dc71582ad126213546da811482df007c045849b01aa03fc25a4157843638ec05288968117022c09cc001083e043e2a683c714ed022e05980d501fe01cc03c83f30272043c045898e821f0fcc03c807301aa02cc09c8157078e0fcc03c807301aa02cc09c815701fe0ae4087821b02a9022e0ab80ff0572043c08180fb100e086c0928021011603a405a8c1117f23034143810905b60bfc00f86071a02173a05ac02d0a9a007c0748255186231cc64582870aea02d463d86450af2118c67982110c5226945184157803e03fc15c810f0436040c07d80e901ae0494010815702de171c00f80fb020603fc15c810f01d2035c092821b0042055c0b7808b031f00bc1df86c10c96281c05a416f8436049400f80e902ee05bc17c818f098e0fac2e089d70a09063e0bb8285077e19e42c8417798d63adc612416f850a0efc33c86b717f225246134157931e2e545c48b7f172615d41df8b970d6e028c0b7413987e603fc06a80b30572043c10d844d0272055c25a416f99e633943148555098e0be41f5415781aa03fc059898f02ab153407d80010422115442f8b2482730fcc07f80d501660ae4087845f089a32241f980ff01aa02cc15c810f0436107c2a6801f0166040c00086071a020cf45928ecf0c6e19b2087cc0b15e231bc5cc8c83185615140168049011e0a1c11585170cea19dc1478cf319ca33a4314855513c639d46d983b1091d035e403810e8197000415288a6816702cc039824707ba0dbc0008df901ae0932059c13900f201cc07d8103042e37e415680cb01660c3c0ab40cb80f201cc09c82110c0e040c5a38df9042e035407d805f070a079c3f585ed061e077c0d78373019625e400f800119661a6a065c2ad08fe181c06a80ff0002034c0c783070a76195406541399bf2085c07d8001054a34d4292853107c2035a059c1df0d3e02ca06bc55d0a5e035a08cc5e307120da445d40d58636181c00f80ff02320a941c9831b020603ec0398079000205541c0838304d604dc222837705f21dec09c87d10fc61f4c3e587d70336099c0bb86950522035411887df111208ec0b787dd01620b9c5b741778d4a0b741b24139854a007c000817706721fd440287fb0b2e18842b282510522347409c4177843a248a094c3810251055608c8381042205541a1817682ab007c08c82a50726040c07d807902aa06d40ea8361035209ac49183b9088a04b443882671b0a0ba45e641d5823206a41dc8377111d06a61c0811882df08ec01084a1087a09141b14155823216ec08c83810771046600f811904221ad209cc7070b69046618d801f0206)))) (q (q (q (ReplayFast.packedGroup 6 0x3864039850f018e33ac207402781262cc40a78bf501262cc45f6841701de2de400085af004e01142a28139022615ac37d8cf3029a2f9c211879514b611a46618489199d05365fa8093166201142df8001002218344ab411397ea024c59880450b7e153c2a88be7124a255c08984690b12119c25980d708c104e65f6852317c62fcc22d86ff11321544233857117cd03be5fa8093166216bc0228bed01de1e540be8be6812700045fa809300a2013c5f38bc7027209540b7409380ce024c5f3818f0271024e0338177000205340498be302df041c5f640938b5e2fb40498bf513d205ba0bbcbf504aa05be0d48bc6829b00040b78be302722f9c0a681ca82df11340b78b7902ee2fb20b7c44d00021d4400089de82732f8c5fa85450b5e0fe40b781391d1905be5fa8a1b04be09545f08bc7009e1d1c238414d806e2de422e8bec82272fd400080c9029a2fcc0e28b31022616841308d0117da017422d8ceb0e162f8a089c11300020534598804517e9053e1308bf482270a7414b8001029a2cc406485a1143607140df8bf51a022fb420b826100ba33ac1b7870b0226396c5f1414d80ce0b92079c261008e009c104822b0a56362407981fd0cea18843498b12814b024c5fa81c7089a0efc360864b029a03a400f80ff16f201e45e6815717d202942c08a73054a2f1c099825502dd05360e38bf5012605340ab8be9029e097c0ebc239056d0536049844d077e1adc67a8cf3006e119c5f4814d03962f9a0e3c09303ae109410381c705f62de20ebcbf5003e040c30f8d0117c2097c0a2409388122fd2001c52317c6102c2338be9089a0efc12986b7178e332c2b88bcd17ce024c00141d597da2fd40e380ff166209841088144838f109410380c88353016c0338083006e2de40d2cbed02fb2fd402d817d07e6105c2048b3117c6063e01d808282fb063c02d8a1b02fa097c12581c717c1063e1438ddd179905f62a2822f0cfa192435f83c117c605f40aac0a917d2144c0aa862701de2cc20bec54d042e15e41cc416f84622f840228b3100ce05bc0bb88d7050e2f341658d4d06d20bca0bbc45d05962f8a0b7c0451662019c5f0844d029e03a400f8eb7179a16046a682a502fa05b20abc42b02aa2f1c2158bf504aa019c0ab808300a2012c2518be682af10ac01d846a82ab2fa4033804f0832020c2b8800d006e2f9c5398b7908de2f3414388d8829f2fd40838be3081211341df86b919d21adc6728e5b1d660b6c5fa846716f20a1c5e680a50b023534539828b06d22f1c011855313c60b7411e85f117c208e417c8356829b11bc2cc8a35178e2f340db8a72820f019c6c381068297148c5bc4107810e2f9c5fa83ff0a222272033cbf117ea019c5f0860704be17e404bc50f116d019e1d280670df633940838be3083a2f9c5fa82ad0516025c3298bc6812f04cc2888183031601d40838be3083a0ab46e88bed007600240088a1b053a0a5c0ef8bcd0d3e025c5bc828703f200ec004804f00fe144445c406797ea019c12f8be1020e2f8c01d800904aa2f1c027807f133e0f9c153834b1bed019e5fa810717c610745f38bed07e600242a28e750b5e019a083c3f3020e04e638081238d7e377a083cbf5077600242598be104be181c5f885f907e614542d782b7042622da035c03719f101a620b8bec808b2f1c5f6812317c601142268069007e01ac2d7854d0a46026c22a858f00e6143c29c89a1086101ae5e38bed0a8a017c0d2828b025101a60918be3082e15140138b790a2603bc36685af024901160138bed082e2f1c12d85530a8a01140838b7901de1b3475b860b00d216bc5e6863d0af6339411f828b1b2a01aa083cbc717da048c5f1803f004e105c12d85530a8a011402f854d08d2026c2ab8be9179a0ebc049812905161d9c11385af020e3864285412985020072091c027082e096c2a98545008a048c12082f90252396c1ce868b03ea0b6c5f085f102d608e41ac412988b62fca091c04504c2151401384170d0a339432086bf0df601a43768495058d044e182830b17c2043e16e8022821315fc1c340d79a561794498400399ea33cc023846f00060f6a06ac1630621034e15b82ad0b420a8a065c92100021ed205ac47b054211f2059c1e103ca0e3a053c3a50039028e0048073149202660458009022e007c5208001001224a422a858f1c3229dc2bc842f09f202641c082f5097e028c2f085ed01a1028e25c80170e8e104204cc3a5063101ce00f800100e615341e683c7024a3864392845509f20264111808b063212fc1c9838303ce0a5441784b88133002404c82f50039026603983c7070a0a5416d800100120fcc051839701323814089801f01d213f44ce80a7163e3b344e440a7822615143168df50cf627340a789a881471e5c03983c7070a0a541e687250002049427c8455003e028c2f085ed01a20aa2051c3c7052a000422a8a1281230abc200408b80120072039c42900130f640044021803e126c74080010249002606a801f01fe0fcc04580090122008424d8c73188a2e54638802d00e631d2010c08b01aa03fc1f980210e8631346358c910b8a0b8c2a54079805a0a1c72340218122022c06a80ff07e600845c68b93006a2e6c0398ba08043035407f84b50122154c04580d501d200b412a8eb70042310c625853f0be6008a010c09104aa) (ReplayFast.packedGroup 6 0x17445e8492821f0ba408741eb83d6248a09cc5bf00220074306877106b900fe01f8138846f064c11b422983c608a2128c1c704660c3414f8156849f0494231809e849b084c08341cb886a13d2031c38503960c6c1c1883f00c5072e1c1824c82bf072c0af81a0849b0e1419a40c18016005406085d884971684306424983ee0cec69e42478a1e213208dc01300f1025601c811b01fe0f0c541809502e9091600f824191960d7a11fc4bd0122127211ec3a505de293211cc31312b108ce06c8cd683d3104406382ac83cf007c16041bf8f5e236c24b88ec822b0e443c340c780fa0d7204fc5bf0002045404f80c71ba21204140823703d2076c00883750321031e08a8895000200442bc860d088e003400a801b038e142c140809f0106007204fc115112a161c00080110af2055c2fe860d0a1e107c213803b013607b43828249055a0a041d38381013e031c20384bb037e01742a341bf867a08240fe845f063a0382063c0010022366c063807700fd027e04f8e0e822b161c00080110af2055c2fe861d0c1a067c0f3840708f208cc08a844906e60a040068015003a06fc03f42338b0e0004008857902ae17f430e860d03ce13dc2038de302760a0400e80511b0e1d7c0d7422f831e17742ef876e845b15e469984670bf508ae05782cc811301cc291403381120d0c01940898112208a113c205017507ce41a81f2835b0c0c0d64223850e1a5a10dc21b00060b84011421b85c61df210cc7650432086c2fa8ab517c9086e1438ab5187908661438ab5187508261048af083fb07f44c7420984a2097c60d41fd84a2097c5c241f996da09545bb40ef855e03ba0e1c2af0385046e157811a807b0abc01e41f5855e0ca20c0c2af030103ae15780ea83e70abc2bb409f855e027a0acc2af02b101f6157807c83df0abc28241e7855e120a0f2c2af08ad077e15786c880530abc01441d7855e230a0eac2af0795074e1578796839b0abc4e741cb855e22c20e3c2af11fd0716157824e837f0abc3094057855e015a0d6c2af0d4506a615784ec834b0abc281419d855e06720cfc2af08ed063e157847082fb0abc1694179855e10b20bbc2af080505d615783aa82df0abc1754165855e0b120abc2af03cd055614f8bb082a300e450c80091ac1053e15788fc829b103441e414b890a00043c3409d855e02744e740fd855e03f2079c03b01e502d66e88581016904e62328cf8825306b426d4105855e0412093c41d096502ce1578297055a0e9c0598028823f150c6d341178dee10346864113831204ca086c9250d75041e4e083c7081d041631880ff07f9040e004807e81e7014420e808281df0c1412740e184f2000417840dd821a171473340b383c602ca030c20b00c1020601d808080a7014c2e940c781c20ed2037c00100dd02a610b8398814b0b2416685610f45024e00d828280df08440378093014a15ec3d580091182387400f82191572003c0818331033e20541f54093814e0ab4037857b014e024c70e801f04320a6c00e80a503ce1fac2fe835c814b163403740939c3a007c0538129053600741aa835f0bc6079a03cc01f06a901be2bd87ab00de387400482cb003e08640818ab9001e0b14262406f803a15ec6b78079020a083c1028a770a9a098c08b82ad13e20a6c0378d4d01ba12143c6812680f300742d48dcd054a01be1bd831880d31534092806e8093007c30f80930de6024c0048049004a27da024c00900023a6c0428093090a113400f882501d2017c07f8103055e2ae403482a51bee01240f9832f18c21e3c02883ed050a14bc2f5878b0cf201e42e3864b0d820f12024c8db113a0d0c4c78dcb00920c9c2b2892f046623ea034c0011d36121400f8825129e1bbc65981ff07161ab432f869d014a05445e48175057204ac37a82f700d102960f9892c810b0024049803b003e021404980a5003e126c26e40a5812600240008485079e007c20d80a4810b059404240a58b0a0de2034c0010c2e253c74d801f104a186c0bc84e7125a054403440938126002405281d30002007c412894f06823a6c19983490c2d0296049831b001234ec000801f104a03a41c08617066e0cec28d8ea71d35024e02f80010012007c41280a50126253c05481ff09c6344c32f86ad1372017c0008009003e20940528093129e02a40ff84e31a26197c356865b0dc2054c4c2844114d102a600f80930266002400f80010126253c02f882503fe02940548d130cbe1ab44dc8966814b047c4b0409381fe00241528d3b003e024c55c80a50153181c64d40a599162e6c63883ff11b60a1c6e58c2c81270a94140406983fe19840e6406796520a1c5a1404392460cb44844027806e03fc699400380862f8c0138bed0006019c0524003803a2cc40218bed06362fd40638b7900d203a4214802700060752034c0270636075a022ca351a1201e2021c043008a052a021c04300ce2cc2022c0431662019c022801f00862cc41658bed015201a45f48bf502ae0ffc24d8be6808b010c5988bed008a041a034c027024901160218b3117ea095426b8bc680872fd40348027008604945f4404397ea010c1de867d0c9201140498b79085605545f6404397ea01140498b7900be009c1438bcd052e010a063c545008a009c0d28be7080a03cc1438bcd047227c2049c54d007e009c5f6852308d2)) (q (ReplayFast.packedGroup 6 0x445a8cf70d5a1b8c00f87e109ee127c25488ad02a6026426c8145099a18446b24131893e12a46f088ac825f143c41c411996fa09545c7411782620d7a089c53b012d042617a84c28207097c0a640ef83c203ba01ec01f007904061a68118807b076c01e40fd82b6057207dc0ff01f9008e50483e28007000c01182df043503de155889c81e30e94068c10f0f0501c603887b101621e82067c29b02ad032e2f08db48127022c0ec4069806612ca023c0471bd1016e6c3801c80ab249403e89568067015403480010a9a035c28780cf003a03cc45e825305e200cc10e8918806701542d785ef0b7e18342a68055000216fc2d785ef00b6032c067801d012602a40198147115e0e0406940338a9a015400085bf0b5e17bc02d80cb019e007407980930a1e01a406b88bd05e2094c01d80a900661c5c394850b0e16263c156837f0639024e2bd861d102a0dec049817903e627d439440cf80b6143c06580550b5e17bc03480a9000215340c780d70b7e0c6c1d2828108fe0bc4097810101a2017c09981050226060c0c580cf07ca1f1421940cf8c46034c06781e30392091c07887be81d318341ab40d181ae0a0423f83a5084e067c06883570bce215c45985f70b490346287812f074a0404311831b073e1aac34782f101a2099414483850639034617a8281074a034c27f8d550479032e11780548153063c2a68583015203a2034c0550002016c2d785ef0b7e15340348583074a0a040ab860d120203441ab851105ea0e142dc88a5048e021406580e983e2109a065c8d50f1206e438640858152361c3c6407f8ea204143a3878c80d3143c02a85bf0b5e17bc30688a502f6082449f8df680b7016c2a6863f1c5a0154000823680b715341ea800d00aa16bc2f785bf074a063c02d857b160220542fe837b06ad016e2a683d500aa16bc2f78e2d0c7e002c1d285bf0002160c30689a5029e03446aa80d280ab01543b4845500d201fc2a68e1902c21044042805b0039021600482ca80b7007c2a68e190c3e055c3a3800b00b6021202ac2b700aa084c4524055856e0494158847f00520e94109840f0411010e48c85bf01d2161c2c182ad10fa16bc0658911040202bc3c0824b12021874484804312460d5c48e89bd0d5a1a742ed8231067a07f459e820908a2009c02a40e9854e027c07b85ad01d103de153828110fa246400081b307060322074c5bf054e0a04479887d073624643c0854d01ae13ac306860704ce010c39a40e58a86045a01ac10f03b900b601a802d1749038e399815681bf37ac024409b81361d7206bc579013e163a062c5e30bb102de2df8454816b109445e878681670284327868709b632fc2d1408d8b3e0f1c6cd88bd098215e40468763096213da053c14702a102861ba88ae811f0ba42fa8d0e8117040c041407f8052007c1d2820f04260e041c180a701f601240d282090e2621f2014c21700fe0a94107838301be0c8406c82330052262469a8e1080ff085c158829f014e013c03f85850b1a053a03fc0a7009e0ac414e829f052e39846ad83a5070620fc064838102ae0e9c128830f0bda10cc062807f0596021c04183f10a2200e440d82470142103c29a862b177501fe064804f042e3404207807f00f620dc29d83071246043c640407f881e013c0a8807f0a6a00ec46383f1042a2f92042c42707a901c6056822a80d71534716801c808b00dc6668141082631aa01fc97f05ee248a01bc2c3169e022c0278085007e011400882b705620a740358b9b006e01c418083250416056c0bb81cc80d700fc633806b1a4e0b0c5a783bf0d82192c35b8cef010a0114158828b011602cc61682b7042600d40aa8c7f01ee0a1c1388223016e1f242ac85a706c231dc0da82db087607c4084408b810a011463f82b70562324c109856f04fa11fc1bb8d4c810b03dc1618b4f010a2e6c01b822d0b5e00fc633806b1a4e322c1df89e90d6e303467a808b011e107c2af80e313e6035c192408f858601c45a740858b5e00fc633806b1916349c4f48c0d016630b414380850b16235a042c03f18ce01ac6938c8b0b5e27a460685bf008a00443068324807f31fc04282c3169e011401f84d70a1e324c13f403f807e16fc1618b4f007601141f9841d0a1e31c405a804f011e01fa05acc8b0a8a021401f85af008a31fc6068c93058e017437d846319e6095a047c3c705862d3c01f8511010a011463f80f700ba324c2c181f102ad021601f82c3169e00ec022801101ee167c0478085002a006c2508dcf0981023e1618b4f007e167c01d80450022020438b84c0810b0b0c5a78045007e167c01d8011010a12040ed80e500ed021616180f3169d00fe04782c3169e021402280b5007e012c4ef40b585862d3c022808509ae023c63f8b9b016a30b413e82870566084c0df40b585862d3c07b808f010a011400880b500a202040f288af049e15ec094408f810a011463f850f13810216022850f18fe041c1618b4f083a374402282b080d70eec0228c7f05862d3c226868908ba01ac5cd4045991631fc1618b4f01d203fc5cd854500de30b4143808f008a319c693845d096d01160378c2d05862d3c07f8b9b01ee00240748c7f1c5a204c2268c77042201142368084811731dc236847f146a3734616403f81ee00fc04583d284b70494763847a830f02e4137818684a7) (ReplayFast.packedGroup 6 0x44213803b0119010e02180e080bb002c2c5806a80ab0eec01e40539d4616da020c5630ace025a010c021009100f600c803c807f062430f403d8016181c0894019807e00d4005817b00820824027808302a2050c0c2801903c6014c14e81c50a62157401e8a2d0c5e12ec30383c71bc614ec2888054803305ec0208209009e020c0a88143003e00640ba81af00ba027430383c70a760156183805480bb05ec0538208807f004c005803e80ab32ec12f8c80807f082402786070a76094401f403d841201cc027808a806b002c303800b18ca328c12f80970016319465185f9193d00c605980a11b4208ec13d8128802b181c29d80351245003600a800d0115005e75380e280270074005c50f015a162c01e8017006201743c6805500d201d400582ad01da0ea407784dd00f1002e00b803d00ba01d4034878d00aa16fc0188013054e37440ab80d9018e01f40e3807f00ca002c00a84f30c6a01da03cc22f193501d65b08cb680d3005c02e803d0f1a004c008865712ad015602a842680bb00c430f403d845e005c04b81a3007a162c4524031806201744948031002e0174259854d00d2004c2c180bb010a109a034c4b30a9a0e9415680130022160c1c280b880bb00c4009801100f601d40c481830316026c0ef8731006201d400b809b0966063c3a3824f0026062c03d818303be01a405d870d0f1211646588255182900c62c580910026005c00884c9059600c41a88347031e07b42c1858706f201641fa805d0e2a170c11c8a430f75017660b889c80b301440ac4031874a0ab400980110b06161c05c4017850202dc03c8031016a005c213805d0b4212cc2a6801301ae11fc0ab80590e4e04e202ec017002602dc034803100f212cc2a680c901ae02a423f80e100ba232405880af0f3d02de00b809b878e12ca018c017096615341e380d70026004405a8133002e049c259854d00f216841e38dd101c2160c2ce807b0312062c0c181df00ea0174034816b0152026c17784bf106e0b6c0ce8299006202dc0fc8bc10232087c1108134816f114c22f8287186d00c605881f917820464018822101b901e603c80b58026005c25982a7024a11fc1264017815a162c00b40ad8026267a03cc013056d005e00984250296167c2c38583015a00444d2861d00f2002c00a8017039e13040488111027d01e600984250b0e160c0a5859f002207d406b80b48027004c05183a5003e01bc00080790a9a030457d80b680f30e940098ebf0489004e1d2801f0026246c6ba836a80270e94009801f0266089a009c001074a004c06180bf141a03e40c3838500f1004e30a83a51236004c156829f07d2046a009c3a5123601bc00f8371002606b41aa40c1855a0a2c07a80e303d102de20881d703d102b607b80010289024605b83a5003e00442c585870b0602b404f85110c4a04542df80bb0f1a03640a7876f001602441ea81088177032405288a5007a2ee205cc24b12020d5a04dc09b01d102de1c280ad8b7e0e942c18587003e0044306818f0bfa0d5a04ec5111af5026e2c385830bfa055a04cc8b504260adc10888b480ef1134195401b803a01ec00e807501d60044753850b0546006c0ed807681270a2c07a809d054501ce07e8df6800b00e404581c30009018e00f8381026d015e28788ec8007086c1748002807b01cc1c18073055a0a2c07a803d003e018c10280db06fa0e1402b8099012607bc04d821b027a06f40b2801c8137081400f800d002a02e404580ba8127007c03182070126178c2f680b681270e1415680db040a007c14580f50182057c04d800d0e62024c0d4409b82be05244e9831704a20c5204cc385055a036c102801f00020a2c07a844d14de0d7c2f180cf013602640af8dbc8137007c1af85e302660ab406d820500020a2c07a844d019e02640d080ba81330ab40b1824308222ebc0c0405780e6081c43e403d80e60ab401e82b70b420df41c28057013224f40be4099855a0adc1c2837d00c61134103893d027601740ee887c80af01cc1c28117007b01cc04c809b0406050c15682b70b42113402b803d033a12fa04dc0730286274c39382ad051603d411482b7013624fc069409b8f8a183a04cc20302860ab415b828b01ea11346f6850d020a183c114893f0f8a034a02bcd0500ae026c3bf40579a0a0df46a68385055a33740d3820700c602b41028057094a026c04c8ab90175015e10281a7055a036c219800100c6065466e82070482104402b8169076e02de7678036815b0ab415b85a1048200dc3b88ece80e702b4097850f0d0201cc22682b70ec2161c2c180d71c7213e415685bf044a078c3d580d9054502b6097850f0d0202dc22680730f5202b41c0887d01920ddc39080f0816f113403987a9015a0e0443e80c909ee06ac6f1838101e21a9c05b871880e7007c3f080cb0702219443e80b1025a04ac25784b1095222b40a9813106ee1a9c44680f11176066c03982cf09b234b2098c7e1095222b40a9809702623b3c3738663049104ae43280b1003e1f840fb8de309ee22340cc81bb0cd21a444548267054a21ba065c01f0fc207dc00088b5089a224c4328cf70162074435686b10d5622ac371869d0cd61a3c4548265028206640d881bb111a04ac096826710fa21bc009827d0462032c04b8131097d032e06583b7115a072c2ed88868283))) (q (q (ReplayFast.packedGroup 5 0xba00cc00911b6001600380050089001e0028009003e001c1fa86b5054a0e041bb8063072a0162003c01f00860e040b34005842200141dd8009003e008401c80190082331465b4005800e00ec1dd800900be007c0028043001a19cc079808b009a084c02480df0c2a00cc2d9873704b100be5cf806f064d001e1dd805f0422008401c8c830082001600c8005006a00241ec80ff0076007c006867301162184003802f018a035410c8096806b0014051806f0112019c43040058146002c0028035005e2d3201ac00901fe0f644308007005f007c18f83811aad001e0378be4800b001401e803f068a0b6c1c0844d00720024448801f0fb607fc01a80ff000e00bc75780530b26047c1a0818c807f002407f800710c222640588385106100f6002800b01462d341c081d30bc6010a002c005003e00f4051816d00162d3201ec0a3074a2d34152801f10c221b40b381011686099c1bb888a800b00241ec801f000a1c4c43c40398016181c000803901320a94140800102f6082408680288073000402b801f013208d4005806f17ca03fc0bd4031802600c2016caab006d001e5de801b007a0eec02d802d1652012c023806d175a19f4492864117023504003402d977a00e401682e9007e2e6201cc1c1005b2edc01e800b17762e6412f89b68037012c0168b73176e00f400d8bad07ee20f412f8bba805b013c00d802d0516006c5d6805d007a0eec01c404f8516006c5d6805d007a0eec0328b29007300e4027841f0105019612e804a80bb2edc5c08789007a0fdc02e401b801600740058b99176e00f40288bbb04be040c2fc8b730072020c04b808b00123a9c075818502fe006c14c8092808f0fec023402d807a0eec1fa8bad005a016c5948e650c861b046ef405d958e048c342405b976e05ac01e83bb00162e640b8817316e62ca40168151170203945dd404b80162e62021c6c5003e012c15b40338b560d8a009c04b0b16004c021800100b6107c06b803280b7012c02188ea8097162c009804b0296010c2df84810002004400580a100160d4a025c00b0a220d4a009c00b0c0e14ec021801300ba107a009c0130096162c264404b8016181c29d804b0086000402a841f005a23743de858b12ba02bc5cc8bbb04be016a02ec3bb0032025a02dcb99175a2eec0478bbc8097010c1fa83f300b9010e005819f0ede00042c5805b013e00442df81d5088608fa019c03100ba162c005850f0066016c032825301c2087402180a90b720cf422f81fc8063143c034811507be143c034842507a20454231847f0a4600442a6800b00260204025803080d3143c00583c7020e016c12d40658146) (ReplayFast.packedGroup 4 0xb44007c01306ee001a000c11d0242002c0008017007e0072000c11d0242002c00e800b0002083400740178026002c0c88193041633f2006c0110096005c287801900160074006801f003614dc29485cd007a0f2425e401b802e002c00e803f0035007e00b800b003a00fc0aa816f00370ddc16b40178a1e0064009800b0d86056c105819100f6047400f8023005600a403040118a1e002c00e8001802600040f38013007600bc02a80130032002c01d802f002a14ec0108001002200e407d876d00360a3400b82d5004a0fd201dc021003216142c68dd10b56014402740218026007a00cc0210026001c00f80190036011401d40198016004c30380070706014c00c853b008b012410e83810089006602c824711ce02ac00c402180420e0c025c013000d00c605e804a802f013446e4005800a00c2008c011002d0166002807080a70014052404f802207d2026c00503f5012e0088148809300142ac4047800a1652022c00506cd010e0028cd280830014085403f800a1c5a01ec0110fdd00ee0028492807300140db403580220732019c0050add00be00289c0805b00146e94021800a032200fc0050561006600287c08023001400840018002021a004c26b0059001e15b800580160074000c3d90c0e0844004800501fe001c0008019019a)) (q (ReplayFast.packedGroup 3 0x12a000c0210022000c000800b0852001400a40038a1e002c0008013002a001c0018041043a00ca001c00308fe003c6a640078016143c0018001002a001420f80510af635bc00c86070026015c0238197000e11fa001c50f0032002c303800100260034092841f002a01440018057008e065c0738007887a001c00483a700f600d2001c50f001a004c092841f00a200040138003021e143c009800d024a0064000800b002a01040cb84390b5608fa001c00100160054303803712be07ac005895f0032004c00180d1064e17cc021803100590036287801900160004009801508fe00140208003012a11aa000c00d0002) (ReplayFast.packedGroup 0 0x10702))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26339 : (runProg 6 (evenMask 217) (s26339,get4 s26339 0) p26339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h48 h82 h84 h86 h88 h94 h104 h106 h108 h116 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u125 := (R u126 (R u118 (R u94 Z3212 94) 118) 126)
  have u128 := (R u126 (R u118 (R u94 Z3218 94) 118) 126)
  have u122 := (R u126 (R u118 (R u94 Z3221 94) 118) 126)
  have u110 := (R u126 (R u118 (R u94 Z3223 94) 118) 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s26339 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4970,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),Z6112,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1825,Z7320,Z1825,Z1825⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z189,(R Z5235 u84 84),Z189,Z189⟩,⟨(R Z1072 u86 86),(R Z6438 u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2028 u104 104),(R (R Z7669 u104 104) u110 110),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3498⟩,⟨⟨(R u88 Z393 88),Z5501,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1369,(R (R Z6644 u104 104) u116 116),Z1369,Z1369⟩,(R u63 (R u15 Z2417 15) 63),Z3799⟩,⟨⟨Z594,(R Z5828 u48 48),Z594,Z594⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z6925 u104 104),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R u113 Z2745 113),(R Z4406 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5025 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z877 18),Z6236,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7411,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z237 65),(R Z5275 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,(R Z6475 u108 108),Z1171,Z1171⟩,⟨Z2095,(R (R Z7750 u104 104) u110 110),Z2095,Z2095⟩,Z3579⟩,⟨⟨(R u65 Z446 65),(R Z5581 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,(R (R Z6708 u116 116) u122 122),Z1397,Z1397⟩,(R u49 Z2521 49),Z3861⟩,⟨⟨(R u79 Z645 79),Z5966,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1629 u30 30),(R Z6981 u122 122),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u127 Z2841 127),Z4766⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5084 u48 48) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z941 u17 17),(R Z6278 u110 110),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1912,(R (R Z7483 u110 110) u116 116),Z1912,Z1912⟩,Z3357⟩,⟨⟨Z286,(R Z5318 u86 86),Z286,Z286⟩,⟨Z1242,(R Z6550 u108 108),Z1242,Z1242⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R Z7847 u108 108) u116 116) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3641⟩,⟨⟨Z497,Z5708,Z497,Z497⟩,⟨Z1413,Z6783,Z1413,Z1413⟩,(R u49 Z2543 49),Z4080⟩,⟨⟨Z708,Z6008,Z708,Z708⟩,⟨Z1735,(R (R Z7035 u116 116) u122 122),Z1735,Z1735⟩,Z2912,Z4874⟩⟩,⟨⟨⟨Z158,(R (R Z5198 u84 84) u86 86),Z158,Z158⟩,⟨(R u18 Z986 18),(R Z6332 u108 108),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1942,Z7643,Z1942,Z1942⟩,Z3437⟩,⟨⟨(R u79 Z341 79),(R Z5384 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u18 Z1296 18),(R Z6600 u122 122),(R u18 Z1296 18),(R u18 Z1296 18)⟩,Z2250,Z3716⟩,⟨⟨(R u79 Z551 79),(R Z5775 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R (R Z6864 u104 104) u108 108),Z1447,Z1447⟩,(R Z2645 u116 116),(R (R Z4238 u48 48) u84 84)⟩,⟨⟨(R u79 Z747 79),Z6064,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1797,(R Z7117 u122 122),Z1797,Z1797⟩,(R u127 Z3050 127),(R (R Z4933 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4980,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z789 79),Z6136,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1830,Z7335,Z1830,Z1830⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z193 u84 84),(R Z5245 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z6447 u122 122),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2034,(R (R Z7678 u108 108) u110 110),Z2034,Z2034⟩,Z3517⟩,⟨⟨(R u1 Z408 1),(R Z5517 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1377,(R Z6660 u110 110),Z1377,Z1377⟩,(R u127 (R u79 Z2443 79) 127),Z3828⟩,⟨⟨Z605,(R Z5853 u48 48),Z605,Z605⟩,⟨Z1553,Z6934,Z1553,Z1553⟩,(R u118 Z2791 118),Z4548⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5047 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 (R Z886 u17 17) 18),Z6248,(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z7426,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,Z3318⟩,⟨⟨Z247,(R Z5283 u84 84),Z247,Z247⟩,⟨(R u88 Z1218 88),(R Z6482 u116 116),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2110 106),(R (R Z7779 u104 104) u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3614⟩,⟨⟨(R u65 Z452 65),Z5606,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,(R Z6724 u104 104),Z1401,Z1401⟩,(R u113 Z2527 113),Z3868⟩,⟨⟨(R u79 Z656 79),Z5978,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1649 88),(R Z6997 u110 110),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u127 Z2850 127),(R (R Z4780 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5153 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z965 u84 84),(R Z6290 u122 122),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1922,(R Z7571 u104 104),Z1922,Z1922⟩,Z3378⟩,⟨⟨(R Z297 u86 86),(R Z5340 u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1264,(R Z6560 u116 116),Z1264,Z1264⟩,Z2191,Z3647⟩,⟨⟨(R u106 Z503 106),(R Z5728 u48 48),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1424,(R Z6817 u122 122),Z1424,Z1424⟩,(R u49 (R u18 Z2550 18) 49),(R Z4122 u84 84)⟩,⟨⟨(R Z719 u110 110),(R Z6018 u116 116),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1751,Z7070,Z1751,Z1751⟩,(R u113 Z2952 113),(R Z4899 u48 48)⟩⟩,⟨⟨⟨Z164,(R (R Z5206 u84 84) u86 86),Z164,Z164⟩,⟨Z1026,(R Z6348 u122 122),Z1026,Z1026⟩,⟨(R u118 Z1969 118),(R Z7648 u110 110),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3455⟩,⟨⟨Z353,(R (R Z5393 u48 48) u86 86),Z353,Z353⟩,⟨(R u18 Z1303 18),(R Z6610 u108 108),(R u18 Z1303 18),(R u18 Z1303 18)⟩,Z2295,Z3739⟩,⟨⟨Z562,(R Z5784 u48 48),Z562,Z562⟩,⟨(R u94 Z1478 94),(R (R Z6878 u110 110) u116 116),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2667,(R Z4258 u86 86)⟩,⟨⟨(R u79 Z751 79),Z6072,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1812,(R Z7151 u122 122),Z1812,Z1812⟩,(R u127 Z3061 127),(R Z4939 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4989,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),Z6148,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1834,(R Z7340 u116 116),Z1834,Z1834⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z201 1),(R Z5258 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),Z6460,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2042,(R (R Z7686 u116 116) u122 122),Z2042,Z2042⟩,Z3531⟩,⟨⟨(R u1 Z420 1),(R Z5538 u48 48),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,(R (R Z6676 u108 108) u110 110),Z1388,Z1388⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3832⟩,⟨⟨(R Z614 u108 108),(R Z5863 u48 48),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6970 u122 122),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2806,Z4610⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5063 u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z917,Z6262,Z917,Z917⟩,⟨Z1879,(R Z7431 u116 116),Z1879,Z1879⟩,Z3324⟩,⟨⟨Z267,(R (R Z5303 u48 48) u84 84),Z267,Z267⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6534,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2116 106),(R (R Z7800 u104 104) u116 116),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3618⟩,⟨⟨(R Z482 u42 42),Z5615,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1405,(R Z6747 u122 122),Z1405,Z1405⟩,(R u113 Z2531 113),(R Z3911 u86 86)⟩,⟨⟨(R u79 Z660 79),Z5990,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7009 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2876,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5179 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z972 18),Z6304,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1926,(R Z7596 u122 122),Z1926,Z1926⟩,Z3412⟩,⟨⟨(R u15 Z308 15),(R Z5350 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1282,(R Z6574 u104 104),Z1282,Z1282⟩,Z2229,Z3663⟩,⟨⟨(R u15 Z518 15),(R Z5748 u48 48),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1436,(R Z6826 u116 116),Z1436,Z1436⟩,(R u49 Z2597 49),(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R u15 Z732 15),Z6032,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1756 106),(R Z7100 u104 104),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R Z2989 u42 42),(R Z4922 u84 84)⟩⟩,⟨⟨⟨Z172,(R Z5220 u84 84),Z172,Z172⟩,⟨(R Z1044 u17 17),Z6412,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1980,(R Z7655 u108 108),Z1980,Z1980⟩,Z3465⟩,⟨⟨(R Z374 u24 24),Z5418,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1317,(R Z6620 u116 116),Z1317,Z1317⟩,Z2339,Z3765⟩,⟨⟨Z581,Z5805,Z581,Z581⟩,⟨(R Z1499 u125 125),Z6889,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2673,(R Z4266 u86 86)⟩,⟨⟨(R u79 Z755 79),(R Z6082 u108 108),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,(R (R Z7166 u108 108) u122 122),Z1817,Z1817⟩,Z3071,(R (R Z4948 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5010,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z6160 u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1838,(R (R Z7379 u104 104) u110 110),Z1838,Z1838⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z226 65),(R Z5268 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R Z6468 u104 104),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2052 u48 48),(R Z7741 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3572⟩,⟨⟨(R u65 Z434 65),(R Z5555 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z6688 u108 108) u122 122),Z1393,Z1393⟩,(R u49 Z2514 49),Z3849⟩,⟨⟨Z618,Z5954,Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6975 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z2826 63),(R Z4735 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5069 u48 48) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z6270,Z934,Z934⟩,⟨Z1899,(R (R Z7469 u104 104) u108 108),Z1899,Z1899⟩,Z3328⟩,⟨⟨Z275,(R Z5310 u84 84),Z275,Z275⟩,⟨Z1235,(R Z6542 u104 104),Z1235,Z1235⟩,⟨Z2135,(R (R (R Z7826 u104 104) u108 108) u122 122),Z2135,Z2135⟩,Z3633⟩,⟨⟨Z486,(R Z5647 u48 48),Z486,Z486⟩,⟨Z1409,(R Z6774 u108 108),Z1409,Z1409⟩,(R u113 Z2536 113),(R Z4054 u84 84)⟩,⟨⟨Z689,Z5998,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7018 u104 104) u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2883 u24 24) u54 54),Z4859⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5194 u84 84) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,Z6316,Z979,Z979⟩,⟨Z1933,(R (R Z7624 u108 108) u116 116),Z1933,Z1933⟩,Z3420⟩,⟨⟨(R u79 Z331 79),(R Z5374 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R Z6584 u108 108),Z1287,Z1287⟩,(R Z2237 u108 108),Z3690⟩,⟨⟨(R u79 Z543 79),(R Z5757 u48 48),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1443,(R Z6845 u116 116),Z1443,Z1443⟩,(R u113 Z2633 113),(R Z4210 u84 84)⟩,⟨⟨(R u79 Z743 79),Z6052,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,Z7110,Z1770,Z1770⟩,(R u63 Z3025 63),(R Z4926 u84 84)⟩⟩,⟨⟨⟨Z180,(R Z5225 u84 84),Z180,Z180⟩,⟨Z1064,(R Z6424 u104 104),Z1064,Z1064⟩,⟨Z2016,(R Z7663 u110 110),Z2016,Z2016⟩,Z3491⟩,⟨⟨(R u88 Z382 88),Z5464,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1341,(R (R Z6636 u104 104) u108 108),Z1341,Z1341⟩,(R (R Z2345 u110 110) u125 125),Z3774⟩,⟨⟨Z589,(R Z5812 u48 48),Z589,Z589⟩,⟨(R u94 Z1532 94),(R Z6900 u122 122),(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u118 (R u113 Z2732 113) 118),(R (R Z4298 u48 48) u86 86)⟩,⟨⟨(R u15 Z760 15),(R Z6092 u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,Z7295,Z1821,Z1821⟩,Z3091,Z4966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4975 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z785 79),Z6120,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1826,(R Z7331 u122 122),Z1826,Z1826⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z190 u84 84),(R Z5236 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1074 u86 86),(R Z6440 u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2029,(R (R Z7670 u104 104) u116 116),Z2029,Z2029⟩,Z3500⟩,⟨⟨(R u88 Z396 88),Z5509,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1370,(R (R Z6650 u104 104) u122 122),Z1370,Z1370⟩,(R u63 (R u15 Z2420 15) 63),Z3800⟩,⟨⟨Z599,Z5830,Z599,Z599⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z6927 u108 108),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R u126 (R u118 Z2781 118) 126),(R Z4454 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5027,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z878 18),Z6242,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7422 u122 122),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z238 65),(R Z5277 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,(R Z6476 u108 108),Z1181,Z1181⟩,⟨Z2096,(R (R Z7751 u104 104) u116 116),Z2096,Z2096⟩,Z3589⟩,⟨⟨(R u65 Z447 65),(R Z5582 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,Z6713,Z1398,Z1398⟩,(R u49 (R Z2524 u17 17) 49),Z3863⟩,⟨⟨(R u79 Z646 79),Z5968,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6993,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u127 Z2846 127),(R (R Z4768 u84 84) u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5111 u48 48),Z88,Z88⟩,⟨Z960,(R Z6280 u110 110),Z960,Z960⟩,⟨Z1918,Z7568,Z1918,Z1918⟩,Z3359⟩,⟨⟨Z288,(R Z5327 u86 86),Z288,Z288⟩,⟨Z1247,(R Z6552 u108 108),Z1247,Z1247⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3642⟩,⟨⟨(R u106 Z498 106),(R Z5713 u48 48),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1414,(R Z6786 u104 104),Z1414,Z1414⟩,(R u49 Z2544 49),Z4082⟩,⟨⟨(R u94 Z709 94),(R Z6010 u108 108),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1736 u42 42),Z7053,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2920 49),(R Z4879 u48 48)⟩⟩,⟨⟨⟨Z159,(R (R Z5199 u84 84) u86 86),Z159,Z159⟩,⟨Z990,(R Z6336 u110 110),Z990,Z990⟩,⟨(R u118 Z1956 118),Z7644,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3439⟩,⟨⟨(R u79 Z343 79),(R (R Z5386 u48 48) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z1297 18),(R Z6602 u104 104),(R u18 Z1297 18),(R u18 Z1297 18)⟩,Z2251,Z3719⟩,⟨⟨(R u79 Z555 79),Z5777,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,(R (R Z6866 u104 104) u116 116),Z1464,Z1464⟩,Z2664,(R Z4246 u84 84)⟩,⟨⟨(R u79 Z748 79),Z6066,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1798,(R Z7136 u122 122),Z1798,Z1798⟩,(R u127 Z3051 127),(R Z4934 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4981,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z790 79),Z6140,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1831,(R Z7336 u104 104),Z1831,Z1831⟩,(R u63 Z3232 63)⟩,⟨⟨Z194,(R Z5248 u84 84),Z194,Z194⟩,⟨Z1129,(R Z6448 u122 122),Z1129,Z1129⟩,⟨Z2036,(R (R Z7679 u108 108) u116 116),Z2036,Z2036⟩,Z3519⟩,⟨⟨(R u1 Z411 1),Z5519,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1381,(R Z6664 u116 116),Z1381,Z1381⟩,(R u127 (R u79 Z2446 79) 127),Z3829⟩,⟨⟨Z608,Z5855,Z608,Z608⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6943 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u126 (R u118 Z2793 118) 126),(R Z4574 u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5051 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 (R Z887 u17 17) 18),Z6254,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1871,(R Z7427 u104 104),Z1871,Z1871⟩,Z3319⟩,⟨⟨Z261,(R (R Z5288 u48 48) u84 84),Z261,Z261⟩,⟨(R u88 Z1228 88),(R Z6484 u116 116),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2112 106),(R (R Z7788 u108 108) u116 116),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3615⟩,⟨⟨Z459,Z5608,Z459,Z459⟩,⟨Z1402,(R Z6726 u108 108),Z1402,Z1402⟩,(R u113 Z2528 113),Z3875⟩,⟨⟨(R u79 Z657 79),Z5980,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6998 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2852 127),(R Z4782 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5155,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z966 u84 84),(R Z6292 u122 122),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R Z7573 u108 108),Z1923,Z1923⟩,Z3380⟩,⟨⟨(R Z298 u86 86),(R Z5341 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1265,(R Z6566 u122 122),Z1265,Z1265⟩,Z2211,Z3651⟩,⟨⟨(R u106 Z504 106),(R Z5739 u48 48),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1426,Z6819,Z1426,Z1426⟩,(R u49 (R u18 Z2551 18) 49),(R Z4126 u86 86)⟩,⟨⟨(R u15 Z726 15),(R Z6020 u116 116),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z1752 106),(R Z7079 u116 116),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2953 113),(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z165,(R Z5211 u84 84),Z165,Z165⟩,⟨Z1027,Z6402,Z1027,Z1027⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7649 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3456⟩,⟨⟨Z354,(R (R Z5404 u48 48) u86 86),Z354,Z354⟩,⟨Z1304,(R Z6612 u108 108),Z1304,Z1304⟩,Z2300,Z3743⟩,⟨⟨Z565,(R Z5792 u48 48),Z565,Z565⟩,⟨(R u94 Z1479 94),(R (R Z6882 u116 116) u122 122),(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2670,(R Z4259 u86 86)⟩,⟨⟨(R u79 Z752 79),(R Z6074 u104 104),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,(R (R Z7155 u104 104) u116 116),Z1813,Z1813⟩,(R u127 Z3062 127),(R Z4941 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5002,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z794 79),(R Z6150 u108 108),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1835,(R Z7342 u122 122),Z1835,Z1835⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z213 1),(R (R Z5264 u48 48) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z6462,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2043,(R Z7734 u104 104),Z2043,Z2043⟩,Z3536⟩,⟨⟨(R u1 Z423 1),Z5540,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1389,(R (R Z6678 u108 108) u116 116),Z1389,Z1389⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3842⟩,⟨⟨(R Z615 u108 108),(R Z5864 u48 48),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6972,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z2811 63),(R Z4634 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5064 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,Z6264,Z922,Z922⟩,⟨Z1885,(R Z7433 u122 122),Z1885,Z1885⟩,Z3325⟩,⟨⟨Z269,(R Z5305 u84 84),Z269,Z269⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6536,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2119 106),(R (R Z7809 u108 108) u116 116),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3619⟩,⟨⟨(R Z483 u42 42),(R Z5621 u48 48),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1406,Z6764,Z1406,Z1406⟩,(R u113 Z2532 113),(R Z3982 u84 84)⟩,⟨⟨Z669,Z5992,Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7012 u110 110),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2880 u54 54),Z4817⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5187 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z973 18),Z6310,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1928,(R Z7604 u122 122),Z1928,Z1928⟩,Z3415⟩,⟨⟨(R u15 Z309 15),(R Z5364 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1283,(R Z6576 u104 104),Z1283,Z1283⟩,Z2230,Z3668⟩,⟨⟨(R u15 Z519 15),Z5750,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1439,Z6839,Z1439,Z1439⟩,(R u49 Z2598 49),(R Z4198 u84 84)⟩,⟨⟨(R u15 Z735 15),Z6038,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1758 106),(R Z7102 u108 108),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R Z2990 u42 42) u62 62),(R Z4923 u84 84)⟩⟩,⟨⟨⟨Z174,(R Z5222 u84 84),Z174,Z174⟩,⟨(R Z1046 u17 17),Z6414,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1990,(R Z7657 u116 116),Z1990,Z1990⟩,Z3467⟩,⟨⟨(R Z377 u24 24),(R Z5427 u48 48),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 Z1320 94),(R Z6628 u122 122),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R (R Z2342 u110 110) u125 125),Z3767⟩,⟨⟨Z585,(R Z5807 u48 48),Z585,Z585⟩,⟨(R u94 Z1527 94),(R Z6894 u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2700,(R Z4270 u86 86)⟩,⟨⟨(R u79 Z757 79),(R Z6084 u108 108),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1818,(R (R Z7169 u110 110) u122 122),Z1818,Z1818⟩,Z3085,(R Z4950 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5012,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z6166 u122 122),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1843,(R (R Z7380 u104 104) u116 116),Z1843,Z1843⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z227 65),(R Z5269 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),Z6470,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2053,(R Z7744 u110 110),Z2053,Z2053⟩,Z3574⟩,⟨⟨(R u65 Z437 65),(R Z5562 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R Z6692 u110 110) u116 116),Z1394,Z1394⟩,(R u49 Z2515 49),Z3854⟩,⟨⟨(R u15 Z621 15),Z5956,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R Z6977 u108 108),Z1606,Z1606⟩,(R u127 Z2834 127),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5071 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z937,Z6272,Z937,Z937⟩,⟨Z1900,(R (R Z7471 u104 104) u116 116),Z1900,Z1900⟩,Z3341⟩,⟨⟨Z277,(R Z5313 u86 86),Z277,Z277⟩,⟨Z1236,(R Z6544 u104 104),Z1236,Z1236⟩,⟨(R u106 Z2171 106),(R (R (R Z7827 u104 104) u110 110) u116 116),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3635⟩,⟨⟨(R u106 Z489 106),Z5661,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1410,(R Z6775 u110 110),Z1410,Z1410⟩,(R u113 Z2538 113),(R Z4056 u84 84)⟩,⟨⟨(R Z692 u30 30),Z6000,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1712,(R (R Z7019 u104 104) u116 116),Z1712,Z1712⟩,(R Z2884 u24 24),(R Z4864 u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5195 u84 84) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,(R Z6322 u104 104),Z980,Z980⟩,⟨Z1935,(R (R Z7626 u108 108) u122 122),Z1935,Z1935⟩,Z3432⟩,⟨⟨(R u79 Z334 79),(R (R Z5378 u48 48) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1288,(R Z6588 u110 110),Z1288,Z1288⟩,(R Z2238 u108 108),Z3691⟩,⟨⟨(R u79 Z544 79),Z5758,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1444 u84 84),(R Z6849 u104 104),(R Z1444 u84 84),(R Z1444 u84 84)⟩,(R u113 Z2634 113),(R Z4212 u84 84)⟩,⟨⟨(R u79 Z744 79),Z6054,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,(R Z7111 u104 104),Z1788,Z1788⟩,(R u63 Z3037 63),(R Z4927 u84 84)⟩⟩,⟨⟨⟨Z182,(R Z5226 u84 84),Z182,Z182⟩,⟨Z1069,(R Z6430 u108 108),Z1069,Z1069⟩,⟨(R Z2024 u104 104),(R Z7664 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3493⟩,⟨⟨(R u88 Z385 88),Z5470,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1343,(R (R Z6638 u104 104) u110 110),Z1343,Z1343⟩,Z2357,Z3793⟩,⟨⟨Z590,Z5814,Z590,Z590⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6917,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u118 (R u113 Z2733 113) 118),(R Z4302 u86 86)⟩,⟨⟨(R u15 Z761 15),(R Z6100 u122 122),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1822,(R Z7303 u110 110),Z1822,Z1822⟩,Z3094,Z4967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4976,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),Z6130,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,Z7333,Z1828,Z1828⟩,(R (R (R Z3122 u108 108) u116 116) u128 128)⟩,⟨⟨(R Z191 u84 84),(R Z5237 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1075,(R Z6445 u122 122),Z1075,Z1075⟩,⟨Z2031,(R (R Z7672 u104 104) u122 122),Z2031,Z2031⟩,Z3505⟩,⟨⟨(R Z401 u104 104),Z5510,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1375,(R (R Z6652 u104 104) u122 122),Z1375,Z1375⟩,(R u63 (R u15 Z2421 15) 63),Z3823⟩,⟨⟨Z602,(R Z5832 u48 48),Z602,Z602⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z6929 u116 116),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u126 (R u118 Z2787 118) 126),(R Z4498 u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5032 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z879 18),Z6244,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R (R Z1868 u108 108) u116 116),Z7424,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z239 65),(R (R Z5281 u48 48) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1216 88),(R Z6478 u110 110),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2107 u42 42),(R (R Z7760 u108 108) u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3591⟩,⟨⟨(R u65 Z449 65),Z5598,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,Z6715,Z1399,Z1399⟩,(R u113 Z2525 113),Z3864⟩,⟨⟨(R u79 Z647 79),Z5970,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z6994 u104 104),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,(R u127 Z2847 127),(R Z4774 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5144 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z961,(R Z6282 u116 116),Z961,Z961⟩,⟨Z1919,Z7569,Z1919,Z1919⟩,Z3372⟩,⟨⟨(R Z294 u86 86),(R Z5329 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1259 u17 17),(R Z6556 u110 110),(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z3644⟩,⟨⟨(R u106 Z500 106),Z5715,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1421,(R Z6788 u108 108),Z1421,Z1421⟩,(R u49 (R u18 Z2545 18) 49),(R Z4106 u48 48)⟩,⟨⟨(R u94 Z711 94),(R Z6012 u108 108),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1737 u42 42),(R Z7061 u104 104),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u49 Z2921 49),(R Z4890 u48 48)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5204 u48 48) u84 84) u86 86),Z160,Z160⟩,⟨Z1023,(R Z6338 u116 116),Z1023,Z1023⟩,⟨Z1957,(R Z7645 u104 104),Z1957,Z1957⟩,Z3451⟩,⟨⟨(R u79 Z344 79),(R Z5387 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1298,(R Z6604 u104 104),Z1298,Z1298⟩,Z2252,Z3722⟩,⟨⟨(R u79 Z556 79),(R Z5779 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1468 u30 30),(R (R Z6875 u108 108) u116 116),(R Z1468 u30 30),(R Z1468 u30 30)⟩,Z2665,(R Z4247 u84 84)⟩,⟨⟨(R u79 Z749 79),Z6068,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1799,(R Z7142 u116 116),Z1799,Z1799⟩,(R u127 Z3056 127),(R Z4935 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4982,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z791 79),(R Z6142 u104 104),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1832,(R Z7338 u108 108),Z1832,Z1832⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z199 1),(R (R Z5254 u48 48) u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1141,Z6454,Z1141,Z1141⟩,⟨Z2037,(R (R Z7681 u108 108) u122 122),Z2037,Z2037⟩,Z3524⟩,⟨⟨(R u1 Z414 1),(R Z5528 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R Z6672 u122 122),Z1382,Z1382⟩,(R u127 (R u79 Z2447 79) 127),Z3830⟩,⟨⟨Z612,(R Z5857 u48 48),Z612,Z612⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6959,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u126 (R u118 Z2796 118) 126),Z4582⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5052 u48 48),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 (R Z888 u17 17) 18),Z6256,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1873,(R Z7429 u108 108),Z1873,Z1873⟩,Z3320⟩,⟨⟨Z262,(R (R Z5299 u48 48) u84 84),Z262,Z262⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z6490 u122 122),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2113 106),(R (R Z7791 u110 110) u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3616⟩,⟨⟨Z471,(R Z5613 u48 48),Z471,Z471⟩,⟨Z1403,(R Z6728 u116 116),Z1403,Z1403⟩,(R u113 Z2529 113),Z3880⟩,⟨⟨(R u79 Z658 79),Z5982,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7002 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2855,(R Z4789 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5161 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z967 u84 84),Z6298,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R Z7575 u116 116),Z1924,Z1924⟩,Z3395⟩,⟨⟨(R Z299 u86 86),(R Z5343 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1268,(R Z6568 u122 122),Z1268,Z1268⟩,Z2212,Z3658⟩,⟨⟨Z506,(R Z5743 u48 48),Z506,Z506⟩,⟨Z1427,(R Z6822 u104 104),Z1427,Z1427⟩,(R u118 (R u113 Z2573 113) 118),Z4138⟩,⟨⟨(R u15 Z727 15),(R Z6026 u122 122),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 Z1753 106),(R Z7081 u122 122),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2958 113),(R Z4917 u48 48)⟩⟩,⟨⟨⟨Z166,(R Z5212 u84 84),Z166,Z166⟩,⟨Z1037,Z6404,Z1037,Z1037⟩,⟨Z1977,(R Z7651 u122 122),Z1977,Z1977⟩,Z3460⟩,⟨⟨Z364,(R (R Z5412 u48 48) u86 86),Z364,Z364⟩,⟨(R u18 Z1308 18),(R Z6616 u110 110),(R u18 Z1308 18),(R u18 Z1308 18)⟩,Z2303,Z3756⟩,⟨⟨Z579,Z5794,Z579,Z579⟩,⟨(R u94 Z1481 94),Z6885,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2671,(R Z4262 u86 86)⟩,⟨⟨(R u79 Z753 79),(R Z6076 u104 104),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1814,(R (R Z7157 u104 104) u122 122),Z1814,Z1814⟩,(R u127 Z3063 127),(R Z4942 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5008 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z810,(R Z6152 u108 108),Z810,Z810⟩,⟨Z1836,(R Z7370 u104 104),Z1836,Z1836⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z221 65),(R Z5265 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),Z6464,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2046,(R Z7736 u108 108),Z2046,Z2046⟩,Z3538⟩,⟨⟨(R u1 Z424 1),(R Z5547 u48 48),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,(R (R Z6680 u108 108) u116 116),Z1390,Z1390⟩,(R u49 Z2509 49),Z3847⟩,⟨⟨(R Z616 u108 108),(R Z5869 u48 48),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6973,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z2814 63),(R Z4678 u48 48)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5065 u84 84),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z923,(R Z6266 u104 104),Z923,Z923⟩,⟨Z1894,(R Z7450 u116 116),Z1894,Z1894⟩,Z3326⟩,⟨⟨Z270,(R (R Z5307 u48 48) u84 84),Z270,Z270⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6538,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2121,(R (R (R Z7823 u104 104) u108 108) u110 110),Z2121,Z2121⟩,Z3620⟩,⟨⟨(R Z484 u42 42),Z5623,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1407,Z6767,Z1407,Z1407⟩,(R u113 Z2533 113),(R Z3986 u86 86)⟩,⟨⟨Z671,Z5994,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7013 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2881 u24 24) u54 54),(R Z4822 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5188 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 Z974 18),Z6312,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1929,(R Z7611 u122 122),Z1929,Z1929⟩,Z3417⟩,⟨⟨(R u15 Z320 15),(R Z5371 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1285,Z6580,Z1285,Z1285⟩,Z2235,Z3680⟩,⟨⟨(R u15 Z531 15),Z5753,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1441 u84 84),(R Z6841 u104 104),(R Z1441 u84 84),(R Z1441 u84 84)⟩,(R u49 Z2610 49),(R Z4202 u84 84)⟩,⟨⟨(R u15 Z741 15),Z6040,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1761,(R Z7104 u116 116),Z1761,Z1761⟩,(R (R Z2991 u42 42) u62 62),(R Z4924 u84 84)⟩⟩,⟨⟨⟨Z176,(R Z5223 u84 84),Z176,Z176⟩,⟨(R Z1048 u17 17),Z6416,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1993,(R Z7659 u122 122),Z1993,Z1993⟩,Z3488⟩,⟨⟨(R Z378 u24 24),(R Z5439 u48 48),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 Z1326 94),(R Z6632 u104 104),(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R Z2343 u110 110),Z3771⟩,⟨⟨Z586,Z5809,Z586,Z586⟩,⟨(R u94 Z1529 94),(R Z6896 u108 108),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u49 Z2719 49),(R Z4279 u86 86)⟩,⟨⟨Z758,(R Z6088 u110 110),Z758,Z758⟩,⟨Z1819,(R (R Z7171 u116 116) u122 122),Z1819,Z1819⟩,Z3086,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5017 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z875 18),(R Z6168 u122 122),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1848,(R (R Z7389 u108 108) u116 116),Z1848,Z1848⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5273 u48 48) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),Z6472,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2055 u48 48),(R Z7745 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3575⟩,⟨⟨(R u65 Z440 65),(R Z5573 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z6700 u110 110) u122 122),Z1395,Z1395⟩,(R u49 Z2516 49),Z3858⟩,⟨⟨(R u15 Z622 15),Z5958,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6978 u110 110),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u127 Z2837 127),Z4758⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5075 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z939 u17 17),(R Z6274 u108 108),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1901,(R (R Z7473 u104 104) u122 122),Z1901,Z1901⟩,Z3351⟩,⟨⟨Z282,(R Z5314 u86 86),Z282,Z282⟩,⟨Z1238,Z6546,Z1238,Z1238⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R Z7829 u104 104) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3637⟩,⟨⟨(R u106 Z492 106),(R Z5676 u48 48),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1411,(R Z6776 u116 116),Z1411,Z1411⟩,(R u113 Z2540 113),(R Z4058 u86 86)⟩,⟨⟨(R u94 Z703 94),(R Z6002 u104 104),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1733 u42 42),(R (R Z7021 u104 104) u122 122),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R (R Z2885 u24 24) u54 54),Z4866⟩⟩,⟨⟨⟨Z139,(R (R Z5196 u84 84) u86 86),Z139,Z139⟩,⟨(R u18 Z984 18),(R Z6324 u104 104),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1937,(R (R Z7629 u110 110) u122 122),Z1937,Z1937⟩,Z3433⟩,⟨⟨(R u79 Z335 79),(R Z5380 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1290 18),(R Z6590 u116 116),(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R Z2240 u108 108),Z3697⟩,⟨⟨(R u79 Z545 79),Z5759,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1445 u84 84),(R Z6851 u108 108),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u113 Z2635 113),(R Z4218 u84 84)⟩,⟨⟨(R u79 Z745 79),Z6056,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,(R Z7113 u108 108),Z1789,Z1789⟩,(R u127 Z3045 127),(R Z4928 u84 84)⟩⟩,⟨⟨⟨Z185,(R (R Z5231 u48 48) u84 84),Z185,Z185⟩,⟨(R Z1070 u86 86),(R Z6432 u108 108),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2025 u104 104),(R Z7666 u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3495⟩,⟨⟨Z390,(R Z5477 u48 48),Z390,Z390⟩,⟨Z1364,(R (R Z6640 u104 104) u110 110),Z1364,Z1364⟩,(R (R (R Z2371 u42 42) u48 48) u62 62),Z3794⟩,⟨⟨Z591,(R Z5824 u48 48),Z591,Z591⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6919,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u113 Z2738 113),(R Z4306 u86 86)⟩,⟨⟨(R u15 Z763 15),Z6106,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1823,(R Z7304 u116 116),Z1823,Z1823⟩,Z3096,Z4968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4977,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z6132,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1829,Z7334,Z1829,Z1829⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z192 u84 84),(R (R Z5243 u48 48) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u18 Z1082 18),(R Z6446 u122 122),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2033,(R Z7673 u108 108),Z2033,Z2033⟩,Z3506⟩,⟨⟨Z406,Z5511,Z406,Z406⟩,⟨Z1376,(R Z6656 u108 108),Z1376,Z1376⟩,(R u127 (R u79 Z2437 79) 127),Z3826⟩,⟨⟨Z603,(R Z5833 u48 48),Z603,Z603⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z6931 u122 122),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,(R u126 (R u118 Z2790 118) 126),(R Z4538 u48 48)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5043 u48 48),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 (R Z885 u17 17) 18),Z6246,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z7425,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,Z3317⟩,⟨⟨Z244,(R Z5282 u84 84),Z244,Z244⟩,⟨(R u88 Z1217 88),(R Z6480 u110 110),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2108 u42 42),(R (R Z7777 u104 104) u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3613⟩,⟨⟨(R u65 Z450 65),(R Z5604 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1400,Z6719,Z1400,Z1400⟩,(R u113 Z2526 113),Z3866⟩,⟨⟨(R u79 Z648 79),Z5972,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z6996 u108 108),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,(R u127 Z2849 127),(R Z4775 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5148,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z964 u84 84),(R Z6284 u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,Z7570,Z1920,Z1920⟩,Z3375⟩,⟨⟨(R Z296 u86 86),(R (R Z5336 u48 48) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1260 u17 17),(R Z6558 u116 116),(R Z1260 u17 17),(R Z1260 u17 17)⟩,Z2189,Z3645⟩,⟨⟨(R u106 Z501 106),(R Z5721 u48 48),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1423,(R Z6790 u116 116),Z1423,Z1423⟩,(R u49 Z2549 49),Z4116⟩,⟨⟨(R u94 Z714 94),(R Z6016 u110 110),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u106 Z1749 106),(R Z7067 u122 122),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u49 Z2932 49),(R Z4898 u48 48)⟩⟩,⟨⟨⟨Z161,(R (R Z5205 u84 84) u86 86),Z161,Z161⟩,⟨Z1025,(R Z6340 u116 116),Z1025,Z1025⟩,⟨(R u118 Z1960 118),(R Z7647 u108 108),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3452⟩,⟨⟨(R u79 Z346 79),(R Z5388 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1302 18),Z6608,(R u18 Z1302 18),(R u18 Z1302 18)⟩,Z2262,Z3724⟩,⟨⟨(R u79 Z557 79),(R Z5783 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1471 u30 30),(R (R Z6877 u108 108) u122 122),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2666,(R Z4248 u84 84)⟩,⟨⟨(R u79 Z750 79),Z6070,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z7144 u122 122),Z1808,Z1808⟩,(R u127 Z3057 127),(R Z4938 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4987 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z6144 u104 104),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1833,(R Z7339 u110 110),Z1833,Z1833⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z200 1),(R Z5256 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,Z6456,Z1142,Z1142⟩,⟨Z2040,(R (R Z7682 u110 110) u116 116),Z2040,Z2040⟩,Z3528⟩,⟨⟨(R u1 Z415 1),Z5532,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,(R (R Z6674 u108 108) u110 110),Z1387,Z1387⟩,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z3831⟩,⟨⟨(R Z613 u108 108),(R Z5858 u48 48),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6968 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u118 (R Z2802 u86 86) 118),(R Z4606 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5054,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 (R Z889 u17 17) 18),Z6260,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1874,(R Z7430 u110 110),Z1874,Z1874⟩,Z3322⟩,⟨⟨Z263,(R Z5301 u84 84),Z263,Z263⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z6492 u122 122),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2115 106),(R (R Z7799 u104 104) u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3617⟩,⟨⟨(R Z481 u42 42),Z5614,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1404,(R Z6745 u116 116),Z1404,Z1404⟩,(R u113 Z2530 113),Z3881⟩,⟨⟨(R u79 Z659 79),Z5984,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7006 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2859,(R (R Z4795 u48 48) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5168 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,Z6302,Z969,Z969⟩,⟨Z1925,(R Z7577 u122 122),Z1925,Z1925⟩,Z3397⟩,⟨⟨Z300,(R Z5344 u86 86),Z300,Z300⟩,⟨Z1274,Z6572,Z1274,Z1274⟩,Z2214,Z3661⟩,⟨⟨Z512,(R Z5747 u48 48),Z512,Z512⟩,⟨Z1432,(R Z6824 u108 108),Z1432,Z1432⟩,Z2594,(R Z4174 u48 48)⟩,⟨⟨(R u15 Z728 15),(R Z6028 u122 122),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1755 106),Z7095,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R Z2986 u42 42) u62 62),(R (R Z4921 u84 84) u86 86)⟩⟩,⟨⟨⟨Z167,(R (R Z5218 u48 48) u84 84),Z167,Z167⟩,⟨Z1038,Z6410,Z1038,Z1038⟩,⟨Z1978,(R Z7653 u104 104),Z1978,Z1978⟩,Z3463⟩,⟨⟨Z366,(R (R Z5413 u48 48) u86 86),Z366,Z366⟩,⟨(R u94 Z1315 94),(R Z6618 u116 116),(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z2321,Z3763⟩,⟨⟨Z580,(R Z5803 u48 48),Z580,Z580⟩,⟨Z1490,Z6886,Z1490,Z1490⟩,Z2672,(R Z4263 u86 86)⟩,⟨⟨(R u79 Z754 79),Z6080,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1815,(R (R Z7164 u108 108) u116 116),Z1815,Z1815⟩,Z3068,(R Z4943 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5009,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z6156 u110 110),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1837,(R (R Z7378 u104 104) u108 108),Z1837,Z1837⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z225 65),(R Z5266 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R Z6466 u104 104),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2049,(R Z7738 u116 116),Z2049,Z2049⟩,Z3553⟩,⟨⟨(R u1 Z426 1),Z5548,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z6686 u108 108) u122 122),Z1392,Z1392⟩,(R u49 Z2510 49),Z3848⟩,⟨⟨(R Z617 u108 108),Z5915,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6974,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z2815 63),(R Z4714 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5067 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,(R Z6268 u104 104),Z924,Z924⟩,⟨Z1896,(R Z7464 u110 110),Z1896,Z1896⟩,Z3327⟩,⟨⟨Z272,(R (R Z5308 u48 48) u84 84),Z272,Z272⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z6540,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2128,(R (R (R Z7824 u104 104) u108 108) u116 116),Z2128,Z2128⟩,Z3632⟩,⟨⟨(R Z485 u42 42),(R Z5628 u48 48),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1408,(R Z6772 u104 104),Z1408,Z1408⟩,(R u113 Z2534 113),(R Z4034 u48 48)⟩,⟨⟨Z684,Z5996,Z684,Z684⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7017 u104 104) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2882 u24 24) u54 54),(R Z4855 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5193 u84 84) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z978,Z6314,Z978,Z978⟩,⟨Z1931,(R (R Z7617 u104 104) u122 122),Z1931,Z1931⟩,Z3418⟩,⟨⟨(R u79 Z328 79),(R Z5373 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1286,(R Z6582 u108 108),Z1286,Z1286⟩,(R Z2236 u108 108),Z3686⟩,⟨⟨(R u79 Z539 79),Z5755,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1442 u84 84),(R Z6843 u108 108),(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u113 Z2632 113),(R Z4206 u84 84)⟩,⟨⟨(R u79 Z742 79),Z6042,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z7106 u122 122),Z1765,Z1765⟩,(R u63 Z3024 63),(R Z4925 u84 84)⟩⟩,⟨⟨⟨Z178,(R Z5224 u84 84),Z178,Z178⟩,⟨Z1063,(R Z6422 u104 104),Z1063,Z1063⟩,⟨Z2002,(R Z7662 u108 108),Z2002,Z2002⟩,Z3489⟩,⟨⟨Z380,Z5462,Z380,Z380⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z6634 u104 104) u108 108),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,(R (R Z2344 u110 110) u125 125),Z3773⟩,⟨⟨Z588,(R Z5811 u48 48),Z588,Z588⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z6898 u116 116),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R u118 (R u113 Z2727 113) 118),(R Z4290 u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z6090 u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1820,Z7294,Z1820,Z1820⟩,Z3087,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5019,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z876 18),Z6234,(R u18 Z876 18),(R u18 Z876 18)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z7392 u110 110) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R (R u127 (R Z3263 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z233 65),(R Z5274 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R Z6474 u108 108),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,(R (R Z7749 u104 104) u108 108),Z2083,Z2083⟩,Z3578⟩,⟨⟨(R u65 Z441 65),(R Z5577 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,(R (R Z6706 u116 116) u122 122),Z1396,Z1396⟩,(R u49 Z2518 49),Z3860⟩,⟨⟨(R u15 Z634 15),Z5960,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6979 u116 116),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R u127 Z2840 127),(R Z4764 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5078 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u17 17),(R Z6276 u108 108),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1906,(R (R Z7480 u108 108) u116 116),Z1906,Z1906⟩,Z3352⟩,⟨⟨Z284,(R Z5315 u86 86),Z284,Z284⟩,⟨Z1241,Z6548,Z1241,Z1241⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R Z7831 u104 104) u116 116) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3639⟩,⟨⟨Z496,(R Z5698 u48 48),Z496,Z496⟩,⟨Z1412,Z6781,Z1412,Z1412⟩,Z2541,(R Z4060 u86 86)⟩,⟨⟨(R u94 Z705 94),(R Z6004 u104 104),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1734 u42 42),(R (R Z7028 u108 108) u116 116),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u118 (R u88 Z2889 88) 118),(R Z4872 u48 48)⟩⟩,⟨⟨⟨Z141,(R (R Z5197 u84 84) u86 86),Z141,Z141⟩,⟨(R u18 Z985 18),(R Z6330 u108 108),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1939,(R (R Z7631 u116 116) u122 122),Z1939,Z1939⟩,Z3434⟩,⟨⟨(R u79 Z340 79),(R Z5382 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1291,(R Z6592 u116 116),Z1291,Z1291⟩,Z2241,Z3703⟩,⟨⟨(R u79 Z550 79),(R Z5764 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1446 u84 84),(R Z6853 u116 116),(R Z1446 u84 84),(R Z1446 u84 84)⟩,(R u113 Z2636 113),(R Z4230 u84 84)⟩,⟨⟨(R u79 Z746 79),Z6062,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1796,(R Z7115 u116 116),Z1796,Z1796⟩,(R u127 Z3049 127),(R Z4929 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5232 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1071 u86 86),(R Z6436 u110 110),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2027 u104 104),(R (R Z7668 u104 104) u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3496⟩,⟨⟨(R u88 Z391 88),Z5494,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1366,(R (R Z6642 u104 104) u116 116),Z1366,Z1366⟩,Z2401,Z3797⟩,⟨⟨Z593,Z5826,Z593,Z593⟩,⟨(R u94 Z1538 94),Z6920,(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u113 Z2739 113),(R Z4354 u48 48)⟩,⟨⟨(R u15 Z764 15),Z6108,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1824,(R Z7306 u122 122),Z1824,Z1824⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z4969⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26339 ok26339)
