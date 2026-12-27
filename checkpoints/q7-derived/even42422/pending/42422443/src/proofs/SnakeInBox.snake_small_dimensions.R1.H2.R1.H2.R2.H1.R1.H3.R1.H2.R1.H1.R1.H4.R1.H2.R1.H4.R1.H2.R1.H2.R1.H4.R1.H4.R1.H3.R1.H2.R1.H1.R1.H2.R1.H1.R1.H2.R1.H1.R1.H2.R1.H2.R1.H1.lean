import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34974 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424531) (lf 6936804527508742930474) (lf 57349)) (node (lf 1269903) (lf 138546787221539) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 900819988549009462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 93466273333256) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869320014209028) (lf 3408193) (lf 114361557975096) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 954842291477528592) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 119854284357710) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478797) (lf 90169349013516) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 129750157590596) (lf 82814444134824463330082835)) (node (lf 11289920815357025861650) (lf 85767007600668) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045589) (lf 1004418175557320724) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 738671707312914452) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 89620667285532) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 1116985074618597416) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 14966980688) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606910140) (lf 8707664933691781955620) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1204359) (lf 3522845) (lf 1062942977796112426) (lf 1204359)) (node (lf 794657) (lf 117658683834454) (lf 794657) (lf 794657)) (node (lf 57729259986953) (lf 9298140900131284402234) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 990895278289027080) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3162443) (lf 12617023548) (lf 13624369291)) (node (lf 10994736881380184383522) (lf 6862891440528599253016) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535388905489) (lf 1008926170815397978) (lf 44535388905489) (lf 44535388905489)) (node (lf 16913375466) (lf 8707664920497642422284) (lf 16913375466) (lf 16913375466))) (node (node (lf 10182728842672787832836) (lf 3252619) (lf 115462277578826) (lf 10182728842672787832836)) (node (lf 12685090981) (lf 9150422815860589019164) (lf 12685090981) (lf 12685090981)) (node (lf 135804116066455) (lf 1062939679261450276) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 101165002326036) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8043618171440365453450) (lf 100066497314860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 954865381221548076) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 1062970465587028060) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 846766897684250660) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 846774591044419634) (lf 2483200005)) (node (lf 10773096719422698307588) (lf 684626311150501904) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829174317131) (lf 954873079682203720) (lf 58829174317131) (lf 58829174317131)) (node (lf 108807751488355205487820840) (lf 1062958370958917640) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 702640716170477700) (lf 3424597) (lf 12617416764) (lf 702640716170477700)) (node (lf 4094009381) (lf 981868287690637336) (lf 4094009381) (lf 4094009381)) (node (lf 123159329702032) (lf 122609640030216) (lf 123159329702032) (lf 123159329702032)) (node (lf 8657969261) (lf 8707709956493916209164) (lf 8657969261) (lf 8657969261))) (node (node (lf 7822122132367603810436) (lf 3473791) (lf 120960372670546) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 9298113862040845713436) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 1004411581171810364) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 8117477200926966628372) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 7516553251) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107741) (lf 117653516156972) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564843680) (lf 738671705165299720) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658034785) (lf 909817292467552292) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208417415) (lf 3326259) (lf 936849882932084792) (lf 11208417415)) (node (lf 15503532199) (lf 954842291477250064) (lf 15503532199) (lf 15503532199)) (node (lf 59929625469003) (lf 1008926169741606988) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 120954064437256) (lf 1925227) (lf 1925227))) (node (node (lf 44531361882121) (lf 3490145) (lf 13959299140) (lf 44531361882121)) (node (lf 15973302414) (lf 1134990677303197720) (lf 15973302414) (lf 15973302414)) (node (lf 133605092909203) (lf 14966423564) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 8117504218126684389388) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 89619862257680) (lf 14429905047) (lf 14429905047)) (node (lf 8120639543) (lf 92366493286440) (lf 8120639543) (lf 8120639543)) (node (lf 51133398229021) (lf 1826884) (lf 51133398229021) (lf 51133398229021)) (node (lf 70926889558077) (lf 990873289667346452) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 270363) (lf 107214598438966) (lf 270363) (lf 270363)) (node (lf 680003) (lf 1135023662652096556) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1044925280483049480) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 101166210285606) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 8707691958588081111082) (lf 90119)) (node (lf 1826959) (lf 117658683621454) (lf 1826959) (lf 1826959)) (node (lf 118210990497927) (lf 954863184077553718) (lf 118210990497927) (lf 118210990497927)) (node (lf 129757943210148) (lf 101159633616904) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 5033271307) (lf 3522881) (lf 115461069619256) (lf 5033271307)) (node (lf 57728185999369) (lf 79172354031632) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523156041) (lf 136347495825486) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930605) (lf 6789149493632830849036) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 3211631) (lf 114362497499206) (lf 14161191059)) (node (lf 12550824083) (lf 1008892084880769052) (lf 12550824083) (lf 12550824083)) (node (lf 14765695186) (lf 1062972117538930708) (lf 14765695186) (lf 14765695186)) (node (lf 16577880247) (lf 6567788569145960087572) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 107212853608476) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 100060658843692) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 1044950569250971730) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060608667254972) (lf 7453313358275015016484) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1597579) (lf 3490079) (lf 891806192492920874) (lf 1597579)) (node (lf 10805780625) (lf 119857707090010) (lf 10805780625) (lf 10805780625)) (node (lf 57729796874249) (lf 109956397891656) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 108856349327368) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 3359055) (lf 7674737350748855124028) (lf 42333143932939)) (node (lf 15772115115) (lf 9297861658262689251352) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192777) (lf 1135030259722092640) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211051) (lf 7674674273965792755724) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182981046451145187332) (lf 3506553) (lf 13556940874) (lf 10182981046451145187332)) (node (lf 103366442500260) (lf 9298059818845317169180) (lf 103366442500260) (lf 103366442500260)) (node (lf 9076798001593970114710) (lf 1004406082405629994) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 103364025614356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537050976269) (lf 109964249595948) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 1135009369000722476) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 129757338304620) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 11006410788) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 11945934898) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 702640709660016656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314768011) (lf 1135017065582559304) (lf 129207314768011) (lf 129207314768011)) (node (lf 136904835915945) (lf 1062960569982205960) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 85771571798148) (lf 3490135) (lf 1062952873937961020) (lf 85771571798148)) (node (lf 7315365933) (lf 1134990677302935576) (lf 7315365933) (lf 7315365933)) (node (lf 63227757764691) (lf 129749620613128) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225898279995991999184976) (lf 990868890010025996) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3691192343) (lf 79167790276624) (lf 129757136912476) (lf 3691192343)) (node (lf 135802102669479) (lf 9150593952646429409308) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1004417078730031164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 114359142055956) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638221) (lf 136347495268387) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980091067) (lf 136347495530540) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 945837291111350280) (lf 942183) (lf 942183)) (node (lf 1056865) (lf 8707809048879858073636) (lf 1056865) (lf 1056865)))) (node (node (node (lf 22541129293831) (lf 3506487) (lf 1062950674377506872) (lf 22541129293831)) (node (lf 2751782949) (lf 79172353753104) (lf 2751782949) (lf 2751782949)) (node (lf 59928820162629) (lf 1117015860944044108) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255266891) (lf 666609715228344332) (lf 8255266891) (lf 8255266891))) (node (node (lf 114909770817677) (lf 3195235) (lf 14093533252) (lf 114909770817677)) (node (lf 7583670313) (lf 9150539907251877609496) (lf 7583670313) (lf 7583670313)) (node (lf 8929188018558074372242) (lf 1004393986301149204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250681444) (lf 120955675049996) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 31337759285257) (lf 89620398571544) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 9150404808059149271080) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 14966898758) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 91270471270436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221207) (lf 102265521045562) (lf 221207) (lf 221207)) (node (lf 46734412161093) (lf 1135024762163740716) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 936839987327189000) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 7453331373773036159014) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3424537) (lf 8560136020396645777450) (lf 548875)) (node (lf 2214830097) (lf 13087146062) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 1008906379606097974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1044936275599491080) (lf 7047274567) (lf 7047274567))) (node (node (lf 80396297311661228071944203) (lf 3227973) (lf 12348981304) (lf 80396297311661228071944203)) (node (lf 128105521160357) (lf 9150539902853831098384) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412361) (lf 9150566961834990714964) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630956) (lf 6789167508031340363788) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161240211) (lf 3482023) (lf 120959567364166) (lf 14161240211)) (node (lf 133603213598867) (lf 819740901605031964) (lf 133603213598867) (lf 133603213598867)) (node (lf 14765695124) (lf 909817291058266148) (lf 14765695124) (lf 14765695124)) (node (lf 9150697582724241866934) (lf 7674611227969055965204) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 107213658357800) (lf 10537361547) (lf 10537361547)) (node (lf 32439015923739) (lf 981884780365135916) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197329564) (lf 14967079004) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007735) (lf 8707691955289546227748) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3227941) (lf 8707800044979138199594) (lf 1089541)) (node (lf 319523) (lf 123158389456992) (lf 319523) (lf 319523)) (node (lf 127557309112518) (lf 1117002666804346952) (lf 127557309112518) (lf 127557309112518)) (node (lf 62129454243881) (lf 557064) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 42334217805837) (lf 3490127) (lf 8560199080687033729084) (lf 42334217805837)) (node (lf 4094009387) (lf 9150341748868272947224) (lf 4094009387) (lf 4094009387)) (node (lf 101553901350691461298487368) (lf 122605478772744) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1958123) (lf 8707691942095406694412) (lf 1958123) (lf 1958123))) (node (node (lf 14295408787) (lf 3391869) (lf 115462680232016) (lf 14295408787)) (node (lf 103366442385556) (lf 1008892084881031196) (lf 103366442385556) (lf 103366442385556)) (node (lf 51133398212635) (lf 1004417078058942514) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905708339384) (lf 936830091722784788) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 85837127537679366701088780) (lf 13086867500) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094124077) (lf 963880277192015916) (lf 4094124077) (lf 4094124077)) (node (lf 106390194929471084095471648) (lf 846753699786227720) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 90167738662948) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 129754318340146) (lf 1006706695)) (node (lf 1026913085091496068) (lf 756683905188560912) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1053962173196812426) (lf 123151745400908) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 128108474212521) (lf 14093533192) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5301723143) (lf 3490139) (lf 1044943972181000260) (lf 5301723143)) (node (lf 59927477723149) (lf 9150404799263056248856) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953392339) (lf 1004384090159480844) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 8707754992490189996044) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 878301992559493136) (lf 15838642284) (lf 10268893331)) (node (lf 828762948696850582) (lf 837761893560320040) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555817045) (lf 1004423675799896124) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 8117513229723985657876) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730837) (lf 138546787147820) (lf 121508719730837) (lf 121508719730837)) (node (lf 499769) (lf 7516831788) (lf 499769) (lf 499769)) (node (lf 1925349) (lf 765702099425329160) (lf 1925349) (lf 1925349)) (node (lf 141304157634784) (lf 11006804004) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 108863999754296) (lf 40133852274697)) (node (lf 2751782921) (lf 9150404794865009737744) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162573) (lf 963886874261880910) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8707529812508821061644) (lf 15906726059) (lf 15906726059))) (node (node (lf 936836693155233932) (lf 3424615) (lf 15570108484) (lf 936836693155233932)) (node (lf 335889) (lf 9150593950447406153752) (lf 335889) (lf 335889)) (node (lf 51132995625029) (lf 828743701672427540) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 8560280119092047478796) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 107212584878104) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511308765289750265880) (lf 1008898681950797864) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718556749) (lf 13556768842) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067180253) (lf 6936741473815424745508) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778263) (lf 10939383884) (lf 778263) (lf 778263)) (node (lf 97926681115941660810297348) (lf 1135026961187029036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 828755793682972680) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 11140628518) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 909820588183814186) (lf 1204357)) (node (lf 270361) (lf 116555749425219) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 9298059835337991585850) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118569510) (lf 909830483788398600) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13624254603) (lf 3162439) (lf 1062950674914705464) (lf 13624254603)) (node (lf 1044936279962468516) (lf 1116971880479064080) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750412305) (lf 1135023662652325972) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824881924623227781164) (lf 8707628891700623392780) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 15944596496403) (lf 3228021) (lf 114362765934666) (lf 15944596496403)) (node (lf 12416606357) (lf 837755297832845340) (lf 12416606357) (lf 12416606357)) (node (lf 12618104422856248573974) (lf 1004418176631062564) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306077753) (lf 801722102096216084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111123) (lf 92369916395560) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 1135007169977434156) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 15839518828) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 7674692301558441803812) (lf 974943) (lf 974943)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 8707908131370195288106) (lf 4630585349)) (node (lf 1368227) (lf 138546787516451) (lf 1368227) (lf 1368227)) (node (lf 127557309112518) (lf 1008916274136858696) (lf 127557309112518) (lf 127557309112518)) (node (lf 66527500738633) (lf 7785185288) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017453136398098436) (lf 3244369) (lf 8560226102284798001212) (lf 81000834017453136398098436)) (node (lf 24741897609229) (lf 83567984345112) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034097864) (lf 122608163454984) (lf 15034097864) (lf 15034097864)) (node (lf 62129856913489) (lf 7453331359479384997900) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295441557) (lf 3359103) (lf 13959594064) (lf 14295441557)) (node (lf 11437512781245968695334) (lf 1008892084881047580) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 104576584825608357357895706) (lf 14966784056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 1062930883168206868) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736230924) (lf 123151745122339) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860077) (lf 1117002666804314156) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564942032) (lf 945832893064773640) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658067569) (lf 7748542328248197529636) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3195187) (lf 103366441533496) (lf 4765048839)) (node (lf 10847144904496058220550) (lf 837748699420786704) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388921869) (lf 981901273039798348) (lf 44535388921869) (lf 44535388921869)) (node (lf 1049465172316979368) (lf 15570108424) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171595) (lf 3375457) (lf 13556596804) (lf 1171595)) (node (lf 16040419471) (lf 83568118824984) (lf 16040419471) (lf 16040419471)) (node (lf 120410819158163) (lf 76972189843468) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 8117477196528920117260) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 954852740864573456) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 954855485616783400) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398294605) (lf 111057050353732) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727732084797) (lf 129752305074196) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8117414157133615939732) (lf 100066497511478) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 981901273039798316) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 891802890870751240) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1044925281288912932) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760533807327459983364) (lf 3178813) (lf 111063023042616) (lf 79791760533807327459983364)) (node (lf 3825541157) (lf 79170072313872) (lf 3825541157) (lf 3825541157)) (node (lf 59929625468941) (lf 117655261069390) (lf 59929625468941) (lf 59929625468941)) (node (lf 15772246187) (lf 738667309266403340) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812111379) (lf 3211625) (lf 1062970465587003460) (lf 1812111379)) (node (lf 1369155862324903952) (lf 756690502258327580) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 46734814781461) (lf 1004411578487455764) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 6125057704176870785044) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302635278484) (lf 89620399128600) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107875993) (lf 954855487496159272) (lf 101717107875993) (lf 101717107875993)) (node (lf 105181121531399715726983244) (lf 1062960569982378058) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224653501) (lf 93469494558756) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319063) (lf 119857706909772) (lf 1319063) (lf 1319063)) (node (lf 43435608825863) (lf 136347495825452) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315693637) (lf 936842186350477320) (lf 7315693637) (lf 7315693637)) (node (lf 3440907) (lf 7748542329347709157414) (lf 3440907) (lf 3440907)))))) (node (node (node (node (node (lf 90117) (lf 3490067) (lf 828755794488393770) (lf 90117)) (node (lf 1826971) (lf 138551552344140) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 100063074943030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 846774590507466760) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3440961) (lf 8560226100085774745656) (lf 1138699)) (node (lf 3825541129) (lf 963849490866487312) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644900102929465358) (lf 123152819290190) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 59930564993069) (lf 8117306059743079727116) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10134659219) (lf 3260781) (lf 7748542346939895201862) (lf 10134659219)) (node (lf 12550856883) (lf 85767141818396) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 9932890132) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 90169885884436) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378259) (lf 954852741669879836) (lf 1946378259) (lf 1946378259)) (node (lf 16711622809) (lf 1134999473396514856) (lf 16711622809) (lf 16711622809)) (node (lf 121510733455517) (lf 122609506091088) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609606779068) (lf 6936804524210208047140) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1597575) (lf 3359007) (lf 7453376411968333201450) (lf 1597575)) (node (lf 10805813401) (lf 117655261069379) (lf 10805813401) (lf 10805813401)) (node (lf 57729796874309) (lf 9298167921729048674362) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1044938474622779400) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3391821) (lf 1044938474622844988) (lf 13624500363)) (node (lf 10994736873683535806474) (lf 8264843990133075312664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192781) (lf 1117012562409291866) (lf 62128917192781) (lf 62128917192781)) (node (lf 138554371817700) (lf 6936804511016068513804) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10182981046451145187346) (lf 3375481) (lf 120959835799626) (lf 10182981046451145187346)) (node (lf 12685090965) (lf 9297996768450533867548) (lf 12685090965) (lf 12685090965)) (node (lf 1108007568553951430) (lf 122606553301028) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259417144) (lf 8560117993903508357140) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1286173) (lf 100060054863916) (lf 1286173) (lf 1286173)) (node (lf 138001260044443) (lf 1008908577555300396) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 1062972122370768988) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 891802890871013412) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 103366038880306) (lf 4630683653)) (node (lf 10773348923201055662114) (lf 6715299469142098378768) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 99740291233317385855918146) (lf 963880278936961096) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807456308923179341512744) (lf 13556596744) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79174300680324) (lf 3359063) (lf 8707854098070271393852) (lf 79174300680324)) (node (lf 3020201997) (lf 1008889885857513496) (lf 3020201997) (lf 3020201997)) (node (lf 123159329702032) (lf 778248) (lf 123159329702032) (lf 123159329702032)) (node (lf 7584194641) (lf 909804095509397516) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237015) (lf 3506559) (lf 129756465823826) (lf 1237015)) (node (lf 101717107957911) (lf 8265123215508996046876) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 909830485197799484) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 8560199058696801173524) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730843) (lf 10939662380) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 119852807847980) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 801722100888010760) (lf 843877) (lf 843877)) (node (lf 1056889) (lf 114360215797796) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 12348588088) (lf 13355901063)) (node (lf 12282290311) (lf 963849490866208784) (lf 12282290311) (lf 12282290311)) (node (lf 51132458688525) (lf 119854284357708) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449976939) (lf 1062977062656868360) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957261) (lf 3514795) (lf 990906273405468740) (lf 5435957261)) (node (lf 15973269646) (lf 1008889885857792024) (lf 15973269646) (lf 15973269646)) (node (lf 133605361344659) (lf 1044912086343999500) (lf 133605361344659) (lf 133605361344659)) (node (lf 1126035163082014898) (lf 8560226075896518934540) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 7896026202252887867526) (lf 107212048302096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 1116985074618040360) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 129749620613188) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 8707908119275567382548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270359) (lf 102265520750650) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 1008923970718318636) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1062939679260966920) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 8707691956389057855526) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286727) (lf 3293461) (lf 846770192997908522) (lf 286727)) (node (lf 999887088542466190) (lf 123156241842254) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1035945575462789314) (lf 9150539923744552026166) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 909828284765110280) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3547567) (lf 120958627840056) (lf 2885804043)) (node (lf 101716168335525) (lf 1116971880478785552) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750412365) (lf 138546787516494) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722466349) (lf 6936723446222775697420) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 3285391) (lf 8560226107782356140102) (lf 12013723795)) (node (lf 16308986035) (lf 85769423519772) (lf 16308986035) (lf 16308986035)) (node (lf 120960574963860) (lf 122605479559188) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577781975) (lf 6567806583544469602324) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 92361929850915) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 100060793061420) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 1062964968028889170) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 7674674287159932289060) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335443) (lf 3522847) (lf 7748542331546732412970) (lf 1335443)) (node (lf 15100813465) (lf 119859854573658) (lf 15100813465) (lf 15100813465)) (node (lf 12101532530700077023300) (lf 954873077803089992) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15503777959) (lf 111055641018376) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 3408207) (lf 108864268189756) (lf 24740957921293)) (node (lf 15771984011) (lf 756688303235072024) (lf 15771984011) (lf 15771984011)) (node (lf 53331750363153) (lf 1135043453861691504) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211047) (lf 101164465455116) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268876947) (lf 3539321) (lf 8560280153176907939914) (lf 10268876947)) (node (lf 103366442500244) (lf 85767142080540) (lf 103366442500244) (lf 103366442500244)) (node (lf 1794139) (lf 909820589593149482) (lf 1794139) (lf 1794139)) (node (lf 140754200477928) (lf 8560136008302017871892) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 51129237020685) (lf 10939367468) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126003273486385306) (lf 109956263641132) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12987084341976450695248) (lf 666609712007053320) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056415) (lf 990882084149559332) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 108863597101106) (lf 11074183301)) (node (lf 11342749829) (lf 7822122127965194256400) (lf 11342749829) (lf 11342749829)) (node (lf 128657491845314) (lf 116553870327884) (lf 128657491845314) (lf 128657491845314)) (node (lf 128108608430249) (lf 13959299080) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 3539287) (lf 909835981346619460) (lf 1171471)) (node (lf 7315234829) (lf 819738700165857304) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020456222141603906) (lf 129757338238984) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 1044912086343778316) (lf 1990771) (lf 1990771))) (node (node (lf 5838675991) (lf 89619861700624) (lf 14764900444) (lf 5838675991)) (node (lf 100617327796375) (lf 9298167905236374257692) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1004418178241675324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 8117504222524730900500) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682637) (lf 136350381572140) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021021) (lf 138546787221548) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 9932275720) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 120957285662756) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 40133852209159) (lf 3522871) (lf 101162854940728) (lf 40133852209159)) (node (lf 22542605918217) (lf 1116971880478507024) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 1135030259721961548) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 7453151215494289850380) (lf 7181262891) (lf 7181262891))) (node (node (lf 87970662170764) (lf 3228003) (lf 990907372917112900) (lf 87970662170764)) (node (lf 368657) (lf 963853890657894424) (lf 368657) (lf 368657)) (node (lf 8929206032956583854226) (lf 765693306889125908) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724918087124272316500) (lf 127552744914956) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10330320810210796666888) (lf 83567380365336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639529) (lf 837761897184313384) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057741) (lf 1004417079669555274) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672658288700) (lf 8707610890496253411364) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 107214866874426) (lf 221199) (lf 221199)) (node (lf 97926681115943860034904130) (lf 1008926169741606956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 11140382728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3358983) (lf 8560136018197622521894) (lf 3358983) (lf 3358983))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 8707709972986590625834) (lf 77978150488493595035746308)) (node (lf 270365) (lf 136352529055822) (lf 270365) (lf 270365)) (node (lf 1035945575395639430) (lf 1116992771199991862) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1062950674377408520) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3260741) (lf 8707854095871248138296) (lf 9597722763)) (node (lf 101166412513444) (lf 963849492611383312) (lf 101166412513444) (lf 101166412513444)) (node (lf 62127843434569) (lf 1008922872280514644) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016382146554406048989228) (lf 6936741460621285212172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161436819) (lf 3506545) (lf 127556637229126) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 9150404801462079504412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 1004413778584485924) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7748398204264028389396) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 92369916100648) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 1008906378532012076) (lf 67623924949035) (lf 67623924949035)) (node (lf 9298167940976811344028) (lf 15570108511) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1007727) (lf 828752499174735908) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3260709) (lf 127554758180906) (lf 872488965)) (node (lf 352291) (lf 1117015865977405536) (lf 352291) (lf 352291)) (node (lf 13960290502) (lf 1135017065582264392) (lf 13960290502) (lf 13960290502)) (node (lf 66527500755017) (lf 120952453627912) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 80999653353768227677749252) (lf 3539279) (lf 8707773033276978577468) (lf 80999653353768227677749252)) (node (lf 3020251149) (lf 819738698689380376) (lf 3020251149) (lf 3020251149)) (node (lf 101553310987325458780586000) (lf 90166329114632) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958119) (lf 828739305035202572) (lf 1958119) (lf 1958119))) (node (node (lf 10537345173) (lf 3416479) (lf 120960238452816) (lf 10537345173)) (node (lf 1499191) (lf 85769423781916) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 14966734898) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315186360) (lf 945837291111743508) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663781805736280084) (lf 117660831105068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 981894675969933356) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450596896) (lf 76970377445384) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153058960071049438) (lf 7674737337554715590692) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 11946328114) (lf 2617319431)) (node (lf 1368103) (lf 7379454313390888255504) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 7516831820) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835670185) (lf 1062964968028782600) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9731956875) (lf 3539291) (lf 1062958370958917700) (lf 9731956875)) (node (lf 90673421238057828838834188) (lf 837753101091291160) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 133605092925651) (lf 738667311078342668) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896947) (lf 7674755338759085572108) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268893319) (lf 89619861962768) (lf 1062970466124005468) (lf 10268893319)) (node (lf 1107986675685277862) (lf 900812289283031080) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555817037) (lf 1062952873400983612) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846119099) (lf 945837293393559572) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 138551552344108) (lf 121508719730829) (lf 121508719730829)) (node (lf 499745) (lf 136347495546924) (lf 499745) (lf 499745)) (node (lf 1990885) (lf 828752495148040200) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 8560280132286187012132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926016521) (lf 3440955) (lf 8560181064089500958776) (lf 40134926016521)) (node (lf 7046766631) (lf 9297996761853464100880) (lf 7046766631) (lf 7046766631)) (node (lf 59929625468997) (lf 1008922871206674510) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 666609718449569804) (lf 16040943819) (lf 16040943819))) (node (node (lf 114359947894926) (lf 3506535) (lf 15838576708) (lf 114359947894926)) (node (lf 925737) (lf 1116976278525575192) (lf 925737) (lf 925737)) (node (lf 64327672045651) (lf 81370236354580) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147507) (lf 8707854071681992327180) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715631349909) (lf 954870333587488792) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639145) (lf 92366493548584) (lf 12416639145) (lf 12416639145)) (node (lf 51132995575837) (lf 14966931530) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067180221) (lf 765702101170208804) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778255) (lf 116559171977292) (lf 778255) (lf 778255)) (node (lf 97926681115943859833552900) (lf 123152819290156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 846770192460890120) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 1062940778772856870) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 936842186350690346) (lf 1335429)) (node (lf 6509830169) (lf 116561319690324) (lf 6509830169) (lf 6509830169)) (node (lf 40136939708425) (lf 102262098198586) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 936852081955274760) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3293511) (lf 891816085010546748) (lf 11476787339)) (node (lf 127555698237606) (lf 1134986279256981520) (lf 127555698237606) (lf 127555698237606)) (node (lf 62127843434513) (lf 1008923971792142422) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554371817700) (lf 801717704049704972) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 46730922074131) (lf 3277173) (lf 8117504252211544850506) (lf 46730922074131)) (node (lf 12685041829) (lf 7822257242551085383708) (lf 12685041829) (lf 12685041829)) (node (lf 135804116164807) (lf 11006631972) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515496) (lf 7453286327881157722132) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12550627467) (lf 92366493474856) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 900822184887795756) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 950367) (lf 794719) (lf 794719)) (node (lf 909407) (lf 103365099356196) (lf 909407) (lf 909407)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1062942978333311018) (lf 1409392645)) (node (lf 1400995) (lf 138546787516483) (lf 1400995) (lf 1400995)) (node (lf 15570960585) (lf 109958679609416) (lf 15570960585) (lf 15570960585)) (node (lf 66528037642313) (lf 936857579513495560) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321394720907) (lf 3342673) (lf 8707800054874742849596) (lf 86321394720907)) (node (lf 59926403964965) (lf 83568118562840) (lf 59926403964965) (lf 59926403964965)) (node (lf 123159329702032) (lf 14965833736) (lf 123159329702032) (lf 123159329702032)) (node (lf 7584211049) (lf 7674692288364302270476) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537312389) (lf 3383707) (lf 8707854109065387671632) (lf 10537312389)) (node (lf 11437512781245968695318) (lf 85769423798300) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 121510733439179) (lf 1004423675531460664) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 81371645640724) (lf 8389615723) (lf 8389615723))) (node (node (lf 86322065875085) (lf 123156241842220) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 1135017065582231596) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714698912) (lf 9395339272) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658067553) (lf 111061680865316) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 79187223900077411688054791) (lf 3227955) (lf 8560136028093227171896) (lf 79187223900077411688054791)) (node (lf 88859811120682653817520134) (lf 900799095143497744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688581) (lf 1008922871206674508) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150634525732254580904) (lf 15838576648) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171591) (lf 3408225) (lf 990902974870536260) (lf 1171591)) (node (lf 16040386703) (lf 1008889885857775640) (lf 16040386703) (lf 16040386703)) (node (lf 133604958691475) (lf 909804096918732812) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880243) (lf 8560199054298754662412) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 963877532305375248) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 963862685005742120) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 122609103093828) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019261) (lf 9933062164) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8117414157133615939724) (lf 107214598160438) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 1008922871206674476) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 936838887815544840) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 1062939679798427684) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605864921497911300) (lf 3277117) (lf 8117477220718175928376) (lf 79791760605864921497911300)) (node (lf 2751766537) (lf 954842291477512208) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947084) (lf 1117010363385823310) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 7453223273088327909388) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 3260777) (lf 120954064437316) (lf 3422724115)) (node (lf 1466419) (lf 756690506821730332) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 909808494965243924) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798647) (lf 6272631656766815633428) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165338640532) (lf 107212585173016) (lf 101165338640532) (lf 101165338640532)) (node (lf 136901614297257) (lf 963862686750916648) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890978005) (lf 122609103437898) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224522429) (lf 8707628904894762926116) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319055) (lf 123158389325900) (lf 1319055) (lf 1319055)) (node (lf 56630687899719) (lf 138546787516460) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693605) (lf 11408850952) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 8707773021182350671910) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 101166478721066) (lf 155653)) (node (lf 1237135) (lf 116559171977294) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 1116992771199696950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 11945787400) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3473729) (lf 8707800052675719594040) (lf 1006739467)) (node (lf 7046897705) (lf 981863889644404752) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929432590) (lf 1117015860944044110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722662989) (lf 8707601870102859120652) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10403094675) (lf 3309933) (lf 111063962566726) (lf 10403094675)) (node (lf 12282388627) (lf 954848888547016732) (lf 12282388627) (lf 12282388627)) (node (lf 12544200348022960848916) (lf 14966489108) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130743) (lf 8707601874500905631764) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378251) (lf 963859940924637212) (lf 1946378251) (lf 1946378251)) (node (lf 136901614182553) (lf 837769590141796396) (lf 136901614182553) (lf 136901614182553)) (node (lf 139103053766813) (lf 14093639762) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513899808129212) (lf 828752495953510436) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1204363) (lf 3408159) (lf 7674737340853250474026) (lf 1204363)) (node (lf 10805813393) (lf 117660831318102) (lf 10805813393) (lf 10805813393)) (node (lf 44535120437257) (lf 1116994970223247418) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1062952873400696840) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 1062952873400762428) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 702645112269930520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750395921) (lf 1135026961187209306) (lf 53331750395921) (lf 53331750395921)) (node (lf 16913375460) (lf 828739301813977100) (lf 16913375460) (lf 16913375460))) (node (node (lf 10182981044251920580612) (lf 3424633) (lf 127556905664586) (lf 10182981044251920580612)) (node (lf 12416491669) (lf 900805692616146972) (lf 12416491669) (lf 12416491669)) (node (lf 1108007568553951382) (lf 14966636582) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710125199416) (lf 8707691946493453205524) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 15944730714125) (lf 107214597963820) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 102262098051116) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1827035) (lf 122610311397468) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 909817289648930852) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 8560136024794692288562) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 684626315713904656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 1008916275210747976) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751456828358694338600) (lf 990902974870536200) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 85771571798154) (lf 3424599) (lf 8707908141265799938108) (lf 85771571798154)) (node (lf 7315234853) (lf 83570400264216) (lf 7315234853) (lf 7315234853)) (node (lf 1728595) (lf 1826824) (lf 1728595) (lf 1728595)) (node (lf 8657969257) (lf 936825693676273676) (lf 8657969257) (lf 8657969257))) (node (node (lf 1677910035) (lf 3539327) (lf 14093811794) (lf 1677910035)) (node (lf 135802102669491) (lf 981870488190664732) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 1004413780195098684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 8707773011286746021908) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 7516741676) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658900734477227884572) (lf 123151745384492) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 876645) (lf 846758097832804360) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 8560226089090658467876) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 990893079265837112) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 981863889644126224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 1135026961187029068) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 129750157590536) (lf 7315742795) (lf 7315742795))) (node (node (lf 5435957257) (lf 3539297) (lf 1044949469739221060) (lf 5435957257)) (node (lf 368681) (lf 83570400542744) (lf 368681) (lf 368681)) (node (lf 8929206034056162730178) (lf 1062926485121916940) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306159701) (lf 8707800028486463782924) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1253401) (lf 1116999919636250640) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 1134999473395957800) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767885) (lf 14966227012) (lf 53332555767885) (lf 53332555767885)) (node (lf 68727329366077) (lf 6789149506826970382372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270351) (lf 102265520767034) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 117655261069356) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 846767993437601800) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 828753598686363686) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3326229) (lf 7674692304856976687146) (lf 548871)) (node (lf 1318945) (lf 123158389325902) (lf 1318945) (lf 1318945)) (node (lf 963880284776317062) (lf 963870383332311094) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 936849882931986440) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033385995) (lf 3178821) (lf 127555697705016) (lf 5033385995)) (node (lf 128104447402149) (lf 1134986279256702992) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434573) (lf 963886876006727764) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792233005) (lf 8560036924712169029644) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 3441009) (lf 8707800060372300988486) (lf 14161207443)) (node (lf 102816619585683) (lf 1116978477548273692) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295908500) (lf 1004406082002976804) (lf 14295908500) (lf 14295908500)) (node (lf 16577781943) (lf 765693305077186580) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957988797898440714) (lf 92369915838504) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 67624059232307) (lf 954863182198259756) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053717661) (lf 122609640308818) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056879) (lf 101166076067876) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597587) (lf 3178789) (lf 114360618450986) (lf 1597587)) (node (lf 15100813457) (lf 1117012567442522202) (lf 15100813457) (lf 15100813457)) (node (lf 12101532530700077023240) (lf 1008916274136842312) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1908841) (lf 114354578554888) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3440975) (lf 8707755018878469062716) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 6715371531134182948888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843385361) (lf 76972189384712) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211023) (lf 8117396131735627300876) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108257235091) (lf 3187075) (lf 8707908148962381332554) (lf 117108257235091)) (node (lf 101167016476820) (lf 954848888547278876) (lf 101167016476820) (lf 101167016476820)) (node (lf 51133398278219) (lf 1004413778987139114) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186360) (lf 8707709960891962720276) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569877) (lf 13086851116) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126002723126591642) (lf 109956397858860) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600452128) (lf 765688905285599240) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2023663) (lf 1044925280483311652) (lf 2023663) (lf 2023663)))) (node (node (node (lf 90169886736517) (lf 3326251) (lf 114361155321906) (lf 90169886736517)) (node (lf 15369314469) (lf 702640714223419408) (lf 15369314469) (lf 15369314469)) (node (lf 119860392116362) (lf 117653516173388) (lf 119860392116362) (lf 119860392116362)) (node (lf 136904835899593) (lf 1044949469739221000) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301739535) (lf 3359067) (lf 936857579513495620) (lf 5301739535)) (node (lf 59927477723173) (lf 7822239225953552613400) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438002440724053245970) (lf 14966226952) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255348851) (lf 1062926485121695756) (lf 8255348851) (lf 8255348851))) (node (node (lf 3691175955) (lf 79169333854224) (lf 129757942218856) (lf 3691175955)) (node (lf 135801968418983) (lf 1116978477548830748) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 12617244732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 936830094138802196) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386137229) (lf 136347495456812) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 116553870327852) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 990873288056143880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 127554355527716) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 40133852209157) (lf 3277113) (lf 7453376419664914595896) (lf 40133852209157)) (node (lf 57727112241189) (lf 1134986279256424464) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625501773) (lf 136347495825484) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040960235) (lf 7674512144379207122956) (lf 16040960235) (lf 16040960235))) (node (node (lf 936836693155233932) (lf 3260771) (lf 115456506216516) (lf 936836693155233932)) (node (lf 925741) (lf 981868289167409176) (lf 925741) (lf 925741)) (node (lf 8929206034056095482002) (lf 801722103908155412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798484) (lf 129751768203276) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330428900450345598996) (lf 107212584615960) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639513) (lf 900812291967615016) (lf 8120639513) (lf 8120639513)) (node (lf 53332555702301) (lf 945866978798223434) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672121417788) (lf 6567806592340562624548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 109964249628744) (lf 778267) (lf 778267)) (node (lf 97926090784102505085681668) (lf 119854284357676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1062940778772611080) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8707709970787567370278) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 846770196219133994) (lf 1106053)) (node (lf 6509830173) (lf 963886881576763476) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 1135007169977909302) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 103358656905224) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403029131) (lf 3293509) (lf 8707908139066776682552) (lf 10403029131)) (node (lf 1044936279962468516) (lf 981863891120898064) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523123217) (lf 9150593983432754987092) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016824881924623630434348) (lf 7674611223571009454092) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 129755660517446) (lf 7748434236364146507923)) (node (lf 12685090995) (lf 7379535384781250838556) (lf 12685090995) (lf 12685090995)) (node (lf 12617996332616565440534) (lf 1004417077119418404) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528440393833) (lf 8117333085738890510356) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127515) (lf 107213658636328) (lf 14698127515) (lf 14698127515)) (node (lf 11585104750433446281242) (lf 100063074762796) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135030266232520860) (lf 15571083368) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 846766894463025188) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 129753781469226) (lf 1409359877)) (node (lf 417827) (lf 136350381572208) (lf 417827) (lf 417827)) (node (lf 127557309112518) (lf 954873077803106376) (lf 127557309112518) (lf 127557309112518)) (node (lf 66527500754985) (lf 127550328700936) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 114361826410556) (lf 81000834017446539126980612)) (node (lf 7315234859) (lf 837753097467297816) (lf 7315234859) (lf 7315234859)) (node (lf 101553901350691461298454544) (lf 122607492284424) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856946281) (lf 846753700323491852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268876933) (lf 3506557) (lf 127557308317776) (lf 10268876933)) (node (lf 31339772796967) (lf 1116978477548535836) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072629275) (lf 122607492825138) (lf 67626072629275) (lf 67626072629275)) (node (lf 140754200363192) (lf 9932668948) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 85837127663781805736280076) (lf 119857706909740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 1008916274136809516) (lf 8389107771) (lf 8389107771)) (node (lf 141302345474257) (lf 909804095508938760) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105473) (lf 108862657576996) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3244337) (lf 8707908135768241799218) (lf 4764803079)) (node (lf 56628540137479) (lf 756683909751963664) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132727140427) (lf 136347495546956) (lf 51132727140427) (lf 51132727140427)) (node (lf 1117020816129425608) (lf 115456506216456) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731956871) (lf 3277149) (lf 108859436351556) (lf 9731956871)) (node (lf 11476983951) (lf 9297996766251510611992) (lf 11476983951) (lf 11476983951)) (node (lf 118211795902611) (lf 765688908842614796) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255332403) (lf 7748542315054057996300) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282175639) (lf 107212048007184) (lf 1062977063193772136) (lf 12282175639)) (node (lf 1107986675685277846) (lf 92364077367336) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057755) (lf 1062972120223285308) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 120956211920916) (lf 2072701) (lf 2072701))) (node (node (lf 6936696433977169445004) (lf 100066497495094) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1056829) (lf 138546787237932) (lf 1056829) (lf 1056829)) (node (lf 1876163) (lf 846766893925957640) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 8707854084876131860516) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3506491) (lf 8707755016679445807160) (lf 40134926082057)) (node (lf 31338833174537) (lf 900799095412162576) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458639373) (lf 116555749425230) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250187) (lf 6272631652368769122316) (lf 16846250187) (lf 16846250187))) (node (node (lf 114359947894924) (lf 3539303) (lf 950340) (lf 114359947894924)) (node (lf 7583637521) (lf 1134990677303492632) (lf 7583637521) (lf 7583637521)) (node (lf 51132995624981) (lf 122605479165972) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 8707908114877520871436) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635278484) (lf 963859940656201752) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416639129) (lf 1008898681950814248) (lf 12416639129) (lf 12416639129)) (node (lf 68725718556701) (lf 990902975072010314) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067049149) (lf 7453250307880231714852) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10551960966120767406094) (lf 117658683621452) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1630279) (lf 1117015860944044076) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 93463052107784) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 108862791794726) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 11409063978) (lf 1597573)) (node (lf 270353) (lf 981902379597906006) (lf 270353) (lf 270353)) (node (lf 57729796874311) (lf 1135009369000869946) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 945859281344233480) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3375433) (lf 909830483788464188) (lf 13624270987)) (node (lf 127555698237604) (lf 702645107706527768) (lf 127555698237604) (lf 127555698237604)) (node (lf 53331750395977) (lf 1117010363386036310) (lf 53331750395977) (lf 53331750395977)) (node (lf 138554371817700) (lf 7305712370893166362636) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 46731190542357) (lf 3309941) (lf 8560226109981379395658) (lf 46731190542357)) (node (lf 12685041813) (lf 8264979100320919928860) (lf 12685041813) (lf 12685041813)) (node (lf 118211661586583) (lf 14966620196) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 97866467393556) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111115) (lf 107213658914856) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 102259682132012) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 1826932) (lf 778331) (lf 778331)) (node (lf 14093889000144529899614) (lf 8560136017098110894116) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 101167015591986) (lf 2483134469)) (node (lf 1466531) (lf 138551552344176) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 1117002666804363336) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 13288128520) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 86321394720901) (lf 3162451) (lf 127555966140476) (lf 86321394720901)) (node (lf 59927477723179) (lf 954846689523761176) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027391120) (lf 111057050353672) (lf 14027391120) (lf 14027391120)) (node (lf 62129722695761) (lf 103363488743436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295474325) (lf 3408255) (lf 8707908152260916215888) (lf 14295474325)) (node (lf 11437512781245968597014) (lf 8265096193911231774748) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 138003542139091) (lf 1062972119954849848) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 108861583835156) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230805) (lf 123151745310764) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094009373) (lf 5235114028) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564941984) (lf 990868890009567240) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056893) (lf 8117477209723059650596) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 8707709980683172020280) (lf 11208351879)) (node (lf 12282306727) (lf 79169937834000) (lf 12282306727) (lf 12282306727)) (node (lf 59928551710789) (lf 1135023662652096588) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129196200) (lf 950280) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1187857) (lf 3440993) (lf 1044946171204288580) (lf 1187857)) (node (lf 11409866894) (lf 83570400526360) (lf 11409866894) (lf 11409866894)) (node (lf 133605361377491) (lf 945832893937762316) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 8707773006888699510796) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159239) (lf 1008895936393117712) (lf 12282159239) (lf 12282159239)) (node (lf 3825655849) (lf 981877083783659560) (lf 3825655849) (lf 3825655849)) (node (lf 51133398294557) (lf 115455096930372) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727731888189) (lf 8560280123490093989908) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8117414155484147122316) (lf 954863187500105782) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 116555749425196) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 11006148616) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 8707628905994274553894) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 8707773031077955321912) (lf 79791760605869319544422404)) (node (lf 7046766629) (lf 1008885487811264528) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 1135024762163740750) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722712141) (lf 7674584201973245181964) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5570207763) (lf 3309929) (lf 1062977062656868420) (lf 5570207763)) (node (lf 11289920815357227327522) (lf 819740897712635932) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327672045637) (lf 1004413777510744084) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 6567779561946705330196) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165808427158) (lf 89620667007004) (lf 101165808427158) (lf 101165808427158)) (node (lf 136901614297241) (lf 981877085260431400) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218715) (lf 1004418179583852624) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 765702104391434276) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826977) (lf 13087146060) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 1135043453861691436) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 1044928579017981960) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 127554489745446) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 8560118005998136262698) (lf 286725)) (node (lf 1826967) (lf 116561319460942) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 100063074959414) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 846777889042399240) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 3506497) (lf 936849885348102200) (lf 2885787659)) (node (lf 7046766601) (lf 1008885487811280912) (lf 7046766601) (lf 7046766601)) (node (lf 1712209) (lf 1135030259721961550) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 738667312487628812) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 3342701) (lf 8707773038774536716358) (lf 12013707411)) (node (lf 16308953267) (lf 963856087935975452) (lf 16308953267) (lf 16308953267)) (node (lf 121510330785941) (lf 1004423673115541524) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 738671710534139924) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 3959660571) (lf 3959660571)) (node (lf 1116994424628641944) (lf 900819985864507436) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 139103322218709) (lf 14966997074) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548160517701820) (lf 7305739405685070168100) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335435) (lf 3440927) (lf 8707755008982864412714) (lf 1335435)) (node (lf 15100813469) (lf 1135024766928781398) (lf 15100813469) (lf 15100813469)) (node (lf 57729259970569) (lf 1135009369001164858) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 103361878130696) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3539277) (lf 103361878196284) (lf 1155085)) (node (lf 12550758539) (lf 9150287705672744402968) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418129) (lf 1117015860944175200) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 7453313345080875483148) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 129755928952906) (lf 10182981046450943836164)) (node (lf 12684927125) (lf 900805694897848348) (lf 12684927125) (lf 12684927125)) (node (lf 1108007568553853078) (lf 846770194809847850) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456441) (lf 7674692292762348781588) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537319477269) (lf 109962102112300) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126003273486450858) (lf 1116994970222805036) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1827031) (lf 1062977062656868447) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 936838887815807012) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 8707709977384637136946) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 9150269686876188377104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233316286277107722) (lf 1117002666804641864) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136904835915977) (lf 1044946171204288520) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 85771370446980) (lf 3473751) (lf 1044938475428446268) (lf 85771370446980)) (node (lf 4094009357) (lf 1116976278525018136) (lf 4094009357) (lf 4094009357)) (node (lf 50033618231379) (lf 120952655151112) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584161873) (lf 9395798028) (lf 7584161873) (lf 7584161873))) (node (node (lf 1677910023) (lf 878285499884830736) (lf 990907374527807570) (lf 1677910023)) (node (lf 101717107859607) (lf 1008892085954936860) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 936852082962071612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 7748569341049868779540) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 13087146028) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107357) (lf 7516815404) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 81368424022024) (lf 876647) (lf 876647)) (node (lf 1056881) (lf 8707800041680603316260) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13745036271623) (lf 3473719) (lf 1044936275599589432) (lf 13745036271623)) (node (lf 1384489) (lf 1008885487811002384) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 123152819290188) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742763) (lf 6789068428839538032652) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697059469) (lf 3162467) (lf 1062963868517138500) (lf 114908697059469)) (node (lf 3020234769) (lf 954846691403137048) (lf 3020234769) (lf 3020234769)) (node (lf 8043744303020015894674) (lf 747678908379611156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867093) (lf 115458116829196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 18143619751945) (lf 83565836787736) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136281) (lf 819747498674798632) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 13288333382) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329235005) (lf 6936723459416915230756) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778273) (lf 963872585778118714) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 1117010363385823276) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 91264028819464) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 7305757421183091310630) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3375385) (lf 103365502009386) (lf 155659)) (node (lf 2214830105) (lf 10939662414) (lf 2214830105) (lf 2214830105)) (node (lf 1035937878814244998) (lf 981884781841825846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 12348489736) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033517067) (lf 3195205) (lf 129754720993336) (lf 5033517067)) (node (lf 128105521160359) (lf 954842293356625936) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523155985) (lf 8265123246295321624660) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016824881924623630630988) (lf 8707610877302113878028) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013756563) (lf 3457393) (lf 115462009143366) (lf 12013756563)) (node (lf 133603213631667) (lf 1134992876326191132) (lf 133603213631667) (lf 133603213631667)) (node (lf 120960574963860) (lf 122606552907812) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577650871) (lf 7453250299084138692628) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 92363473387560) (lf 10537361555) (lf 10537361555)) (node (lf 67624059232283) (lf 963870381587218476) (lf 67624059232283) (lf 67624059232283)) (node (lf 1135030266232520916) (lf 14764728412) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056863) (lf 8560118002699601379364) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 8560226092389193351210) (lf 7158066364012550996100)) (node (lf 303139) (lf 123156241973344) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 109958679593032) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642343) (lf 115454224400392) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217707533) (lf 3457359) (lf 111063291478076) (lf 42334217707533)) (node (lf 3020251173) (lf 756688307798474776) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192721) (lf 81370235961352) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995278) (lf 8560117989505461846028) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10537312403) (lf 3219847) (lf 1062960570519355466) (lf 10537312403)) (node (lf 103366039732372) (lf 981870486714155036) (lf 103366039732372) (lf 103366039732372)) (node (lf 67626206978123) (lf 14966669354) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754200477880) (lf 909808493555908628) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51131384569869) (lf 10939383852) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 954873077803057196) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 828739301008310280) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 1062939679261229092) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3457325) (lf 127555295051826) (lf 1105927)) (node (lf 15369281669) (lf 9150287701274697891856) (lf 15369281669) (lf 15369281669)) (node (lf 128656485138570) (lf 119852807864396) (lf 128656485138570) (lf 128656485138570)) (node (lf 136904835899561) (lf 1062963868517138440) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301723147) (lf 3391835) (lf 13288128580) (lf 5301723147)) (node (lf 59926403915789) (lf 819738702581776408) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020455122562727954) (lf 666609717040283660) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 108861046964236) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838921751) (lf 107212047745040) (lf 15570206824) (lf 5838921751)) (node (lf 135801968320663) (lf 819747494782402600) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 14966816828) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 115458653700116) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572181645) (lf 136352529055788) (lf 121506572181645) (lf 121506572181645)) (node (lf 138551150198940) (lf 123151745400876) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892581) (lf 81371645247496) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 129753378816036) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 7674737348549831868472) (lf 22541666230281)) (node (lf 3825541159) (lf 819734304535265296) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 138546787516492) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726091) (lf 81373255860236) (lf 15906726091) (lf 15906726091))) (node (node (lf 114358941237388) (lf 3342691) (lf 14764703812) (lf 114358941237388)) (node (lf 7583670289) (lf 1008889886931681304) (lf 7583670289) (lf 7583670289)) (node (lf 1744981) (lf 1004400583371014164) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250566740) (lf 9396191244) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330428900450345598984) (lf 89620398833688) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279021593) (lf 92364211847208) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057693) (lf 1004418179181199434) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 6789167521225479897124) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 188431) (lf 109964249923656) (lf 188431) (lf 188431)) (node (lf 97926681079912863791333380) (lf 1117012562409111596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 91267250044936) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 936839987327434790) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3244315) (lf 891806189405896746) (lf 1138821)) (node (lf 2214797329) (lf 116555749425187) (lf 2214797329) (lf 2214797329)) (node (lf 44535120453701) (lf 900822185156345914) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 891816085010481160) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3342661) (lf 1044936276405190712) (lf 11476770955)) (node (lf 127554691580068) (lf 1008885488885170192) (lf 127554691580068) (lf 127554691580068)) (node (lf 62128917192783) (lf 1117009263874408532) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824868412175078228012) (lf 93467883945996) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1220629) (lf 3178869) (lf 13288505414) (lf 1220629)) (node (lf 12416606373) (lf 837755297698627612) (lf 12416606373) (lf 12416606373)) (node (lf 12618104422856248672278) (lf 945846088077295652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926621122665) (lf 8560054943508725055508) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550627475) (lf 963877533915988008) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446215706) (lf 1116992771199516716) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1135030266232471708) (lf 15838576735) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 974959) (lf 7305757420083579682852) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 11409457194) (lf 2483101701)) (node (lf 1351843) (lf 136352529055856) (lf 1351843) (lf 1351843)) (node (lf 15570903238) (lf 981894675969982536) (lf 15570903238) (lf 15570903238)) (node (lf 66528037642341) (lf 129749620391944) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017453136196747268) (lf 3211601) (lf 8117504244514963456060) (lf 81000834017453136196747268)) (node (lf 33538124898341) (lf 900803493190008856) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085524113) (lf 103360468844552) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584211053) (lf 7305757406889440149516) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108257235077) (lf 3539325) (lf 129756331606096) (lf 117108257235077)) (node (lf 11437233557518980268054) (lf 1134992876326453276) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 104576584825608357357961242) (lf 122607895085112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 990873288056537108) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 119859854393388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064438813) (lf 109958679560236) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890896033) (lf 936825693675814920) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658067577) (lf 8560181053094384680996) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764852231) (lf 3162419) (lf 7674692312553558081592) (lf 4764852231)) (node (lf 10846928731713944436742) (lf 819734300642869264) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 59928820162635) (lf 138546787237964) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117020816129425576) (lf 14764703752) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1187983) (lf 3318163) (lf 936859778536783940) (lf 1187983)) (node (lf 16040419495) (lf 900803495874592792) (lf 16040419495) (lf 16040419495)) (node (lf 133605361361107) (lf 846753702135431180) (lf 133605361361107) (lf 133605361361107)) (node (lf 7718199347) (lf 111060070252556) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429659287) (lf 89619861979152) (lf 14429659287) (lf 14429659287)) (node (lf 1107986675685179542) (lf 92364211585064) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555816989) (lf 122608163913788) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 127553281785876) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117288054694580748428) (lf 107214598144054) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441222253529727008) (lf 963886874261880876) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1876131) (lf 90164517175304) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 8707908128071660404772) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 7674755362948341383224) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 900799097828081680) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 1008923970718318670) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 6789140486433576091660) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3178857) (lf 1044956066809086020) (lf 1204243)) (node (lf 925713) (lf 9298275989428408090648) (lf 925713) (lf 925713)) (node (lf 64327135158341) (lf 891794096455729172) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 1062926485658894348) (lf 8121147479) (lf 8121147479))) (node (node (lf 87971199107220) (lf 963877532842246168) (lf 87971199107220) (lf 87971199107220)) (node (lf 16711622839) (lf 92366493564968) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 1044946171204460618) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653533) (lf 7674611236765148987428) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 117660831105100) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 1135030259721961516) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 909820588183601160) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 8707755006783841157158) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1044928579018194986) (lf 1138823)) (node (lf 6509830161) (lf 117655261069347) (lf 6509830161) (lf 6509830161)) (node (lf 44535120453641) (lf 1008908577555464250) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 12616957960) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3424585) (lf 936852081955340348) (lf 11476885643)) (node (lf 1400875) (lf 6715317487938654404632) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 1135024762163953750) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906717924) (lf 97865930522636) (lf 15906717924) (lf 15906717924))) (node (node (lf 46730922074117) (lf 3342709) (lf 8707800062571324244042) (lf 46730922074117)) (node (lf 12013838485) (lf 837755300114546716) (lf 12013838485) (lf 12013838485)) (node (lf 135804116164759) (lf 1044925280483532836) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259515448) (lf 8560090972305744085012) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698373275) (lf 100059182366755) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 102259816349740) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 1044956066809110620) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 8707709969688055742500) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 8560118010396182773810) (lf 4630618117)) (node (lf 1351717) (lf 1135043458626453624) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1135017065582280776) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 1044943972181000200) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 702640716170477700) (lf 3277139) (lf 129754989428796) (lf 702640716170477700)) (node (lf 59926403964941) (lf 963853888912719896) (lf 59926403964941) (lf 59926403964941)) (node (lf 15034097808) (lf 115455096930312) (lf 15034097808) (lf 15034097808)) (node (lf 7584194665) (lf 8560136003903971360780) (lf 7584194665) (lf 7584194665))) (node (node (lf 14295408773) (lf 3441023) (lf 1062963869054238800) (lf 14295408773)) (node (lf 11437512780695877238806) (lf 954848890426392604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733439131) (lf 122608163520572) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 111060607123476) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 123158389325868) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107757) (lf 116553870311468) (lf 8389107757) (lf 8389107757)) (node (lf 9445746397716005126304) (lf 1062926485121237000) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658034801) (lf 8707773020082839044132) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 909828284765208632) (lf 13355835527)) (node (lf 11342766215) (lf 79170072051728) (lf 11342766215) (lf 11342766215)) (node (lf 42336231399437) (lf 117655261069388) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020815994978472) (lf 1062970465587003400) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1140957193) (lf 3473761) (lf 1062960569982206020) (lf 1140957193)) (node (lf 15973302438) (lf 1116976278525280280) (lf 15973302438) (lf 15973302438)) (node (lf 120410953375891) (lf 9396019212) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 114358605185036) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642887) (lf 1008913528579162128) (lf 14429642887) (lf 14429642887)) (node (lf 3825655833) (lf 1008898681950535720) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605901) (lf 778308) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926889558125) (lf 8707854076080038838292) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117414157133615890572) (lf 100066497790006) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614467) (lf 1117009263874179116) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 990882084149297160) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 6936804525309719674918) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760605869320014209030) (lf 3375425) (lf 7748569360841078079544) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 79172354015248) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523139655) (lf 1008926169741606990) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722712109) (lf 7748371178268217606156) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5570453523) (lf 3178861) (lf 127551134302276) (lf 5570453523)) (node (lf 11289920813158002606098) (lf 900805692213264412) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995510293) (lf 945837291984273428) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 6936714443421567451156) (lf 16712130803) (lf 16712130803))) (node (node (lf 101165808427156) (lf 89620667269148) (lf 101165808427156) (lf 101165808427156)) (node (lf 12416524441) (lf 1008898683024703528) (lf 12416524441) (lf 12416524441)) (node (lf 123709890977949) (lf 13959422032) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606910172) (lf 97867541135396) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269911) (lf 136352529055820) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 837769593765707830) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 1062942977795899400) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 129753513033766) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p34974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ebc2fb8fb082f705ec0fc817ea423044c276520f8e6a223a906c6050191482e01c83eea4130f8c02f8412a40f0d048b95205a1c211dc76f52038c0a480602480c8a3ff026422651fd8b4e1a948fdc02f031e082a53cc4af092e29e28fcc59b0b6206c48fbc8db23eb24cc40d51e582ae05f28efc7450e8617aa128c0d701e5032611b8250818b031400b80c8a3bb02642275173847245ca8e5d1dd21ce472c86b51dda3ba117c22e8ee4a3bb447c23b8ed2a39f062429c51cb88ca117476251c1813211428dfc74b09ae15226dbce2d1c9e11dc6db51bba376439c23a8ee4a37711cc23c8ec4a2773b8489d847721c546d6301866f0d3d40f644388e191c62382480c047020a00ba0efc5a30b1216f20eec1dd03ee077a450c5cd23ca1a5a44cc50301f6049a123c5f5048d20e630b805908091fbe114817c8fcb09ac3f0c2450fbb01ec3eac82f0e6b24bc3f742b98bda0ae484686051f1a418c11780450e6a092415c908d0c0a3e3430191ce859b0b341244735857242348318603211e20e415c908d212220d43f288950fba416439a903d0da220b43ea88a110ae418c3028603211e0f6c7c68045045e17b42eb85d50ba617441f783f323be470427784f7236a422483c84eb0cca14ac223800f011e0c04802838905591f7641a87e5112a20cc3f0891b10621f7448082b9211a418c1ed86051f1a01148488603211e17b43b282cd11320fcc34b91b50cca41e244cc2b9211a42448318603211e17b42ea85d108ba472c2399079211646d422891d10a761b3c8444735857242348318603211e1cd441cc45d20f2472c8df4735a0c60f6c84891b3063a3c8215cc5ed1c1e47bc39a8f8d05020ae47f088f90faa20e48f847d9896e170215cce0f0e6a3e34140822f23de17b412388991c1e418c21391ef057241e41ef90910bda20d43f2889507de0fc422f845b09de140c27b87d91d56422c790908900ca011c0e791dd0a3a05040be8229019122667079063084e47bc15c907907be42442f685d50ba61f640328899106a1f9444a83f109de140c27b8f212112477427448999c1e1cd47c68281045e47bc2f682468fb3383c83184270e6a3e34140822f23de17b4838805511f21f5444c80dd00f61fbc3ec882f048d23e6117882d048d2266707907100aa18b421b9063084e0ae483c83df113223e423f91baa3e308c4309827700a6096239ace0f050e47c2398c7350f421cc28f9c1d3018d47c6303908f20c60ae483c845d0d7e09345b951ef8072418a8e4c22f048d470e461893b101d0ae615c91bf8baa174422751b58a0613f427b8f212116422408491be8573383c84885ed004a0264755803320c60f6c21382b9236a0fc48e491bf21150ae670780991d5600cc0519005057217b444a87e5106a470c84786071f1a47b61408244a38722443ee87fb1c1e418c04c8eab0066020c8e591c2a3d71d8c23c8696a3d3462c44651c988ea116c8e451bf8baa174c27784f7237d479e3be86a0a3cb23fc49688e6a3c71d8c28086eca3c3117c83c51dd81ee20d43f28895105a1f5445e83db212217b40838109207a422436884f7099a0fc428991dca3bf0f6c8d983f31e4213dc0849088a3bb17542e7841508321044838480991261f844048126a3b702fc0dd81c5041547661cd820aa3af0fbc34b91d59122474e4908900a3a31d9437651cf858a423a8e0c4152381473613e8244a397117423b91c9a0f2026475551c78fc2246c37651c58e1e05841aa51c39c1e037c16580b485730afc15c908f0c0e3e328e0d1c3238241c28e1c0290b9e007c20751c18836383a8dfd0890a7613aa8dec8a1125a22328ddc4bd210146e606f8e0ea36f1afc34951b587b60fbc01c8e0ea36717f4021850307e546c627d80fd024d46be2ff8248a35b1c3c0b08524a35708540fa85af104624ec46c51a99066469e4858808904b07d44678933104946960a586f7234705bc8d0c723233f204c4718928a33b07ec0fc82e30f5a0d5a8cdc6710bd600a4156519982921be419e91978e464656431893b1245464e04b80be8b83168c2e0519187ca464234cc621051e0d1c03082648d2b1a642e28694a32319e4051844ea3071d441d34007800e00148c14105820a040c10548f790ae24b448b478991ee20e23c3c7870f3e1e228c7c063005d460e36882fe908705541ba81748fd31fa4421489b91ae226a422d1831089463649688a0a3171f5444c518982aa082a47bc92d11ed461e4968844a30b055c10550198cce199480c48bf8fc222fa47cc611080521763ec88f890b31f8442e483b907624bc42c5183925a23fa8c0c92f107545fe302860721f9211e41d892f108d45f64968838a2f7216c424c921109145e611280bd03ad1a960ad815f005d1a8635285d10d4105760ae8159005d45de0a98151005d45d63a381950a9145ce0328264a2e30b1416182af1d3145be7e782cb1d0145b616582b3202545ae36386c3212945a68b4907d08ee417a8b4c46508be41a284ec4772139459e0fd820103b5459620c84271c7909161178244a2c71e7c8b0c1930751457636186c7218929d68ae915b22be30b42578a74a2bf12a42498c50a2bb45746338a7f095630ba8aed15d188a129453b515d893a12842448a86a2b7127c251848d187145668ac8eed08ea45228acc47708e63ba28abc22107ad) (ReplayFast.packedGroup 6 0x10161ee840484b708c412d42598462096212bc23104ad090e1178242849308bc1244301846a0c0217ec23505f90fbe1ed83ee87d70f6c1f543f387b60fca266c3e1099910061ee840088070f7420144cb87c2132a29cc59d0a71120e2d084829003222c40048899116222243bc88b10ed21ae445886a902b222c40a41f591c607d2080c8e30201207e471881e914b238c45248b191c622c243ec8e311a1204e4718812802721f4009483790fa20da3ffc87d0ffd1fde43e87f690c321f443047e391ae1f8a3fec8d70ff923d6488890e915f2444457484f9222213a415c92710551f9e49387e69183249c46048c5924e231244fc927113d23ce4998930919f24cc46748a39266228a438c93310e1239e49d88e68fd724ec3f5405b9276016a466c93b1199230e49d88c2915324ec454486f927621ba431c93b10c523c6485891a91ab242c46a487b921621ea436c90b10d90636490818c9173248445c4855924221523fdc9210ff51abe49786ae916f24bc45b4853925e214a40bc92d102d1f4e49687d2917b24b445e479d92821e72477c9450f3923b649e879c91d7250c3ce48e9927e1e72473c9390f391abe48486ae8c3323d430c482b91e21862414c8f30c31173647685cc904f23ac2e6482391d2173240bc8e70b99200e47785cc83eb20a40fa4801905607d23fcc82703e91fae41181f4831b205c0c64101900604023f3c801020102463fc809080b71fac02d40138fce004a3f1c7e300251f7e3ef80128fb71f6c00947d78fae004a3e9c7d300250b3611785f7059914de2ce85368a2f167c28b45158b3e145228cc59f0a3112062d08480890b1684242515f893e457a222c3df0889111e1ef844688870f7c22144cf87c2133a956c59b0b5d16ae2cd85aa8b5b166c2d6528384424a0a93dc28d24f549862d19260a467169c919525f87ce497a903c62b240d023e335808ea3ff0f948ff52118dc248428e0c3e5238146ce1ed91b283bf089c0ef51dd87ca477241cc3dd107146fe2d291bea2eb16148ba45458b4a1512226c3e50899112e1f2844a89cb0f9c272426584720992156c23b055913b61f384ec89cf0f9c273441187c61042294c5a70a51149e2d385268a4b169c2924313847a0c4a209c3e30825103e1f1840e88170f8c205440d87c61032227c3e5089d11461f2845089d70f9c27545238b4e148a2dec5a30b7915362d2854c8a9316942a445478b4a151a2a5c5a50a9516ee2d185ba8b73168c2dc45bf8b4616fa945c3e325154aae3039200a4b70f9c92d524d847649328d6c5a723591a6611c8698a35703ec17f921b024d206e2cd85af11b624cc40d8187235606d406580a701d54aa60b692a791ba204649388108c4b099431282e0a54b45cc1328621086d4a8e02183f0a543049c94fd22707e1232647188c890cb249c432529d80ba082a94dc22901e54a66375929787e24a5644a891ca52703ec5b4529190162472947c065086d4a363d982db04154a2e032862b08254a2611e87490e860c4a943c0db01b200ba1f8c3db07e14a1600e85d501914a0e2cd87c90b5d4a062c385bc94f3128c53c527f8f9215a408e8dc523ee49e27a7cf4f09f613dc79a4f4f9e9e140c874527d8e8e16143c144e987ce13a293dc2370c42483400a8264a4f3084c1d98187036543ae27d90eaa4ef1f042b48dc524eb085447281b31043222c410527383161d042638536a4e308a40ba526f8e920e9a2d9c59b0b6549b6310865aa4d705541a84dcd91ba249649389249b8b166c10a85690b5d2ab61b5836d06c22ab26d5cdc51b9a06b40d78daa9b9b37340d48dbca4d3188432b4dc59b8a36c40d58e20a28f215c44650fb9ec243ec27c914698d31e843d3877e96d30f6c0218125244e0fc2274c6e109d12ac65b48ab096930f9c2864b21a4ce2c841d88b0c880f169c38584070a4d13a608984e8966b31a45a48565166931a62b4857318d1499e1de83b3174d49962d1822b0f9a16f2931c1f703fe05d2930c22b0b79213643e884c96d30da41af8b6895632b441ae8ab0a4bf0424275525d862600bc153819b0755496e2d285a709c9496631486250f650bfe11a82fea4af1d241d4525587ce13a2929c6070191191630880550c8a01f447ec8fd0feb235c3fa52518e920eaa927c19303b5493633c80a305593a662c584c29d273a6474982b51d813a6616482b11d3145b6163916ca4970b7c924c6b30d6217aa1f6c3db07d9491e1198087054949162098436a487490c8788421219d490e213841b222548fe75581691cdd48f691e923f1d921174779523fa47a48fc22d8ecca483109c2f983f0a47f118491ecedd1db211cc76150db88de11ac22c90daa477038c0728daea4731e9c3cf8732a46f318c637855518cd3a3614382711d1948d66f682731cc548ce0ab8524a463118c22f90f8a45f00fc915522d83ee07fc0bb408f8466023c152522b8bf20fca44ac8d7112948a60fb81ff02f9202e46b880a86df0dbc3755227912e203643e880ca44b11cc23a8dbea2e718ac8b952238f7a0f5a910c3db08d217e41f7521f8bee1d9434b521da30e20b290dc857100948668ef87cb0f65485e1f185a7082509461168250a42b1c9c39487b2a427023c1514857925a215a07ac0f50d121a2c63540f5978a1a1c5fb40ef81ea07ec077417f82fe17fc2fd910082ff)) (q (ReplayFast.packedGroup 6 0x232428c52f7a5ee21a23eac7d504894f5e8d3812494870d8452153d5890e10e29e9c01f01814f4641a87fd016d4f3e9888248a79b14ec8e053cb90d2204c0b653c9906623c437453c782261b8418953c58cde1a6a9e1d1d30d214f060b4864486df0d7c5cb43658da203ec1b282ff10be215c4058917024a0db4375436586c20d7c9e043638da203ec1b182ff10be215c405891706de04921b1c36306ca4f0609292910dd54efe2f791b6a77b021c05b53bb870a1fba9dcc38b0cce491a202c055080946a60208125235247229dbc61f0821133636b80ff09994ed612486eb276723c441953b18da21baa9d7c73f11cd4eb697082448dbf08ec11c82de8db71b7c36d53ab8e7e1db29d4c7a30b814e9e338869aa74b11dc79a53a382ae05da9c9c4bf08751e3606688c7118622bc46c84850f1a4e4a9d0c03704fe17fc9cfc07d273b1f548e4518f841604348c7539b833e1d4c2a453998f9e1cba069c0d301aa00ba9cbc589030b1f3c91540a9815206140da4395830e1cfc1ca53958f924e4e10f84ab0b654e4637e814f06794e3e2b781b4a71b052c37b8516a717490c72d53899f3e09ec7125387a69e031a9c2c2fb065d4e0e01b82470faa0202961c3bb25853e3e9c1828704f63e3a9c1ce1104fa374a9c0c8dd11be249447a87230f2e1b229bfc5b326e621ac472537d82ba00bc18283549203025c11d8900a2b3025c06340f5a2b203d45f9537b8952124459d5379892e2c9a9bbc2150312155c8fbd1f725594d961b39364a6eb2e549b9c36702921be419e523d85960b1473b515981ea32a43468c66924348f4490915921b130c6491818707761cfc6185371a49a08ec2a6809f03320ab42f1802ea2df45bc16282c31dd94dbe0b08528a6db1cf495e536b843605ba9b4c6f70e3d4d9e0a4814b171d4d960a493528223063c0ea410d822204341055363a24e3bb422f90f2a6c31a2c3438bfca6bf2b243438ac4a6b34d643458af4a6bb04c4017535b8d0e42fa9acc68d0d122b729abd15921dd05e69648155063a05e29aac56b0ada15945a053538f824b9610d92e4a6a3005400f80c6a69f064c105534d83260eaa9a5c07126014cce0a79332a6931d040c58c3190de0e5a32fc65f18da122c644465f894612a4618465d8cba173c32f413781b6098c171412d825a04dc017534789a214929a2c2dd040a0d629a1c67705594d060f48396a58f4b1c0dc532da65a06ca99fc8af11bd4cee2b3821b26754cf60b08526a6774ab48e7876a91df21ac47752bd8f764af299cd28705c54cde1f383e50a8d4cd60c981d8a6671bf419d5331900222ca997c7a10f464caa996c81f10e94b0e0c3873f258606d243ec047232514e61cb853910fa21d2994c25d05be0b743d69328a65709741719329840a0d5a993c0b50ffe225a992c85d111d4c8e129862d05354c868608f290a06428298fc20101e54c763138410a6370fa48705319832a15fc0ed5317918a237298ac8cf11b54c4e40f8886a6234b841f852bb8f9a4aea987c1fb0b814c36461930b91b216ca186c263061a00ba984c6050cb54a963e692a4a60f02ec8fec0bd23f94ba60c392e88323063c0c8802ea60b094c14d530382ae149a974c3bb25d14c060a4816e9157233c45552ff8ffe241a97ec7070f651b6e36d87b2a5f7217441752f9910e4bde47085b2a5eb1d441d552f3844605f2978c7470afa1e12977c187076606d289dc3bb22754bb62b787bb0b614bae3d483aaa5d31cfc1cb4e9585863a528c2c5a723094b9e479888091d722c447552e58b664a9c0b752e385ba0b8c35882aca5c320dc44b52df84524b2c96ec20502e94b6e3a0843f0a7148be1eb922f02dd4b660ae8356a5af1d4c2a652d5823a05b2969c54d0a9613442cb52d1822e06e2967c3f70dfa053c28c513b8e7e061c2b787bb042a236446d886f23ea23cc1cb81b50eda44ec0438667015a1a4c47f92cda30e0a8a965c22901d54b260aa8354926b011c06043118e9a065c18883ac8f731a1c3dc857703121cf421f876d126a14e2963c81d102205b2962c8cd10314b0e3b68937904224da960c18b0e820e5a95fc30d06a14af68eb85b0a577089c2c585bea573089c2e052b7832a152a95ac6ad09054ace3158410926b21f449a52b1833e1d4c2a552af81ae0b82952c58b2455213e4278884a3ef47dc0da5299a07a16c2909c7c924254a0604c80c6a4e71d1c2a54915911224523ecc22b0fb1497611685bca48312dc918c22d0b8148be4098886a457089c2de442d87ee10b2909c36922ad482e0c4873d23f3131c29b51eb91c2244a8f1c8bf1125476e102817ca3af1db48e7c8f311b546ee2a785bca35f2134401519b83ea23aa8ccc5fd253102fe8c980bf01b20b7243bc87711c944ee3b585f70ed9206e10a881a956308f492e4aad808e476a4a2c3db23ad189611c8624928708e49524645884219124a0c21523f11f9601b87e4927f3d3c87a45af8f8216ba49ec23b233524ee2fb91e2927317fc8e849338bee47aa498c367233124be8dd913a925b168c94049278b3a49ca490c4652461246e23b922e922300e4920490f955a2ac2485c3db245524261ed920a91c719ac90948d78b3a473a468c041235d091e11782469133010c44c488b8f961e0a120c22f04810a8611982a0854b08cc15242a384660a8a2d8c59b0b61) (q (ReplayFast.packedGroup 6 0x2e605c8ce08a5b1eac3d28ce90a5a521c2968ce9140224f46d48da50ed2359249eca030ec61d9c49e4a039b461d941938d50940314b467487a51b2a1ebc192872d14021afc6d48d3d0e320bb45fe4a019406168c2d28ca5140232a2501cda31b4a34ec35f8719195528062a992368a5b33a405c8d950f561e942d385a519a232446848d070bde342c3bf876323fe33f41ef866508c228045018c650a5a34049088cef0da2209c8e98c9499d3341419387ab0f4a1e0c350490781fe1b5c43040b9817251cc6828d951b3202e44838cf919d2361c3678d9c99d33584a428d2f07b633e42f782330cce361c6ce84f71236223440b89338c261844a494907a90a36746978d611b220f6c27e893323aa246a3f2c6cf0dd5091e02987e4817336541238d050172241c41a8895007a17d467c8ce8920f00f42fa82c3239902e605c803f1ac102e648380b91b3124f61938d548173091c6828cf90b46169405c893d058e34340e8877d0b2924f63d582030f5e012c193860701920c7c1d486e3127a0b1c1598d28927b1ec4104893d04c20b8a05cc2471a0a349405c8d371a1d02e605382090b4607f405c846b08be52446b540b999f236542f887ab040602e4193831f075234646b783f3111a225c44988570ffe23c49de8d150169346604193311a5934562d180dd01c612fc6be8d491a621b3c69f4d1381fe0c0205ccd950be233e468c8d1309ee022405c83f31ab634526b7ccf909ee361a696c089010e34b269fc6ed01fe0eec1804d37864e34fc19283d11a6d34961238d051ade34946bd4d6f858e348e6918d65864e355a692cd6508be02246ca85f30172360c6928d5b81c64c9a05ccd950be602242d180b9097e13bc06e932707e502e66ca85f319f233a444b87ff0171241e68282471b2a241c6ad84ef1af6359423286bf059650526adccf91b1a1afc2d385a505962f745f284c717d9241e6ca82471a0a33e4a0982cb120e35bc35f8d5b09ee2f72483cd950bde199423294970ffe241c8db549788ca02242d185a5016e068c2c85413a92e0b2ca0954978cca35caa09c2471a0a13bc6ca85ef19f2525c6b78d5b07c21afc23b94131235525e2778d951ac2119435f94148c6318c440b5495884e242205cc5a30b4a164425f81a301ba02e2a3ec3270f0147b62fa91eca8a317cc2f88d64a77b02dc9de8083011234b4998c671055934961f784231b0133e6283947699d335846b98d9d1b0e13dca444c958d7e1a3a123c2471a0932462d386130c2233a49458cf88a63367438c8d388a5f4cc42414247848e3582136c5310a5e466a123c7af0f4a1cac6c88d950be600fc64a947d111a225c8c588371b3a324438c8d391a4a0c9468e826d048d34966ca85a71a4a4a2c21b94931ae63314a28847f1b020a1c02a84190be6168c25d80dd27ed524e2d38d25251635a264ac4fd1b3932466ce803f0be6168c2d284fd28fa224c47894930a12324464a85550ddd524e27e85f30b4e169408484ed0d961baaa48c0eb097d20262d185a50aba15a463043ed90120fb2a47c92511d1496e273925b0042176c90b548d9b9a1c8aa45d1c71125522622f83f292670afc4995445a88a225aa43c3270f0952162d29431814650c2a41c3cd0f01520606780d10fa551fe02293ad07e551f623a83f2a8f74a4437647f18ff61fc23eac7d5010151e62138d6091f723c447d54778b4e169408484e6a86f1b4407d83f1111a225c4498857101a50daa3ac3e7242151ce2d294718cde112aa37c753033e0eaa003c5fd122e247442b8895000e0fc2a0ac6650bf2505236ac6d50e7e0c02a36c239046e0a52959c06525654dee2cd85670dce16bc6e6871ea6f30f2492b4b25a6f64de4592546b86f20d5aa34c0fb0da2049490dd21b06014c969928642a7bf0a1c9ef546787120ab2a32c05904b1518e16788d0a8c30c048bd9246a8bf187c207545d8e8e1512a2dc52d18b151661e482aca8af19c434f54558cde113aa18c67908a102cea18830080cf019c0595453832a1532a28c61108420154201544f90c621fc1eb544da3a206a448e880b2361491e33382bf248d512e1a08264a89350ec1225447a3021f5aa22c80d0249510e3d387a10f01510605080a307554dbe387936ea87f10ec205543d807a00dc6d9483d84b20be442a883ca877460441754398a76497aa1bc8f1286b0c0444c83bb0dd950ce3e183d728461c7aa18c857105950be3f5887ea85b06d43918925103950ae1f98897106e0922a13c0ff284d50a630080450491509e36b84cea84b11743328696801f003c1805423911224aaa10c8f11205218618088611005507e42b887897530f045d4541d912a46caa0dd17d04b1506601280190185505e00f80c2a82b0fcca09d1d50d25504601280c6a81f180c32a540d884a4fda8e8c4fb0d9e4742a05c4f70dd5502638c86eaa80f0b3c12249338cce24caa02c07b11fa190aa01c6c70c8550063088642a7ff0d7c52b53fda3924b841f753fb839a031a9fcc6030d3d4fde01c83f1241e01ea8d7c66b235e023a9fac6610d3d4fce2e793f18bb21a7a9f7c10706254fb60a5936927d7467c0b653e98cde4772949c50325254f9e02a807ca73f01040b4827f273d4f9627783f0a7c74c448e453e180aa05a403e53df8d7e190a9eec82d04852b7e56f835f18094f6e41b8246a7b3) (ReplayFast.packedGroup 6 0xad416486bf0c5a1ea43d187ad0f021cb47ef8fa11f063dc438c8285294e2e027efc24d0c5a1eb43d1872d056a0b2435f8fdf050a2e041b0836d0e322d9c557901502aa0b5c1ab4fdf856a0b2435f900105ae3f7c1398d529c0f1afc3d1862d0f521eb43c0872d17f62fe470383d128821d941e08f93161609349a68b6105ae09cc7f24e078d7e381c5b0824d1f421c647c14e07850a0a1c70350c9a93a1c548648f9f07a23e42a53c2d70529432612690c905621ea43d1878105da522414294a705ae4022864c62d0f5a1e8c39690c920ba1c64142824d29530bb45c0549d8e2a3f3c126862d0f5a1e8c396949d07a2423aa53c273050a3f8aa52c285050e384aa51cb65076a2d42a4ed0c920ba1c641428b628e2b527438a54a19d72117475a549f81ae0894079549d849a411aa4dd49b1f4a119473c549b88ee117473d4ec188be3b02a4cc097018552560fb9491840203aa897d101225e117c77b54858f521e8c3c088eea84b00e4213893d80a647c449e807a8e2b1c54823c62d0c1137be11281d49bcb0b945e348ef9aa62d8238ac7a90f461e0438a86bf11de0b246f748ef8e2a1afc3d487a30f0223bc15a8d5304e60a1c6f282d71be5354e5b9868d170523be35f8b61050e2f1c70a85d108ba11dc6d891dd1c311c563d487a30f021c5447782ed292132460c9945a91df0c942f690a521923cb447780430a060fc4446917d192242941928f2d008617b4864850307e2224c478888d10ae354c3538253290a509482386d101f6525238ac7a90f461e0438a94991bdf5104a428deea9331c543d487a30f020bcca3ec7a916ca0ed45a8945b16ca0ed45a8819328991c56a3e8b61214a23bc86483251e5a010c2f6850307e22234a3e917d0d8a1c54648d4631fd91c561928f2d219242946a985ed0d4e094c16b9485202650945a8904707261c52477c4271c491c5636885030086466438a88ef1921525e42b8300a92b466418082ff0dda1c5c37c8c910e7e23baa48c2e529130efc5c154878da203ec1805485862e50aaa3ec2871c494c9699283eea8d70b5c4718f7aa8c747c4712545b862e0ea2a28c22501d550f607d8d0c9bdf18b43d483170752064ca268273050e48d46f786bf287951365b283c115f151065fd83b5174950f63b28bfa9af71ea4a2083a9033e35eaa15c7a905ae0e9aa12c5d30b9e0d04a2580210625241e1f08906a35f0f7c8d7430d847a0c324a2c5f91289485e3839216a81317c4a04537b8f6e4deaa0ac5f72899504e22e9414a7bf17bc9ef536d8aaa4db23c6c4950f194e3e10a938ea6771eec99d417986ea05e29a5c217269535be30d8d6e9a6318046984d198aae3462a03c03d280d500e02091c8a7c700fca4453e1845e518a9e0c5f928494ee615e93b8a5b7062c96d520b8aba482a2d7c59b0b5d4c363e08930a5bf180498642bf857e4b7a8f6c03723d920262b98808a77b0554a35533f808a50f21cac3bb07294c661139318a5db085497651e58456479299ec7cd1259246e1ed891a92230f6c48848e38466238a468c22f11a1455e3e49156a2eb16948ba530d808a0fba806c2c1055e403297dc5f329294bbe7c78279050a378296fc087253b199c151525b8a761142033c3df0112019c3e952178bd2179c352802f0812149a908c55125054736387933ca36f186c30e87b29b53160c6d451798df20cea885c2930c0a0a6a868c09701260b8271fc5b1267e12126d4c4d11b453696012801901d2072c0604da3832a15226c6c5dd0baa19526c1c063081935f66be8425083e433a6bece3d082e38c26bdc67308a135be33686030bd535ae311840e9acb1eb42d3815f0a4e356e02f820a8943128425584a9093a29fa250c4a1152e127c53e44a1895a12846334d5185063e3a6a5cd4b01ca038c6dd4d4b9c96037c76f4d49844a0354105441d9ab610746a884211a9510766ad8d491c5a107471a4d5b9aca35446ad8d4a9acb35247144d5b9aa210a48664d4b9a9643926a8c4251aa1355630982589aa3109c20d910a9a9710a420f90d09a93352472684191c75352621184171c7d351618c831503b1350692c826502a64a7269ec1ff1a7925de10c816c92eb25d44bb85ea95e3088410c8af09a7f19e4051858508a134f611281d722f202ec8bb4d3b819a126c35684849a6f02842a184509a630114a154d2f812e0ab2696c7a30f521dfa694c7cb0e5534961d481ff06a1348e11192df017a02ec8bb81749a33062410a81b49a2b084c9774d0f85da0bdc53343638be21c641b193c09a1b1b4417f4d0b8f82086c986938c9a1347fc6b94d078b4612fa680c8c3124533f63e0937699f312345ba4cef806a4f82674c5a70b4a496a25dc5a3097533460e68934994b140c3754c9596fe12445bb46118bea09f430892fb2391324602183f1111a215c07d82ff26e62da2501c89123a61a3a47cc22f10c2205c00288f89403096449ed17d0fd923ee2f085d30d4519ae02293e28c8313c422d945a8c2317d413e9402817302e4682452d8dd623ec32040b981720124296823f1b2a1e942d182030f5e169467c81cf127a51cc193831f064a16442ca80c728a21cb49bc84ef0eaa007c04b85311642348c6a58d291a8a1b3c37783e1046619ac48b88170c16184490b8d40927b14b405c81cf0f561e942d185a528fa16523b4c7810b29)))) (q (q (ReplayFast.packedGroup 6 0x3e3436086510526227412f945f1dfb37747d4841b1f693be620d8fb2913b2ee41b0825d170d10b61fb842d0a32230c44e4e1186da2ee24c5d44f26e5245620d8f8690770d7c12e8b968e3b0d8455946c18f461eb4327872c82f341140a2826f06ca1b0483982290baa523c11487a90f621e8c3d687ef02f648a40bc813529951b06a42836d05710d963d187ad0e5d095e179816796ae38445a941479f9e1b0c7e1414584de0c54191835b00ae0ebc2e885ed0d4e0d9484b898b2826099c147865106e60dfc48a86c30d820514563917f15661be47f28abb0b42051c1eb94b3110621fc561892511ce08b438e948f0eae34bc1e48ac8828f17441068213291e2a741e38d2e828b1a9c2f683af06b60c8c18a8365122a1b040b38f071dfa3be4368821907ae220c4088977028a051a0b3c6a70bda0ebc1ad8323062a0d9448a81671bb9051e0a4814705fe20ec12b41678d821b0c1d78323062a425c4c5836506b617442f6816705ee0f5c97c8883110e24944588f6b0e461be452b8b931fca08b4a478b891a5e1a1c1e48b989ed71b0c35389c9139a2ee48638bd2922b3ebc7ed8f051f02378c7b580430a0603ec029940d122a45fc09280dd100e1cd403b491582ce2452a06c0e5281924563e38914a82709bc1d7805706460c5484b898b0baa17442f687a90f621e8c822941320e60dd4114948f245a05dc7958d411fca530c697803107120f24a348687294d51a67d78fdb1e0a3e042819468a827197420a835b02ca0e1c19991470d86411417987e316be48be25b8250a28f3ebc7ed8f051f02010c28186d101f60bfc8a383f093170d6c1c0838320e63f3c36186c1131544fe10c922e9317193438985ed0d4e0bcc10c83d71316263c5a98b57110e22c478190c79bba00d47e88f7f1f52140c36880fb08361bac2429481122d425e1b28fcc83c7248c495886311120cf40f183d6a07f0e6c04f92e29c230fdc5ad43658d7e3f3a142cd2d17f5015e708828506ca015c1374f2397e61f8e10c92f880af18141d787a30f5a0934190832706362d843968bf90f860dac84b90671e4640fc5e8850317ba015c1eb915704262fcc0ef8b0a80af010c2819413138227143538887218e22c440f80fb0da2140c02184830902015c06794810fc62014446891710be049c48d893b1a2a0c02708cf9306ca0a14137913f0c0a1eb43d1872d0d820ebc126824f064e0c6ca428e1129560db483992c906c2531aa55d06729563aba708c7ad0f461cb4a4285d50bda384483994cd84524b24931c7a90f621e8c0ba926329973504a61507385e62aaa708c36d1c22425c8338f23207e00e40b3850301f6532c68694c710be0d4c8e2889525160fc420d9072a9971be4a64c723125622241eb54c785e62d3aa62c2152965530e10291772983025c16e54bf83f607248c982dca97b08941168b08a9774aa42d9537587ee14628bfc2f714810a161b286bf1f260934142505b84a609749ba505597e603cc110848725f10a165b0828505713d8e11092f886cb09bc82d8605064245548bf85ed212a0c9c18d8f6320aa010c2818364922b1b2448a83d6a83b0bdc530505ba0b63e4c30287ad0f461cb4a0e8bf8a973081407554b7a50640f681e9156a5f31f2497c915691fb23f403d54ad8b0e1dfa82dc60504de1e8c3d68f930e5a44fc1d7824d06361b1436394850c7a18ec82d8b53096e2d7c11085b311ca22241eb836106da2d3c9648aaaa90b0bcc5b1541d85724b1e38c9150a46b0bdc535513f849a411282dd0850e3244fa7f5cee501be393a7c9c32104dd3e2610792c69ecf074c0624d2585ee29b238ac7a30f5a1caa1e9c287246909be38a941d07a63e2416482b51a4a3e0c7b882d705da442c16482b51ee20b5c7b3826f2909349615a82c905961e8c2e887a90f5a1814396905b1d7e404469782d71fd609bc176824d29520d845b383031a493e2638a941d07a652b43d183d30ba21ea47cd87811f260f447c28bcb08ee117473b91dd1f1152cea4685b2a95f058412e83569f271d941e88f92a77b09749de54ad8f461ea43d686050f021cb4a568bfb17f252bc1e88765212d52be302905b06d609345b054ada95a0934a5354ad8d0e093479554ab88ee3caaa47c0d701d52e0617b8a5c87a71ea43d18781170252ac16494ad0d821b0c3d487a30f022e04a55948f05920d6c7e8876505ee0f4c53680d70c12193c5fe94b301d608b4a5754b58df21c8aa59c2c90ba247745e58fa908ba3eeaa58d4b11f5611847d254b188ba11cc7de54af97ee16cc46e89250e460dcc37c8b98a91f0b24a4794ad97f61d947e8548f8592523aa55cb811f354e1e00a8063270d35ee01c8d7aa94f0bcc5b2549d89322f42863c469178d42c63438f2aa08b0bdc1798a509e570bcc5aa4b818f521e8c3c0824d170135ee03d920f121132463958bf8970318142e8832519220b2c16482b51d7e431c8518f2b202234bc18b8389208a35ec36880fb21620c0422e8b8099230c9430285d10f525274a3e82f317f651041e08c911615527686390a31e56010c281948f282642c48ee8ebf08ee2f1aa47c2f316ca1a1c5aa541d8e2a3f3c302914ca02b1efc80a534d8df24326a478722a02b1be4486c6c90e4624944864fe581ae0b727efca6d076a2962703c8df11ea1b225c0d41d10bd1c5686487151c0e) (ReplayFast.packedGroup 6 0x263c2f687a90f461a9c1bb8781298e529c0a486870ad616c446e88db11be239443288a311ea222419e833708f61b24911860f0da611041da88f8a08b07a40d94fef8f521ec43d187ad218e4a32529cb5305de294a7c5cfef0d8638dc7f98f8b21a53fbe8668fef1c5a3e2e02a861704b13e16a6f904516c20bc45344eaf881e036c16e4e8d80ca35aa6a0c2ed188d0f4e1cc832c84df0d845b340578f8644fa003c00700ae09bc6a08f8507a53a2675982cb21310f4e7c594df291e08a411683d30c0a39d416b919d1d1a3a244874e8da47a3e42744c64d09710f4ea6f948f045203741d78f8b0f461eb4396900705da533484182d707a60b2c6d78e891d5e3a947469424a107537ca47822d090e425416582b51d213e2e07794df1f0b442c16b824d1ce9350600380571a82442c7b2860529e93d96126829c9ba745ac84286bf21053506003805704de0ebc2ea85cf29be4e2c20a922f1a82181432690071ba6121c176950128d253326e9d00729be035c06e80f30452374c17694cc9ba717b47c88f851ba63e2c15a84691ede0b5c7b2827129e535069c5805729be001c13785cf0f521ec43d187ad228e53bc07494f929f635040aa8175251a011c7c054fb81ae17542e787b10fb646141058153248953e6a6f8487245e1e8c3d690972a065334a78c72d200d53be21d938aa9c72ddca7b8b7ea28f0c6c02494df01ae17542e885cf0f6210ec0748f810416451c7f28061289e471492254cd85ca52961b68aaea12b4254a5294fea89f018413243d3a12a384c83483d3284a3f8a9c5c0070f461eb4a27938a922b08a448a54a9955e0d7c5b3538b84de015c003860929be17543d68049064e0c6ca6687ad0f461cb418d8049297e17542e794a9121e0d540b0815d0816025c9c582b529b3490c6fd54a9809252fc2e88df1228f34bc04b83c7018d401e17294a89be3451c15a90071be2109c8015147a12a384c21390689ceb39d4a784aeb95d60fdc5724f9380b235527bec2ed29c53a1604c80c29aa70bac54c4c959f5e3a1422f8fbe94ab2abc5c18d5316fe2df410d936c800f53ec13780571f26295400386511efa325413780571f262954a7d8f7d000e0a3c328835b228d30ce344868b1865451e2438fe5075e17441768f63188a08b4a478c2f1a5e3f3c34683c918913df6003828f1fca19441ad83af0ba2094407794d71a5e0f2417681471edb37747e184251f513beea2f801529b1051e6248c45164e15bca5b4007828e1054326800705da121c917835b075e53e4a7f40078bda1ea43d680d701e607dc0fc8229044a0e1c1998323062a451c1ac82b505ae3dcc7be8f6d075a3bec28186d1000e0f3c3aa86ec828f0ebc1ad8147192a52fe17694ee992b173c77e8f87113603a48b7414784a2035c079820d028e52fc7b48c94aa0f122c6175505833e0eb2a81c3af2a030b94a7fc7a90f462dfc5b991570f92088444388e10b62153c2b5877f170553f6624868d185d53ee7c98608a96352c47df8faf08b63f52a7bc48b16e5325664a94e0a9df0b945b654bf84a253bc1728c95992a2db2907d20f0101431e03090c694ab3e4c02b826f0b9e0bb4a7b82eb14aa194414794bf14ed539ea73889a94ab015c7c982eb05da2954a7cd4f51ed337741388f68a97f3bf4a2f889b002a52fc8b754f79f26015ca6f829729eb0b5c7bc54df85da537a7bccfcf056a3de2a79c0531af553c67bd82b31d095306061878981b25302321c61323e21e243214e7585960ad473a54ef85ae53aa4c5c7c30432262aa76c2eb15132a2454b848b14fd53ae7e382b51eed53a61758a89091229fa77ccddb1df23e9aa73d45f002a52faa72cf63192552b63d487a3295945960a58149181940fe72c91651c611f6e100903f05b906360c687da85cf2db41738a76a9c70bac53b54e1a5f22dfaa6fc2eb05ca295249ec035127947663d884132412007c8ec4a01940201eaa6ed2431cb1536e89a86bf226d536625c80c701dd535e06b8f23844a245625c80f2850b12f420e4145845a12e202bc26f00ae051479185cf050a0a74149864f0ca22fe45db891506c209745ca49159f0e2452142cb61075e173c1788a6901ae0d945fc836b1ba63e3c138865d1eca0a145628229291e35040aa87eea9ab1e8c3d6872ca3371be40a4919a84e73f341398f68a9a7086424892f8a9a31f04a67c21b0b654f4e00a93d29e47051402b826f075e52ac79154cb8a9e1dfaa55c35b07020dcc1bf8bf9172a2b143e186f904320f5c4418865124a4dcc12982970c5a1c8a82ad34f017a530a791c14516c20bc453480d706b6015c13783af0f4652aca658bf90cba0a1456282290fb24152142c7c304320f5c44388e1050a121c25b8f22850b09440798bf3044a4ab4585854f0ade0a12a65cb61070619345628bb700ea3772a55c0570c1151ae24587e2a8d305ec3f7804702a6530c0aa8264a89f1cbc32e49159f0a24546e95361a6c22f226b2d46b1f7d35063d487b10f4635046b28264a8270734062540d88ba24228ecc06325c6476416e4d65802a3e0244dcd6b0816007c06d8d6525c60e6c16e4847908e096241cc841113620e2863c34704c93ece5dd868717553e1e032840e9f0302540df80c69ed70bcc5a94f0790ca4e42360c22b0b810bd617b8a5a82f32d4c17a8a5a828b015c0a28179212e)) (q (ReplayFast.packedGroup 6 0x1ce6a47822116ae12343e381f9044a2be42b685b111b22394437888922ae0ebc39c4885821a13aa39ccaf90e72263c47c47398f5a0d6c1af94c706aa263c17d830316ca0e545a84183a75a4b7a02dc49716bd013e003805b055e0b140c18f85009e08b402d8007055e0b1416085cf217e280439c84b7110a2db2500c2ed00b52216442889b1337396c1fcd0f3083644520dccff3140237b20dbd027084240e2027c05b000e0abc162804f030709a413d80a99bfe0b5c6f6404f800e3e1402d804f03720bb416282c1014e08bc2e885ed0f521a9c5bb899b16fe2bec11087c923ba2dcc2b6848b0b62236c8fa88a31a3202a468a81b7036a11f45be8b6b0082500c0f581810306152c41688351c7e0f243e988950b2e0fe49f24a0188363fda442c5cf06870b5c12bcf871bfe408420d902681671b4405941b981ae0abc16282c10bda404c16b80971fda09a40dc82ed16ee2dfc0638b73008e122c0798e251e5a53fc25c8053082a4e7a0dcc0e921760bb4a71404f9f0a016c06b8007055e0b1416085d50ba2173c3d487b1044a02ec05e818f23ba013c65281e1037e074c0e6820b0a9634f4a2782ed037209e41348fe283732ddc5b98b7f09162952027c0bd044a035c06e85d50ba617443d487b120260b5c6978fed269e064c13483a902162ac40278063215a535c7128617082a00dc500405b800e06e413d82790ba2016c7c08bc723ba384c705845d1c11078606b85d50b9e1ec411280bb017a06fc1e5820b031e078202dc007037209ec13482791f0a095c7c08343194a22145858213075e2f444e280a7045e17b45fd9223110e21fc40f8bc70aee02a40db81b5008207ac0f48183049220b43e9805b245e0fe45db4343931e3e147c081b901ae095c116800704d209e405387a90f622fec6a28b0b04260f049118883110e219440f8de50aee34540da8ba503d206041d4820b05f60d0c19b8b949a8b3e045fd81b917a23e1406b8257045a001c13d8269047e17542e985d10b9e1ec405d80bd1bca47746a285890afe07045ee8bed04163fbc21f86a51ff63fa45f284e50eca131c8a24d45845a1ea481e9441032635141d4503da71238642308e209f030bcc0dc4885845a17442e783c91a5a34bc2be8fe51fde02547c0801903411ce611693a884af001c0dc827904ae0bcc5f982210f922f444c783af07ae221c47087391109095e00381b904d209e47c282f304ae2fca652c5cf2079095e5e887c904422fec2ea825716160f042b783d7110e2384442c5b10da7122c5e3425797a2035c3e4822117f61ec411280bb017a063c6f28b95091615ac2d888dd11ca2194444939122ae2f94a2086a5269d06e60538f85000e2d845ab81b904ae3cac952898f15f21ce41e48d2d16a215f48588b5d1032233496d42579f0a001c5b086d3037208b45ab80d70baa174c2e885cf0f521ec45b2825715f2513444283cf1e56477434387b916ba067c2a6854b041604342bd8b5924aa46140af816120e60994a63811d1fca0d7c4808f24910b2d849ad8f2a84af2d9411687a316ae035c2ea85cf0f6202ec05e818f1e56531c343848d194a22140df81d3041616fca2794c30d4a12dc83991d904ae0d7c83a4ca5845a035c2ea85cf07a2528c842934f096e1a94205825720e9221606b80bd0176063ca63905d06be41cc099926283732d5c3e380a716be08840dc888515f21ce484188db23ea34545a883c9131d221606b85d50b9e1ec411280bb017a063c4c781bf0796082c0f0d44f25c506e65af823f16ca2d5c24b82210f8e1a9c79586870ad616c446f88f5208e1b220dbc1b703c206e239cc7a90f46532a369cb6116ae1f1c1ad80a71f0a001c2f685cf0d4e090c41988f10da60ebc81e8af904260f5c4438881110a238440f88a511e623d48418b5f1e5612348588b5107922d9434385770d921db43b781b908fa425439c8ca4a1631ea43d183891a2a532c1e750959f0a18ec9178f6aa107125c2d892ed0a9e34b45b2503d81ae089405d81bf078e3fbc97146d3800e17b4121882d22fa2d843e3835b1f0a17542e8898f294e1b4c5af903d04a63f94697809721062be4a26821307ae221447a90b10d7e518a841c22d16ae168406b87c706b61ea43d886a7017a4d3c0c9818f0d4a0ea4a638b5b05f6351437e93330afe21945ae873d11d140f67c2822d0f462d844c794a70f8e0d6c0538007047e40f457c944d04260f5c44288f52106521484a90b1a16208b43d184870b8142c63e386a721621b2284ac6bf0d8e18ec85d84b71ed5420e1ad82130f8e0f5c443881f110621941bb8383298e41cc0a4833705f616f4197854f25a140f67c2822d0f462d844c794a701ae17543d880bb017a3cac343818f207a52141c391770fb24d3c7b5865d294618ec862418f8f6205749a7820b25c6063c131802ea07b3cac2e787a3272e2d6438a864d24563dac0e083e91fde3fc2369cb61131e529c5ab8f8501ae1f1c1ad85d50f521ec4110849711f2089405d80bd0da63cac129856b25c616c49a7819311ba057435283a910ca531c5ad82fb2665263e3d487a30f0123e657c94a7289a40f497646d396c23e1406b80070baa1ec411280bb017a3cac369813322ee48b410546d396ae0d6c05385d50f521ec43d190730da60e1ca35815d269e1e04a5146d396ae125c11087c706b6) (q (ReplayFast.packedGroup 6 0x1c11f85d10bda0a74149862d0c9e094c0a2889d17721f1c12e8b870de63824709818308ee11746d791dd1c151bce01b8245106a1fd44988080868738a4724845f1b7d05162eb834300220514a4743438b9e175c003823f009e0a4c7c3829d0c9e004406e82670ba217b48ee82d710760d0c7158ff31be90d0e16b85cf0bda0114122882d106a20c48c3889523a61bcc1a188e31c911bce721845d2782238c3798bc89077099c01b8245105a20d441891870fea22548e98e471f16015403b883b20be238c8014f8ba196238c80b4e4784ce106c1fc8e4711c64a748368009107601da723d023205211749e09095179138a622e8e429bd3175c008804f000e08fc2f680ef04a2379c6f4829d0526193c7238e289f03442420d90e09c8f08fc1498de701ba097c8378d6b1c96391c3338fee9c8f099c01b8245105a20d48c387f50546002403b883b1f02418241dc36d107538a613385d10bda22748429061030611748ee90769bcf379c24984a9179d379e5da8247892e2eb2111c3af0f0106de12385d1000e013c0088de901d2039c0db828f04ce17b43d88fe50f1234bc7238f8b1c7643346f382231c5143360228245105a45f471e8fe91bd53fee22e890a9f171744027828f00223f94697878923ba03a4073864f04ce001c2f687b1006e09144168835106245f444a91d31c763e2c8678fe91fe13e2e20d8f8b08ba44127c5c41b1792242c88b91050dce4f0277dc19f032e13aa723c5d1036e0a3c7f28d2f053e1e246f480e901ce099c2f687b11c8e02a471b8045048a20b48be8fe91c763902723c5d11fca34bc3c480e901ce1ec41fc8e3ba70e517a123c007009e00440db828f0ba2004406e80070bda1ea43d18fe51a5e091c5d58687177638b61e48780848f396c1238ffe9bd306dc14782671c8e09442f6878929ae3bec7c58e3b1c5a37a402294491fd13e2e01b8245105a45f47c5841b2211391e128835b0f521e8c5da80d729ae4a6c57f8ab70fc60ebc1e08dfd8f022eea0dbc23f052e037413385d123ba173c7c382530bda0b5c0db86bf1bfa00dc122882d230e40cc47191249bfb391c6fe41b78ba247742f681b7219a3fec05441b78ba247742f68e5b006e0914416918721ce238c0db50e7a25a108488350cd806e09144168835230e1fd403d8055204e238c88350bb806e47b421080550fb940f63fa807a9fd7467c38f4151a2fa3fa2008c007009e08fc81e800702a208fc8b780109c033fa4a1d91c8802312f400844ad82c20d5a008c007009e054425690bb0c9e2fe40088bd0844738047f44011800e013c0a884ad14d22edc24a8267045e17b43538feb267e0914416883123a61f0c008906f0446442a008c66700221a4285dc4bd000e013c0a884ad14d22edc0278007047e088c14e50b1a6e62e2a817c7bf12613b9602291c89c9f249438d4e01a2fa4f72489d41b105912b611f916f047e40f425646f5806e00f46df44ad84ce17442f682f5095a4cfc122882d230e244c25e8b810cfa472c8c8844f01060364151906f05b91bce7008e4f1be900468c385a111c60a8c150801101161cfc24188af0f3a1bcc37a88169c9f1b9c4854913a05e193c91a87bf0c5a12b417a90830d4e1b2448988b1097a3b947278feb21ce297422f841b0901425637383f2a05f12b417a8267047e17b414b82d7212a1afc25e8ee3205e501c90e82bea12b08fc14b825f1ad612f4727913d08424432841c2f714bd41d655b9373170d41be16b825f1ad637e2256c4ad175a126c52d4183808a060a0a8c04f02a2001c823c23f207b19443045025806e01146fa501b891e2f1a723cff31c8d404e1bf917e9ff739247f9c8e3230e4f720a8c007009e05447fd82af058a0b0411f84bd1efa53a47f94ffb85da05427fbd0391bfe109c8104ff38b9e393c85d903105ae0a5ca738fefa1ce106c8864fe98c2e5192796d23510cf18ec89a4151809e001c11f815114d22edc10e8bd1092a219c14e82930c5a193c129825d17f22e543e186f906c224c4a598ac517e647945f291972721219e5348bb7097a088e5e8822306fe2b1239cc78117f5088e24a80711c95054625e82f5095a013c1338007047e1a9c39c829d052618b4327825305ae097412f9235044637946b587bf0df224c46fc917f047e174c2f68243105a461c7968fe902ea0cb40a1815105f60cfc1898867071223d415086670d913fa609989348e73013c003837f05ea08fc39c8373246a45fc31d87bf06b6379437c81490e4624a4491892b1026218c444833b05f608644bb83d7022e0ebc1974fe385f60f5c6f6c3af075112b6256849314bd088e11f8ded053a0a4c316864f04ba48d43df8de5126245fc11180c49f03106c8374f2d91c6020c04c82a30cce447a6fcd01b204a106c6fc4ded85ea1ce491a863b0f7e0dcc1bf917f1262379617b8a568e731e8c3d6864f0e55013e0278007047e45bc0278f850e722d845e380d716d603bc6f288f91589379625b8bf3090e37945858225291d37963e482210ada16c4472888924260ebc1e0898f17f5351610983c124451ce617987389a7b4534775847721e132960f7851896d703ac0a2c14501dd1ce67c2804f0e722d7c52ac22d291d28061f490f28e7316a439c88f906b61e8c3d68aab06da5214396864d097203ba39ccf2b0e7241cc47cc229291d) (ReplayFast.packedGroup 6 0x94c14e835b06fe1944809843b090e0f545798aef154a2b743e18221077a15b481143d587aa262c81d8b4d194e15b463643d584320ef41ea8b4d26fe2d1a81dc2191316329c817c7c920474a648ab5013980e3044601848b200535ae3e08e40828f001c0a386030e29051e00386070c060a5c12f8d6b029a051c142c2851ef9051e00386070c060a5c12f8d6b0dea053412e82d704a60a740a386a106fe0d6c81192a520262b5c59383bd1316311a811cc0120273bf415794d89f470fdc37b8518828f181c301829704be0b6c12e8253053a0d6ca6b89151ad6180c0a38fa2a0072b3c6088b11077a1f8a7d1cad7188e30046228b2726e60ef4431887f22ad390610d937e92d71f142d949678f8a16aa37ac2ed02991946112948f0c0617542e7896724890e3e1f48573023a3cda0a6c0070c061e8c3d6814d0dea1cac534821d17a203343038603052e0a741bf825d172a2fe437c87c317a2168416b87a90d4e2b1482d8149295621a443283af03ea23a40c0838f0ca11bd600386030f461eb439580070c0e180c14b825d029a3794841825f04a60a741ad92350f7e0bdc37a84bd097e1a845c09013090e1ea43d186a704324dcc4348863116221fc1eb83af0f0615f421b8a6507ea25aa37ac2f708761bd452d48538afa152a37acd6b0839053600386070c060a5c12f826701ba053417c8853105e1bd49178bb71ad6099c2f682431df91bd630187a30f5a1cac5f987c90c0e180c14b82db04ba0b5c129829d06b619ec3d48bf90dea121c3508e41291e0dfc0538fa315891bd607981f7044a52ac58583af076619461d58ba4829b001c3038603052e0974129829d0f461eb432886f5029a08b4917948f175a1a845d587c720061cac5dc5003814e121c1ad867b06fe1ea43d18ab720ea08644348863114a21fc1eb83af0f06153c2be847b087e2eca0a6c6f5090e001c3038603052e097416b87a30f5a1cac0a64fa7a5ee4e42578c37f158525ae21f848092cf175c2ea9306829b1f1c35086070c060a5c129829d06b619ec2f68e41291e029c1bf814c825b180c2eb85d50b9e04b4922414d8f8e0d6c0a68bf5158e2bc45cb8f630b6605241d788dd102221944bb83370673045c9c2414d8f8e1ea43d186a71f4e259c4b58ab315762b0c55c86f90b4208847b185b31fe60ebc46e88d911b618bc3c18865124a239c451854f067a0ce438f86cd08f605341c6844110c13e9e3d487a304323e8c5c98bc5179e1be40a4937310d2218c40988a510fe248c4bb83d70e3e0ebc3c1854f08f611f421f850317d616045ed4fa384321ea43d18f630b660ebc46e88db0f062194451854f26e62e245c5847b087e2e442c0858528de2e3457e927f170939060fb8229044a3e8c7208bf5161a3d8c1d7925124cd3e8e5618a9d1ec60ebc1d992511569390611281f7041a3904a5e8b9326e6218c43f83d7075e0ecc9288ba29c833d8c2d983af11ba4944432937315fa0ecc5c246f5800e180c3d187ad0e56001c3038603052e0b6c079820d25360944328825d04a610ec37a4e3b87822e62716cb931716125c7b146f5976a2adc5c38de717721f1c9bf4651800e180c303829704be10546b58257a48640fa0dcc63b205d051e25c841c828b109c2108fa28153376c7d384271f89013e31d94dc80230bb456b4007828e175c0038145055e0b1400880dd009e099c11f81b9082a194414b825305ae02a49c190388373175c003804f028a0b14157814704ae0b0c00885ed1c5a1bd40dc82ed06fe2b5a37ac0dd04ce3a3c6df86f500a64e7403b41b98bae013c003823f002205140a38e2d052e3f9416282af04ae0d6c06b82c104ce17442e787b10f1234bc8118e4101d206e471d4e4184a24a6c5728aef09223d8a0dcc89b0bda06e271dce25214a106c71d90ac9c5b0b14157825701ba099c129828f05ae02a481c90472705095e11f829304a6097c16b903b015235ac80482572742015481341478bae001c0a282c5047e013c0a38651052e0abc16b903491fb01141f941478bae001c0278011028a0b0416282af2046400c06e8267047e17b40a3829704a6097c16b80a91ad640e48238037204e015447e9400828f035c5b5864f0c5a0d6c0a38c4704321f0c1eb8883124a0dcca5a8c00828f051c07485d1051e3f94697809701ae099c2f687b11c81051e1478fe50ba234bc327862d06b61ea43d1825129ae41b47168146a0db035c079820d06b641b465387c307ae220c49287230df20dcc608506d86b63d8c3d487a3296e1244592854f0ade1dfc64550478b9e37fc81c8421208d095e2e78256a08f3e1c8135029820a058a720ce3b037306e41fc8e371c8201147005025873e082a811c2ed0289400e0a285d7000e0abc16280112006013a810c6f906ce1c8a801c0dd04ce08fc2f6829304a6097c16b80a91ad6409481090272392015420d87dc9fe71f1470385b29fdf15c43b74e4797c215ac5df41458bae001c0279047028938a625184971779384e2d988dd11b22194454848521622f4a096d185274602540964e0b9cb21afc72d47d5806e1f526f4c3f72229238e37c8149234520ee8cf816e8de7125c9b241b7a2d23ac4752845d1d4d05160a285d7002203740278267000e17b417c8853105e090a0a2c1451bd2121c2eb801101ae06dc5b541458bae004406e804f04ce))))) (q (q (q (ReplayFast.packedGroup 6 0xffc01a807aa6d713742c84ffd84fa3ff299dc5172666131417d86e29e0f3c1c2d94ffd84d23ff2983c4d324651c967ac93a51cdd1c86392878b0e414bde373868722a13c1e97288dd04e23c1a4a7c94f129617aa977c98d13224922968c4d30a454a763589299800e1a7a946c4d3235935466a892eea4fb0fdc9218e3ca06340c4a7552638f76498a93ac2c9058e11f27b2c37f1ec9499e49483f7029e4f62931c56b0b5549463e094c4a47b15942b38bcaa45b297c2488a5aa43b08542d688db016247d468c51d9898a15328e1c4791d8d051e29381470a4540d65ab8b6307aa2d6a818c2c520613de681a8f78a347086c0a4906e926f24dc0d95031a0620abc7e35197877e3d8a8c4c225018d45c61df836d244545a61df87e386da1f8a81ac2af058a40d28a3cddd04fa396289ec7192269447e1e08b08a21b1e8c3d6872b16c5442613d8fcc9fdf1edc3738fee9ceb45c473a510790220ebc873c88307ad433610d937b0dce1e4499d50b18b0a4ada84ad3eb0e3d41d63e085b2a0df4aa42d6506d829e145a82dc78925c541565ca901526ca2fe2823c149102224940b78287296924f649e94baa04749d42d84f6f895e3dba80ad49d14d13dbe24b8a5e9cef0a540a686f717c5294e5298e77055e3a42529c2c305663dba174c63b202905e60bc82e914a520e641c8fe89f4705243df936526d61b1c40989292969376e1758a44921b131c28b48c786da0d7c60948a785820b1c74041e587ee0f5444288c703ca22bc242488582960f548e1816e904315bc1e094b689d31e8c92044938b0e144223dc497052b086c7f9426fa54a1a82123c36129690786249849f177905363df890c828f056c275412d84ba0dcc14a404f8952091a003c0070c0e180c33d87a30f5a051c7c280d7009e04b4116922f04a2523c24386a1014e078417294bf16e613a457d9023077a084c17287b10f461f0c23d892d16f215cc0a688a7104222240da826f07ad11ee17287a3155e376c23d44e98bae1ea43d1858b110911ee10c87c3077a0f5c44388a5029a24b45bc43d582963e8a0f0c7a30f5a2d845db8bc7192218fc49683d517b904b60a380070c061e8c3d6812d204604b41728147009e001c7c284e901ae2ddc7e28b730d42121c5bf86030cf6175c2ea87a90f621e8c23d8229291e029c81f81e115f540fe3e482210f620ef42b685b111b623948fa8889036a455c137c181231209ba23dc2e516fe1f2411087a90f46376ca7085b3075e0ef416388db0f062bec451854f24fa11ec21f8b7c9f8b180c21d4ddb8f461eb41ad94a529e113a65bf8b7701ae180ca6b8afb077a12e45b687ad253603cc20e8aaf03f23a34a69835b06ae52a2096c0070c061e8c3d6872b009e2f445f9814716c23e1406b80070c0e180c33d85d70baa17443d487b10f462fe41b58f8f025a121c3508bc71bb608a4a4780a723ba13a458581e183c202f405d878322ee070410544e98f9208843d487a30ada16c446d88e523ea228c4448d1508f6455c5d2843f075e2fb43c18581033e46149bc84e90a99376e5b08bf906d61ea43d18ac5070e1f8c1d787831bb6029ca479495044a2c2c1d98ba51c9b0c0c9bc4ddb8a9e08843e485b311b6228c46e881108f610fc5f6927d0b022c2c5ee811d12ee1bd60f48940825b181c30186d302590f561f48fad04f638d2096c6f5050e09f46ed404f828e3e1406b80070c0617442e787b10f461eb41ea8fe5025a08b4917948f0f1234bc726872b009d04b6176814705e62d5c3e383d51f0a001c30187a30f5a2d7c1108497207e3cac096872b208d04b67f2919116ae035c2eb85d50ba21ec4114948f0f1234bc82a80a70cf6174c3d48af9018e15b400a80190b6204b446d88a308f610fc7e28b5ca08f0bb40a394851f0a001c1798b5716be3cac350849704420f54303867b0f521e8c839836d12d64be446e88db075e219445187830a9e411c57c822524fa523c5ae80a7087e11ea823c3af05da5214839836d05e61ea43d683b316a2411c19483a9070e07fc1ac504785f60c0c5a787d7829245e208cc11900f61cd43eb503f85da051c1ea8f85000e180c2e78f6b29ae12e4077841d0f12031c00a840ea0471cac8034fc5833e15348c292549c9b4e1c20743d5800e180c3d187ad0e56051c7c283d5245e0b5c003867b0bae17542e887a90f621e8c3d682ed05e61f1ca428b5716be125c3508f2b1c9a41cc114948f014e47747e28af9017a02ec0f091770f0607049464fc5844219ec2b685b111b647d44518d1508f62d4421f8b5d28de067c3be854a9c9b125c11087a90f460db43f183af12d61e0c46d854f11463f14a4780a708f610fc5ae946f24fa39327e2c3af03ee08941d58e4d95f20ecc5a8418f817a02ec0c7488583c21e0a37acfc504f639321eac0070c061e8c3d68e8d0e56051c0038603009f0bb47b5804f29090b6e31d82211fe505361f4857308f9051e00386030f461eb439580070c0e180c14b825d029a1bd41ea8651028e097c16d8253053a0d6c2ea85d30b9e1ec43d187ad1aa60bac81186a12076262c4428a44a0771ea43d183af077a1e0c2c58a4ca0470f5400386032726051a442c22b24c224b4922857d110a48ca328c2eb14dd0f5600386030f461eb439581470dea053400386070c060a5c12f82db04ba48bc3038603052e) (ReplayFast.packedGroup 6 0x1efc9b9893110d218b435f8813052e35948f6816e9363086c9b392e5297600d403d805100aa014c70949af8f461eb4329873293431efc24b8abb12622e2a4b6ce41264652d24b4c96912da17aa471c9cb139e17aa39cc9af136217aa1bec9bb137e17aa0f5c1eb24922684720896883d725b472089a482cf1acc00387a30f5a07ac20a865902ce32440f5816717a23e1420a88e3000e0df45f9904717ca0fdc359840b0cb24e2a1becbd10d66105432c87a30d4e1eb424887c904421ce45f283f70b66237446c88c511524b3c2428b9503de4dd437b837d17f11ce611087c917a212447fe89c724922d8435984150cb21eb40ab871517f218fc1b594b30df22e5439c936f0dc20dd4964416785e61acc0f584151f0a238c65290470816001c32c816720cd411e11480d70d661e8c3d69185260616f420780eb002a007c81ac1c1018d32961798ca49d1b0c1c1aa4ca583d6105400386b30cb21c54652437d86fa1cb2652cb5f04421f1c5ab81eb082a379c81a88e3000e1acc32c8f851ffa1a9ca42863f12d6237446c88c5124a22a44668247298e055439c8e8d270e059c5ad84850dee3292746cb5f044210545ac8e8d273940d600382f325dd238e00386b303d6105432c8f85206a1c545628b6106d2086403a8bd117f218fc3e1888517ca411c4718b94a08f10547fe89c7208e492281ac2f3000e1acc0f584150cb21c5481a50678d62001c88986bf0d3e445281ac7c7000e4bbc83986b303d6105432c94850c7e0db4833903509a642348d68386a0cf41cca42836d03d618fc00386b3082a19645ac9067070e485c205939ca0cf3cac1f49066a42f07ac00392ef1f0a1054823c7ad02c21ce42934e8d82c21ce49b793a90dc20ebc8e2835b25f11ce635886b30f5a3a342078fe506b2007c18782ac83d73e143d181eb0e721f647b5cf6b176d1ce67c281eb04523ff406b86b1000e1e8c3d69047138e2f445db8b6117e649242d0929b01d6121c783869f17ca1ce48868bf8a423484c46e473984421f243d487a30d4e1bdc1b58f630b660ebc46e88d9124a239c9b487590e71411e7c281eb0452035c35886b3000e1e8c3d680eb0d3e4804823910d2421484e37e814f0f521eb446288652675484632b8e0b04f6425a823c1eb0f461eb45af9047221b0e0c39750479f0a035c0f5822901d6001c11087c724024a6c79586b10d3e121c0b280dd0d661a9c32b948512d6382c84b88df0faa23d431b86850d913c1e3d69233230a4e8c2708095008e485a0f5cf850f4607ac7839241176d3c1e7c281eb0f4649047b541eb83d644345628bb717e648445ca87ad1f0a035c0038ffd138e49245b08bd10b42411c5fc87a30e562d745f287c906d21b4c78350478f920da410d87a90f461a9c37c904711062374474921325060ebc2a7875d0f062fea908c0071f0a3ff44e39249251a2f94a008ac502961f245b083690436001c7c28ffd138e49243d487ad17f21bdc18386e3098a4e3446588c3102a248c0b782870e45443600390732422531c1af814905e64432954c21b20ea411c46e510d8f461eb45af8b5725de1f1c24b92a90e264434397862d27052d7696884d3085e2d742925383892e08643e387a90f461a9c97c94bb08f60ebc08b867b0f0251f4a0352a984322d8c83a88dd10ca4f92908c2f320e607ac2778f8501ba001c3538b5f16ae4bbc3e384970d964a345ad921128022d8a908c21906da1f8c6f6d07511ba249446c859b0dee4e0c9b4872311ce1fcc2f88759238d07ae7c280d7000e07ac6f6941b158a2f445ee8bf328022e5436992109b8b086c08e92a91b8948460a487c906d2086c7c285b325f24b94a5d88dd075e09c408b811d10ca0cdc58582fb044a0cbc90080ea9e0f052410d8f069bdb07aca0d8ac5176e2f745fc8bf30f860db410d8ded172a411c46e92830aca2f1a6f6cac517f20db40038f851ffa271c9248bf317ba1acc06b87a90f5a4f546f69211060e4a2c209806306b148463d887ad02c2082c0c091ad098a1b8426e835917da48442a888d9296e23341d7853728561d045d24ded83ee0894585927f0ad22e94a5b830f1bd94f565628bf317f20db40038f851ffa271c9248bdd0d66195c3d487ad28922f9418386e3098a4f5468554498d621ea43d187ad02c24dbc37084dd06b22fb42a894b7075e50aca20943b8d3e1e02a0dc2f303d72d845558b5f16b207aca0d9401298d506e5b08b57092e08643e3800725de3e1406b86b10f521e8c1af814925f252ec1d78117023a2be411280eb017a1a7c0648781280f0cbc18594a2a8031e8c3d683770e5d2d760fc80f283d72d845af8b57092e2d64555821912d6236446688a911ba249443287c7000e4bbc35387ad290a0db43f183af27ca4fac5ad91cd235a05841fa84c50dc21374242835916ba07aca1585510a6e1d045a853eb8296342c9b484fb29754f9655587e3075e0db410c8387169e0524a5d917927bb045c9ecc2fb06554ea63d6816126de131437084dd06b22d74a15855116a24e963a0818b0a6d4e7620a8b6302ce4e2e31f91129f6f3edc20d8faca06b2d6c81a93898dee230c4918722a70f4dbc1f384d3249118fe31d863f16c12ece5dd87b9176544268849146a70b104c21b4ffd847608e47f242739ffa09ca9c1c21b20ea237446288110dee052c28c935302da)) (q (ReplayFast.packedGroup 6 0x3d2402381408a53013c3d680070d661ac40b38bb506fa0bd45c9851317ea0db43e382670d3e14a484786bf1262423441c842f20e114a65fa852917b62f143d487a30f5a4bdc5fb87811a5a0c541e6936b0dc514a63d487ad09a61b8c18c850c82df1be40a4836d0432237446c88e51022219449288e7111205b40b7833d0676091c1eb811b00a60e344e68d5485eb0974648404f82ce013c29482f501ae26bc11480f30de612e24d7c0d1156d268612e837b0535253e0ab93ba85eb0bd48bf86f3870a26ba294c04f0a521bcc4d0894e939304e40bd49a181ae121c24b929b1575253e3d686a70f461ea400386b30d62059c379894f134208844b588dd10ca231446c80d70f8a1ac400387a90f5a27245638be725961bf40a78517098a1b8c17d830b067e34bc5aec2531fc9273641f885906012726492859b0f521e8c35386f906c2239c7b1871f075e1d64909943b17d126863d686a70f461ea400386b30d62059c379894f044225ac46d91f511ba249446c86f301ae1f142cd81670d62001c35389a115662e5c5c792cb0dee029c473869f171227241e889cd17321ea43d187811a5a0f241e6854f170a345457e49cd92d6236c47987c50d0e15ac7f987190edd27263d487a31ec61c7c1d7875913631e045cc49a18f5a4ef412e8ac7157e1bdc4d0835b13470c1c1a949a18f5a4ef4563825d0e4618b44cfc3730535253e7fe87c50b361ce447189690bd6125c9de89b3134a08841b086fd12d63d8c34f88dd11b20ebc49288e70e3e1d643c089d28de7059c35886b3000e1eb491a908322fe0b649de8de5092e0bdc110836114c648444b54529809e1ac435980070f5a1bcc06b8ffd0a52253c6f38497129a2aea4a7c04f0de6035c0b38007129e245455b494f8f5a1acc3588ffd0a52035c3e2894d158e08844b588dd11b224944a7835b06c252bc559494f81ae1eb435986b11ffa14a44a68ac70b361ea43d186a71ec60ebc4a78ab30df2239c38f875928762b224a7c7ad04ba35924a6c2291e0e4b2a294c9690bd6055c1f383e30a511bce0b386b10d66001c3d6923522fe0b649de93071bca507437c83610442420c24b86b1000e1ea43d18f6326f60ebca1d8d248cd31e8c3d683810e590b6617b894e83df134c067c5250a46057c207404f82ce013c0678669000e07bc71482d88cd30d6c4d7848186be2e1a16ccffd04361f1435886b30f521e8c35387ad05b20524a5d811701a226a47b185eb075e0e04195872d061618b45cd8295076a19ec6fe436f87ce0f8c29142d981a22e1a0f7c16705ea03461c089ae819f059c00387ad04ba0dec1a98357047a08146f6404f84361f1416c81eb009e4d9c06784870d8e125c8418bd31716035ca5a80f3125224ac11288e110262224581928302da06b48ab40cf809e0b649b381eb04361f142cd816704ce1ac435980070d4e25aca5d88dd11b221940678be7172e238c17b8f630dfa4ccc36589b111ce03ec1c694970fd9033e027821b12d6237449282d926ce1f140f592e502ce099c35886b3000e1a9c06780dd1ffa26c43f68f6322fa034472091f12969034610d89a517162e3c65285ea819f086c4b588dd124a219446288d90f8a07aca5d859b1bca07bc72086f9296a45e4685936927d6146447386371f2603ec367883f11e2216436a86ec809f0b6406780d10f8a059c3598007170e013c32a8bb9260a3902068c6a702ce099c16c851303de035c06781eb02ca1f1435886b3000e1eb406884870d8e125c0798bd317161ce411289a102922c0c1298dc505362d745e641eb86da0dba068c21b12d6237443286a702ce099c16c851303de035c06787c50d621acc00380d1172e238c7b18149075e52ec08b81eb1fca24f4185832a83d70ebc12993d9066d034610d896b11ba249443288d90d4e059c13382d90a2607bc7fe80d7019e1f1435886b3000e12044d28b8b0bd607ac0688fe489033904991824683df48d46f283670901033e71486a702ce099c16c851306b6120406e821b0f8a25ac46e8925019e2f4c0f78b8a819f1a9c0b3826705b2144c1ad8481000e19a47f2821b12d6236406b80dd0f8a166c35886b30f521bcc4e689c9172e238c97c8149075e52ec9728035127a0c2c1d4818103261fac0678b0c927b2c8469794508de71a9c0b3826705b2144c1ad8481000e19a47f2821b12d62374492886511b23ff406b80dd0f8a1ac435986f30bd603440f7c1491f46390408cc93d2969034610d92f9075e22a406e859b0f52267c4d181ef29764d4c01a894d06160ea40c081930fd62bf4067c0d1019e04624a6cb851a5e0ecc075822515f907be35387ad03de050c242848307ea14a426e8b91087e2e22379c21b0f521eb41f383e30052269429492e325f205240ff83af22f20bec1d44669843625ac46e886506b61f14129828b25f20ebc0f58b9702920cdc19c94ba83d7086c97c83af04a6059435887a90f4607ac9b98669170a0ed4a1d8b988cd30c2ca15448184361f142cd92352106379437c86f3092e05244b58e412976237446c82311072014c01a89251152239c69d848100f652d438f86cd0cd225343f686370c5e205a6b2c37309590b660b3825d000e1eb46b2932906a608ec16c8ded860e0c0c924802925c535961b98166994b1b2c9f58dec992305841ac91ad047a0f9c37085ea9397) (q (ReplayFast.packedGroup 6 0x1eb45de89ad16020db492494ad0eb22f2c5e083c109a6148c85e8f8711351dbe35887a30d3e48bc7fe89a9249252b43adc1df17562eec3438aff078215dc483847d8af646fc861819f079d0786027814d245e07845dc8bdf000e1acc35886550d3e2f241f489a305d31afc87941e18d66001c0b3804f029a48bc32a822d1ffa035c3d881e108fa2adc4d482e9259614a405d80bd04be45dc8fd447d8f7e48bc3d6863b0eb6268c55c8bbd277a411c5c4847d17811d6e3df922f0f5a2af45e693bd208e2e345eb847d8df2499c3ea42e9800e059c027814d03c21efc359922f0caa035c3d68ab7175a2ebc57f8bab25964ef48238573091a029c2948b871762094c44e86f9029e0cf44348863119222944918517048e1c7c27b86bf08f907863df86b3000e059c027814d245e195435887a90f461a9c34f876f127a18ec0f0894913462ef410c836d0b42267c5c482e90df205243ea89231256218c473888922f20f5c17d838d0eb62e7440a8bca929307843df8bbf04320db44cf8b8d05d21f54343892b17c222242c583d7075e1e1249ed22f1ffa38444d48baf249224f49528bba927b2eb42d087bf0f521a9c3d686e706fa2e1c37c81490e3e248c43193af22f22e6c17d8193078e0ea23b7c00702ce013c0a6922f0d621a7c35986550f521e8c353876f0c7624f44d1836d1291268e1f490f092931efc580811d133e2e240a487d5233e25da49ec1e10f7e2efc10c836d133e2e3417487d50d0e24ac5f0888904460f5a3b7c00702ce013c0a6922f0d621a7c7fe87ad1c2226a4924837d175e2bfc5d582190ede2eec08e87bf0f521e8c5c38915829225dc88387808edf15cc3df86e70d0e0f043b792e707ad241e5d68aff17662eaa16cc2d9159120560c993788eb34e241ea414d82ce1ac400387ad029a48d48bf93bd1bca1a7c5c0837f02f604cc06283610883423c83184771d550b663dc8ac0829b013c0b386b10d66001c3d187ad05ee1f1c10c82d9246a0db448a8a63029a50740ef8a490d3e0df46f29213295a220c69283c107ad05361b690830b420bdc4a480070d661ac416c87c7009e059c35387ad06fa379434f8b81102a123452487590dee11040a586e70d0e1c7c0a68929124618bc464886311ce4ebc9c691790e76241a48ad235000e1acc35882d905ee013c3d18915283a077c4d2869f170252b41858d251fbe0f3c9ad49158f5a059c00386b30d620b6402782db1bca420c17b87a30d3e2e0440a8a49254a48ac692857f0d0e112c532843f224d20560a4836d04321f1c3d487a3023a25dc408888307ae0ebc1e087811a491d6669287398b1634b21bec3730e710b6e12e8161235a1b841ac404f82ce001c02784151bce0b6c687853f06fa2b0a29fc0d712290df649e87c70d661ac41be84150a7e2f8c0a582190d661ac41be8bcf0f5a1d645c9835f0dfa4dd4465886b1112205499983d712ee0bec1d7811707020caa29fc7c70d661eb431b81ef172605241af8bdb0432035c3d487a30f5a3c8c584811d02da204444183d7075e0ecc1e08ba317ee0c2c1d487830dc614fc2c8493d882a035c49e8915158524f65fa86b3082a19545e785a1133e0db410c87c70f521e8c3538b930faa1be417489231256239c33d888907ae0ebc3ad878117ed1ce612e89a285b70b6c0b387a30f5a1c861c0872e87fb1eb43ac42db87fa035c3e2804f082a379c0b386b3000e08844b588dd124a0b6c39087d5122a2b1a390c4150caa035c4cf891515650b6e02784151bce08844b588dd124a219446283fd1ffa035c3e286b10d66001c39c872103d60b6c7b181490faa2f4c49e8f23259e2c345f38dc517be26963d487ad09a61b8a49ec0d705f60c2c19b893d16b91f5631d82468e43001c359804f082a19544cf816685b708844b588dd124a1ea43d186a703d62e5c716863b05b60ebc390867b0eca26c239cc73911c617ac1ea863b048e0f9c1f189b326de26921fec1670f461eb41fe87d522fe21361c2872e8fab013c20a8de70f5a1acc0b384c1000e1ac416c83fd0eb237941af838121011d6612e837b134518de12e837b09590ff602780070d6610542608de70caa3cb2027c167009e2ed406883fc8a530dfc14d43fd809e343c0b380d707fa2b0c94d8bc5000e1ac434f8bf50f5a4ef45c983610df2121c96582f7137e26ec13386a7088214a470787ef02f6423c3ea80470d7e3e34a61828d211914a6027816707fa2bc2220c6370d0a05321fec04f179e27340038167009e1f1c687852917ea2f8c37b814b06da086406b86b30d620df436582f7179e16844dc89bd04ce1a9c34f8bc507fa18b435f899f172611048ee80eb0eb22e2a220c6bf211e18b4705862f0c6e449c220882310064604426883723e2272c1458ffe97172f6c8478bc50f521e8c11294bd0ae604748a48f590b2e0c8c3c043fd8dee052c73b91a50e4619f434289291192204c28c816d07fa0ffc01a88230e6a01ea3aec32128b50c3e12e83591fca0c3c69747598f521e8c3539213110623a41eb83af0f022fdc07a875907821cf43ae8b0917d6160c8a9499f84ba267a294c04f179e14a44e6c48d178926be37c814906da0864498824704a6248c49592e310c622247f1833a8a5305940278d0f01ae001c35986b106fa1eb429480f301de07e411294bd0a4a134c2708bdb023a) (ReplayFast.packedGroup 6 0xd4a068c7a90f4603421cad04502d9085e3d487a32905059e46788ec823f186c32b411b872a0eec0c3932c81f3186c32a40d18f020236336869e809f001c3d686b302ce013c4e189c72492023407c811b023e10b45f28ac501a22edc10b847d17e5085e10c8bd10f9212442d988dd118a0ff49678b948237270c4e3924917a21acc3d6811b17e648bc5db865503de2f94205927c82372fe406b89c3138e49243d6811b158a4ef49838b9525362f9424381e482372fe44e189c724922f4410d811b17ca148c5ca836724262374369907482372fe406b89c3138e49249468b9506ce0524269821b0f821eb429281f901e6121ca5d81170a1903e60b3804f011a1eb407c847d02362b14379853e82372fcc3e48bdd042e2f9406b87a30f5a052c29a8b9506be046a29ac37b0e5d085e5ee80d70f5a253c31b8ac5172a05241af876f129e2b145f987c90237371458580d11e4503e60278bdd02ce099c04680dd05f2214442b918701ae001c4e189c724922f4435886b30f5a2fe407c8be502362b1496593bd172a4a6c24391dd03ca2fcc9178bb70caa102c5e383f70a520fa416b8f8a83cb088410b411b97f22f745f28bd10d661e8c353811b17e60db4116922f176e195420585c1090e490c0f2411b82962f442d089c3138e49243d487a30d4e086c3e08523172a0d9c08d92131b8a2fec46e8b0b255a0f342a787828a47270c4e3821d920e492207cc08d01ae001c02789c3138e492407c8ac5129a4a6c82384b881f3013c5fc8bdd02ce023400386b10d661ea43d187ad01f22fcc9178655133e2e5429182190439148e3e18bf8843b05240278167011a48bc5db836d17ba099c06e82f910a2215c5e885a1000e1ac43d487a30d4e046c5fd869f178e1e044d183af0c66262c02b80531079046e0a486f907fe24a4491881310c6239c0b6917902361b5207ccbf90f82086c17a8b9502920d9c37c8dc526f62c2c5fd83cd287502360278bd10b42001c4e189c72492059c3d187ad14d2033404680f9158a4ef45ca821d260e2f940a7842d17f20d842918bf3045616f449681df0af62fec5858bed0782488c0c4942e8a4729a410e9015042d10b63d187ad1099085e3e48361242216ca07cca691386271c9248bd10d661e8c3d680f917e6085c5fc811f27321cac5f2837b0c5a194c0a58b95176e1bf424a80710859085e07c8bf314d2085c5e880cd0b42270c4e392490d621e8c353836d0a462f940a586f703be2c2c34f8bc7018a52b424780ad17f61edc4838577172a3ba4909857b115a1fe44748bed0a6a120a291cbd10b421e8c35387ad05b6134c2928b950a4607e437c83f50b7a170499e857b090e2fec5f684850f6e1cf447540f994d2085c4e189c724922f4435987a30d4e1eb480a80f9023e2f940a5878b114a2eda3c5c0cd07ee1e34242851911521e2c985411f8f461eb445281ee81f3405453482171386271c92487ad17f241d446e80f917ca0df45ca8367242503e65e8901514d20334353821717f241d446c88a9090a0fd44e189c724921eb4968408d809e29a45ee889b02ce1dbc0278bd1019a168400389c3138e49240b386b10f521e8c35387ad17f2023456293bd04562e542e08361043a1f0c37c8487023e2f940a7921301f2220c3fc83d703020ebca20818d86160ea208fc22b0b82121c2d09233260613741fa8bed090a22cc45788890f3a0f5c39e83af28762fea046c04f17f22f4406680071386271c92481670f5a085c1b6811f17ca052c046411f809e0db410b8bd1019a001c4e189c72492059c13386b30d4e1eb428982db172a063480d811e8e7f2c2c1e08bfa831b0b6c5ca8149042e2f4406685a1082a238c9a580cf17f6203c26e92a50fd62fb40c48b0a823f052437c818d07fe2fec9528b0b023a05b440788631152047a1ffc7b70dce1c7a0c6c929124622c4431811f890a20e419e408d811a2fec1be8b950f86406c07cc6f70b421ea43539213115a1fe44748483030214d421e885317d902360a58217000e013c4e189c72492059c3db86e7011a4da4072883a811b1b9c3db86f70296085c5e880cd0b4227144e086a7120e2e541b3921327da22b43fc88e901f2047408f84850906023439e873f07fe0632483c7ad06f9238e3db86e706fa2e541b386f91fd64d2a44dc04f17e62f740038167113640540688bb709824c6c5e348a58ca61caa0b5d2a702d5226e5348bf3043e40545ee8bd1019a270c4e392490d4e1eb45fc87c10b66237446c88a9090a0fd444d8ac5277a4c0c5ca8be506c2484a44dcbd1202a29a406686a717f2087c3e085b311b222a424288dd124a1eb444d8be527d60d9c1be8b9491372fe43e0901514d2099c28982db172a4154720807110711f568598ec121491ee679a8f3d0836372a0a6c7b1020a0502027c167009e05343b7c7ad08f91d6e90990e688fb0e049cc41e19eb21afc7ab414d8d66001c027814d245e19541168ffd0d621e8c0f0869f08fa1dbc3ad863b0f72226c55c47b9a45e1acc823840b29b91d6e358869f0f4626a4496875b249111f6358869f0d661e8c5e988e3179252b49b081df17fa2c341e087b90aee11f45f7476f8f461acc9178655045a3ff43b781df0c761efc358869f0f46226c3ea489d9bda0d4a44dc5bd229a161c2bd868708962fc45ea843f22491f56358869f0d66)))) (q (q (ReplayFast.packedGroup 6 0x484c1be8c008ed727bc50883d50e770dbc51246f386da086417286b30f5a23ac5c18b77291252fc924922303de220c5bd88c507a91a0e00387a3009e26e436a81df085a0b9492080f91ffa1eb4379873b11c632646378c4924920fa44d186390d9618cc341837d18291a0e6378a3914760db43e1814921e60b24341898b227e200c3f491f08e770db43e182190d621acc3d683bf2446220c440892511e61cec37383ff26d21e4437c876b0ae2300c17a8c5e8e770db41df82192446220c4928865118a204443f87c31ffa1ac435986a70f5a310450d8a1918ea285c1ea92490b42323436582f518121be40a4833b848e0cec47393af12ee18cc31c873a8de70db410c8b8316f25224911888111e62dcc4778fee8aef1a3450041df8daa001c21689b9009e1e8c6a9836d05d62a6c10c9171110223cc443881f110624941df86f3151e077c0628a4d14fe15dc05881b50d1a0624779857b15291bce3e186e70ff20ffc5268791044e46ec3b546d59372046435886b3009e001c3d68ca7146228bc65487b724920efc172836d04322dfc1eb8883124a1b5443287ad06fa304437c81490676484c17d89a519351b563db8c930dce0ffc9b486f919360bd4608465f8d1643ca1fec7a90f460d9c0a482231f110c3e04694ac860f18ec69e421d8dce1faa08cc04f023208741768af2843b0464003830f009e26e456b8ae509220b94557821d159e0d847b19197077a2bd41fe8aa4843b25e44bd821c8233001c187804f0232197c4dc8a35146e311c6449249200e241c46394d3232e0ef465583fd169905be07c899e82330c3c02780070daa26e41838267113a04640b78491093a314a0b7d507187504661b68ffd01ae1a9c37981190d96492208cc0dd023216a40b7411998020d9c08c489d860e1b54003889c82df05bc791900282df086c83a88dd124a1f042cd86f926ca3904a5a871f00d6355431c883f22d205bc8e3411982323002379c5a90fc60ef479189888dab086c003830f01f216a402787ad14ea130483a88dd1022537c7be894910ce0df43288367269626ea187c6b1009e001c3d689150daa035c4dc86f315e61f041728aaf11460c3c07980ef159e07dc11280a706c22a941de9377296e2bb42a78569237e2b9a451c7a90f461eb4243808d06fa2b3c1b08f63232e0ebc3c08af48de726e436a80d7122a1ac402780070f521eb437990070f920df460988c70292228c07980ef03ee08940538b4d077a37148ab8c97110e207c68c8ca309ae47742a648a38f92228c04688e51112455c1df83bd1956085c5a648a38436121c2d946f3937224543d6830706fa231c3d68915060e0df413387c113721b5406b85a9009e001c3d488a301e603bc0fb8225011a404c4d7825305ae1bcc4e0898a935f1e2406389af04962672379c25305ae0a2c379898a937b26f44e0c2c9056240224ded001056a4172451c0dd082a16a42438119180e404c601946b10c20ec45ff4119843641d446e89250f8205249bf811926c90c1e3e089b90daa035c48a804f000e047ca668307070e228c07980ef03ee089405392011aa22bec1de89b119fa52dc5bc8b7d0a9e46fa451c307070e013c4dc94cd000e047c10d86d501ae03742d48487114608940759201137a3544a7048a3843641d446d88a311ba2494a6687c10b52400c0a4937f26ca4aa4a5a94bb284a53845b98afb035a49d2183c04f1372001c08f86d5122a270418346f385920b041588f7a860f0c1c02786f3139247141728b7a9393001c0468307009e1ea43d189c92402272c1d787e293971e043f182c9058252246f182871fad272606b87ad01d607e41ac82d71cea0c844e2d16d1d25270617294f716ed21861e38860937f0c2c9bc49b19b8a07a44d848618616458239dc0fb0e762182379c7a90f5a1bcc685430f81ae03cc07781f9061d26f6027800705920b040468f909363047493b46d5809e26e46a989b9009e376c4d889b9137a16a402794df0ca20d9ca7686d4937b26e41ad85a9009e001c17594ed13773d8c8cb83af01a22a6a4dcc2ed009d26c63d68f8506fa24560278007122a25247fe9249136226ec4dc82ed06c227824dcc9b9129126ee00389491ffa49244b6804e9373001c7fe92490052007406b89b901e6462407749b9809e001c3d487a3090e3d8c8cb808d075e1e0447149b1800e252444ecffd01ae1eb412e837311392676316829692db0bb451b494fa0ea1bdca464949809e001c49e9249125a013a49ec2ed05d62582496c2ed05d6258a48ac04f000e3e147fe924911d70bb4172899c91d308ec11c823d2689238e1768a3c886350fc21848cf8c361962255c4ab245922ce0aa8379259205d418f829c915f4654a5a48ada2120a1c8a348a9825605d2452c4dd0dc5226e13d8dea90a70dfc0998d2290a3084c1e0922328460ffa426c58b079a1e1241ec5a125b61d040b34395841e0e541eb483b979a2efc21f8bd8902708643e187a90f4624523fcc11d04320f042ba9223072b220c4438811103e0e523f5c1490df242523cec1f90a491e36a0f83c48f174804077476f840a03ca36ac21b20ea373436a46f3898a1b8a36ac7c112d9134e26985248da7195414e463786fe272229ac11d07d23cd20a6c22d029a011c5b545238f521e8c2c6877e885b19b434e43fd879a03421a9c239047a) (ReplayFast.packedGroup 6 0x206e1b6881a9433456c6224a179c222ada4f0cf5109ee3cda4e6c24d0d3d060e30081829397125c61449c986c20db456547218f461eb439080569383041c0a049bd937a2c741d88b08937f0ef41d98ba4937b0ef41d98ba29377430438c90bc93730ef459f49af87c610da4d1c3e3086524de110821904262a8a29bc73d0312158c29b476d926e1db24cfcb1306be2a9a084c1090dc521de976887725d125ee9a3859492f322248ab475983321d6226bc4d70b2d25de22f907692db106c763494f8ce6112a4a6c5810efd25267778465225124f62bf922a925b3aa406f8e0c84b7016412d491f8b0e1e0a48ac57f256d123e2478c82920f4204477d13d2271238e11085b2916745dc0be48a98f82253a089c11309d51d6e37c83610eb5228e15c8654913b22741b68a42913b291c1af8a70910b106c88b488182121422429c01b004e030228bce4b0a2e4202426c6c7261920f63688d1290370d8454f4813a0e2423420c90629007116c23a8eda8fd71f1c1eb47e9821205023f0c45f21410cde0a483368fb3188c209476f88be3ce23b5c68726d91d663ac854c8eb71f0ca6447598a9613642cb4739a11e1afc84646f380aa1b5601b87e08d070d845674651806e1f741204639a9b61b1c361914c8aef262c608453fa1de395c20d91108a5342f485084271c3d148e6be8f811c95146672590e1084e44d228bc1691e9113a6311840a85cf07e4a5c41e583f21dba0c7d2450c4610da0bcc5f91af503e6339844e81270254049820a80af015c07c94df009d047e0bc82e680bf017c2074057809e0bb41728057045203e400387a301ae3ff408f900711d64a6c0759249090e029c27487d91e0e2dfc5bd8b7303ca40fc5b3818f15f513a602782e505da2ddc3598b6d0a7e411c205927d16f50f5604a903481f3015c02780070f5a03e49de82eb05da2a645378361011a29fc1bf817b02660314220414d8d16159436491eb12cd03e63d18057009e001c3d68229029a1f6407c88b305da0dfc31b91e505364acc35882d70d3e0f542748c89188e31b464b83f707d2434c15a901689d30dfc8f2829b2566094ca36863705da1f0c2748c0113de0d849c88853137a218c59383af10fe084c1eb44e985da37c41b08c071812300c1fb89a307d21c6486a43d585da310c64e8c0d06c237c20a6c057009e001c3d682ed277a035c7fe853f029a28c46538c1124921f0c1b0894d1936214c5a38213077a1d6a0a6c05701ae4a6c003804f05da14fc24386b125961a7c7fe87ad277a08a43d487c906fe18dc274896d182631b464b924910a62cd44a68b4d193a0ef40a7921d07aa206c651824b184a031c153814c89d30dfc11087c901ae4a6c24380070d621a7c3d693bd009e0bb42d988dd124a145c4f08361048e13a431682d70a51145e11087c901ae4a6c24385b311ba231402780070d624b2c34f837f07aa092c8ee80a71ffa1eb49de82ed04521ea43d8924910a625340638095012e082c0a184e906c20f445888c0d26ee1bdc28b91d9181d13a64e08f6287fb45dc454802e87ab0a4c16b8f7885eb06ec06342db83ee4c7a111c4271b7507be02380c703bf00940a04181a01a3e641588f7682df08041d6414d8616541208cc36d0ff103462b4906e80af013c003811900ae26e44bd897915e62bbc92482eb05ca2914557922f01a2023456e94ad15ce05bc5678361029a4a94552414d8f860ef4109857301620f5c443881f036a34540c089bf15a503469178ad712f225ec92486b30f5a10b457a80d103de2b74575840b0d1a4452068d22f15ae2b9c2bb8adc80af001c0ef80d1011a52b41fe800705b6077c068808d1372015c6368739188e325c06b8b4d029a14d202bc9b907fa001c16d81df01a202347fe86b10d66013c3d487a30f5a1f0c1b685190a46015c0b792a50f861ea43d186a704462ccc59d8b110df21e0469683c90a9e15f458f883d1689088e1b687c3023a13a44098c0280af1d54620822318ea1b2c1b687c304320f5c44188c5124a0f5464682f518121be40a4898b296a1c7c02b86390dda47c43f4891e8a471ea43d19249143627f4274884d131114661728b7916e613a49528afa89d30ef408e857307290ff616d84e901a30b6c0ef89b90232013c00382e516fe329c1b687c304320ff406883af07ae221c40f808d18ce148c6968b470a9e160405881b5031232821fecffd146249243d68c93011a0ff41be8c1087fb0db4409811d042e2d1a16dc9b9009e354c0ef811905b60cea187c01f01b64b8a16dc007061e1eb40278f85000e24f4496924906da0bac10c87c3151e023453f82db15260df4328903b0eb50b6e3d692a505b62934328811d0ae602c41fe433b85d62a5a0efc9b90d66013c00387ad085a1b540ef8ffd067625b46448cab249248bc623851903de31b464e840b0d1a37a228cd22f188e325c2bb8c6c8677001c02789b9085a1b540ef82191ffa1acc3d187ad0f860db492086830de60cec4718c8b189249240f7840b193e0f541fb88850eb2232c213888907ae0b24869433b86da086435987ad077e488c44188c50ed649240f7836d077e08649118883124a23143e186a70f5a1fac19d86f7029614643918421227d0cee365836d077e08649118883124a2194408887f0f86287c63c8a230b420df460691650df20cea3f5c7ad1886)) (q (ReplayFast.packedGroup 6 0x4062f680451a42174c0808cdb1ada0314a0c85850b1a13aa080c5ed008a34842e985d10202337466b853b1a7a50c46678cd5056e140c5ae4101a79a47048ba80c481231b1c62140699a4611ac0718d128027366c69185d30ba2364c30186051172223444b8579231a20dc0098cc9196611a422180451a3232f465f853b279a34f465693e1195d004e44788b7111a46342e885ed0b42166c01c8d211a3e11a422184b3096203840098cd31a2e4f346884013802601a45b3407d99f64f3467f40138072225c41b82cd0a9e20342f6879903da079c3c7801311a24e7c5b3868900de1bbca1688d48027167c446918b0b42100406e918d088617b401c8d21112e1fdc2e980130fce4e8403e826704d602443688cc719ce33b46718099012e34aa048c8730b3e462c2d08401106e0b34117885707b617b43cd87990f2a07b40f8809128520aec33f8397102e0bf430c886b067902462cf918b0b42100441b918d088617b469083db285208bc3cd879903da07c40f982bb0cfe024440b87d3020220a2009c0dd00261f9e0378b668027167c8c585a1080208bc8c684430bda00e469088370fee0f6c2e9879b0f3207b40f893a100fa099c135882b285219fc40b86d10fce004c0418ce719c633b666e8d3919b5339e67b8cf119da481c6734ce3839e24d2663c897106e34b246ac50302450bf636882fc917317b445c8039121234849108ce2917333246598045244115e644988d511723324663846909fa15e245cc8b909fa363a45cc5ed1aa211a407288b89aa317b401c8d211a3f347c67180e51a2534f6283925e9a7713bc27e8d8f1b0a50e46b84d398a0e50e22bcc59d0b3615e2696c2bb2851338e2338ce29a4313dc6964d1f9a42369c3038d1e99c711ac2298ce29a5b0fc48f184ca99c71744672860319c6367c6bb93cd1b1133966d08ce51af24f346c544cb8b3a167c36784ca9a43180c3028d20917316842cd84b311720faa691cd5f084a330a68cc59d0b3e13dc3678d19121515e63b185789a33478c26544438b42167433284429a2b1c0c9194d138b42166c96f88b90965310e2d0859b18850bfe36b82fe9a1f1f3c93045b18f8a16c2685c7650bee1a4267ec221205d33e638287b2994b1bc43d6833d04a60b8a64ec0651939328e11585ba99430f343c34c9f8036009c06144198bc617543514145883205147db4c9d8c56103a20ccde11bae10646ec4c9b87ce13549434c99873a4d0a649c5ff276932460c3932d25d1323e7af8f3908b63d12646d191188e113a636c6dd0db21eca62fca65087e297a624d4552322311e06c82e098874b7c45c84b09877188413248b991722242617c12f02764a1a612cd390415305638086ff0bd5304e844909109ee418a608c38306fe1972607c5870b71303638293bc9813191c32691de980f08946f7877d03ad020628e8063082101fe381852680030204000807e97ff17f444c86d128f513a620584e917e3189c3d94885a1ea221472e4befa56613a41714be98f9e16f2547ca8f05ee0bac5ee4be79efa296c17b8bb695332a641758bf8951f2a3c1768a60935318ec39149a7934e26a40174be38bb6017a5ebc67508951cae3cf87a70e552f561158bd38f9e1702094c60109f203f48d44123825200140914bcd8a062bd25d9c5f723a12ec601d9414959f073c5674a438cf6290a269c70709a52e763848e8c86fb1c241be47d786ce1f5a5c5c7cf248121863a6886097071d1c85844ad8e1e12b25bfc67323b9019e019806684db167413649af87c6463a297c5a10a5d063e4d7818e96ef11c422b8ea6963b472c58e8b7689230f9424880f896fb43bc774845f224505ae10d816a963f0b9458f4b7b977a2f1424b8bc69447288c5804b7796ee116423590de96ef3b342298edc8923009c924448996ee457c244849118a52de692f85850fd12dde8af8c670913457c24e848919052dc622d8ed296df15842b68c8e96cf180402293fc80b7016c5b04b5d808a4f3a377c5fd0086140c94b86ee963f538c58f84a319f12d3684682871c1d2d1e3e28e070b610e563e38394968b17d421080550fb92cfe08e839496772aac1b68b62842f1c8494e8217167645bc0274b3b8f521e8c1908780966b0524068c215023a034202dc05b16ad2c7e5b8849716dd2c7623884571dad2c4e17387ee96233d8c5af49cb939630ba57dcb0507662e82572d17724e1085e10b872186ca015a10bd29d0e421ea43d182170f020f2402b83770d66035c572905a95eb50a4300804526212b9e573838695e317f47ec4aeda8524b8496f4aeb86622b9e1a0832e95cb4d441324ad795ae371c6e484f71b9d2b5e56b850309f2395256bce3909f638ba54bc26b152d2b4e36886ec959f011c28387e895970064a084aaf8d9e1bb2552c095018d286650c8c2c9547122c61d4a9f953e388c70a84231c352a7e54f8429084e427a54fd0a3084a42e254bc0530fb92a5678181691f191f7601b87dd23912a4e79a816920c529c64848039241d29368798a47a2a213dc8a146e18086140c8cc41138dc2044a522c0411b8d290e2fc817e947739d4027414d8f8a053251cc55718b128d651a83bd07662e6a51acaff07622c52512c237049600ba38ec1eb0e3a2b1a4cfceb108b241f240dc81b133d288e1d983bd1739287e08684e6937f26fc58583b1163d) (q (ReplayFast.packedGroup 6 0x294403a8a4080e701cc0388aaa80df2d4c52d806f156d150629d811288a319d42a08450813b02742264af38bb6174c32a4af18a822f5a571c25d05c52b66115815506f205f24d4c6f71351211615e8697108a023a546c35f26012a2e14090ba950b116c23090f28d37180c34d425590ae08c436880fb102e1f4c12a8d0c950722640d180c69503176c2e9865a941b169c97e40f1a5d2061c43b8875090e207c07880a7271d26ae36d831292ef181c14e49718a42104a4b7c22503b1244e4638af291ab0524400476b89461daa468cfcb0a023f4213ac27504ee1c8a0c6c74d031922fe21393f69177035c7f282e104161acca2748b9a6820cf245bc7050e6522d64b8896f005d11b6237846d1d990bfe07f82fe90d719bc22848518c92193c2f548478f4e0ea241bd029041520ae4158ea51d52114c753482b9056418422c905e905711ac4bb44cf88d2133a414c23b1cea26aa3fcc5f90be617f48aa47e78be62bc23ced063211213e4790479ba40a11c42348ec68f3317642e886568f2b438489c84f7226108be11790ce8f1f177c2eb86568e9717942eb869a8d7b17642e886548c331c141aa4305860a0d422e2c7a90751167ea2382588b33037c05a457f807606a405b457986be2b12267c92f08d6119c77944cb9eb243cc27c9142896b199c34b44b3965a31742b78c5a889308cc04387d2888b128c5e74409a64e2422166c4f727c64a5455742b7808e4fea151c4a30b6108be88b84f7221d03f607e84fb0d9e133a0f9c1f30b8a170c42382a283e709140f9882d0b8e4b320f9c9130489079e0ca82270afe07620cec21523ed066630f840a82371f342be85b882030274227409186c2214203ec19f0ea60ea2009c07d088a121c0cc85b90af648c42d081e700fa121c0cc85c1045611142dc857d257248c408080131b3616842cc80910e064e641ad84b30a7a1ecc216811b0b422b6462b87f91655046e6cd844500fa121c0cc811b0b8208ac0ce409183e6024425382b683cf31d454084a7189506660f38487088a01f408087a1033216841178c751896129c9178a80845f16846cd807d0f9e1f34048822f056f322c3738c88845f079c03e87cd0f9e366c2d084a7245e07ce54686e71515079e243844500fa04043d081990f9a1f3c6cd85a103ce348c0f941e7986a31d424f8c4a833315ec9a381f90b75040603e85a10b3e066408087cf18f50406243807d0b42167c9188100833b08bc15b8d58833301f42228d9b0b42167c24381990dce06742dc857d18f906766cd81990dce01f42d0859f0f9a31f20ccc48700fa11142d0859f18e215ec2dd822d020331e454184a7189901f62cf859b0b4231dc25a84450026366c243843b0866187c204810118e601f408dcd5f09ee13f46c2853b1b1d01f62d0859b1b36004c22284b5090e10ec219861f0b3e31dc204810118e601f40f38c8680fb366c0cc85a10b36004c22284b5090e10ec219861f0b3e31dc204810118e601f46c7811b0a3a137c2658c5102ee08a422441998b42166c50684b5090e10cc21d861f1416004c2cf8c77088a046c26e851b0a3a366c204810103e2066400b819d0a960b346438b7918a20fac2bc837f0cad15e62d0859b0fde112654384a719050fae3e5910c859b16842cd8c7303cf1b9c642865319060bcc5ba41998b42166c50684b5090e10cc21d861f1416004c2cf8c77088a046c26f8d9b08120404639802f026a04ec166411b8b42166c6cd8013088a12d4243843b0866187c2cf8c77081204046398a0b141a07c41f585450a9a07fc0ce81990a4a00bc3818c850dce321c09a84ca8203166c2d08a0b141a07c42cf8c7709a214242868da90b0204042a68759033a04fc01741018b42166c2c08c870a9e040409f85a10b362834505935c8203166c2d08a0b141a07c42cf8c771b522ce408b84d103ce11242f581010dc60bec185811b183d132e2228d9b0b42166c2c282cd859a314225ac59b0b42348c61c44b397a61c0c3ce44b1a6260f5a22bc7cd181d111622b84450b42167464082f7245e2a1222bc5a10b3a115c61b85a10b3a127c62744578b42167464044458b3616742d08c7e87d70fac6ae850319fd0fae27b83ea88031d1c2a643eb89f633ca17ec19f25ad0b362cd85a1167213bc571822f023a356467984590282011c66c42bba04246543eb42b788ae358a117c46709ee11ac22985031aea336c67d8acf1ad907ce61e86e7187d07c63a5874f0bd507b62fe8d2083bf005c0ef41018c3a1c1c2f5409198ae1b9c62a407d8a02340a034c7cd0b71008601081408027357c6cd8d230bda004c034807d1b1e119c27e83eb111e22dc6cb85a10b3611a435e84b080fb01f42338d8e80fb348c30380911a3501a60098d230bda16842cd806900fa11ac01f83ef111e22dc25886bd0202365a03ec0691b36348c2f6807d09ee34842658039117e224c1f584691966181c664407d80d201f4080c6071a3501f66cd8d230026337c2a785d100fa11a42298ce480fb16842cd807d020246ca03ec5ed0b42166c03e83eb0203223c45b810080fb16842cd807d020312c435e8d9680fb174c2e885ed0b42167445a88b7231a223c1f78003088a01f2034c0130c5a366c691823f0c1201a4080407d9a7601f2080c6a10122114c02285a10b361df408080dd0d8e09f425a93db1175) (ReplayFast.packedGroup 6 0x3634419871311e208bc3759116829b0f8c20c8efd0c020dbc094833304ae008c2ee83e71ca2381436b814d04ca099c14791c91c1e0d8441988f1281639720a6c3e31c7a05347008dea883304a419983e304ae100c20c8291250910661f184190836412c83883351fe910667028e0f066a37aa201c0230bba0a34132412987c6100c20d81291dfa0c6c18b8e1f07a2383a094c3e50806106c72183e71ca20f8c12b81410bba011409483150632387c72e8ad705821b3c6988c9308ba1c4ca07899a8253011430083e70806106c72883e304ae178c7078279239220cc4788129063a397470f84f70d9e2abc49c87550d36266a094c4030836383c13c83e71ca2372c1af812888070f8c12b81410baa17741f38e3d221e100c77e827b07b21964147907107a20d7c8558129063a3cf2201c3e31c7a0f9c18b831f169208bc838817b1e7a10060b4897287b30f8c12b81410baa177411f86591b1a0e04149436f807201146ee419d8bf250320a6cf6904d2226a0a0c14105e60b944e34141833a10544d183e3086e23ac0a0814d05da0bdc1ec83e719b60dbc33e86850802433c8748e3100aa1b547d4828d1fe208c430b8fe92302208c36790f488030f8c1f283e708ba390c890910500aa4fdc27b912886df067420a83e3086e23ac17682f71cb644548798055007201ec3f6873522fa20bc7f48fff051a3f3c122c60104890bf622f9128829b27ec25b8cd512a905060ce83e3086e23ac329862d1346121c0168023005200743e2814113fe053417e88dd124a1c8c123836d13ae0de445a42fd8f8a238a0a6c6f10dee0dbc4fb414187c610dc47586530282067431689a3090e05344b388df11ea1f1417e86c90d16273a17ec6ad142505362a7856b0aa628fc66c8a2c828306743e289a3090e050449488e111c505060ce83e3086e18b44d1848702821bc43cb86f706de0bf450a814d13650bf60a086f106de1bdc3c8819d0f8a0f8c21b862d1346121c1f382fd1692142408b854f12ce23649c088cd0d0e289c2c0858d143a261c0c488d708ca250217ec8eb0de20dbc37b85e70baa178c2ee836d0c6e25d20a0c19d0f8a268c24388e307c610dc316819d0f8a1c6c39185a907ce236417e84ef0aca334c7a78403028216440e881cf07a21f8475e414189de0d6c1f18437005a178c00e83e70e76293434d840122ea48a40a0440387ca0f9c86c84f722410bf646f88f511b206743e283e3086e18b438d82fd0a661cec0ce83e3086e18b44d18487082a1b2435686ab1152106472d911521e6015401c85fd080647a41f848a999b21604503473b833a1f142cd8029003a0f941f3845d08ca1adc76388e70e6e514c063453387c610dc316819d0f8a1c6c17e88df11ea23642cd83e70e761a2c22e90e90d6e239c29989b68e770f8c21b862d033a1f1447586531346121c36486a70d5a1cec59c824704ba276a39dc7c50b5222a217ec19d0f8a16a41f1843711d6194c31689a3090e10541f28e4321b2441402a85fd27ee0374454419d87c610dc47586530c5a268c243841507ca0f9c4fe8a370e76251c4b184b7142228cc518819d1456154c21f85ab1c864364890910511ba015449289510e3506761f1843711d6268c3168653128e258c25b8a31146628dc39d89fd090e0f941f382fd13d606744c48b83199228f42c19263143623743738e4e833b0f8c21b88eb1346194c4a38963096e28c4519819d13f925462fe84f727ed06760ce89c6928f0bac4e3473b8de21bdc39d48a987c60f9c17b896512be08844b588dd124a091c4a8936f06f2256c454894691d723ac4c84cf78f4e1e7c397425b8c2e096a679c3e719e33d3c87a8f5b09f24512454c36d11510de60aa837904ba49ac8ce8175063e0a4a200c3e507ce1002676c56f042a1eec9059315255903c61dd80f099cf0f1c9714ce5878e0ab2671c34904c928ce6718a330f8a28da671c7bf0f8228c24d6c6870d1226b266ec0290bc61ea43a482ad05c1336e2ea85e30d3d33661f283e728b9335617789ac91574ad445588d699a70f9c667d14121de13dc8a54cc9832a4cda503c6ad140d331e1818618859b17f41664cbf8dee0db49c68d010e3d31ce59d8c72992b0f4c1984b73a93632520e1cb7305da2d520d0c0d71f09006600c80170386068265ec7770ee21eca4bdc97b0b2d32ce63684ea833b061c2b683b701620672657d0e12272140c7a44cad842a155c8114c8b876a4eaa644cc891cf600fc7d24c89807a01147614c718c0231c2643cf85190b015c59c4c83a49217ac33882e099030d2c8124c7f86060f3a63ec79f0dc531ee39887d098f31f2c39948d191a23c0a336c66d0ce24aba63bcf9b05863af2639cb5f15f220845b240f981f231ca63ac2ab0d624aba639d19105bd135626a815b165531c602293ad07e1315e963914c95332a64176923498ab3d642819150989f3b9c27b8eee989b4a5c3764c439886312e8a785031ead310e192908c987f14ec28647598eb2165205ac089016930f62fe9292987319bc83c4c37a10211a48474c358da20c0260fd0d10185303e86880c697a72f4c229845f1dbd2f4e88c846b1dad0a96163857e801f0e2c00782a496eb4cc404d82e28cd718043354b5d9f861b1c7e64b3981ae0b8a595c7030a49048e3388d2e80eb0554a274073a53e048a037c06f00e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7442841f1803a07c2459c01d23f9064600e81909163007460448ab803a3052454c01d185d226e00e92d890db00744594853803a28921fec01d07f920fe00e8d6e81a700740694829803a4df2412c01d1201200600e9248861b007418647e7803a2ac23a5c01d24951ab600e92188d4f00748ef415d803a0572352c01d22ed17ae00e86a4805f007401745e5803a17aa2efc5df055e3a522efcf77056639f22e0d191089a253c62345bf8da2324a2a9c7bd0aa516863de8c8a899f121c26745778f7e26a22a6c747129909160228244898f0ddc66344ab8f92238a24bc62712e10c1630087e682b3056418244918dfe34a2242c0971931004e0098d7e89070074013928688fb0db42bb447b8912286221fc50716f110f620a84aa86df1f044d843398d5a11ea178c233235d09b62b98b6e84d30a045a242478dfe11f210fc35f131508463e1824683e753441b3833911b905be11585be819b1f3497840cb8026351a02cc4611c6500ae0ab807e804f009c0158ffd00b2283c24c8960805700ac7fe896105da252a015c027019605bc17b8389141e266401580cd043e08dc11c823b0dbe0b743d686a70f52080410288e913be07cc1ad829283e71f248ab8cfd110e153c458848509060fd421e85270a96288451486fd029e09b20b7c2f7047a08e411d86df05ba1ea40b789e8804f009c5178ffd05ee2572065cffd05e60bc44b04059804e032c02c895c8197009c257849b1415016624b89568057270c1d889e8804f3ff436f87a300b2009c91582370b161d2c64f8828804f08e401380f90dbe08e411d82dd03f61e8c2de8ffd0dbe08e411d82dd019607ec3d688e900b207cc10087a9040a1e8c2a7823d04760eb411b82390b8227c44bf89e312a6275425e85a1030e084401589f50a4e10bc1398297132500ae11e823b075a278c4f985e90056144c0a7925510021534469892713f107ce3d185bd10a608dc2c3874b1051016611d823905ba1b7c0fd87a31ffa08dc41f88530b7a01642c381f280b33ff411c823b0dbe1e8c16e81fb107e16f4429823700b215f40f9c74b147501662eb8ffd04761b7c2f48491107e214c015823709d6179473a8b1d136a16742eb8ffd047208ec36f87a30f520b7410081fb0bd2124411e83ad107e16f42a788530f5a23a410280cb0d4e177c2438525241221b41b784c700b210fc4ec895713ca26040a78211030e20944934059846e08e411d8c891daa40ac7dc8ff922060acc043826900b207ca1b7c98312b227745028211029e0dba436c9e7130a28845048741087e22aa41fc7a3245608dc11d858b0e96327c51d45e58bae179434f47e58e8e1e0a3f0c22d26791e5e8c88fe48e770074572433982922044432816d06721f5a38fc01d0f4e3024694471b839e1bae04c89348daf171c50146c99d7642dc0d58f268a8f15342a387470b2d1a162fe83f08a5f1bf4297465f8f521e0a2f3c6cf09ee324a2f1c70506ad17763dd92ac8bab1be41b0871e8b5f1e9c3c14581a1ee3b2c23190dc8aa7322c8e792828a7f252489745338f860db459f452f898e41b220ccf4d09ee3cc2201c2171671100610d94ba87cf4a9c2d743e581ae2b8a1f1c3c7266903fe36b80fe87b30e140bd436f831210fc29742ff892e1ab45a342c38e0a4e62117c2030f6505366278ec68083010c0208fa88283180477240ff81fe023e1c5830122f6023a094c60128fd01de61b906280534d8c01490d908ca3b1a016cb7d06de43642318ec680531174117402388be3baa00ec023028217542ee8655003a0f8c0a08028804700740a083e3004600a612b89ec8047008c09485d500523ea41c0906307a2428401682c5055e0b0c879901d1d8e048c1e493a6805b008c13381291c6200dc12088350fea20b442b83e3219e01541f390e9005a01dc17b89c6805b05a41af8f3505fe0c748244029804604a4148906307a2428409490631c620f9c1938f3502f624fc2868400804704a471881410baa1774475827b050e0a0c1388fa921e2418c7f8840306ee196a00ec14107c6008c12b8d8d0baa148c0948d6107ca436401485e3003a1a7c4cd8a8508ca14fc76380c70186039c0e990a105920f444e3804f20c626b490a8cdd13a5008e0948141005a008c2ea80290bc600744d389ef0d3e197a094c12902990dc67dd845f1d010dbe22d84751dad096e10b92ae829b05040168023005200740a689a6845f11dc76b414d85da27ba094c3e707c604a420d910f029a095c0a085d50bba19641489071045e05ec79e816909f214344b9422f8252106c1f1814104ae05342ea85dd0cb20a4483883d1064e42aa094c14d0252099c942412987c638f40a6825707ce04a4146840326de265c1fb89948253053409483e31c7a37ac12d883f07c6095c2ea81410bba19641488e0f10b20f9c72882ff1c0a0f4418d8e1e829b05341f183d91df905361f18257028217542ee814d051e19620a6c3e31dfa18041b7812904ae05042ea85dd07ce05347288e0f04f24724416883310ae23c417f8e05045e1c4c32a422f87ce39441e88e1f063a33cc3f28e5c829b0f8c77e860106de04a412b814107ce106c13d907123923634419871311e221b41b8816907a23cf4855831d045e445c9d8904a82530f8c12b814107ce04a420c8efd06de18040a6841b04f6443c82591c90dae) (ReplayFast.packedGroup 6 0xba453c8a718ed2576083802e92271a9c3bf443d887a257a463c10b02c51a0e9e88240892b231c3418912887b10f44ae8bac887b10f424a8bce92bf48b4533495d89322ed24adc5ff280502d601e80b4819f1c0c0674959842e0f3a422c6671089255e898904d205a42d407f911892ab065c017495182d20a0c53845218a424c724a6c35f06da30124a4c55126a11a8e12686a2926712a425548f583f64b7246fc1550415234e11284b0917708a406b820a83370a9c0cd92eb05c10176030805d04150a0621382810cd520de1cf820a888b123422248258bfa4a8a404c5031132489c3424807900e20247a984fd1e65202627884f31e75201e4f08f608f67027c10547b187021cc23d7c7ab1f662eda3d5cc3329f9113e227844d0cea15223d2c0e908fd1e1654a8ddc817302e446947698172237a311c0b90c451b6e05c8cb28d9f02e465e46ad8172320233fc0b9106d191605c89aa8c8302e445d45a78172287a049c0b90125169605c8c6c89d302e427445a3817233e22a8c0b91a9114c605c91b68a5b02e436d44bb817226ba258c0b9269d11fe05c8824821b02e4086442181722ab21f6c0b924b10f8605c921486ab02e435641058172041219ac0b90f65082e05c820a854b084c1d984b124f10a267228e2b08ea36d2135c8ab0e5d082605c88df081d07f6459928a83af0e6417040ed839e0312070c6cf11e902e607681d71ac236041448cc501723474300843307ea524c1358a9716ce038419a8ce083af341c6b080dd0512331405c8d1d0c022a5ca49819980aa075a076c289198a02e468e82a51b2a06646b4805501da358430084bb01ba075e13d87dc81db168c6c08a751b0202e468e8cc505120a946ca81991ad208240fe80ed1ac20cd42d291ff03ae30a219ac5a508a63422152c5a312920a042fa87dd01ba1542144ccc50c8251e46ca4207831232b2101c4330357187c32b41758ba6195a05cc2a504061ebc15287a50e5e02e414482070f5e243c1aa831b0f0902e63d582a51b2a14c405c87af054a1e943968d9504ce0a240ba84ef0356364410383e102d200d456383ed08fe355c18d83551a6a2b4407d8335024a524c40384210e6a33ba23fc3bd077e2a9c2c68af687db0a9405c83e102d200d46ca82670be21914982949287c33654499824d04ce05d42778ccd0be20f84a4983dd07da32d411a86d1281214b448b86bf102e4fd466543ed86360f4465c43e19b2a33342f8893301721ebc15287a50e5a0934133828902ea13bc103825304620d5c38e83ed129a0f8436794090a5a245c40b86610cfe1a7c66543ed8da20cd4a1e88f728110a26152820703fa05f20bac2a5040e07f41f685a70ed205d4682847f1b3a331401a87b11b2a17c429882890c8a2ba46b484fb19d2361a3d8c2070f5e1e1418d8355121e1eae3d88209051a0b8a3b4c3ed064e1e122d3c2a50f4a1ebc39743ed854a080e104820703fa080c6124359831a1792152c2a5051608243d882e2854b35841ac8d950be60fb49558325064233842d29471101202e46a78cc51ae6109c22f808907de225c3ff82a487db0c841f681fd064a080c0ea876887db0c843d587a50f0206ac6c885a30b4a163c2ca83250b4e16941f694750a190fb60d184ef0b4a47fc1ac80b91b2a34cc6628d611b3235cc07d842708ba0fb21acc32512a20c5c302835892a717f420d929286b3081c0fe87af02ee0e1c934835892a30ddc3d8820924f60b8a3b4c1ab1b221eac3d285a30b4a1da2320c415033219046b4494d8b4e169465a947519810b3e1678477030523f601282ac9013202402180391961202667a803519751e161e88d4e88ff082410381fd040611fa320ccc5083635822e5c6210cb106662d3819880e7010c03943ed80860fb22adc5ff15a5155e37685cb243d154653a84c11b01142e8d98043288911fe6128cc502d234120a0c1410c024b8447e41d788fe35ca0d5c8090b4606ac5e282ed18cd06ae0d588090b4a155c4a641ab8356075c2a8813d1012168c2d2850b18c231ac2ad8c5a8aa3075c0d5854f0f561e942d283cd027a1e14a3b94711ac2361c3208d728a17142c2b3855118c9142e62e855518b109b60a5840083af202428541ab9012153c0fe820304da075c0d5850b96020bb459941ab84da34140d58ce084db09b42d288090a9e168c4a892370a160bb45e2450b8b461694404854f04da254491b85a510120bb428549518f561e943bf494d98c60bb45e1450b978615545e5426d8a9e1eac3d286a10f060f344a5854f0b4e169456584ed0a1620242d2826d129a15a451c494d965e1544596494b8bc2174c34f4809929620246b9494b88b63582404d4731011252602980552925251e00a9416901316948ff8d9908f23382136c5a30b4a09b459e8b310ab22d0a136c5a30b4a20241368c5a9283086410f875b04a6267249fc12d04ba0df4125824d02b2200445a49298dfa41b2493c6530e61242e2b58cfc92031b442fb87650cce1bb448b918710ae003a47ac601008a13dc62648eb8bfa13f423987632916242a474c7030e5d238e352817691bf018c6ad464d8c9a191c2f243cb83260f2c4b748d7817a37ba469c3ad05aa082a17ace5b21e6109489b4211808e02520f1c7c304220d8437c81e2812b025417a46238c462fc200ec01d190522d600e933890a3)) (q (ReplayFast.packedGroup 6 0x2fa45fc99d1d750b9600e82e50535210642787a718f10bbe3a4884e85cb0e0402b811f064a0b941258267003a10544d682df23260bbc8c888bf0c870bac4ca42ef85920b1c77a8ef71d1e36fc73885f123e2014c01a864310820bbc81e49ad870226ae02b801d167126a674582cb1fd91a8e93791830d45269e552949485cb0074172829a8f170b8c45a820105be1e2c5ba830926f10b9600e811f07020c5c02b82e305be08045ba92570f15007608f82e5003a0a34a6f49a3a32200a24cec0e301be386a4ccc027040207ec45481d48f17181c9d3401d803a0b94a6f43038c52338a00ec303003a26643c58303003a3af44ccc2c9058e3bb2159c19b132e214a00ec25f04ba098408f824b049a0a2c18182e5004e1a7c2f08671003a0acc0fd80d907fa1cc436349879332214a4b8c97105920b1c758469d930e1a72159c2b305620b1c7484999a662265e0cb85ec86070b941818f8493170bb46ed498382d23d62363c49505de2272181c11f05ca01243348c1e85cb047c36383030c0a0a3493d920105ce49a418684c7138a493445f81c385ca070a4b8cea30596417245fc7d505965282453c70f108d0ace75182b32001211e945843686071b1c08f8303061a3af43c5c2cb217d12c685f82cb1d7e3ad47518eb90d7e117456e835f18050c0e06b8027009212c445388bf00921e2c2e8800721a24abc697802705b610d4032917310520c0c42348bf809219a4a4f8c0e914f0124145878b000e43444b046c7823e0b2416386c70c0a0a3493d920124d20c341bb83d11d611b1e08f82c908761b1c163830d1dd9213e3e587808d8f035c0138049096303a4258828b04be19a486892af018e00bc0ec81910416042c19544b18092035c90085cf0ba2001c86892af018e0ab4106806109611ab684c90930a023c92334c66900ad17b61548358894301248ac4359804e09341ac430d8c0e25fa106c26503220574105418185da2b7208fc9710302047c35684bd041a180c08f8967028b023416f411f8302009c250811f0c06195404692af0979047e45384a10302047c94e84bd01ba035c33692af03b2051434f8eff1baa3e547ce85ed050e3e8428188bf00aa32747cb4145914e4a7486884a10d42060408f8027255e03a4091830d0d8e32740a246c783020bb44c144a1841a060408f80270caa4a749578f6d17cd02a605484a11bae10a47d644a1884610946f042d3877e0ef4594420d8302229c33d80a7023e4a742508dd51f323e7454f80e5050e1b1c53b8b6d01ae4abc12880f3053a0a7c622820d06b60b4c3e4884f07ad12860c088a7023e1a844c580c525762f9c25080a89317229c94e90d112c202f40c0811f1eda2d744c149818396070410549618186527c06342c1877e0ef45a04181823e3e6c1608181004e1ab44a58f85052e180c34f86710e951ab606b866d13150b0608f8960830306044c041d981d20b020c0c11f12c2047c7cd88a70302035c94e82e1024619b434f86030b9e1a84868802703b203a418680c715964d441768047065e0e7c356820b289e3d940b184370a3a143467889b8861b035c05e8193102a12c4186805d0bd61a9446341d9830219b40ec4181830225c608f89611f35060645381810d4203144a8d2a5097d24d66788a8e89f3025c4b889348303229c0628181023e254415882c91f8e3dec6f18faf012e0b5407289711e0a265422984671f7e3f5433c91c124b6160c7e484f9151d26561768a7e92a3229c0628181023e3e647cf895108d23e524a8c11f1baa229c0c08f9f056a3dc416a89711dfe3e6407284151f2a17e44a88f8308760a3ca6f4181830225ce33881d99f8a1a7a0c0c8a7253a43440c080c3114e4a7417081fb04024fa408f8973008e3e6c1588f751ba2114c07280c50d4229fc53c81d90b1629f24c9c7ad0f461cb402b4985842e0b8a4c1c3bd164d195630186710ca9260608f8f9a8583011c3d2809500b9047e16282c1023e42fa4b8c09708420714030847e8c23087c537411f92e219c4013811f01ae260c4c586110c06195632a869c8c23229c4b88123023e035c33882c10c221a84074869f0b9e261412f87a521420b044c08e1f084e42f24c0c2c1130126461768c408c23260c4538971012e048c08f80d70ce20b044c882670d421d5416d80f3053a2a7c92b82250d3e031c18c85ed0062472441988f1264219ac84f90a3214e18442e486ec93232a7ca5f465585ae188432a4983823e035c4b886711306262e94c82e2930725c433893f912e2105408f80d70582229c4c1825f08761e94850898184ce26024c1c971114e048c08f80d70ce2260c35080e90d3e173c4c2c98503fe513c3569256930b025c258820b018e0e7c023832e9307025c09180d70ce20b6c07982250d42495c34f80c726a2173c023944b0661047e4b886710582260c4c284bd27f2047a4c4d0a91c36106c84f411f852e2a7c08f4985930625c4338802705ae261430186210d3a195632a898791560d524c2c983114e25c409182c117ce2a7c35080c509861d2474c87cd0f05260e4b8867127f2229c4b8812305821a847c282e5018a205414e8319214210544c0d3210cd525fe336869e92eb17cc99249739f2a0ac47b94971855e0b04807461380a6184ca0249678c06515a4b2d3f10ca9258e04980c292c30b247e7495f8612) (q (ReplayFast.packedGroup 6 0x7f435682eb064224fc3c586e70c6e1b1c34646e7803a0064013866903fa1ab454c82eb064224fc193878b151e1b9c0bd86c71d110bae17582ed15351ab6190829b05aa097c1308731138d0ac635682b08d1b190c346908e8d5b1ab41658eb31cce140475649c7849a0c6c1938027245e525417394510fa20f3c15482a70bca214c2d2811483fb007400c83210536097c33490d110a6092ca4c829b04be07f24e2c5030a0243ba4d7c623081d1e2e00c801d064e009c1258669064224fc3c58253135e4abc17089bb91ea26c63988610932733c44c949af803226a63039456933b015c15a470d8e1a1c242f24997855a1784189406d94f201b22cfc675066902a67ac82c51e0501b62528a88803301b48b7801900da167c062899717ce00740e98185098602a24cbc0190b3e007406281d3030a4e4a2cfc297053a00642cf44e7858a144454784e70995167e54c825d04a6167a4cac511151d02a60548991858a0bd219dc2ed067526269a488d882d705aca674987a11e0b147c6447d803a0ebc1768f6308f9006600c8415032e0a5a426cc5521e51eae2e88d2e803319a4036801922dd11f6577847d194d006614e837f003a0e0414b825d04a60ebc00c836f9a820044176821f18010b260088d41109a035c00e83af132233c41b78f23021a2c940748cae80330a7400e806d064643441ad829704be099c013922f03fa00bc21b80bd003a4abc24280d70876121c074928b12e20b24288850d0a3a1344105839b00310b2600e87ab0b2e1dec164833492e30b148798c550cd51eae46882b083fb10dc86880d7004e10ec07481fd1595177e2ef91e71a1d01b614e8381053a0a5c12e825300da1eaa2cfc59f06fe262a163c711066901b600e8057255e0a74191806d0d420f24998924d004a007402b92af083e03bc8f387730a961de406b80eb045a121c1ad85110db60b1a036c06d024525be5ba82de909b0bb462245df94ea13042ef41d783ae0cb20b1c02502c51eae1bf86119532262c2cfc01d075e0bac17686108963037c740441f8736027c998430d803a0ebc17582ed128229ba164c51b058f33c4158c01d075e063617694e4823f21346b5406d87921a8202fc5d124010076036811f00be1814900801d0cb218840c6405f80be0c3415889950962167a158c11f003a01b415892010b9e001c2cf87ab05c50ac6036801d297e065e64e825680bf065c186811f00da00742cf82c704ae48042e7800700be0b8a0cbc06d003a52fc7c280d705920c3408f806d004e0b1c12b804924020ac403291730ba2025c697815d005e065c10580e905e9105e4c4841f1c2e105c70a441f883e109484d48aba4da0ddc93d47ab80be095a186c11f00da0c347c2461b850e25d22cfc06d003a52fa163c2c9058e3b346df84271de90ff604682e2856b515c16f42b1856a0ac41648ff681f31a9445d40f78d4a4bca036c11f01f20a443d589af12e227144b7828d0496009c30d898706ca1eac08f80f9051a26bc013824b052225bc4e289710c3626c44d48231132a014c00e8be704ce0b8c45a81fb0136036c02f80f7132e0ff4455924d13160f7430b806d0b3e3af404490ae8c37176430d8649133a0b8c36389b983f6476a4d8c11f01f20a443d589af07a225c24d7c96f023e03e4146824b29812186358880110c20ab24b7c11f01f20a441468721167122ae85682cb1d6d1eae08f80f9051a092c1268027011a1e2a290c0630a410ad64d889af12de109c15a42b3a8f6049a111cdfb2066109c80e40f9823e007415987ab0cd22ce417182df0136088c25e864301f22c723d5c0270cd22ce4125941911690ace11187ab1156265400e82b317ce12c64b782cb1d7e109c75a42b384461eac08f88ab138a0b54130825f0566493412e828b259612c24b7d0c5084e4292455c01d023e088c3d589c505aa098412f82b305920b1c6df8ef511563b342138be691573bd46df80eb044a28d42138ecc8f57047c33490d104961eac95780c28f57047c33490d10496030c08f824b04be009c334822305160984868885305aa0acc6078191025e0ab433b85e1003a08944558209108225bc12b87aa93570bb424a49839306396a4b7c25f004e064416a8261003a08944b7810d04123c8c26585891327095c4c848ab84be009c0c882d521a20974130949f044a22cc4b787111e46192e2da833485cb22ac3964285a566095a111c027023e19a4125878b023e0a2c4c9801d04464abc64e801d0509088e08f824d28ad068677582231d8d044664e841c803b047c00e811103420636a6f802701ae0b8c00388010192005c971949503190686088811f240200740d042b5856a40420d0c00703420b8a088c2e5003a047c12589ab0c96194c02b8110936f04bc0694111804e044409788b49357047c125801d2982192c32989aa936b26ec82c464b8c96007414d464b803a0e0402b864b05bd125e24b84368c970e0402b811f064a092c172801d0c9604424d9d4951bdd044601382e3116a07ec088464b96725262172c01d023e0b94148864b0ca626cc05f898780ae0b8c06d82df013607ec08f802704960ff4429898702b21b1c4b849b3803a0b943298c849363389415a8df2935f402c15a90a487570eac3a88358935b396c4c1908e933b0b8c45a820501364afc15649959c4a0b2c6d840bf8092) (ReplayFast.packedGroup 6 0x11c4b08c0f18ea1e8c135477b851a1e24429475980ae2ce412e8019051e0a344d589868e8f116c893473b80320074396925d28be074c9a842c58f0a0b144d6447d85ae0a4a165c2cb08f91cb677e82c513351c661e983ce8e1f04c401740b3815215448a88fcf20a2256c07d80b28aa30b147bf8fd10aa23f2a386c9911ed9154607d86d1127623dc61a42cb864e0a1639d828505963d62263c4531db112ee8f3925c886b02ec459441f8cde00b21f6c093018d058e00f8162875b3bac38c8eee869f1da420842b1897610da142c73b02d20b2c72d424f8eea1d1c5eb892083fb015c3e8833481231be4048418f8eea0ac207cc0e901ce082a00cc18f01f200647c292af0f5a1e8c02b83770e59063e00c94df01f20064013801d01ae4abc7f286250f52001c00a80611002063c4ac8551037e51420c7c18f0326269a0c7c30b075903e600c8f8501ae07f496580191f0a07f4114801d012e03e40639351008e063c421824e831f00647c2822901ae00743ed82e3230a1f6412b818f297d03e601381bf017a03e2127c01922e610d20fec0191f0a035c0fe9451012e07f412780191f0a035c673801c849f025c00c8f8503fa02f4013822501ae00740df820b02ba513c2ec8ce483fb07f412780191f0a035c142870916d6093c00c8f8501ae085c1719173086d0a1600c8f8501ae07f45b5801907da07f41a78057190e093c0e1801d232224843ba877b114e0cd20fec24f004e00742429351050a107c314800703f9107e00c824f26a2025c0638049050a321c02b801d090a070c1f683c9249a107ca5f825725661c3c19a877b29620b1472d90f3084e453220fc01d049e0f249268019190e015c9a88097018e01240238285090a070c1f68437082a0074945870f066a1deca5882c512e209ec13e8e62850b0074242809700323e1406b82850f9624fc4c242858032007464382650bb25162127c285003a0f3c1ce82a7055200640e18f8501ae0fb401380eb05ce08b438684c700ae1f4409b841f232245bc12789210eb200ba386c0191f0a035c14283ed069e10d48b9871505c510d621b8257297d0d3e0e18387121e46440db4285803a0f3c1ce839b054e00647c280d7018e4d4402480470e1a10d4074820b050a0ddc1e9428582c200647c28057190e0d3c19a87d1096e0a14a5f443580323e1406b81e5086a094426380570fa20cd4387843b17dd1c3600c8f8501ae1c341718715190d1c3600c917304ae250ca5f47098e0a0ddc63c46298f96168a2a5c377068e1f44116820a886b107421a94be883f009c19a82e30e1a18a413243ed803a107c00c86a107923e14a2b821707da173c45d8b7487db00741e49331002e494c012801f249a107c3b9877d0a960f343bc821716ea0cd41f68265069a0c0c3878709065a13b428481de917701d445d493f87da0992452d3172719206e1a483348f1713fc403476f900e140c87d470b86fe26e2334ca0d0e1617920c0c5031ddd006600c8181004e00741938669064224fc95782df05c2094c4dd400181be000239dd23f1b751a360f888a489230124a4c42c9897a148a0fec4911001060600e81fd004e0064190893f04960c9c3c5818102f600741e6919306420b2231bc5a506c7043492a42c98e621b1c23e4181803a0064190829b05aa009c334824b064e060496590d10e75060600e801906420a6c16a81fd0cd206041e6863716d50ac63bd833483030ac40fe8181003a00641908731049a009c14d82610d4e24fc33482c90ef610dc19a85a50edd0b2600e83270a210606158801d00320c84398922f03fa0f3412589a709de0934013829b04c21a9c12f8253127e19a418d83270f160b243d0863705ce03bc08a848710a631d42f28a0d2516060423e849510361a2c0588ef71da23a847388dbf1dea00d41b1436f86de48fc6d7447d9d560dbe165908e830306044a6847c856307f400c824d004e0074190829b04c21a9c129893f0cd20ebc158877b066a1a344c985a50e621c4428d825706dd264e00c81fd049a009c00e832105360984353866905620b5412f83cd0792092c9b8863701d608b42c8468d83fa00641268027003a0c8414d82610d4e19a4158877b066a097c1e483cd127e1a342d28731086e1dbe28d87108dcf1dbc7a246ad9cd239c422e8e6a8d1b48bc12593710b210ac60fe8019049a009c00e83210536098435383c9249a0f3449f8669064e1e2c3bf87cb0f9a18dc0778921090e06044a682b08c6f092c60742c98496269c12680270dc617941558853022a2b2c17341fd803a0064013866906420a6c130825f05aa07f431b893f064e05ec1644637849a0c6c19380270c6e525407582e728a208b41e782a9054e1794429811509b6138c2c94637849643448f941fd803a0064190832702f6007400c8321004e24fc0fe829b0593094c4d841fd803a0064190829b05aa097c1308027049a19a418d832703fa525407582e728a208b41e782a9054e1794429811518f616920fec01d00320c8414d825f04c207f4013893f049a19a4125832721a2214c39d82c9003a0c843984521873618da164c01d064e144416a801d06360c9c164822d021a32744c942c9803a121401387d1066a0b2412b92b30a42283428d85e5022a0aa431bc1bf079d0b264d582c883fb007400c83210e62007400c80270cd2)))) (q (q (ReplayFast.packedGroup 6 0x102601c8408843b0d9c10e477b877632421a9c3531051013e003804e88a7418c83c845321011dbe3cd90f31dda11ac89b433b86762cea3acd0ef21ea140479a47518a1a14442c184ec8e9b1f4c44683f0850b07fc88d8ee108be438a0ffc28503fd1a46a10869089eb13d43c590ec8e5b0d4c44d46d5a0e2383c02a908f20c6383c7c690710bf6106c36a47199f1a31c4831470b88ba41ea087c10f04151b8e01380d28cd3525492b464388c60a22134d0bd1f36387c13490aa8c330e8419744c78ad6131a309d0fb0ede43ac40344b38b524d542594611821a1b6a259c4b30ace15a459b45df84f63f4a263c7bb23ae498a0ffc1ff21b6131a2ddc3af1281169633483348b2b2e0c5f5455195862b244108a9c81430284226454b817602f4017452185d62f6a08cc52105d60462290d4b70231142e51a830c89cf383c13d8f8c89af2f2c1b4c3c11ec50d761b4835d1565134e58683c117f913061d98ba888df083c96a445595920ed455a4413a23e2fda1ecc12f027600ba1e9cac907822a721b7cbbb07822bfa1b5c135025600ba19dc36b06d22b1a18dcaab06be2d3a186cf63176904665fb8ac317ea2f6c08c8b0885d748f4723420d8be208320ffd0e321b63b220aec4d30fb102960ff80a502b90b2e0c8867e85930ec41de836d15410b161d883bd162d0abe2298eda850b11bc22a84671d85018e0318157082509de082810d0a1909960ae86a5070d083613b861280af0ef402b41fd80aa014c7f341858cee0cd20a2cb77133d03dea508465213902fe72d914d1f9e09a488a40b38c3a1c4202bc3b1077e2c8a00ec0d328a100664e48ade800f001ca6f80f7003202cc301801d051e0e144ce401d81ee02cc0038019003a061402b865317ce02fc2ef828d064e23d416e40bf8032194c07b8007003a3d9c05f84bd1a1e0a4c53a8c9d1085015e0c280f700ae1c2c17040f780320514329805703fa001c00e898b030a0b8416f80d9051e09743638a5319a203da0a2c185003202cc301820d051e0512106c00717ce07f41498c9d000e0b220fec185016600641468603028906160598967003104560a493cb26e503de80282af0f0902e6102869905c502ce05980071f0902ce059916f017204541c28759003902ce00e80b9022a0f640e680b2817f009c1468049017e1e2407b411581720e040c2811522dd0616003898b003a006405c8007022a193c01382c519a243443d186b104d50456003811503fa262a08ac01d00320a3405c83270ca6001c05f81d31316001c0c284c114ea145a05cc11506fe02e408a801d0eb245ba05cc0b9022a08ac02b8007003200748688cd102ee0814171828f02f5045608a8007131645bc0fec01d06420b2a08ac01d000e015c8688cd10172006408a81fd051e0b8c16f81fb040a036c00e8485000e00641068265085e190c8c89419018a3d9c48a922b0f42149c00384e729610996003801d1ece16ea106c0070032517c3968be683fb001c162898a822b0a3402481148173006405c829122de015c00c80b9051e0b8c06c820503f600740038cd102ee006400380b905222a644c58373000e0c3208ad49905bd02e608a80b922dd045602b8007003a04548688cd102f5045605c8293000e094c12e86108173006400e832700ae0a3417188f5000e262c05c800706762a6400c801d064e015c14682e311ea262c06c82df1932036c10287db004e0ebc02480bf0ef60c6c1e383cd02b2045469781fd0fa20bac36385a50bb243343888c9b151d070e281850a81730a141b740b3818a001e00c873b000d00463019269190d001e05980070022006400e82e701ae070c8b780290642483418d91910f2e005430c862481670064008879900ae001c64680290385001e003822904ca0064008801d0706015c3cc8c87255e34bc34c848507360e6405c40a983ca05da003c0190e76007400c801104ca02a400380b3042e4abc24283e08167015c3cc92af21a25162054cffd01ae0832003d3511ffa035c13280190022480c00e83cf062a0c8c05983890e4e0ddc61d82e30f52001c40088bb0dc62e2c05440b381ae015c6438387255e0d2424285210a960cd2054c0a909ae1652054c0b30152154472d827b1f9d0b5e3a8874d0c99099606b8011004e006400e8265041b089405d81bf017a08341718fe5000e2182132c2650cda4fe400c426581ae004400c920311ee03a49a88f790032480c00e8485012e11fc467862105ae09941e986290e3123de00c80112406094447b8b1f206123de9a881e500320044901801d090a025c063804711ee188416b826507a618a463f861887a7006400e879907a60ab247bc01101ae0064901801d119f0f4c82d420d8c42017410648bb800e233a459c0d32535229e3e087b719511c862fe860114863f6a008c01106fe0044589801106fe0044114801d114e0c9c149825f01ae11fc39092ae914f05ec00848439df20abc6fc4759864e05ea008c01900221cee301897e8e1b36ec4b68ece812b180c4b24011802200648b780d7051a2ce45b5865300ad004600c87590ca6035c00e870d045a1f3c92e81d315964d443bd873b00220e0400e801903a62b2c9a8877b0c92194c14982c504ba011c04a867f159e033a386c0190eb2194c25c80190eb2194c3278027293e2b2c9a8877b0e1a00441c0949f058a) (ReplayFast.packedGroup 6 0x1ece24182e08e3f034c96545bf8e3e3ec2246d33f0b7d118e2318a87091a2a223c2c7850f761f1465547a398e2438232fc7a30cbd156e99f85ff04924ecc2ad4645821619122d7c7a10b5d16962d28524838f1f6c3d984f708be3a1a0dec1c7037a082a373c6e71bc11f6e3d9845f1cfd1c7e38f8e868f673ee427b8fc088b3437422c8eca8f2744cc89c84fd21c117d618285ff0bea43fa279c7d9267e50a412485f50b0113c666784f109fa13ca278c4f121e91b76a378113074e0e9436e8efa8e6743dc778845f2255008600a80208e3f117c7e045a58f4e1eb42d2470b9d023ea422f8fba89e713cc874470182260cba373caed1c691b5e22f847722591a4e062813b038a258a257c4af0d2511e69128e3708f236ca35dc3b707863062352c677074223f43224413853200421dfc3bf08251a6e53380ad16110efe1df83bd16950396353878081c722fc07180e51b61026e04d87b28b1f0ef42c7436fa3723aaa169c2d306dd1936003871c8c830d7c60544c79c1e131c831463f84ce004230dc4270c35146638085188c7b2a74314c35f15f918969ff8a408bc7178c561458f877e2aa203ec07d0b1d178e1af8b928903120455b45d995fe0eec5cd44e988ee38ca273cdcb0a0639720c0c1811cdd136671880df1d8d07ce10d81f2898f106c8384185830a34ba257d1d507dd029610280a486af0efc1ab44338656042c4294421918e20da1abc3b114e506de1ab81b708e61c2a1abd0692126116c83e433b89b2368a19cc3ef0dae25d218dc0491d090b0e286851d0e3d0a062c38786836f4194230905e8127024c060415386524fbc198405ba0c6060c7c6401180221cc40a983531169004600883530cba016a0a9c1b70586016c008c011045605f40a989b92452237c7c288b70502189202dc011000e016c3e786e724721ccc18d870309d2204c7b5405b800e0cec02d42c3836e00441ab843a836f00441a9865d06ca06dc91489b9045605f446f815318760b8a0dbc3530cba004400381b705860c6a0dbc01106a619743e78f8524ba08b41b285d9116e20246468339036e00541ea805c8817119483b435380220d4c1abc4b71f090d4e00882511f0902ae05580b1015e292a055cb2d015629ea19cc2c318750a5692082838f9a1a820aacc9d06ad018e031843680230a0c00892291f0a1fbc11481550c810a0e0088f85050308ec4dc817b25961fbc02380970d4901de11d8047012e1a94210401180221cc4008800706760ae48468b4d00ee0a0490087db12fe1102140c00700220cec5a68b6316be2d84846863f1556086c70782f71f1a1944028908d15161f14831892f0502128c2b28b570d7638fa03bc00716be2d8452884af097e420202dce0f211a418c213863c8023016c008840b06ca4abc7c240118022016e02d8f8500ee181432c8621116d01de02d8f850cba18b4003827916be2aac5b0869b009e22dc310865919ee0ae418d83d10c522d945aa8687052a1e4c263405b80b6480c7c2804f12b6202202dc05b085e18b40038279131a2d7c5558b611f0a037436a8b5516ae0ce4027868716ca0cec18d88b10c51016e003805b240603bc496405b88661054003807704f2263455582831f0a03bc0f2831b0bc62e74032864d06a6016c02385168507001c20a833b00ed09e627382790506139a496c76f1a96297234dcb5316be12a45b0464788ee38c203bcf8d20c601dc57644ada47624b2205c3650c0608ec34d86710c8d0d5e256840b1b06189c1ab45198e061042211c51912aa39642118e3092ab10a421290f0929b1174891492f9f1a418c7c78b668e3f1434288851b12f51c3e1df83b115a91a6e32e85d90d35133e2678adc8d1304fc38744cf8d122b8213cc2791bb9123e30f865888db0e9c1d482a712a90a1649784cf0509118e253848e850b11b487c84711d9107fe0ff8285129a118a34ec71f0669191e30186470d390abe23582ae85830b045f083c11609259e4b38ec9035a39a24b3c1af03523cda4a6c47516e122de0278b38839307240df820a900f010c950448b89162f42087c02f0217042c087461386ba1a8227ac613100e140427a46e78f9e22da31ecb53177218f45db46ad8d5a1b9c23284771e5d19ce339867507c21e622cfcc3f0a21126e339859e8933126424d44df89be2caa231cec508c6435a24cca7914fe126462948f5891223d249fd0e5129a44722d1c5a3127d2596013835492b3001c7b5469b92b21a6a4b0d0b71dc206a47a5495b93464aba4acc7cb04d5253622f8ee2928701f4a18493b809e4aba1aec2170d9d0c6e1ae831a8bb317642e88658922b464495743538e0a31d41a946198cee326430c82ac921f312c878449b94fa314424d8c6691ef2f1c7b78bc491eb272c61641758bb605d2467c20105c113c62789144917742845768f9a916b180c32c85d927f1229e99892ae913743845768fc290c32004171434b86960cb2421c5110a1a15ec276482991a22bb43ac4809800e3cac5e347db978e2d5431e8bc88047449401190f086e32bd41b847d98fb21f6c7d584631cf11f6e22d845f1d051f6673d8fa508ea3ef23d2c0e70f4908763db821c83ff121c0ff479b808620222eac7c30ba91e5e3e18cbe8dbf1b7c45a478b8a062ffa3c4c007277d1d2e013874a85f3001c17c47858f7e229a0cdc0d90335)) (q (ReplayFast.packedGroup 6 0x205403e412b8dc606f2054c02702ee03bc0548047025622ca054c177045202a20bbc38302ee05ec023804f181d0b4e51a82d30a431d24208c7cd0f010e0e589817782ee30441c1440d8c4610421c1c8f901ce05dc1bf822907064d442c082292746103412b8007115a2d4a1c1c229046e0c9402488e3012e24ea0bbc37f0a420e0c3c7837502ee4d4461d88b68b0305c4108820a82ef08a40bb427b96e609ec1a1452186fe10dc1ba9173116d0e8e01388e286870d0c35142ed8e66200c2c0422f96da0bb45a94185845e0e8c0c24091975e2e1c5dc8aff01222eea0bfc72102fd12ce1798bc685d7148425982eb17891cb658183b3173d1b9e5c98bf503c62ed45f9863b17e9027e04f810b073e265a363c7f90d8e43fc2fb90fc8d8f17bc2f8910085d30ba487846bb88464edc29145d9946a495c169454388e61d1a1dcc5430d762ca41dc8b148a8717645dd40a18a86028207bc0f70fa915162fe948a85334acc14c410997d604245e2448ba7364934156874f0a8911165bd844509162fca360c56111751aae2348dbe8d5339942398e6080b338dc02c8e2a8d4f11cc22e8f408d4738dc71584651b651a0e0278ae28c3713d42f6458b851e211a26fc58b1f0a0e0400c83230d420f3426f80190efa10540038a8f059220a43ac88d10ae622fa26fcf850d420e0400c832309bd162e7c28381064200622b8c58b15710bae175857117ed17b63d18abc8b172f245c48d6b1789149e5b2890b16bd137e28884978efa006222ccf6317b509f6003827c855f0f6c1ee90ca850f0abc49f4173840a2e72049c173008e05c4099809281ff03fc75e427d850e1f6413e8732855f0abc22c40ff9d3e3a5c77380ff1dad12264a4894688f7122423d446d8f9a247a21fc02710c110c615e890087fb16a43c2433b8b060cea0adc15b09bd08f611e895c82231054088424f8ee6093a1d5c5ed0755057e0af8496859b00e430d42c7861611b2162c6a90d56205a0d7c847053503862178526814b34945fd404d865e01344af406d87622c6a031c2e312de080492b403d807a1a0a016c1af12c1006600c8f850d424fcc4a5802706fe05ec09a812b005a12fc21d860328ae1c7a016c7cd24ca2b643b8806280333e1401682cd01c20c7c12583250b1600643f48007018a181ca2b86a3139a19bc350806d0f9a16e42a784b107fa1c74415406d894a255a00cc2cd005a03842c580c50c0e0c7ca2b86a3139a19bc192824b27e6252c35080270d8201b40528431058e10fc0ff8019058a415a163c0c50eaa1b1c1634431814a1c7484040a5814a47141a8828d0861162e303831f28ae273433786a112964aec09e8b8324be01b4003895681c3001c350858b0e5a0b34353802d08ae077c435894b24be03141338755082a03843f2458b8b16099c01684150dcd162e35380c504ce00b4166894b082a001c252858b21c2226c69c8bd28d4f099c01686a1082a4aec35386e7800e12943c986e68d4f0b3409d802d0d424aec133894b082a10fc003858b894a1e543734561858a288a1fec60707f912c65808a2317922ae42998bbe85fb2e045e342c99616071e17b8a4882131584584402d9f0a0b34016860328ae071c125828d0211071e35082cd005a009c4a591b512a203149f9860304ce1d5420a84bf0e5a1b040e3414d815a2982016c2cd27e6252c3508027097e1f34396802d0c0e0c7c4e6832528ae1a9c36091830f06497c2c582c918260ff4062889d00321c74057814c805b12fc3a580c50d421cb4a3882cd04ce1d544a58415025a0a5c129802d038f497c547800701c303842588a5c81c303843ed8c5f21b100b63e6891f0b0e1d2400380c5005a2e245e48ab91446087a070c1c701c20bf23a5c9510d410b367c282cd0e960ad6303828b011a0ad23a5c32f0d42220439684930e951f963f28a6091030b3425f883f12e61eb241fc28f08751a9635283348fcb0bdc5ee47ad809e0b7a252c4a511ed0d4e53382f717e50b361a993f3004e1a8419886070d4e0cac16687cd123e1cb43a5c11312690b26062874b136a2bec05582c91d551d2e64b82f715210b36198860728ae252c16684bf00da241c54c42cd851a1d2a163d07f210e41dc83082cd1d51018e03191e5107e0b1a3d1cbdb171a35ac5ef43fd84ba0d4410283fc8e5b1f342be87e4894b1cb47b784a514d11cb653384a717e516fe5cb8ac723462fd217ec5bf18e20bf4627471f890620041704263826e098c3d6872c8407080c21d46c983360c4a031c22b00c605f2360c7cd0d4e247a0d7c1af0d9117d63e686c0860b17d41828fb10be23eb2373c7a31f85190e9e482428bbf3814284d0490836412a276c7cd24b905de1738177025604d438f44638a121b9c27640db97de036c20643118e960c442ef445b88c632742e78eae835f06b40d78e6c85132204144864308b636ca440c27b0fb11b9e4408510896313640c184b11bb9177e24182dc850f177c143827d1bbd177e2ef86e691eb094c08f42cb82760b2a46fc4e519e11d4613b8750917f3d545e6914a916b3e6c57a90a0906f00e40218dc08fdf0ddc8b940e1989e117c07091208fb71364627845f01be390a23dc47b11ea128c551449982e605c41054463993a1d2c5f182dc80db1264036846283ab08040fd81d482130b7c3a582dd0f5a1ea424181070211) (q (ReplayFast.packedGroup 6 0xe04129825d15fa052419b93dd0801057e36880fb0565013602682c8822301fc1cf404d80fe2c240888aff02be01fc5848b0b0f8a533c46e886505e62be41d18b0d00fe2c2458587c5009e25f406b8b3904ba098457e8629029232942008355022e193c0268c78822301fc585804f073e0bcc57c83bf1672094c12e8110877f2c2c1798af902ca194c1df87090c790efe03f8b0904362c2c3e285b305e62be432987cb11ba2194027897d01ae268457e8149194a1a7203fc2c9161601fc1d8c2f315f101fe03f8b0702960594027922f1672097457f825315fa18f437e939110d223249ba8b0280ff0ec41df8b0d07ce29243e784150e06013c19a88b7193a01fc9cc86990e550f9e17b8b0a877f0e8c1d8caff16160bdc9178a4887472c2c31d8b0b0f7e013c17b82f314922be459c825304ba24c457e439f96122c042518b0a86e3086c1f3816c8627088410c8ada860f17fc3214305815215e45ca42c385864d5a17cd0631f1a18fc5b34299a76e0a62176c5f710b6216442b91d30b9a245c34782e98c5e1ba2161c2c3238643ca162c04f05c10b0e23a84731dd9076e30f842f081d057608c842317cd034ea5180d282630dfc7c2412b953a2c2457e8d6b1619046626f84bc821309bc26140d38a4e2d5205fc0a916c62aac57c8b5f0fc60ecc5a8949526f10246027881b190d002e1c0800a80631e8463e400b85d202fc0778313004e02fc005801d825e04ec00e402397ba18ec5ef400b800e002c1898319017e02a401181df0d42085ca4a9379114d008e00584870626009c05f8131027e034c01886a1042e1d54277832506320dcc08b826706b602a459c92af292a094c9bc8571249a02442a78023082a1c2c1b890f50ab64122011c37306b602a42c084d30b7e0c1c0114091a92a02a406e927305da13cc08888310212215417c86c5054a2e145d38ba3023e2ad2018c22d01d5002e1898323017e5254173800b001b08940ed812f027604aa005c313064a0a5c12980bf0646001ca4a848706320dcc08b826706b602a40488415096e15c40ae85ed009e04442b985bf02321e1c9bc8591060a002c48a854680171f0c054893701ba1fa429d803101ee0b0c5b9853f068609041d889bd137e002c006805500a21b9441682c51c7d04661df811882bb0b9c1928297064605743c394430a0e14942c5415d864a182409f81310152001c1b9829704a6121c25b857105ce009c3e8815d0a0e4a3c2c5868918ea16920aec9212322041602787b281230c4c192829704a602fc1918007292a121c18c8373022e0d6c054815d01221e1c9bc854f096229542c0850b020a16fa183c63b137d02460038297032e02420aed495004e02a4098813f01a603ac11685710b0217641df93791642041618389be817f0ba4082409f813e02fc5d54105820a0c4c013815d044a0e7a0aec313008e05743508217181d05761d18313042204141928027008e02a40f2839f091208940f780c71596025c1f6860908724abc0ae871e87db3de414b825306e6116c20e84d287470c4c0828027045a0e7e02381e501e626dc1f641058626041445b80e703b20e0e12d86a0820b0ba418980e701d20414192831906e6009c02380a9052e08440ec805d005e152c33f81df0c124abc4d2871e86270134174c28f116d0b4e23090d882bf2bfc2548b0a8223001c0548b0b161a2bf454e811f161102fe5db84a31769027e04f849d093e2fca04fcbc509522f1a026c3a3052e0134088825304a20e041b98007107e134a026c3a30706085c169838106e6027c05f84bb052e31244a58253065e009c24380a901ae097c95784cf0d920c4c026839f01d203e4210815f0c26144495882e8899f009418493308977027c25c42e98e020ba21c1c6a1017d0b4e05f86a10ef20b4ca4a83a3052e094c336812d23ce027c24380a907020f2410b92af249a0ab493980250a221b6c174c0070a1d0b4e05f82d30d41027e1d1829704be12dc64e80bf05d2035c116948f025a1a843e680a9065e085c0858645255e4a2404f84210d4a11b407c851f19e2001c12b8bae85d302fc350877909750b4e1e4821702464aba161c3430fba2dca114c0a926b202a426740bf87460a5c12985eb06e60e0405f80650c5609a4114832f251603a407384870152001c02792af013e03e428e8cf10a1a17b2114c0650c5609a407480e704a608e4243928b086a0ebc0548007009e08a416185ed121e0ba435f8c5485870b0c28683830a2109a625b840e817f17ac1d180bf04d2001c1c0837307460a5c129843704ae134a134c4b701d2039c197810b052e08e406e825f0a96095c16982688a1f143c30d40bf890e0e8c14b82530aa20dcc1c0835b075e160413380be8aa30e041b983a301520a5c1298007075e12dc12b8bb9170e087c55b44858f52121495744d381522e1c5dc8bb5156e047c5db43bf8aa2134c1df8d6b1c762bf22f5c3a3052e0dcc1c0948f045a17aa2c0c0070b0117ae12984870bd50e0e1c1818e8bd702a4003804f12b615c205fc41501ba001c05f82288b033d8c37340bf817e382c84b86bf0ca2015488943b18e5a0ef41d88b18821315b4084451b8a2226042f58750841b00d410643a3851622da1c1c51b0c4e1b64388422981522b145f987e317f105de27e8f4a815323e405480bb017a08a409983a280fb) (ReplayFast.packedGroup 6 0x2d944e88bfb10f219f4318400f8da21d942fb80c31e5e3c3480c838b001e0bc447f891705d2342a061c45d1e1e199c00788ff0d7e342a002c0c30a9e017c1928f5b08121d9400385f7062e00141d38167096a103c4828f19112a4bec6e1416799d63c2c78780031e190016024831701c60f545e585d126f234ba001c3db0da208d43b285f70cca4f0417688a111fe240c306860f231a23c437686e909ee1c5c31a862f0c660ce40018005088e30d41c681672749103e3b285f70cce12d447f800fa30e215c00743a79e3e3d0c78b838b1089079e212890882ef0a44901400f8da2003a061c32100be0c9420480070185038e248800b2401030e33d87871eb61d940718bca80bf0c947ad84090eca19ec1908317081e102c21081e700be1e1c21684f50dba05dc36180c282ef05dc79840c398de309c1c5841c80bf0e9c04c804900be002c061405f80be4f3220cc04925010e9e18b83210816026422883a703ce108420783251eb610243b280070866199c218838b08323d1c79984690d86306a20ccf5b0bee106441e86c32786216a219cf5b1e1a3c44789846909ee2efa0f3c3251eb6108436883170642102c20784090eca17dc0f3843308621bb448b88bd063e3c4ca13852b23fd10ce19283210812103c18b840b08420e940f3cf5b0eca19ec3c3842d09ea1b742198f371e1a0e2c60e85650ae615646118b2303ce3082219c4fd1ea910b63b2843118ba107678a84731e19103e2778409064a3d6c19083170816103c21084311e2e0a44339841c88430c9418b8f1c883b167c8e0440f862e0c947ad8409000e1afc78e84ef0eca1b44207866123b9103e2fb86910dd9102e33c89431a5d102619283211e51100e376929512210fb670a82bd1be90f9e892845d21e10f4e2c685850225023e07d86d1011d08a611480a926bd062e3a0818a80df157403741058bd20412163c653058d01de0548076829b159c0a642af87be0aba1e5c43306610b2e09982ca867317bc19c42c9844a10d20ecc0e703b108ee11d8654822b0d9c08a41058bb60412163c3850e6108be2c783d2840f2aac0548a50831315bc3e281890e7a081c361876c83cb08b42bd8be8829b086c2ee4123877e19c49fc94570846181c16486a101520b6c07781e5058e023409184890e92053411787cb0e2a168a1dfc01d28ad09ce45787d6845f09cc11742fd800e0bf21dcc7c70f7a31ba1d8c32d192a4f1a1d2c4ef19e20c7e9e6853b0bc202742758da50219085e30282168013109c2f98008816f11dc05b40099af6002420441c588ba02da0dbc3e10021021e0db8477010d0096337853b24b6253c01284eb0db6174c3bb93c4837702b41d98a58820b1c1c346405d818a06ec0e2812f063e0c9c01380471152017423f810487470d5c536430f8e1e115202ec05d061e171436f439f839e1e1a05bc039016d062e0c5853886234a942ca4309835a13fc173c043024e489c1f9400d93665254173800c822308b4088925c86074a449d842cd8e7625fc164c01d08750b1e005829c856f17f437642b3803a25fa0a2c145210a102c7544163918e0cb204dc16301350a26268857b273509f6072884084cb0cc4194804701da073c05489c08497140c412417988ee05e210bc28d0b95021e1f78087112108464dc82e2840314eca1840b7884e1afc2f78007059a171c2574087810e21243fd91d3248e02dc1dd84b483ab43d4213914e838f4ee41c5884b10f60f120dbc043007e39ca0b7c94d2291039601387cb0c92193c072414d9c9a0e1a0a3c14711bd04260db88131855038e64786a71e6e118479740d59e36117478c40c98efe03243a2874310a1032691c877e812305345df401d803a046404840bf82a60ca418483a10fcd02463018607011900763018607011a1a8400588b70122007405f830301aa4d445b540bf8122085c36784ed09710246048801d0c0e180c2e88437001602fc45b917306920d7205fc8b7015216bc694800b070e12dc20a8217090e0d049478aeb04b632343d28007017e09f414484b28123181c3018487075e479c3b9877924ba0d6c0488381115a001c58840918152002c0488386803b1a84071801d0191038e07180c90c0e180c2eb86a1017a02ec046810904220adc2d78d290016099407c410981921a8407183cb024624ea071c0c90c0e180c2e780e3038203e4046800b218e22da071c0c90d4200760718c070bae0072071c0c9044a5242064c0c909be0422064c6a10c061cc495284c3079a0062046c29d002101be0c491f8805b00440e3812b0c0e0c9418b8119051626a4064801509be0c0c64e802d085a0b8410081d5074a01bc20e83b9193a107400380e314b501be14588aa805b04ac04682e10d9e0754003807f1b5600b4037843d0f9a05ba046c6070119071e30381c7011a25ba0e3c1c704963e120e3c60728ae0c42095c607004e4aac02486a10256048c33880970e920f240e384030185071e12f8261058e1792095c0490c0e096ca0c808d0f65044629e861080ff01fc54e80a9059101fe58581c702220acc1cf807f02ca013c59c825304ba04aa159c2b315fe0e7c32987b0873f0ec458542b396160ec4159835b02ca013c1d1863d161a0cde382932a85670b2403f8b09009a2c3c3dd8b0b0952533c472888911ba219410d804f07461fac5868b39075e))))) (q (q (q (ReplayFast.packedGroup 6 0xc8418b835b035601647138cb703c23854281805f053e02146d8840b094238640d1845d05cd0216281804307b61b4407d84770186246c0e182e70ebe1d5c4468893041e069442b88f1287a521c9d8814925d21be4439887510e221940fa88ed067a0214331825480bf0c8402c8e150356389c001804300e61b44475850307b600140f08cb701f608d41ad8df30cce017c8d981c305ce2234449820f230e215c40b88f1287a521c376814907260e443af808f057e06d2047c6fb103a206443288e70c2a0cf202fc1ab064201646f9866701c638547138003008601cc36888eb1c4200140f0831708d211dc22e8e1b1b623864024808f1c3a4a047138e150a060f6c36882350346072c0e0805f1132201445e8817099a182c28983fb069e385a047c04900b20c8470a81ab1c4e000c02180730da223ac7108325046e0ce49404059864a0c8400180730356016472e86d10bee1d9404780430a061e2c218803b056e068c6d6891d009222547fd92811bed023e36880fb1bea0fb4218838b011e140456b94611c5638cc29d91ff1b6501660d5800300e603ec0028321062e0c9407e82b10bee1d94184878b00b238cc0ee82b48613068c2508daa856338e473086a90bf20c2207ece5d035601cc00186d10bee1d9407e89170dda140c71840fd835601cc002800310ae22f4a43838902ce03f46d98bb1056238ba07ec7650da2140c15b80c30f1624641db91d3278236d4a1882010a5603f46dc41ab80e6001400183211cca389471b838d1bfe06ac3c588990ece20148d38e5f10ae22f4449948723660e240b383432862080429580fd1ca50e360028e65000638dc28180730da20c84712838b024e521c6df885f10ae0124405891711320adc0d183c3011e4a0472441ab834606a42508dbe81c7001472d83211c3e105403980050006038c72e86d10bee1d9417481ab1b6606a4168803b038e14046fa8e33056308041a180891c5506ae00184151cba01cc368876505d20c840d581a305610ba60218503007d0ac62508df507da023c20c8e2a835739743b280e3082a01cc00183210f3601640d58df507da08c61c582f08357012411b8177012e124425083d50396035c15840598eca17dc039800500060c8418b8e330a0210c46fa81770816016417440e380e6000c72e8e5109f62ec45d984311b76245c6fd885701c6025ca4385d128cd00ee01d81a902bd059e3d580e280e70c5c702831700e608c41488605082a123c284407380e60c5c824408b80aa185c138825880e70c5c190904300060c5c8298503006a0e342fb83f1111a01cc44891d3112623c48c5823105221d9401f85c9011610140b392031d39059e23b81668117000c18b9053071a1d9437787130462181414881aa80e70c5c0018231052201cc04581a924063a7a039c003006a0e34118862d062e414c190835b208617dc281807307e2225c40691b10eca1bbc37b938d1186248c3e18722871b0c5c002905084630c5c0029051062e413c18b82311c090ce60e580990a764f3418f809d0bc2146a118c3172092109c18b90530006140c01a85f707e2223c42e808b0eca100c0c3c5c927bd022e18b8321208501463cd8c3d041e215ca438187287a1b4407d823500860f6c19c83970cce205c02882310c1a466a028c05101161f4a19cc6f9029203ec11a804307b621cc43a8871124a07d447690212902183435a86630d5d0bc63c6948685db215ca43408985a21994044921f25fe15fa145c28b22e5051e281814682cf0b440b342b58a020ad43b1815f20823a6c168807e85d31e2c0af86d1006a1bb471b8e2b1c6a246433291d30f110ad601d8035008636ca043c5f9010d08c646a892b204107862fb85fd214905d63ac89c509fe452a0b3c7650bee155a093c1a9007603ec368838b2436049a0a3c5fd01f61b44a1a40d5a09243d486c808f2039031e87982bd2039017e7138e150f36380a01fc5450d0900ce2f8803280070c9400180051eb100ce3b384fd0805001615a8005005b048c49d4005864200b2001c3251eb617dc00384090eca000c002805f006611dc01f88eb0186031c34a89051206225447883ef0dd2105438981470522181432d8a8101a9051e1928f5b00be00cc23b84090eca001c0638695120a225400280c3121e4bec6e540c7864a19ec0f083251eb6017c2048765000a00cc061803f11d611dc00185f70522181406383ef112623c4374871302ea195c06ac61d0c3e13bc7ad8f4f1eaa14ec0a340c7882a196430f87b8818717dc37692951235017e1928f34800b0c947ad83170009000e1928f5b062e000c002c6d11e39000e192867b000a1ab47ad84090eca001c2fb80030dda247448c889523a61a5c3328e6b12363cba001c32506423d6c33d84090eca001435680030a9e13f40ee878712ce2cda001c3251e7e0c9433d80050d5a3d6c2048765000e17dc3328697120a1ff40018e690112003c6e34003864a3d6c2fb84090eca19ec00286ad000e199434b890311e21ba438988ff231a110c8e983df062e0d6c019803f128a105402f8f1d0006310a02fc317064a0a44302865b24da182c4138231046a3c22019c325000a39ba007c0330b3100160bb805f00920c947ad84090eca001c2fb8317000a0f9c06a82350da2003c04b849101c6031c00585d1034634bc1c48815078a) (ReplayFast.packedGroup 6 0x78c5ef405989fe0162011c023175d01ce67e8b5e80af015c0394089815230347c2408784322a32042d46f019a4c64039c4c100fd00fe0428007010e0304027880901860cdc003808515722e240a480c3009e202404482fd178e023c03f80dd01ae2ce4107803f04a60d7c3f58883110e21944708ca527222f049cc8bc512662eac329807322d6135a061c007010a021e55c804f10122f2417e8bc71672094c12e8b89010e06e49178baa81830e0440440ab8fae026617d8066811f023c404800b05f9023e1d7800705fa022406e8561178e01fc01f87c707822f2c3a4884f010e48bc047408985fa021404c80890626089406b8809004e001c5e38ab9178a22dc5c487c504a6097c1af948f088a0b247d38bc081130bf404480991012035c0428007245e013c55c88b71712097c130835f04a208941348bbd17561f3c9cb893d20e218441fb80cf17810266404809184ba22da044c2fd010a022491792a50772023e4048007178e2ae45e48bab116e18ec129825d12622e22044c2fd010a202402783e5010f001c0278bc715722e245e28bc911ea2ce2042c0a905f901e61b5817a80e71f2c381800b0e5d01ae09180c480cf0cbc001832a80b313f47ad405188361bca01fc007005a297201dc0ab012201fa019c28d24050016002836d06c22b32002c64115d1000600087f1001d000e001803b00cd000e01d80330c0a0a44028803f0006016401a8073000a01ac28185fd286d01ae20a86590c3e266a01dc00300e6014401f87650da200ec28182b70f16245c42b83b3290d00ee001807300a200fc019832502ee17dc01d8ec68067000c02c805100e61b4401f806b0eca021403c8035010e00cc0028321062e0c94877808909de33c404781a303820264248816700fa458c3ae80d70f52044204cd01d018e08c2047c4a10832031c06a40898eca17dc218815f203a068c2504085807e01440358765006601cc3688003010a140c174878b0862068c2508222810f1d942fb8501035a057a042c03f00a201ac019807300060214a43885b10921d9400382f10346128480f866705410216019803f00e60e241c58167203d01ae019804900a201cc00280030d8e019c0358083010a521c42f880b15050216019807300a21b4401f8059000a000c1c4838b02ce40e4213807907761e6a035c0510006140c01f8059006a01cc07d8235000a0214043805300d6215ca1e948706660e2c044838902cd0226813828b1fb901ae2818035100a2234092806b0495021e1ed80fb046a1f4c3ef8805122e21640a3408587b6015420d874c80cf00148794033800a019c001807300b200fc02886c721e600cc0d480fb0a06201c1738127084e1b5c8c8903880671b4401a80fb1dea3b3428184270066201c1f88079034e22343b092c305d9019e00286c700e60144368803f00060c943b2803b03420ba4763403b8eca06a4168803b038e019c3c5817519e24364100901c80f3109c174406788ca022202fc9432499014687a800522a20164028841503aa22141488605091d01461ad83250642000c0398059007e014414885f901f6017c40381a924063bba02fc05f06b60c94190800300e6016401f8051006a03ec11a817519e20474042888d112e01e43ff903702ee0804777912905a2019a042c5f9121248840ce847722720214894405f864a000c0398059007e17e401a80fb16d205d4678805f2252080481b8079100a22340909221035244e4042c3a5030101e6333838b057a461c150405f800601cc07d85f916d20d6c192832100b200fc0288035033a225c4068121035205dc0c0405180a2310c0ba805f038a44a202fccf109de080481b86dd057a0e2c02f83a5010e3bba02fc43b227211a460b40518bf200d407d880707e2068c0d4888d111e453c777885710ba128481b838b030e0c0201fc3212182017c190800300e6016401f800503c24284368803501f6140c23b891b0186070c173888d11261d7c42b88f1287a521c9d8805107b6109c0359021089230c202fc005064242fa01fc321000a42fc190800300e6038c042805900f2017c08e808f02ee335c75a8eb7083600fa047c6050522187c217865880f3038c042829100be068c2fb80730006016401a80fb06420c9406580fd00f2187c217808e80f3215ca1e83330c0a00d407d8235018201e404c40fd81f61c4c9908303024901e601a80790fe64c849eb40cb900a4c8409240c19d6a254c75b40998092026203cc0dd24d219740fe841500f1026606093d30106026461d82af03fa1f4a042c085064242d2042c321000601cc02c805f019603f408e8085084a00fa07ec321000601cc07d805901c60a4430285f7006a0c9407e861f26420494405891d27621c4c101808e81fb105c61e90a081c70c84192932100e6000c02c8321010a14a4028cd4d007f17dc3688035007e092c370875f0eae2234028888e80bf017c33380850bee01cc368800300b208d419083db0a0622643cd8805101610542138817123a182c9d88713217a023e148930880bf17dc039800300b203ec190835b010a140c173845d00be349c8c88d42810b0c84850405f8bee1b4401a80fb046a0f6c281878b11321e6c8d582e70ebe1d5c40291a71016109c34088570b9a2474a4386fb2762432439186151246218c43788b880b3000c03980fb000a)) (q (ReplayFast.packedGroup 6 0x1972092c22d024a001413b8842824b13bc1b18cf08243063c00c40db81b600fa074c7a70e06103206ac3db07ba433a068c4b9014216dc104403594d6295c01a8a66819300dc52240bda2de03247408ddd1f523f3c7da80df017903260c18e3121e6136486785fb033102fe1a2834d052502ee01388008027004c9a640878026239a00cc7cb0191003606880bb079a328432f800d049a04ac8b380e8801b021c05d80d1079a197c2d7932b194200340138331065222a4097813b25120b8c170888b04c2097c05f85d300321b4a068d2a5001a12fc02780d101760f34043802701aa0cc409081cf02661f2c3bb932f000e00fc38e814482430cc419488a9027606f429682e305c2018412e80be81ab034400680bb079a035412680e3133203a6a2b82e081ab0124a0c812b0922120c4c782e081a316142e04087801a0344043858d151d021e0688087001a2652068c08700b2021c1e6806707a633c2043c0d1079a263c3c38087025e04ec01f87b31a7e00a2068c0bb07020344001800d09be02ec04a829681a3003426f80bb051e057205dcf85001b00341e6802d0f0d0036a4f800d03a602ec01380e71302070406a8061116d003607480d103a2003208fc38110810346068945081d30f344d940e3963a00fa068c3cd22cd021e0e6839e80b31d640ba80591ea900d652086f906ce05243e0821b01c629b407480d110222194492811f010e05b43eb833d0baa408413a807f00a600d436885010be206b437687e3123a10a481e40d191ba0344255411f86ce0524408886502da045c1e680aa81d30d9c0a494b725060dc41d788dd022e03a2071c6f906ce086c9bd882114c201fc09e80e314ca1554a5b9283075e2374074c8650155038e1b3882100fe086c37c937b14c206542c180e90a9236a407184c514c6229494140e980261be41b381490f82086c39b875314b20ed43f19157227e1d6ca19821f110621fc214881111ce05b435c820c81c7208403f8583032a15246d484c514c61e5c9c6876712f2232a068c5a9094901ce071807306e63e12039c0e9023a083c0b280e303460d6c003837306ee044406885690b5a07a446d91f5036601cc63982f30e7d01ce074835b01c60dcc08880d103d2083c2b4811d09de05942d688db23ea06cc1d788b7068224ec09181a30f0e019c0ef80728223001c0888b5e80e7153c071837301d205941bb893b0006047410781a306b603442d681e911b647d40d880a7292a39344df82ad00e61e6445640e981c6001c07480fb8152001c562804f05e60f9410340e986ea2902071c35b000e03a407180fb1f0a001c05482f3158903ee003835b01d2038c07d811185e62fca07dc00701a205241798b9481d303ec074800706b603440a4800b14ad03a608e820f009e001c5338b93070203a45fa410f94ce02a456140fb86fe001c0058a4081d32ce4129811481c7081c5af8b35169d01ce0d1835b000e0dcc1bb8c73040e2d7c45b8073076604740718341075e2d44053866881c71f1437a80d081b7038c06d406b977629b40388ac880872bc432540138026357c0878d8f08e600fa009cd5f0222004c6cd8cc3007201ac02180e903da361429d91fe81d3105420d84271ace047c6c9406b998600e40358d970026366c09284150836109c6b38d930c3e049c6c284f701f635c438d80e90241049e30f8acf010202a460884c30b6e05f2092cd9b03da361456780a901d904860508208823f076c05084b90b6e1da2021c06b1b36365c6818d710086140c07dc0fb237a3fea088ccdf021e357c23b803e821f365c035cd5f00d6043c66f845f007d043e6b880130cde007434f41098f9e23a2035c10900d60e0a084c6a127d2001c062859d0b360c42035c0070246166c1a9826f00d503f622e803e81f7117422140e38a860b4c87940db82de43ba063c4150183110417c40bd80aa05e2048c7af099501b6099817b006702a40984005800a001c5ee82f316b1008e1649450800b009c00280ef004e00cc0548023126e0014036800b0122094c12e8007009e2f7455e8bdb017a2e3495787eb023e048c4438bdf1ba623843298933175d024600580d705ba1284063402384a200160548091018201b4019800b000a035c0548007116e2f7403f8abd0426094c12e87eb00462e34441814910ca32949cc40c180da121c06d80a9012302440604005890e02a4917800b01b6024400240db831a1162002c9270009030600380bd971a0d7c55e403381ae02a411280fb0182514400580bd20b6097412f82c90a96064433f810b065a00cc0d740c1916e097c12e80e301f6089403680d70152514400580bb0392074c24281cd0592152c0df88c701b604342a4844f1e464a94350832d0066042406094d5255e0a7c00380fd17422f6441d818a81fb001c01f8be10abe2f62071c0d7116e097c07140fb81ae064c07d825f078e066c06a40fb878e035c16e8b390d621acc0c9800b06b211f2036c8b7075e035c129825d04be01b4071c0e301765142071c22507b2002c1e540d5844a0f6446b810f00cd01b61d780a9058201b43a480d5077a2f745c68abd04b6048c427841117be047c5ed40d5800e01fa036cafb077a01b2066c921007d032e220803e818f035c59c847d05b9030e005865c81830d6c002825d06fa442c21f408f842601fa011cb8d0046) (q (ReplayFast.packedGroup 6 0x193416680250d7a02a40048155000e095c50b402580121df434f86030c0e0d740128329069a104a012c0a90c99003e0548ac515720b6455d40099c1e418c012908f0012464407e90788013013c0178009211a003c10b82de804b00bc0958024801f00bc012800f0256423a007c03f0cf60094017804920c630dc22e800f1d0a41e2017c03f05720024846802504f2001c02a802f007241c430f8c9d0526196201ccf8d20c60154847860104f2001c20d805101ba00e202ac05521020efc831805b082a106c22d907080b742440129063000e3e3413c8c7109de13f484591e704c9015683180071f1a09e41228835112a18040128487084a079c638846708a6422c33793cd182500e6012845d08e641e4845871b1e422f34848402fa0c6423c20a871900b613bc61b845d08e6003c0179078804b418c004908d004a423c75591b523c200fa012c67b0195002601280090c5a00e4213906280731ce40038bb6804b00e483c862d004a0024847808d20c602dc18d8eaa8073002484781c520c500268318039001204ac7554009800e004413382b901be002422f8c390d3d00e6316808c805f422c18f871b0f39003e0128e0f082a037421782b320e2423c8318055001e3aac31f8178801f009483182b3211e17e4707842f20e2015406a841501ba00fc239845d211641e405091dd232247fc07c8661200a14ec007823321123f84138808b0c2e20e49fb91810992208a012c01128da10ec1598025211e039c14e829b007e418c0d7928f08ba008c83c84a116fe0b82012ceab211a383c159908f016e418a007c00f0072018434c8025005e0d2c0b1402f805e01d400782050d320d940b082e1124e009431083b1019d01ce039833081034e6438186ff024901d601782670d32009410281f90c4201d4079800711460374159842f0da901d601780d1082a099c34c8025001e18840608007066201d48f3808081a31a6431088a28183001c19884151ece020602c871880eb031c451402f8d320042012c28d0021003e34c8011001e018410281f908fe0b12007c00f0ca6001c1468267022e00e434c820503f2050c07580c701a6009425f84ac804b034c20a8a69148229ac53387bf08020dc4831846700b5003e34c9091000e0a34133810300c208e4007802f008e1a643108e0f1f1a418c03a80250102304c09440759c1e3e34831836f20e217fc028400f80c208140fc800f08fe00f610282c4801f0a3413380390d3208140fc80eb001e3aac01e8e0908d612f4706403d8d32099c1468039001e001c83180258d323aac310847508be11ac012841b2102422c83c80d120e1009634c8eab08ee117c23a908f0e32422c83c84ef004a304a007ceab0106001c7c6933f0bfe00f412081a3106a077c3fe889509de003c1f98e08807304f434c862100ea0a340ab80a900c2081402782e109f200e49db823b098e030201cc007018e0efc256803914d104f634c817a826f011441b40e189264cf40fc8407004e115c2c387cd01a60a04193891318d203843044127870200b2088c3fd0b6503ee005802c81ef14c4311843681a70a5426f80d30e620a5435087cd018616f42dc80cd877e0332069c6030506515c06982832482030c329802c81a716f4066c1fb0589030e24b86a08173180c4bb407383ae0f3a02bc3c905dd00b67c288b700ae00b4917819712b100b67c280a9002202e400188b7070e0d1c02b835b12760b540168007115a2d8431c848700e6034c4698c7280e7001c7c280a900ae004405c8003115a0d6c0168b610c72121c58883af009e0e1c09b893b116e0374013800d00fe01cc00283b315ce2d44153868881733e1400888b700ae02e44ac87ef086d02e67c28011116e015c3f7825680af3e14008893b116e009c02780b901861ca40db87270cee015c697818505ae03e44ac87ef0a45015e7c2801101861c9c02781b70e2622dc001893b05aa00b406e8027000e03bca479451090e08b403f8073019a03ec02b82d70742256464e85df1dfa123444240579f0a22dc49d82d528a200b402b924d01ee00fa07dcf85009e06dc077948f045a009c45884b8819b013c64c839d01460f3c0c780cc81873e140548011116e000c49d82d5009e030c1c3922f069204f43e8833501f6186457390d1054e51441e740fb809e3e1445b80a900220e1c1a480c3245e04f43e88335026e1e6449d802701f603bca4f90d11a5e011c34487530fd200142c984f081f7045c7c280a90022030c91781110f9203741c380fb009e04dc001835b005a24ec0038487024e1e94136803f2322473413d8b5a827b3e140548011116e0e1c3cc802d000624ec0a2813d007e46441d78ae703b200a20a2c0ef05b63934697413d800e003403f8f85116e02a400883870692030c9178415005a000c49d80dd009e121c039919101b6063c45a413b87d200fa098c4a912d504be560852f157d01ee0a5890c80a70e145ea80a9124e12f201cc039211e04bc7f082671c1e014c03d87ed0fee45f444b8fe904b241c42e1842f20c6420409881e680f710548f7807a825f00e4847841504ce0a347c68e0f006e04bc03d805520e210bc17c8131a36a114a097c0070e6a20bc12290628073105400382670d86420421790631c1e41c42fc803900a201547c6807b051a1fb40a88fe08247048c9574127885e) (ReplayFast.packedGroup 6 0x3a02dc4c30a4501363e7864f04d500c6142803e80470014016802307022a62011c005001600b41bf83730006003c00c85bb000a001c25281f28033001c02d8a56801f001c8bf8ac48017001c1a94005805a002c027802d07ca003c01680050ca6002c3984005805a013c09183e5000a0064011800701521204039830d075e0292011c02d009e01f200cc04f005a006403e802d082a013c59c83e50152001c38e8c9d0016131a00cc02d00161054002800d0eaa00b40278b3904be0f9409180a9004e099c0038937003249ec01187130f96039409086f101d2002418285e30f8a04c446c80071dfa22144cd83070d6e1b340434023805a013c1f2800f8152001c0074019805a013c1f280a9000e1cc4007c71d00110016016800b009e00b40028007001e0f940f58008801f001400380a91592003c0538019158e1be4562804f255e0a7c0168b3904be094c06b83e501ba009c38e80230592527c55f8487272221a443188e1124615dc55b922f158608840884023959201fc11782131a8a220c443887f10ca207c4379391067a4ba455f81e9156a06d49c785750ac6043c55e82891581003e06b804f005a0f94054800701d65144077871d045a01fc24383691585001602792af0152001c0268ac9001e2b0c0028097054e2ad406b945100450016054802d000e01340078ac31592001455a83810062008e02792af053e001c03f807310ed00160168005001e001c054804d1592002c011803180ea527a011c02d004e013c59c8261255e0aa400580190152001c0118abf0dfa053c5618221158a097c129807f00e615bc2d888dd10ca1a2419f8c9505f60a34126885305ca25a426d80308047001c0548ac3005a013c957829f1672097c06b802709aa008c03f807310ee0da455a835b0d12214c64a4005815200b4003804d001e2b0c1108ac5159200640278b3904be094c95780d70246009c0028567007e08a415188db11e6168455a82a7010202a40038ac9007e08a45618567158a088415188db11e6168455a84a3004608bc2cb876b257a430c56087370736464496940818152001c564803f04522b0c2b38ac504420a8c46d88f30b422ad446e8865118a2afc097814f0dfa24a40cf8753067e131417d848b07520f1c2cb400f800e01340078005015248bc55b804f024600fc1148a00801f02a49cb81e500fe08bc007404d805a013c026807d870208b459c825f255e035ca47847f01010136016800b009901d603a8730809b0134398802d00eb194c25c404d809a01cc016804f1672097c01380ef21a21a2428b4073805a001c243809f0ca610ea026c02d009e2ce412f80d707ca009c0268073044a008c1654073809a02a40f7804f005a035c9578b3904be0134039822d024600fc2cb82c280e711fc075404d800a00640a4802d009e0f9409180a9000e0134039807f023a01d49178481013101d600382eb00fe047401685971ebe1ebc07a86530f923d746e286bf060901ce016804f044a035c59c825f004e51442a5810d0046001413081230122194c9c2404d800a013420a80d71e46001c01f807f0b2e0e3a026c02d070200143e7822d009e035c084863719e10066016804f1672097c95780d707ca048c054800715662e5404680190bc608b4a47847f007e01345cc868713050136016804f07ca001c04680a90032178c116948f245e00fc06b92af1672097c23f8b871566003402687e101150066027802d07ca001c03a8b97011a0f440548ab306b64abc14f8123004e01f403f80730f9602941e48019170a153c93f8b8d0a9a4a0c4c48b9080e7001c03e807f009e00b41f28075172e02341e880a915660d6c5ca87c704324abc14f8b3904be009c5cc856f00e6045c0c4877b17222e140cf82a7055202b4344829d000a193c3298851029a2e1c135830b0062041446e84a9098a2e3c9b388c5118214140b5841b0a2901ce003804f005a0f945cc807d011a0d6c06b809b03ee01cc056c007009e00b41f28b9900fa01fc03a8b97011a0f441ad8b95255e0a7c59c826104be048c013828d015a2e141e7915d10ed02b612682a705520eac42985e505ca0e6401884e109c6136c5c78b9119da001204dc00700fa01fc027802d07ca02341ad92af053e035ca4780f1170a128464a407d8b52013c01683e5000e02341e880a915660d6c10c8b951672098412f92af01ae009c0068225004651445cc809b0596152c01f810b021a1dac343856b065a2e442a9824d091607c419d8b8503a601f2046c007009e00b41f28b9500ea2e5c3e380a915664abc14f8123004e049c046800d009a1f2c10c80a5075e0f2400c83d7170a153c43f82a510de04749608b8d0a9a2e42046c007009e00b41f28b991672098403a8b97024e02a45598219172a097c0568653170e0234911888711c224cc5c9825104d2131a056c007009e00b41f28075172e049c3984075800e013c01683e501522acc1b68074814b039408f409987023c82046c3d100e9022e29a800480eb00b4005800880c3013c171802d004e003445480490f6e0a5c316809904e5016e17b8b9480ab013c147899905c5012600380a4807301142f3402f815a02bc03f40258eee00bc04a88e90c06515c0128be70f5a097c25e86ba805f002401787310c9900be05c869f0ce24ca2012c02506ca048a012c0a90012)))) (q (q (ReplayFast.packedGroup 6 0x35402983af07820ecc06b80cf00ae1d2404d84110009018617b803280a700cc03f811d0ae60d6c1ca4021802a007c010822b01cd0096012804b288600b40728d28804b00b43e5827d00f60034015878300a6009202dc37b066d00960258024801f00040074051809602e2026c01f00f9009e1d78084803b02c4082400b8d0600b2000c02d06fe0004054802d009e0844130800b000e0a740bd922902660c9c02e807f075606842948105007d0006016804f0422097c13089b905c2009c0058267000e059420a802b02f648a414e8133064e017408183ab0106028c0268b21010e007401980610002382a026c02d04ce001c75e8e1f136a016c00040278e62002e4dc802d009e0b14171828d04be05ec005810301460142005c02d058a013c171817b00ee04cc00b825f051a098411d800b0c9e013401382990a3200c468a89650a0e165a013c02d058a05ec00b800b009a01e2005c02d009e0b8c0bd82c50152001c099807f04be0a343418af30016148c0138153015602641e7400b805a006407586f9000e18b414c91e50016027c1b09250809b08ac02682ab01cd014601682c502f601dc133802b00520142015c0d3001900761d68eaa801b1a8400680c501c600ac061803f000e111407d801d083e1a7a07dc0c50096002476f809300b646d447740e3805a00ac025892680571a84006802b08f602ac04a80c5007e001c0548edf0066219c02d402b80961cc4006867b0c5a11ec05580c5007e001c0158edf00fe03ec01782150ada0bfc0644079815202ac2914051882a038c21780bc808b011402884711c6d0116028846b1b6d010609b8045008100d606281d3011e144402c80e8800b001401a4027804e01e203dc02700f5024e0028092801700140054019800a0062085c0052825016e002805a809b009c0264049800a0122061c005018501ae002806a8077001401d405d800a0172083c0050745041600281ba8207009c1b540ed800a03b207ec0050d2503ee002869a81f3001437540f5800a1892079c00510f903c6002835681df0014a4c40eb800a2a62074c005151d039e013886c81bb00147b340c5800a031206dc00514c1035e0028a6c81ab001452040d1800a29aa067c00514b1032e01385e48193001452f40c1800a296a05bc00514c902ce0028a62815f001425e40ad800a12fa055c005098502a60028be6814f139c71840a5882a015412b409b86e600b2009c757002501e61538078813302a425e85f4812f011412440918ca60042020c0411e01022638e868b0929020602a899a8097008c04080fb0c06012a040c0fb0232515c16286a10f9a4c3a03dc7450e86214491c406187ce1afc003803280a336cc3558db6806700ac5fc8033005a0dcc028807b158901461bc802c805700cc015809117e500ce0168081070200ac5f98033254a01fc04482130f9a02041ad8b95005a2fe4030874906fe2b140a4846d17ba04742378115101e094c3c0886300a202aa030c02b17e600cc95289bf00c102261d7806181022e54016838106fe000c5fc8941158900ce0408b95005a0e041bf800317f22b142dd800500562fcc0448227005a02041bf8ac507022fe4001803306b62e5404c8097043e094c0304099a49e023c1f14033810200cc562821917f600ac5f980890b122f741ad8b95005a0e040018bf90df208741ff8941022e248c1d78863015502265ca808100662b14016873f0702000c4a08bf881032e540158bf301022b14002800906c22fe45ea809b097902065ca835f001100ae01680a5014e013c4e180990152026c0448a69176e2e549ca88dd11b2231446680ad02ae00ac3818d1508b608441f584c504be2fec040807f227614dc5d28bed054e0aa40ad84dd10a6214414e40ad976e2f949678bd08133026401680a5014e013c562835f066e2e52052c0a5014f0d6c04c40a597f200b404c836d06c22b145ca89b90d05026e163802c813316a40118008812f26fc5d2800d076a2fea049c0c503fd01ee1b6800880df01bc3c8807a81231c141bb9398811b11e4046408f808e03ec74281cf001a1a8406d408d9b7a13a472f408b8bc202cc24d408798ae0022007c005001d02061bf92f280fb00541314045808a032203ac267005901ce20a86ba80c702a4049405b805e29ac0588a4e80ab12e40508af10b6e16d43b489ae80a3013c00b86df020e018a025c4df02b900c60ed8030803718040284017827e00b40258055052e094c03a8073153204b400c80070036005c00a811706d60f64007808f0229015603a807300b60d6c0168007008e006c00b80150c5a2a3c54c87c306460dcc02a836b003201fc00781490df246842374075824e016a039c0fb00b7001403a804b005a0a4c129829d0c5a002c12e801900b6194c54c930d00e5016e016804b05260974003801b002e0054004808100ea2f9c02d802d00960a743278a8f00ea002c5f38007087a0a4c310862d009e006c1fa92b30e0623a41aa87b50092159c2d588dd113e04ec2154075805a012c1498015000a097403e808717ce01d408486ba810f00b4025829d000e011c00d8017002a194c069808680fb00b40258293053a005400b801b008e001412e800700fa12f43298087818e02061b5871c80fb034c25e4075805a012c14e829304ba0064129862d15321f0c4988073826a) (q (ReplayFast.packedGroup 5 0xc7400e8035047e00bc015817f082a001c04b8835112a014c57a84ef014e0164678884d033a150479f824b225100be00e8053015200fc1f480dd0a2203a200ec315003a014c0158007082a00bc02040539c622a4c007402f95da2bd4017827f0011010620a8052805f13bc04683430a822b5a00ec02f047e007413c803f001201043928169001d00760bd8e311526136400e405380a619aa020c23f008205fc8e48835112a029c0a0866b011a0d0c02280551336246c6dd4045808a36da029c181059e2132010c021008702ac23d90e0807701c407a402f801a007c350401d800e035200ac08f00ba073419440119f9e060c8794005803e1f34017803b000a004400a83230f021d14021857d00c20c6403492a503be03b4003803f00fe0ab4029801d01fd014e952802f007600140088015064615f42a78069007e03b400380791d79005601d8005002215f4010801500ae105400392a500060c8c03486c0802b02740508498800b00b40088005007615f42db87cd00de0274021877500ee00841638ad9245200548c2844b0116014a03bc06f007600bc2be8011254a077c2264043803e010a037c01f00dd01a600f83c90a41018669e87430f0100460348011007615f401792a519e2044c03383af000e0184007401182f60014017803b0b6e15f4008807719e201a203bc113238a169c0b984e4802300bc01d857d00d233c4004811300ce1df44268011007e0224084824709c901be952803f018a00a2029c7cd01ee4e12021c03b000a01dca218042807700ec029878680d300bc074403b8076014e00287cd019a16f201dd2a50f9a03143bf824f007d00be2c387cd003e1dfc3a1854d005e0384231402f815e001200fc005005602ba002c03f000e00cc952800502360314a3880930efa00ac012809501520a1c31d80ea800b17d495280c500d2161c2a7811b003e10441d783c9005a00fc003807f000a3b7c01d802f016e03540678053023a14cc93c80d1103a206408488c5119a01bc05940058066127c25380a901b603540028533124e034203cc07f007600bc05b80c901aa033c96d811d258a49e200fc745254a031408d803f08962c7200ac015003e039a03bc94f0afa02b2039c10701e20ed4067406d811e0312031c00700021c72030c053007d015e0108063005600a2010c021007e015c031804b0051015e054822b00ae2f5465185230846187c35e8d370411015e010817100da03e4054803f00c2012c115807300ae0b0a039cd0f014a013c1f04057814a1af402b406184561e7c33a926100af34dc080820a804304e4036802123ca02bc03980a8800b0004030804b0346) (ReplayFast.packedGroup 4 0xa4c0328031006e099c0038241106a1ff420a82f500aa3bb406f80b5224d0086133823f002e266c05e4017804e005c02380fd01de00f200bc01d047e0a7401f801708ee002400380330d0e0a4c013802101520244014402187d2008200bc03f000e00cc343801d047e009c00b80c7003a08fc14e8091052600a612e80628043000411f832902163a7c2ad8eee802f008400b4027803a08fc000832c804b08fc14e801d807e00740258001000e0094191806d004600a485f805f004e1702012c007007e099c012801d00960004033884d006a31c43b78029058610540404025803a012c879401d800e00cc01f868700460014024401780860014035400180ea00b402b862d05f600041c08373000e00cc3e38019001e0aec0754001847e0a4c12e8261003a0004006801f11f6014402981528003007411f83310526097c000819b002e08f2000c001047e0a4c12e93c7003a054c003817f048620cc4788057004a1054048871d007100960038af300821c4c012803b061e01cc038802f1c6100ee0038e1f20b200ec0074057805a007411f812d053a0a5c025831904c2182402993c70a1a33c407440538616032c05d82a9119e4bd201cc01d047e054c9e386cb20b2304c6388038808300cc17b80c0807341a449c906a805f397401c8e50803b))) (q (ReplayFast.packedGroup 3 0x360128011001a007c30193a70056116c00b4011804a004400d801d085e011401f401d8036007411f8c9d0525006e012801b003a024411f82930052002200dc011007e02a44cd86470e19004600d8011001a007c0128603274e00ac22d401b802200ac00bc0a9015e148a008c027003a000411f83290216009400b80110ede10bc0574017804e006c0238017133600dc1338001047e05fc00a91c9106a1fd4879866b09de291c3f4816527ce445200dc01704ce3bb4879800701be006c88a4011802e099c11f8007002200840138017000210541fc845b002a03ca010c267000e08fc00b80110042007411f829d002e) (q (ReplayFast.packedGroup 2 0x1c019800906b6012c1c0800306e61f1c07580230032001402480010c5a003400886b70025000600480030096001c00080328013003c004804f00c600a400581592656013410280d906a2214c05f400f8012013c02d801906be003a000c001212d00460008fd0801b3f3c000c02d001a00040628015004d) (ReplayFast.packedGroup 0 0x5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34974 : (runProg 6 (evenMask 217) (s34974,get4 s34974 0) p34974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h68 h86 h87 h88 h90 h96 h98 h102 h103 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s34974 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3405,Z7423,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R Z4617 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,(R Z5614 u120 120),Z1787,Z1787⟩,⟨(R u49 Z2551 49),(R (R Z6792 u68 68) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z167,Z3615,(R (R Z7668 u44 44) u108 108),Z167⟩,⟨Z986,(R Z4876 u103 103),Z986,Z986⟩,⟨Z1998,(R (R Z5829 u103 103) u120 120),Z1998,Z1998⟩,⟨Z2761,(R (R Z6912 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨Z429,Z3813,(R (R Z7768 u98 98) u122 122),Z429⟩,⟨(R Z1260 u26 26),(R (R Z5079 u86 86) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2155,Z6148,Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R Z7043 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,(R Z4158 u103 103),Z618,Z618⟩,⟨(R u90 Z1435 90),(R Z5310 u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2380,(R (R Z6636 u44 44) u108 108),Z2380,Z2380⟩,⟨(R Z3225 u122 122),Z7225,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7451 u98 98),(R u65 Z25 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4682 u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1828,Z5701,Z1828,Z1828⟩,⟨(R u113 Z2624 113),(R Z6835 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3661,(R (R (R Z7692 u44 44) u98 98) u108 108),(R u65 Z238 65)⟩,⟨(R Z1045 u23 23),Z4909,(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2043,(R Z5863 u120 120),Z2043,Z2043⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6969,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z480 u26 26),Z3854,(R (R Z7803 u44 44) u108 108),(R Z480 u26 26)⟩,⟨(R u90 Z1325 90),Z5136,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2235,Z6227,Z2235,Z2235⟩,⟨(R Z3095 u44 44),(R (R Z7113 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z669,(R Z4262 u86 86),Z669,Z669⟩,⟨Z1491,(R Z5356 u86 86),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6695,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7247 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R Z7578 u98 98),(R u1 Z43 1)⟩,⟨(R Z885 u26 26),(R Z4735 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1874,(R Z5771 u120 120),Z1874,Z1874⟩,⟨Z2669,(R Z6854 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R Z295 u102 102),Z3710,(R (R (R Z7726 u44 44) u108 108) u122 122),(R Z295 u102 102)⟩,⟨(R u24 Z1087 24),(R Z4947 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6008 u68 68),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u24 Z2874 24),Z6990,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z507,Z3884,(R (R Z7833 u44 44) u108 108),Z507⟩,⟨Z1369,Z5177,Z1369,Z1369⟩,⟨Z2329,Z6500,Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z7148,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z706,(R (R Z4301 u86 86) u120 120),Z706,Z706⟩,⟨(R u32 Z1516 32),(R (R Z5384 u86 86) u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2505 u108 108),(R Z6731 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3270 63),(R Z7271 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,(R Z7645 u98 98),(R u65 Z128 65)⟩,⟨(R u87 Z950 87),(R Z4792 u86 86),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1932,(R Z5807 u102 102),Z1932,Z1932⟩,⟨Z2700,(R (R Z6880 u68 68) u122 122),Z2700,Z2700⟩⟩,⟨⟨Z366,Z3762,(R (R (R Z7749 u44 44) u98 98) u108 108),Z366⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z5028 u102 102),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2125,(R (R Z6084 u44 44) u108 108),Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z7018,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4038 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1401 32),(R (R Z5205 u86 86) u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2357,(R (R (R Z6552 u44 44) u98 98) u108 108),Z2357,Z2357⟩,⟨Z3190,(R Z7169 u122 122),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z726 15),(R Z4460 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5402 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6761 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R (R Z7338 u44 44) u108 108),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z7432,(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R Z4626 u103 103),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1800,(R Z5635 u120 120),Z1800,Z1800⟩,⟨(R (R Z2593 u98 98) u122 122),(R (R Z6819 u68 68) u98 98),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩⟩,⟨⟨(R u1 Z201 1),Z3619,(R (R Z7673 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z990,(R (R Z4880 u103 103) u120 120),Z990,Z990⟩,⟨Z2031,(R (R Z5835 u103 103) u120 120),Z2031,Z2031⟩,⟨Z2768,Z6920,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z3820,(R (R Z7777 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u90 Z1267 90),(R Z5084 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),Z6164,(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,⟨(R u127 Z3057 127),Z7055,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4180 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R (R Z5343 u86 86) u102 102),Z1447,Z1447⟩,⟨Z2387,Z6663,Z2387,Z2387⟩,⟨(R Z3229 u122 122),Z7230,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R Z7460 u122 122),(R u65 Z30 65)⟩,⟨(R u79 Z789 79),(R Z4698 u120 120),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1837,(R (R Z5753 u102 102) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2635 113),(R (R Z6839 u68 68) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z256,Z3680,Z7698,Z256⟩,⟨(R u87 Z1064 87),Z4920,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2047,(R Z5870 u120 120),Z2047,Z2047⟩,⟨(R u63 Z2808 63),Z6975,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z485 u26 26),Z3863,(R (R (R Z7811 u44 44) u108 108) u122 122),(R Z485 u26 26)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5156,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2241,Z6308,Z2241,Z2241⟩,⟨Z3115,(R (R Z7123 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z688,(R Z4276 u86 86),Z688,Z688⟩,⟨(R Z1496 u95 95),(R Z5362 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2454,(R Z6712 u122 122),Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R (R (R Z7252 u44 44) u98 98) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R (R (R Z7592 u44 44) u98 98) u108 108),(R u65 Z67 65)⟩,⟨(R Z889 u26 26),(R Z4752 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1917,(R Z5787 u120 120),Z1917,Z1917⟩,⟨Z2682,(R Z6861 u68 68),Z2682,Z2682⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3722,(R Z7732 u122 122),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z1091 24),(R Z4951 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2086,(R Z6023 u68 68),Z2086,Z2086⟩,⟨Z2880,(R Z6997 u98 98),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z518 15),(R Z3985 u86 86),(R (R Z7844 u44 44) u108 108),(R u15 Z518 15)⟩,⟨Z1376,Z5188,Z1376,Z1376⟩,⟨Z2344,Z6508,Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R (R Z7153 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z711,(R Z4305 u86 86),Z711,Z711⟩,⟨(R u90 Z1533 90),(R (R Z5388 u86 86) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),(R Z6742 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7281,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨Z147,Z3578,(R Z7650 u98 98),Z147⟩,⟨(R u24 Z971 24),(R (R Z4796 u86 86) u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1936,(R Z5812 u102 102),Z1936,Z1936⟩,⟨(R u49 Z2717 49),(R Z6891 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z394,Z3767,(R (R (R Z7754 u44 44) u98 98) u108 108),Z394⟩,⟨(R u24 Z1195 24),Z5040,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2133,Z6108,Z2133,Z2133⟩,⟨(R Z2987 u26 26),(R (R Z7027 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z579,(R Z4058 u86 86),Z579,Z579⟩,⟨(R u32 Z1411 32),Z5245,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2361,(R (R Z6584 u44 44) u108 108),Z2361,Z2361⟩,⟨Z3197,(R (R Z7183 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z731 15),(R Z4502 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1723,(R Z5407 u86 86),Z1723,Z1723⟩,⟨(R u113 Z2538 113),(R Z6772 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,Z7345,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3434,Z7441,(R u1 Z14 1)⟩,⟨(R u15 Z760 15),(R (R Z4640 u103 103) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,(R Z5647 u120 120),Z1815,Z1815⟩,⟨(R u49 Z2597 49),(R Z6826 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z218,Z3635,(R (R (R Z7681 u44 44) u108 108) u122 122),Z218⟩,⟨Z1011,Z4887,Z1011,Z1011⟩,⟨Z2035,Z5845,Z2035,Z2035⟩,⟨Z2775,Z6934,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R (R Z7787 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1280,(R Z5124 u120 120),Z1280,Z1280⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),Z6203,(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,⟨Z3068,Z7075,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),(R Z4192 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1464,(R Z5347 u86 86),Z1464,Z1464⟩,⟨(R Z2396 u102 102),(R (R Z6676 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3237 63),Z7236,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7472,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4712 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5759 u102 102),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2654,(R (R (R (R Z6843 u44 44) u68 68) u98 98) u108 108),Z2654,Z2654⟩⟩,⟨⟨Z267,Z3686,Z7709,Z267⟩,⟨(R u24 Z1078 24),Z4935,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2051,(R Z5960 u68 68),Z2051,Z2051⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6980,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3874,(R (R Z7818 u44 44) u108 108),(R u90 Z495 90)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z5161 u102 102),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2304,Z6424,Z2304,Z2304⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7130 u98 98),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z693,(R (R Z4284 u86 86) u103 103),Z693,Z693⟩,⟨(R u32 Z1502 32),(R Z5376 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2478,(R Z6720 u68 68),Z2478,Z2478⟩,⟨(R u127 Z3260 127),(R (R Z7256 u98 98) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R (R Z7625 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R Z913 u86 86),(R Z4768 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1922 u102 102),(R (R Z5792 u102 102) u103 103),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2689,(R (R (R Z6869 u44 44) u68 68) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R u15 Z318 15),Z3739,(R Z7738 u98 98),(R u15 Z318 15)⟩,⟨Z1096,Z4989,Z1096,Z1096⟩,⟨Z2110,Z6032,Z2110,Z2110⟩,⟨(R u49 Z2921 49),Z7007,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z539 79),Z4000,(R (R (R Z7848 u44 44) u108 108) u122 122),(R u79 Z539 79)⟩,⟨(R Z1388 u95 95),(R Z5196 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2349,Z6520,Z2349,Z2349⟩,⟨(R u127 Z3165 127),Z7159,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z716,(R Z4311 u86 86),Z716,Z716⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R (R Z5394 u86 86) u103 103) u120 120),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2526 113),(R Z6749 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R (R Z7286 u44 44) u108 108) u122 122),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z159,Z3591,(R (R Z7655 u44 44) u108 108),Z159⟩,⟨(R u24 Z976 24),Z4836,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1940,(R Z5817 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2733 113),Z6899,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3787,(R (R (R Z7760 u44 44) u98 98) u108 108),(R Z403 u88 88)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5052,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2141,Z6123,Z2141,Z2141⟩,⟨Z3018,Z7031,Z3018,Z3018⟩⟩,⟨⟨Z594,(R Z4088 u102 102),Z594,Z594⟩,⟨(R Z1418 u26 26),(R Z5281 u102 102),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2365,(R (R Z6611 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3211,Z7191,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4590 u102 102) u103 103),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1736,(R Z5411 u86 86),Z1736,Z1736⟩,⟨(R u49 Z2543 49),(R Z6781 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,(R (R (R Z7357 u44 44) u98 98) u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z7445 u98 98),(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4663 u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1821,Z5671,Z1821,Z1821⟩,⟨Z2619,(R Z6831 u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z227 65),Z3642,(R Z7687 u122 122),(R u65 Z227 65)⟩,⟨(R Z1020 u68 68),(R Z4901 u120 120),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2039,(R Z5851 u120 120),Z2039,Z2039⟩,⟨Z2779,Z6944,Z2779,Z2779⟩⟩,⟨⟨Z460,Z3845,(R (R Z7798 u44 44) u108 108),Z460⟩,⟨(R u90 Z1317 90),(R Z5130 u103 103),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2214 u44 44),Z6212,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3086,(R Z7097 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z657 79),(R Z4242 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,(R Z5351 u86 86),Z1478,Z1478⟩,⟨Z2401,(R (R Z6684 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u63 Z3242 63),Z7241,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7486,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4725 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5764 u103 103),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2661,(R (R (R Z6847 u68 68) u98 98) u122 122),Z2661,Z2661⟩⟩,⟨⟨Z273,Z3691,Z7715,Z273⟩,⟨Z1082,(R (R Z4943 u86 86) u102 102),Z1082,Z1082⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z5988 u68 68),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z2865,Z6984,Z2865,Z2865⟩⟩,⟨⟨(R u90 Z501 90),Z3880,(R (R (R Z7826 u44 44) u108 108) u122 122),(R u90 Z501 90)⟩,⟨(R Z1363 u31 31),(R Z5168 u103 103),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2319,(R (R Z6476 u44 44) u108 108),Z2319,Z2319⟩,⟨(R u63 Z3125 63),(R Z7135 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z697,(R Z4297 u86 86),Z697,Z697⟩,⟨Z1509,(R Z5380 u86 86),Z1509,Z1509⟩,⟨(R Z2501 u108 108),(R Z6725 u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3266 63),Z7266,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3555,(R (R Z7638 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R Z940 u23 23),(R Z4787 u86 86),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1928,(R Z5797 u102 102),Z1928,Z1928⟩,⟨(R Z2696 u120 120),(R (R (R Z6875 u44 44) u68 68) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3758,(R (R (R Z7743 u44 44) u98 98) u108 108),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u87 Z1171 87),(R (R Z5021 u102 102) u103 103),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2116,(R Z6063 u98 98),Z2116,Z2116⟩,⟨(R u113 Z2952 113),Z7012,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4022,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1393 u95 95),(R Z5201 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2353,(R Z6539 u98 98),Z2353,Z2353⟩,⟨Z3184,(R (R Z7165 u44 44) u108 108),Z3184,Z3184⟩⟩,⟨⟨Z720,(R Z4438 u103 103),Z720,Z720⟩,⟨Z1659,(R Z5398 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2530 113),(R Z6755 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z7291 u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z163,Z3598,(R (R Z7662 u44 44) u108 108),Z163⟩,⟨(R u24 Z981 24),(R (R Z4868 u102 102) u103 103),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1944,(R (R Z5825 u103 103) u120 120),Z1944,Z1944⟩,⟨(R u113 Z2745 113),(R Z6907 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3794,(R Z7764 u98 98),(R u1 Z411 1)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5057 u86 86),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z7037,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4110 u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1428,(R Z5295 u120 120),Z1428,Z1428⟩,⟨Z2369,Z6623,Z2369,Z2369⟩,⟨Z3218,(R (R Z7197 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z743 79),(R Z4602 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1772,(R (R Z5415 u86 86) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2547 49),(R Z6786 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3365,Z7371,Z3365,Z3365⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3408,(R Z7424 u98 98),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R Z4620 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,(R (R Z5622 u102 102) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2568 113),(R Z6807 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z194,Z3616,Z7670,Z194⟩,⟨(R u24 Z987 24),(R Z4877 u103 103),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2001,(R (R Z5832 u103 103) u120 120),Z2001,Z2001⟩,⟨Z2763,Z6913,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z434 65),Z3814,Z7770,(R u65 Z434 65)⟩,⟨(R u90 Z1262 90),(R (R Z5080 u86 86) u103 103),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2156,(R (R Z6151 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R (R Z7048 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4162,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1436 90),(R Z5311 u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2381,(R Z6652 u122 122),Z2381,Z2381⟩,⟨(R Z3226 u122 122),Z7227,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3460,Z7453,(R u65 Z27 65)⟩,⟨(R u79 Z785 79),(R Z4683 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1830,Z5704,Z1830,Z1830⟩,⟨(R u113 Z2632 113),(R Z6836 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,(R Z7694 u98 98),(R u65 Z239 65)⟩,⟨(R Z1046 u23 23),Z4917,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2044,(R Z5866 u120 120),Z2044,Z2044⟩,⟨(R (R Z2804 u86 86) u102 102),Z6971,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z482 u26 26),Z3858,(R (R Z7808 u44 44) u108 108),(R Z482 u26 26)⟩,⟨(R u90 Z1326 90),Z5137,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2236 u108 108),(R Z6232 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3096 u44 44),Z7115,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z671,(R Z4263 u86 86),Z671,Z671⟩,⟨Z1493,(R Z5359 u86 86),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6696,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7248 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R (R Z7583 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R Z886 u26 26),Z4738,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1892,(R Z5776 u120 120),Z1892,Z1892⟩,⟨Z2670,(R (R (R Z6858 u44 44) u68 68) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3716,Z7728,(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1088 24),(R Z4948 u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z6011 u44 44) u68 68) u108 108),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u24 Z2875 24),(R Z6993 u98 98),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z512,Z3885,(R (R Z7835 u44 44) u108 108),Z512⟩,⟨Z1370,Z5183,Z1370,Z1370⟩,⟨Z2330,Z6503,Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z7149,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z707,(R (R Z4302 u86 86) u120 120),Z707,Z707⟩,⟨Z1520,(R (R Z5385 u86 86) u102 102),Z1520,Z1520⟩,⟨(R u49 Z2509 49),(R Z6735 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7273 u44 44) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,(R (R (R Z7647 u44 44) u98 98) u108 108),(R u65 Z129 65)⟩,⟨(R u87 Z960 87),(R Z4793 u86 86),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1933,(R (R Z5808 u102 102) u120 120),Z1933,Z1933⟩,⟨(R u49 Z2701 49),(R Z6881 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3763,(R Z7750 u98 98),(R u24 Z369 24)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5032 u103 103),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2128,Z6091,Z2128,Z2128⟩,⟨(R Z2961 u122 122),Z7019,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z562,(R Z4040 u120 120),Z562,Z562⟩,⟨Z1402,(R Z5206 u86 86),Z1402,Z1402⟩,⟨Z2358,(R Z6563 u98 98),Z2358,Z2358⟩,⟨Z3194,Z7170,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z727 15),(R Z4478 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5404 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6762 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,Z7341,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3418,(R Z7434 u98 98),(R u1 Z10 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4634 u103 103),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1812 u103 103),Z5636,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2594,(R Z6821 u68 68),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z206 1),Z3620,(R (R Z7678 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z998,(R Z4881 u103 103),Z998,Z998⟩,⟨Z2032,(R (R Z5836 u103 103) u120 120),Z2032,Z2032⟩,⟨Z2769,Z6921,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z3823,Z7779,(R u65 Z446 65)⟩,⟨(R u90 Z1268 90),(R (R Z5085 u86 86) u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6168 u122 122),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3061 127),Z7069,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4189 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,(R (R Z5344 u86 86) u103 103),Z1452,Z1452⟩,⟨Z2390,Z6667,Z2390,Z2390⟩,⟨(R u63 Z3233 63),Z7231,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,Z7462,(R u65 Z31 65)⟩,⟨(R u79 Z791 79),(R Z4700 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1839 u44 44),(R Z5754 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2636 113),(R (R Z6840 u68 68) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z261,Z3682,(R (R Z7700 u44 44) u108 108),Z261⟩,⟨(R u87 Z1065 87),(R Z4921 u86 86),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2048,(R Z5872 u120 120),Z2048,Z2048⟩,⟨(R u63 Z2811 63),(R (R Z6977 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u90 Z488 90),Z3864,Z7812,(R u90 Z488 90)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5157 u102 102) u103 103),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2295,Z6319,Z2295,Z2295⟩,⟨(R (R Z3118 u108 108) u122 122),Z7125,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z689,(R (R Z4278 u86 86) u102 102),Z689,Z689⟩,⟨(R Z1497 u95 95),(R (R Z5373 u86 86) u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2475 u44 44),(R Z6713 u68 68),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3255 127),(R Z7253 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R (R Z7600 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u90 Z904 90),Z4761,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R Z1918 u102 102) u103 103),(R (R Z5789 u102 102) u103 103),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z2683,(R (R (R Z6864 u44 44) u68 68) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z300,Z3724,(R Z7733 u98 98),Z300⟩,⟨(R u24 Z1092 24),(R Z4982 u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2104,(R Z6024 u68 68),Z2104,Z2104⟩,⟨Z2912,(R Z6998 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z519 15),(R Z3986 u86 86),(R (R (R Z7845 u44 44) u108 108) u122 122),(R u15 Z519 15)⟩,⟨Z1381,Z5189,Z1381,Z1381⟩,⟨Z2345,Z6512,Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z7154,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z712,(R Z4306 u86 86),Z712,Z712⟩,⟨Z1536,(R (R Z5389 u86 86) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2518 49),(R (R (R Z6743 u44 44) u68 68) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R (R Z7283 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z150,Z3579,(R (R Z7651 u98 98) u122 122),Z150⟩,⟨Z973,(R Z4797 u86 86),Z973,Z973⟩,⟨Z1937,(R Z5813 u102 102),Z1937,Z1937⟩,⟨(R u49 Z2719 49),Z6893,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3769,(R Z7755 u98 98),(R (R Z400 u68 68) u88 88)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5044 u120 120),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2134,Z6111,Z2134,Z2134⟩,⟨(R Z2989 u26 26),(R (R Z7028 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4059 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1412 32),(R Z5255 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2362,Z6604,Z2362,Z2362⟩,⟨Z3200,Z7186,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),(R Z4504 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1733,(R Z5408 u86 86),Z1733,Z1733⟩,⟨(R u113 Z2540 113),(R (R (R Z6774 u44 44) u68 68) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3340,Z7350,Z3340,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,Z7442,(R u1 Z18 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4644 u103 103),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1817 u103 103),(R Z5650 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2598 49),(R Z6827 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3637,Z7683,(R u65 Z221 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4891 u120 120),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2036,(R Z5847 u120 120),Z2036,Z2036⟩,⟨Z2776,Z6935,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z452 65),Z3831,(R (R Z7788 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1287,Z5125,Z1287,Z1287⟩,⟨Z2189,Z6204,Z2189,Z2189⟩,⟨Z3071,Z7076,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),(R Z4218 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,(R Z5348 u86 86),Z1465,Z1465⟩,⟨Z2397,(R (R Z6679 u44 44) u108 108),Z2397,Z2397⟩,⟨(R u63 Z3238 63),(R Z7237 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R (R Z7480 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4716,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5760 u102 102),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨Z2655,(R (R Z6844 u68 68) u98 98),Z2655,Z2655⟩⟩,⟨⟨Z268,Z3688,Z7710,Z268⟩,⟨(R u24 Z1079 24),(R Z4939 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2052,(R Z5963 u68 68),Z2052,Z2052⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6981 u122 122),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3875,(R (R Z7823 u44 44) u108 108),(R u90 Z497 90)⟩,⟨Z1341,(R (R Z5162 u102 102) u120 120),Z1341,Z1341⟩,⟨Z2312,(R (R Z6432 u44 44) u108 108),Z2312,Z2312⟩,⟨(R Z3122 u108 108),(R Z7131 u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z694,(R Z4292 u86 86),Z694,Z694⟩,⟨(R u32 Z1503 32),(R Z5377 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2479 u44 44),(R (R Z6721 u68 68) u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7258,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,(R (R (R Z7626 u44 44) u108 108) u122 122),(R u1 Z91 1)⟩,⟨Z917,Z4774,Z917,Z917⟩,⟨Z1925,(R (R (R Z5793 u102 102) u103 103) u120 120),Z1925,Z1925⟩,⟨Z2693,(R Z6872 u68 68),Z2693,Z2693⟩⟩,⟨⟨(R u79 Z328 79),Z3741,(R Z7739 u98 98),(R u79 Z328 79)⟩,⟨Z1101,(R Z4999 u120 120),Z1101,Z1101⟩,⟨Z2112,Z6035,Z2112,Z2112⟩,⟨(R u49 Z2927 49),Z7009,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4014 u102 102),(R Z7851 u122 122),(R u79 Z543 79)⟩,⟨(R Z1389 u95 95),(R Z5198 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2350,Z6527,Z2350,Z2350⟩,⟨(R u127 Z3166 127),(R Z7162 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z717,(R Z4312 u86 86),Z717,Z717⟩,⟨(R u32 (R u24 Z1620 24) 32),(R (R Z5395 u86 86) u103 103),(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R u113 Z2527 113),(R Z6752 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z7287,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,Z3593,Z7657,Z160⟩,⟨(R u24 Z977 24),Z4848,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1941,(R Z5819 u103 103),Z1941,Z1941⟩,⟨(R u113 Z2738 113),(R Z6900 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3791,(R (R (R Z7761 u44 44) u98 98) u108 108),(R (R Z404 u68 68) u88 88)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5054 u120 120),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2142,(R Z6131 u98 98),Z2142,Z2142⟩,⟨(R u63 Z3019 63),Z7032,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z603,Z4096,Z603,Z603⟩,⟨(R u90 Z1422 90),(R (R Z5282 u102 102) u120 120),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2366,(R (R Z6612 u44 44) u108 108),Z2366,Z2366⟩,⟨Z3212,(R Z7192 u98 98),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z739 15),(R Z4594 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1737,(R (R Z5412 u86 86) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2544 49),(R Z6782 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,(R Z7360 u98 98),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7446 u98 98),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R Z4664 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1822,(R (R Z5677 u102 102) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2621 113),(R Z6832 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R Z7688 u98 98),(R u65 Z232 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4902 u120 120),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2040,(R Z5857 u120 120),Z2040,Z2040⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6961 u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z463,Z3847,Z7799,Z463⟩,⟨(R u90 Z1319 90),Z5131,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2229,(R (R Z6215 u44 44) u108 108),Z2229,Z2229⟩,⟨(R Z3092 u44 44),Z7099,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4243 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R Z5353 u86 86),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6687 u44 44) u108 108) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z7243 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R Z7488 u122 122),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4727 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R Z5765 u103 103) u120 120),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨Z2664,(R Z6849 u68 68),Z2664,Z2664⟩⟩,⟨⟨Z275,Z3696,Z7716,Z275⟩,⟨Z1083,(R (R Z4944 u86 86) u103 103),Z1083,Z1083⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z5992 u68 68) u98 98),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u24 Z2866 24),Z6985,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u90 Z502 90),Z3881,Z7828,(R u90 Z502 90)⟩,⟨(R Z1364 u31 31),(R (R Z5169 u103 103) u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2326,Z6480,Z2326,Z2326⟩,⟨(R u63 Z3126 63),(R (R Z7136 u98 98) u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z702,(R Z4298 u86 86),Z702,Z702⟩,⟨Z1510,(R Z5381 u86 86),Z1510,Z1510⟩,⟨(R Z2502 u108 108),(R (R (R Z6726 u44 44) u68 68) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3267 63),(R (R Z7267 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z113,Z3557,Z7640,Z113⟩,⟨Z941,(R Z4789 u86 86),Z941,Z941⟩,⟨Z1929,(R Z5798 u102 102),Z1929,Z1929⟩,⟨Z2697,(R (R (R Z6876 u44 44) u68 68) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3759,(R Z7744 u98 98),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u87 Z1174 87),(R Z5025 u102 102),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2119,Z6071,Z2119,Z2119⟩,⟨(R u113 Z2953 113),Z7013,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4028,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,(R Z5202 u86 86),Z1394,Z1394⟩,⟨Z2354,(R Z6540 u98 98),Z2354,Z2354⟩,⟨Z3186,(R (R (R Z7166 u44 44) u108 108) u122 122),Z3186,Z3186⟩⟩,⟨⟨Z721,(R Z4440 u103 103),Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5399 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6757 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,(R Z7292 u122 122),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z164,Z3602,Z7663,Z164⟩,⟨(R u24 Z982 24),(R Z4869 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1948,(R Z5826 u103 103),Z1948,Z1948⟩,⟨Z2753,Z6909,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z414 1),Z3797,(R (R Z7765 u98 98) u122 122),(R u1 Z414 1)⟩,⟨Z1235,(R Z5070 u120 120),Z1235,Z1235⟩,⟨Z2146,Z6139,Z2146,Z2146⟩,⟨(R u63 Z3036 63),Z7038,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4112 u120 120),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1429,(R Z5300 u120 120),Z1429,Z1429⟩,⟨Z2375,(R Z6628 u122 122),Z2375,Z2375⟩,⟨Z3219,Z7200,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z744 79),(R Z4608 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1773,(R (R Z5416 u86 86) u120 120),Z1773,Z1773⟩,⟨(R u49 Z2548 49),(R (R (R Z6788 u44 44) u68 68) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z7375,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R (R Z7429 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4622 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,(R Z5623 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2571 113),(R (R (R Z6813 u44 44) u68 68) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,Z7671,(R u1 Z195 1)⟩,⟨(R u24 Z988 24),(R Z4878 u103 103),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2002,(R Z5833 u103 103),Z2002,Z2002⟩,⟨Z2765,Z6915,Z2765,Z2765⟩⟩,⟨⟨(R u65 Z437 65),Z3816,(R (R Z7771 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R u90 Z1264 90),(R Z5081 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2158 u44 44),(R (R Z6152 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3051 127),Z7051,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4166,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1440,(R Z5340 u86 86),Z1440,Z1440⟩,⟨Z2384,(R (R Z6655 u44 44) u108 108),Z2384,Z2384⟩,⟨Z3227,(R Z7228 u98 98),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,Z7454,(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4684 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1831,(R Z5705 u120 120),Z1831,Z1831⟩,⟨(R u113 Z2633 113),(R Z6837 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z244,Z3677,(R Z7695 u98 98),Z244⟩,⟨Z1048,(R Z4918 u120 120),Z1048,Z1048⟩,⟨Z2045,(R Z5867 u120 120),Z2045,Z2045⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z6972 u98 98),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z483 u26 26),Z3860,(R (R Z7809 u44 44) u108 108),(R Z483 u26 26)⟩,⟨(R u90 Z1328 90),(R Z5149 u103 103),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2238 u108 108),(R (R Z6276 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3097 u44 44),Z7116,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z676,(R Z4264 u86 86),Z676,Z676⟩,⟨(R Z1494 u95 95),(R (R Z5360 u86 86) u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6700 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7249 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,Z7585,(R u1 Z45 1)⟩,⟨Z887,(R Z4748 u120 120),Z887,Z887⟩,⟨Z1893,(R Z5783 u120 120),Z1893,Z1893⟩,⟨Z2671,(R Z6859 u68 68),Z2671,Z2671⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3719,Z7730,(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1089 24),(R (R Z4949 u86 86) u120 120),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2083,(R (R (R Z6012 u44 44) u68 68) u108 108),Z2083,Z2083⟩,⟨(R u24 Z2877 24),(R Z6994 u98 98),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u15 Z513 15),Z3886,(R (R (R Z7836 u44 44) u108 108) u122 122),(R u15 Z513 15)⟩,⟨Z1371,(R Z5184 u120 120),Z1371,Z1371⟩,⟨Z2342,Z6504,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z7150,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z708,(R (R Z4303 u86 86) u120 120),Z708,Z708⟩,⟨(R Z1525 u26 26),(R (R Z5386 u86 86) u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2510 49),(R Z6737 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),Z7275,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R Z7648 u98 98),(R u65 Z130 65)⟩,⟨Z967,(R Z4794 u86 86),Z967,Z967⟩,⟨Z1934,(R Z5810 u102 102),Z1934,Z1934⟩,⟨(R u49 Z2706 49),(R (R Z6883 u68 68) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3764,(R Z7751 u98 98),(R u24 Z372 24)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R Z5033 u103 103) u120 120),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2130,Z6095,Z2130,Z2130⟩,⟨Z2968,Z7020,Z2968,Z2968⟩⟩,⟨⟨Z565,Z4044,Z565,Z565⟩,⟨Z1403,(R Z5207 u86 86),Z1403,Z1403⟩,⟨Z2359,(R (R Z6568 u98 98) u122 122),Z2359,Z2359⟩,⟨Z3195,Z7176,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z728 15),(R Z4482 u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5405 u86 86) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6768 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7342 u122 122),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3420,Z7437,(R u1 Z11 1)⟩,⟨Z758,(R Z4636 u103 103),Z758,Z758⟩,⟨(R Z1813 u103 103),(R Z5640 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2595 49),(R Z6822 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3632,(R (R Z7679 u44 44) u108 108),(R u1 Z212 1)⟩,⟨Z1000,(R Z4882 u103 103),Z1000,Z1000⟩,⟨Z2033,(R Z5840 u120 120),Z2033,Z2033⟩,⟨Z2773,Z6929,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z447 65),Z3828,Z7780,(R u65 Z447 65)⟩,⟨Z1273,(R Z5086 u86 86),Z1273,Z1273⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z6192,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R u127 Z3062 127),(R Z7072 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z643,(R Z4190 u86 86),Z643,Z643⟩,⟨Z1454,(R Z5345 u86 86),Z1454,Z1454⟩,⟨Z2393,(R Z6672 u122 122),Z2393,Z2393⟩,⟨(R u63 Z3234 63),(R (R Z7233 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R (R Z7469 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z4704,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1843 u44 44),(R Z5757 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2647,(R (R Z6841 u68 68) u98 98),Z2647,Z2647⟩⟩,⟨⟨Z262,Z3683,Z7703,Z262⟩,⟨(R Z1074 u86 86),Z4924,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2049,(R Z5955 u68 68),Z2049,Z2049⟩,⟨(R u63 Z2814 63),Z6978,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z489,Z3866,Z7815,Z489⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5158 u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2300,Z6320,Z2300,Z2300⟩,⟨(R Z3119 u122 122),Z7126,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z690,(R (R Z4280 u86 86) u102 102),Z690,Z690⟩,⟨(R Z1499 u95 95),(R (R Z5374 u86 86) u103 103),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2476 u44 44),(R Z6716 u68 68),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3257 127),(R Z7254 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3525,(R (R Z7613 u44 44) u108 108),(R (R Z87 u68 68) u98 98)⟩,⟨(R u90 Z905 90),(R Z4765 u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5790 u102 102) u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2687,(R Z6866 u68 68),Z2687,Z2687⟩⟩,⟨⟨(R u15 Z309 15),Z3733,(R Z7734 u98 98),(R u15 Z309 15)⟩,⟨Z1094,Z4984,Z1094,Z1094⟩,⟨Z2107,(R (R Z6028 u68 68) u122 122),Z2107,Z2107⟩,⟨(R u49 Z2917 49),(R Z6999 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z524 15),(R Z3987 u86 86),(R (R Z7846 u44 44) u108 108),(R u15 Z524 15)⟩,⟨Z1382,(R Z5190 u120 120),Z1382,Z1382⟩,⟨Z2347,(R (R Z6515 u44 44) u108 108),Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z7157 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z714,(R Z4307 u86 86),Z714,Z714⟩,⟨(R u90 Z1545 90),(R (R Z5390 u86 86) u103 103),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2524 49),(R Z6744 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),(R (R Z7284 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z156,Z3585,Z7652,Z156⟩,⟨Z974,(R Z4798 u86 86),Z974,Z974⟩,⟨Z1938,(R (R Z5814 u102 102) u120 120),Z1938,Z1938⟩,⟨(R u113 Z2727 113),Z6894,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3771,(R (R Z7758 u98 98) u122 122),(R Z401 u68 68)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5048 u120 120),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2135,Z6119,Z2135,Z2135⟩,⟨(R Z2990 u26 26),(R (R Z7029 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4060 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1413 32),(R Z5274 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2363,Z6607,Z2363,Z2363⟩,⟨Z3201,Z7189,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),(R Z4556 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1734,(R (R Z5409 u86 86) u120 120),Z1734,Z1734⟩,⟨Z2541,(R Z6777 u68 68),Z2541,Z2541⟩,⟨Z3351,Z7351,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R Z7443 u122 122),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4652,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1818,(R Z5651 u120 120),Z1818,Z1818⟩,⟨(R u49 Z2607 49),(R (R Z6829 u68 68) u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3639,Z7685,(R u65 Z225 65)⟩,⟨(R Z1018 u88 88),(R Z4895 u120 120),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2037,Z5848,Z2037,Z2037⟩,⟨Z2777,Z6939,Z2777,Z2777⟩⟩,⟨⟨Z455,Z3832,(R (R Z7789 u44 44) u108 108),Z455⟩,⟨(R u90 Z1315 90),Z5128,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2211 u44 44),Z6208,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3073,Z7078,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z648 79),(R Z4224 u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1470 u31 31),(R (R Z5349 u86 86) u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2398 u102 102),(R (R Z6680 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3239 63),(R Z7238 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R (R Z7481 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4722 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z5761 u103 103),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2656,(R (R Z6845 u68 68) u98 98),Z2656,Z2656⟩⟩,⟨⟨Z270,Z3689,(R (R Z7713 u44 44) u108 108),Z270⟩,⟨(R u24 Z1080 24),(R Z4940 u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2055,(R Z5980 u68 68),Z2055,Z2055⟩,⟨Z2860,(R Z6982 u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u90 Z499 90),Z3878,(R (R Z7824 u44 44) u108 108),(R u90 Z499 90)⟩,⟨Z1343,(R Z5163 u102 102),Z1343,Z1343⟩,⟨Z2315,(R Z6448 u122 122),Z2315,Z2315⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R (R Z7132 u44 44) u98 98) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z695,(R Z4294 u86 86),Z695,Z695⟩,⟨(R u32 Z1504 32),(R Z5378 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2494,(R Z6723 u68 68),Z2494,Z2494⟩,⟨Z3264,(R (R Z7260 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,Z7630,(R u1 Z92 1)⟩,⟨Z937,(R Z4781 u120 120),Z937,Z937⟩,⟨Z1926,(R (R Z5794 u102 102) u103 103),Z1926,Z1926⟩,⟨(R Z2694 u120 120),(R (R Z6873 u68 68) u122 122),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3746,(R (R Z7740 u98 98) u122 122),(R u79 Z331 79)⟩,⟨(R u87 Z1167 87),Z5001,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2113,Z6043,Z2113,Z2113⟩,⟨(R u49 Z2930 49),Z7010,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4016 u102 102),(R Z7852 u122 122),(R u79 Z544 79)⟩,⟨(R Z1390 u95 95),(R (R Z5199 u86 86) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2351,Z6528,Z2351,Z2351⟩,⟨Z3177,(R (R Z7163 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z718,(R Z4434 u102 102),Z718,Z718⟩,⟨(R u32 (R u24 Z1621 24) 32),(R (R Z5396 u86 86) u103 103),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R u113 Z2528 113),(R Z6753 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z7288,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3595,Z7658,Z161⟩,⟨Z978,(R Z4859 u102 102),Z978,Z978⟩,⟨Z1942,(R (R Z5820 u103 103) u120 120),Z1942,Z1942⟩,⟨(R u113 Z2743 113),Z6902,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3792,(R (R (R (R Z7762 u44 44) u98 98) u108 108) u122 122),(R (R Z405 u68 68) u88 88)⟩,⟨(R u24 Z1201 24),(R Z5055 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2143,(R Z6132 u98 98),Z2143,Z2143⟩,⟨(R u63 Z3023 63),Z7034,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z612 u68 68),Z4098,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u90 Z1423 90),(R Z5288 u103 103),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2367,Z6615,Z2367,Z2367⟩,⟨Z3213,Z7194,Z3213,Z3213⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4598 u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1765,(R Z5413 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2545 49),(R (R Z6783 u68 68) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R (R Z7365 u44 44) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R (R (R Z7448 u44 44) u98 98) u108 108),(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4676,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1824,(R Z5679 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2622 113),(R Z6833 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3652,(R Z7689 u98 98),(R u65 Z233 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4905 u86 86),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2041,(R Z5860 u120 120),Z2041,Z2041⟩,⟨(R (R Z2801 u86 86) u120 120),Z6962,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z472,Z3848,Z7800,Z472⟩,⟨(R u90 Z1320 90),Z5134,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2230,(R (R Z6216 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3093,(R (R Z7102 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z659 79),(R Z4244 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,(R (R Z5354 u86 86) u102 102),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6688 u44 44) u108 108) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7245,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R (R Z7573 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4728 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R Z5766 u103 103),Z1871,Z1871⟩,⟨Z2665,(R (R (R Z6851 u44 44) u68 68) u108 108),Z2665,Z2665⟩⟩,⟨⟨Z284,Z3697,(R (R Z7724 u44 44) u108 108),Z284⟩,⟨Z1085,(R Z4945 u86 86),Z1085,Z1085⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5999 u68 68),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨Z2871,(R (R Z6987 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u90 Z504 90),Z3882,Z7830,(R u90 Z504 90)⟩,⟨(R Z1366 u31 31),Z5174,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2327,Z6488,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z704,(R Z4299 u86 86),Z704,Z704⟩,⟨(R u32 Z1514 32),(R (R (R Z5382 u86 86) u102 102) u103 103),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2503 u108 108),(R Z6727 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7268,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,Z7641,(R u65 Z126 65)⟩,⟨(R u87 Z948 87),(R (R Z4790 u86 86) u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1930,(R Z5801 u102 102),Z1930,Z1930⟩,⟨(R Z2698 u120 120),(R (R (R (R Z6877 u44 44) u68 68) u108 108) u122 122),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z353,Z3760,(R Z7745 u98 98),Z353⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z5026 u102 102) u120 120),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2121,Z6079,Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z7014,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4034,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1399 32),(R Z5203 u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2355,(R Z6547 u98 98),Z2355,Z2355⟩,⟨Z3187,Z7167,Z3187,Z3187⟩⟩,⟨⟨Z722,Z4442,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5400 u86 86) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),(R (R (R Z6759 u44 44) u68 68) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,Z7305,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z165,Z3613,Z7665,Z165⟩,⟨(R u24 Z983 24),(R Z4872 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1950,(R Z5827 u103 103),Z1950,Z1950⟩,⟨Z2756,Z6910,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z415 1),Z3799,(R Z7766 u98 98),(R u1 Z415 1)⟩,⟨(R Z1257 u26 26),(R Z5075 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2153,Z6140,Z2153,Z2153⟩,⟨(R u63 Z3037 63),Z7040,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4126 u86 86),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1430,(R Z5304 u120 120),Z1430,Z1430⟩,⟨Z2377,Z6632,Z2377,Z2377⟩,⟨Z3223,(R Z7201 u122 122),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4612 u102 102) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,(R Z5417 u86 86),Z1782,Z1782⟩,⟨(R u49 Z2549 49),(R Z6790 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R (R Z7389 u44 44) u108 108),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,Z7431,(R u1 Z6 1)⟩,⟨(R u79 Z753 79),(R Z4624 u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R (R Z5629 u103 103) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2574 113),(R Z6818 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3618,(R Z7672 u122 122),(R u1 Z200 1)⟩,⟨(R u24 Z989 24),(R Z4879 u103 103),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2030,(R Z5834 u103 103),Z2030,Z2030⟩,⟨Z2767,(R Z6916 u122 122),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z440 65),Z3817,Z7774,(R u65 Z440 65)⟩,⟨(R u90 Z1265 90),(R Z5082 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2169,Z6156,Z2169,Z2169⟩,⟨(R u127 Z3056 127),(R Z7052 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4168,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1445 u96 96),(R Z5342 u86 86),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2386,(R (R Z6656 u44 44) u108 108),Z2386,Z2386⟩,⟨(R Z3228 u122 122),Z7229,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,Z7459,(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z4692,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1834,(R Z5706 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2634 113),(R (R Z6838 u68 68) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z247,Z3679,(R (R Z7696 u98 98) u122 122),Z247⟩,⟨(R u87 Z1063 87),Z4919,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2046,(R Z5869 u120 120),Z2046,Z2046⟩,⟨Z2806,Z6974,Z2806,Z2806⟩⟩,⟨⟨(R Z484 u26 26),Z3861,(R (R Z7810 u44 44) u108 108),(R Z484 u26 26)⟩,⟨(R u90 Z1331 90),(R Z5154 u120 120),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2240 u108 108),Z6307,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3106,Z7121,Z3106,Z3106⟩⟩,⟨⟨Z683,(R Z4274 u86 86),Z683,Z683⟩,⟨(R Z1495 u95 95),(R Z5361 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6703,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7250 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,Z7586,(R u65 Z66 65)⟩,⟨(R Z888 u26 26),Z4749,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1896,(R Z5786 u120 120),Z1896,Z1896⟩,⟨Z2681,(R Z6860 u68 68),Z2681,Z2681⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3721,(R Z7731 u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1090 24),(R Z4950 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2084,(R Z6015 u68 68),Z2084,Z2084⟩,⟨(R u24 Z2878 24),(R (R (R Z6996 u44 44) u98 98) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z517 15),Z3976,(R Z7839 u122 122),(R u15 Z517 15)⟩,⟨Z1375,(R Z5187 u120 120),Z1375,Z1375⟩,⟨Z2343,Z6507,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z7152,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,(R (R Z4304 u86 86) u120 120),Z710,Z710⟩,⟨(R u90 Z1532 90),(R (R (R Z5387 u86 86) u102 102) u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2514 49),(R (R Z6738 u68 68) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7276,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨Z146,Z3577,(R Z7649 u98 98),Z146⟩,⟨Z970,(R Z4795 u86 86),Z970,Z970⟩,⟨Z1935,(R (R Z5811 u102 102) u120 120),Z1935,Z1935⟩,⟨(R u49 Z2707 49),Z6889,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z383,Z3765,(R Z7752 u98 98),Z383⟩,⟨(R u24 Z1194 24),(R Z5039 u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2131,Z6107,Z2131,Z2131⟩,⟨Z2977,(R (R Z7022 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z576,(R Z4057 u86 86),Z576,Z576⟩,⟨Z1404,(R Z5244 u120 120),Z1404,Z1404⟩,⟨Z2360,(R (R Z6583 u44 44) u108 108),Z2360,Z2360⟩,⟨Z3196,Z7177,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z730 15),Z4490,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5406 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z6769 u68 68) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,Z7344,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,(R (R Z7439 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R (R Z4638 u103 103) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1814 u103 103),(R Z5644 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2596 49),(R (R (R Z6824 u44 44) u68 68) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,(R (R Z7680 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z1005,(R Z4886 u120 120),Z1005,Z1005⟩,⟨Z2034,Z5843,Z2034,Z2034⟩,⟨Z2774,Z6930,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z449 65),Z3829,(R (R Z7782 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1274,(R Z5087 u86 86),Z1274,Z1274⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z6196 u98 98),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R u127 Z3063 127),Z7074,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4191 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1457,(R Z5346 u86 86),Z1457,Z1457⟩,⟨(R Z2395 u102 102),(R (R Z6675 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3235 63),Z7235,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7471,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4710 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1850,(R (R Z5758 u102 102) u120 120),Z1850,Z1850⟩,⟨Z2652,(R (R Z6842 u68 68) u98 98),Z2652,Z2652⟩⟩,⟨⟨Z263,Z3684,(R (R Z7707 u44 44) u108 108),Z263⟩,⟨(R u24 Z1077 24),(R Z4934 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2050,(R Z5959 u68 68),Z2050,Z2050⟩,⟨(R Z2829 u23 23),Z6979,(R Z2829 u23 23),(R Z2829 u23 23)⟩⟩,⟨⟨(R u90 Z491 90),Z3868,(R Z7817 u122 122),(R u90 Z491 90)⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z5160 u102 102),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2303,(R (R Z6332 u44 44) u108 108),Z2303,Z2303⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7129 u98 98),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z691,(R (R Z4282 u86 86) u103 103),Z691,Z691⟩,⟨Z1500,(R Z5375 u86 86),Z1500,Z1500⟩,⟨(R Z2477 u44 44),(R Z6719 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3258 127),(R Z7255 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R (R Z7624 u44 44) u108 108),Z88⟩,⟨(R u90 Z910 90),Z4766,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5791 u102 102) u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2688,(R Z6867 u68 68),Z2688,Z2688⟩⟩,⟨⟨(R u15 Z315 15),Z3735,(R (R (R Z7736 u44 44) u98 98) u108 108),(R u15 Z315 15)⟩,⟨Z1095,(R Z4988 u120 120),Z1095,Z1095⟩,⟨Z2108,Z6031,Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3988 u86 86),(R (R (R Z7847 u44 44) u108 108) u122 122),(R u15 Z531 15)⟩,⟨Z1387,(R Z5195 u86 86),Z1387,Z1387⟩,⟨Z2348,(R (R Z6516 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z715,(R Z4308 u86 86),Z715,Z715⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5393 u86 86) u103 103),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2525 113),(R (R Z6747 u68 68) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R (R Z7285 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z158,Z3589,Z7653,Z158⟩,⟨(R u24 Z975 24),(R Z4835 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1939,(R (R Z5815 u102 102) u120 120),Z1939,Z1939⟩,⟨(R u113 Z2732 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3774,(R (R (R Z7759 u44 44) u98 98) u108 108),(R (R Z402 u68 68) u88 88)⟩,⟨(R u24 Z1198 24),(R Z5051 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨(R Z2991 u26 26),(R (R (R Z7030 u44 44) u108 108) u122 122),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4086 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1414,(R (R Z5277 u102 102) u103 103),Z1414,Z1414⟩,⟨Z2364,Z6608,Z2364,Z2364⟩,⟨Z3203,Z7190,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z735 15),(R Z4580 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1735,(R Z5410 u86 86),Z1735,Z1735⟩,⟨(R u49 Z2542 49),(R (R Z6778 u68 68) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R Z7355 u98 98),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3445,(R Z7444 u98 98),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4661 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1819,(R Z5663 u102 102),Z1819,Z1819⟩,⟨(R u49 Z2610 49),(R Z6830 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R Z7686 u122 122),(R u65 Z226 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4898 u120 120),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2038,(R Z5850 u120 120),Z2038,Z2038⟩,⟨Z2778,(R (R Z6941 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z459,Z3842,(R (R (R Z7790 u44 44) u108 108) u122 122),Z459⟩,⟨(R u90 Z1316 90),(R Z5129 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2212 u44 44),Z6211,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3082,Z7079,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z656 79),Z4232,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1471 u31 31),(R Z5350 u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2400 u102 102),(R (R Z6683 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3241 63),Z7239,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R (R (R Z7482 u44 44) u108 108) u122 122),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4724 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5763 u103 103),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2658,(R (R Z6846 u68 68) u98 98),Z2658,Z2658⟩⟩,⟨⟨Z272,Z3690,Z7714,Z272⟩,⟨Z1081,(R Z4942 u86 86),Z1081,Z1081⟩,⟨Z2074,(R Z5987 u68 68),Z2074,Z2074⟩,⟨(R u24 Z2863 24),Z6983,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z500,Z3879,(R (R Z7825 u44 44) u108 108),Z500⟩,⟨(R Z1362 u31 31),(R Z5164 u102 102),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2318,(R Z6456 u98 98),Z2318,Z2318⟩,⟨Z3124,(R Z7133 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z696,(R Z4296 u86 86),Z696,Z696⟩,⟨Z1508,(R (R Z5379 u86 86) u120 120),Z1508,Z1508⟩,⟨Z2495,(R Z6724 u68 68),Z2495,Z2495⟩,⟨(R u63 Z3265 63),Z7262,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3553,Z7636,(R u1 Z101 1)⟩,⟨(R Z938 u23 23),(R Z4786 u86 86),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1927,(R (R Z5795 u102 102) u103 103),Z1927,Z1927⟩,⟨(R Z2695 u120 120),(R (R (R Z6874 u44 44) u68 68) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3756,(R Z7741 u98 98),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u87 Z1168 87),(R Z5018 u120 120),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2115,Z6059,Z2115,Z2115⟩,⟨(R u49 Z2932 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4018 u103 103),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1392 u95 95),(R (R Z5200 u86 86) u103 103),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2352,(R Z6532 u122 122),Z2352,Z2352⟩,⟨Z3182,(R (R Z7164 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z719,(R Z4436 u102 102),Z719,Z719⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5397 u86 86),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2529 113),(R (R Z6754 u68 68) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3319,Z7290,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z162,Z3596,Z7660,Z162⟩,⟨Z980,(R Z4865 u120 120),Z980,Z980⟩,⟨Z1943,(R Z5824 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2744 113),Z6905,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z3793,(R Z7763 u98 98),Z406⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5056,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2144,Z6135,Z2144,Z2144⟩,⟨(R u63 Z3024 63),(R Z7036 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4100,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u90 Z1424 90),(R (R Z5289 u103 103) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2368,Z6619,Z2368,Z2368⟩,⟨Z3217,Z7195,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),(R Z4600 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,(R Z5414 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2546 49),(R Z6785 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,Z7368,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z7450 u98 98),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z4681 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1825,(R Z5683 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2623 113),(R (R (R Z6834 u44 44) u68 68) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3654,(R Z7690 u98 98),(R u65 Z237 65)⟩,⟨Z1023,Z4908,Z1023,Z1023⟩,⟨Z2042,(R Z5861 u120 120),Z2042,Z2042⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z6966 u44 44) u108 108),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z474,Z3849,Z7801,Z474⟩,⟨(R u90 Z1322 90),(R Z5135 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2231,Z6223,Z2231,Z2231⟩,⟨(R Z3094 u44 44),Z7104,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4261 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,(R (R Z5355 u86 86) u103 103),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6691,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z7246,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,Z7575,(R u1 Z42 1)⟩,⟨Z864,Z4732,Z864,Z864⟩,⟨Z1873,(R Z5767 u103 103),Z1873,Z1873⟩,⟨Z2667,(R Z6853 u68 68),Z2667,Z2667⟩⟩,⟨⟨(R Z294 u86 86),Z3703,(R (R Z7725 u44 44) u108 108),(R Z294 u86 86)⟩,⟨Z1086,(R Z4946 u86 86),Z1086,Z1086⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z6007 u68 68),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u24 Z2872 24),Z6989,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u90 Z505 90),Z3883,(R Z7832 u122 122),(R u90 Z505 90)⟩,⟨(R Z1367 u31 31),(R Z5175 u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2328,(R Z6496 u98 98),Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R (R Z7147 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z705,(R Z4300 u86 86),Z705,Z705⟩,⟨(R u32 Z1515 32),(R (R Z5383 u86 86) u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2504,(R Z6729 u68 68),Z2504,Z2504⟩,⟨(R u63 Z3269 63),Z7270,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R Z7644 u98 98),(R u65 Z127 65)⟩,⟨(R u87 Z949 87),(R (R Z4791 u86 86) u103 103),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1931,(R (R Z5804 u102 102) u120 120),Z1931,Z1931⟩,⟨(R Z2699 u120 120),(R Z6879 u68 68),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u24 Z365 24),Z3761,(R Z7746 u98 98),(R u24 Z365 24)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5027 u102 102),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2122,(R (R Z6083 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4036,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1400 32),(R Z5204 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2356,(R (R (R Z6551 u44 44) u98 98) u108 108),Z2356,Z2356⟩,⟨Z3188,Z7168,Z3188,Z3188⟩⟩,⟨⟨Z723,(R Z4458 u120 120),Z723,Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5401 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6760 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,Z7332,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z166,Z3614,Z7667,Z166⟩,⟨Z984,(R (R Z4873 u102 102) u120 120),Z984,Z984⟩,⟨Z1978,(R Z5828 u103 103),Z1978,Z1978⟩,⟨Z2757,Z6911,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z426 1),Z3810,(R (R Z7767 u98 98) u122 122),(R u1 Z426 1)⟩,⟨(R Z1259 u26 26),(R Z5078 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2154,Z6147,Z2154,Z2154⟩,⟨(R u127 Z3045 127),Z7042,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4154 u102 102),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u90 Z1434 90),(R Z5307 u120 120),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2378,(R (R Z6635 u44 44) u108 108),Z2378,Z2378⟩,⟨(R Z3224 u122 122),(R (R Z7222 u44 44) u108 108),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4616 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,(R Z5595 u120 120),Z1783,Z1783⟩,⟨(R u49 Z2550 49),(R Z6791 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R (R Z7390 u44 44) u108 108),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34974 ok34974)
