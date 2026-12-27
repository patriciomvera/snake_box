import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s33200 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293511) (lf 8117315071340380995604) (lf 155653)) (node (lf 819750800901554310) (lf 1008885487810969616) (lf 1044946171472969802) (lf 819750800901554310)) (node (lf 12322920488879339913230) (lf 1116988373153251374) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 1099000916973879352) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187977) (lf 3473785) (lf 6789203550022498926628) (lf 1187977)) (node (lf 131403384971431) (lf 981870486713860124) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 8855446067257749012544) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130775) (lf 747672307484426248) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946329107) (lf 107213926793256) (lf 8560199068592405823526) (lf 1946329107)) (node (lf 135801968320663) (lf 783720896249823272) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556701) (lf 81370235961356) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 8560172030501967134728) (lf 1056863) (lf 1056863))) (node (node (lf 270359) (lf 1116994973108994106) (lf 8560172056890246201400) (lf 270359)) (node (lf 11806492703664705568800) (lf 7084333445201925619756) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 747687704472633380) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 882803388063301644) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3293523) (lf 7305739396888977145876) (lf 1597579)) (node (lf 10920940896786378424328) (lf 783705505637187600) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1974417) (lf 963870381587464246) (lf 1974417) (lf 1974417)) (node (lf 1657395039200723048) (lf 1098986074036666436) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1946296333) (lf 878287698908119056) (lf 9002839860469435924516) (lf 1946296333)) (node (lf 1080969475363537040) (lf 9297933718055750565916) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 66526426882133) (lf 1117010363385823316) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943288) (lf 6789068426640514777096) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 138549404860456) (lf 8560199070791429079082) (lf 14429642899)) (node (lf 66524816023593) (lf 1008901980485435432) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 108858027065356) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 8560280116893024223240) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 1116998268757762112) (lf 8560280143281303289912) (lf 1237135)) (node (lf 12027736550504854511682) (lf 7896071249239915102252) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 90166329540644) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 1098979471933243404) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 8560199058696801173524) (lf 11074084997)) (node (lf 129204361715851) (lf 7600923328666862616592) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222074355730) (lf 927843783457488954) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 1004423676739420234) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 1080953530431176720) (lf 9002920925262728740900) (lf 13892706439)) (node (lf 3825623061) (lf 8855274910680699322396) (lf 3825623061) (lf 3825623061)) (node (lf 138003542139091) (lf 9298239994716249522262) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 738665112927502344) (lf 2056315) (lf 2056315))) (node (node (lf 101165808386184) (lf 1080971124496269356) (lf 9002893911361545863218) (lf 101165808386184)) (node (lf 1126004372998078618) (lf 105558753935400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942181) (lf 134153237331980) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 81371108376588) (lf 8657838145) (lf 8657838145))) (node (node (lf 1581217) (lf 131954482479188) (lf 8117513256112264724548) (lf 1581217)) (node (lf 1613961) (lf 1135001672419541036) (lf 1613961) (lf 1613961)) (node (lf 16175145191) (lf 1004410480183771174) (lf 16175145191) (lf 16175145191)) (node (lf 3162411) (lf 111056580591628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 6789149506826970382372) (lf 11208351879)) (node (lf 7315234829) (lf 8043744265628499492880) (lf 7315234829) (lf 7315234829)) (node (lf 64327135158341) (lf 9150512907644345892928) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 127550328922200) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 864780749122306076) (lf 765703203366191142) (lf 5570207763)) (node (lf 958485) (lf 9298086840443081441308) (lf 958485) (lf 958485)) (node (lf 68725987057755) (lf 860288693024784392) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 7305712368694143107080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 9002956961756329164850) (lf 1286173)) (node (lf 4362444829) (lf 136347495596072) (lf 4362444829) (lf 4362444829)) (node (lf 1925283) (lf 1004411578487455764) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 801731996492808204) (lf 3260675) (lf 3260675))) (node (node (lf 6778331173) (lf 1135039060579942512) (lf 909835983628353606) (lf 6778331173)) (node (lf 7315480645) (lf 9297978763947629002798) (lf 7315480645) (lf 7315480645)) (node (lf 1126030764498567338) (lf 1004411580500721714) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3350935) (lf 127550597431308) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 765693307761541140) (lf 286739)) (node (lf 8486322024707295297670) (lf 6715389541134645952528) (lf 115455969394770) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 9298167915131978907694) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 1004413780731969604) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885902347) (lf 3219847) (lf 7748434241857140441124) (lf 2885902347)) (node (lf 12953444525) (lf 1134992876326158364) (lf 12953444525) (lf 12953444525)) (node (lf 103367511432038939215151126) (lf 9298239982621621616704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 882780298318807048) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 105557411561507) (lf 1098969576328855590) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 927836086473162792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 122606552645644) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 7748542312855034740744) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 105558753935395) (lf 891813888537444408) (lf 188431)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 860288694903832612) (lf 15369543845) (lf 15369543845)) (node (lf 3490065) (lf 990889780730806284) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3490135) (lf 828743702544842772) (lf 1089541)) (node (lf 58827831894059) (lf 8855220860888101011472) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 8855401025763917086774) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974511) (lf 1004413780866187334) (lf 1974511) (lf 1974511))) (node (node (lf 1171471) (lf 878296495001272336) (lf 8117450188125295378468) (lf 1171471)) (node (lf 3959873587) (lf 8264925057125391384604) (lf 3959873587) (lf 3959873587)) (node (lf 1549291054346977364) (lf 1117012562409111636) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775554745) (lf 666607518889443336) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659209) (lf 864785697394393132) (lf 1098971775352274986) (lf 10134659209)) (node (lf 16711688377) (lf 100061195714600) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 115455096930316) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 9003056017858387312648) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 1135014321366990912) (lf 9003056044246666379320) (lf 1318945)) (node (lf 14430101703) (lf 9150449846254446313516) (lf 14430101703) (lf 14430101703)) (node (lf 1908841) (lf 1044925280483532836) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 107758045659148) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 945837292856688660) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 8265006115321614434320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1089990970954113218) (lf 1116994970223018042) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 111063493083210) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 1134996725959720976) (lf 990882084149723172) (lf 9346855575561)) (node (lf 958515) (lf 864776895999770652) (lf 958515) (lf 958515)) (node (lf 138003407855819) (lf 122605479125012) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266907) (lf 6789149491433807593480) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959644179) (lf 1135014320024813612) (lf 8117459203021131530290) (lf 3959644179)) (node (lf 4362559533) (lf 1080969471201902632) (lf 4362559533) (lf 4362559533)) (node (lf 106994141370981130044981282) (lf 1004392886789505044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 801730896981164044) (lf 17249050817) (lf 17249050817))) (node (node (lf 1335331) (lf 1008923977362178134) (lf 1044942872669519940) (lf 1335331)) (node (lf 6107553867) (lf 8265123224305089069100) (lf 6107553867) (lf 6107553867)) (node (lf 16712016101) (lf 1098983323579875366) (lf 16712016101) (lf 16712016101)) (node (lf 3326251) (lf 1098989367538040844) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3408241) (lf 747687704002871332) (lf 13356032135)) (node (lf 25841409253391) (lf 8855419019271705673744) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672078421) (lf 1008911876090396736) (lf 64327672078421) (lf 64327672078421)) (node (lf 138555110105330) (lf 134155384815704) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 82814444134824463330082835) (lf 85767544659996) (lf 801732000385220646) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 1080949679992766492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398294557) (lf 909801897895477256) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389566557) (lf 8117369107938839773192) (lf 8389566557) (lf 8389566557))) (node (node (lf 1946329101) (lf 963877534855512118) (lf 1098976173398622258) (lf 1946329101)) (node (lf 1024045) (lf 1117010363385823272) (lf 1024045) (lf 1024045)) (node (lf 1876069) (lf 1004418175557320724) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 990883183660941324) (lf 3326211) (lf 3326211))) (node (node (lf 125355869642914) (lf 6862891436130552741904) (lf 1044943972449714246) (lf 125355869642914)) (node (lf 7315480589) (lf 8043645202929371578414) (lf 7315480589) (lf 7315480589)) (node (lf 8389533805) (lf 122607492595762) (lf 8389533805) (lf 8389533805)) (node (lf 3506497) (lf 6567779561946705330196) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 7453286327881157722132) (lf 1204357)) (node (lf 31338833174537) (lf 7895981161854204739600) (lf 1044956066809086040) (lf 31338833174537)) (node (lf 1843407) (lf 8855274924974350483510) (lf 1843407) (lf 1843407)) (node (lf 8855513644349823500462) (lf 122608700555332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 3506557) (lf 9002812838871671652388) (lf 13624369291)) (node (lf 16174817455) (lf 7084324429206577840156) (lf 16174817455) (lf 16174817455)) (node (lf 118211661586583) (lf 8043744299713359953998) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 74772696367112) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 119857706909736) (lf 9003056034351061729318) (lf 5838659603)) (node (lf 3825655849) (lf 1008900880973791272) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520860) (lf 122606955347980) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 909801898767892488) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 981890282822516800) (lf 909828287046959160) (lf 1319063)) (node (lf 1614019) (lf 7084387488397454164012) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1004410480049553444) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 882806686598234124) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 882786896731209748) (lf 4630585349)) (node (lf 102816082665643) (lf 7896026197850478526480) (lf 102816082665643) (lf 102816082665643)) (node (lf 63227623530515) (lf 9298276005921082507318) (lf 63227623530515) (lf 63227623530515)) (node (lf 1990771) (lf 1044943972181205062) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 864780748316999696) (lf 7453376408669798318116) (lf 5301739535)) (node (lf 133603213598867) (lf 6863008536317934354460) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 1135030259721961556) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 6567779555349635563528) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416458901) (lf 94568939421740) (lf 9002839868166017318962) (lf 12416458901)) (node (lf 3959775259) (lf 1135007169977434152) (lf 3959775259) (lf 3959775259)) (node (lf 106390194929471084095537184) (lf 14965997580) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 801722100888010764) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346513) (lf 1080977171206242382) (lf 9002902928456405270596) (lf 4362346513)) (node (lf 127008023109831) (lf 8043708252224643252268) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 1098968476817285156) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309861) (lf 1098986069003108364) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 1098959680724205588) (lf 4764803079)) (node (lf 24741897609229) (lf 7896134284241535614992) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 9298140900131284402234) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131123) (lf 115455096979538) (lf 8121131123) (lf 8121131123))) (node (node (lf 1224996691971784712) (lf 107212853018652) (lf 8560280132286187012132) (lf 1224996691971784712)) (node (lf 466981) (lf 8855301932278463594524) (lf 466981) (lf 466981)) (node (lf 9224371956933029675210) (lf 666607518017028104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 8117315064743311228936) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 878307492130979886) (lf 909824987169898546) (lf 12550643867)) (node (lf 483357) (lf 1008919572671741992) (lf 483357) (lf 483357)) (node (lf 1876163) (lf 801722101760671764) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 909817289648668684) (lf 17248952513) (lf 17248952513))) (node (node (lf 417827) (lf 1008926176385433690) (lf 990899677409542212) (lf 417827)) (node (lf 120410416439435) (lf 9150593961442522431532) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 93465736896554) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 1098993765584617484) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541129293829) (lf 3506545) (lf 9002758795676143108132) (lf 22541129293829)) (node (lf 11142328850567594819598) (lf 9298275985030361579536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610133) (lf 8265105220901695832128) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 1099000919389798492) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1008892084880695324) (lf 8560118003799113007142) (lf 14161191059)) (node (lf 101717107957927) (lf 9150548916650155622428) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 1044909887320743944) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719069) (lf 7305739390291907379208) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 1135007172595253302) (lf 1044932977333436466) (lf 121506572230805)) (node (lf 516155) (lf 1135026961187029032) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 1004423673115541524) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 828755793682972684) (lf 3178761) (lf 3178761))) (node (node (lf 30239724216359) (lf 9150287701274697891856) (lf 945866979670638666) (lf 30239724216359)) (node (lf 7315628045) (lf 9298023799943902789678) (lf 7315628045) (lf 7315628045)) (node (lf 110016824881924623630630956) (lf 882810542673657912) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195205) (lf 7748371182666264117268) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 8560090972305744085012) (lf 1204359)) (node (lf 57728185999397) (lf 9150359758868735950864) (lf 134148204101720) (lf 57728185999397)) (node (lf 15101190289) (lf 8855301946572114755638) (lf 15101190289) (lf 15101190289)) (node (lf 13577380161132323242088) (lf 1044942872669577284) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140957195) (lf 3441023) (lf 828752497295687716) (lf 1140957195)) (node (lf 16174817425) (lf 8043555121041219354652) (lf 16174817425) (lf 16174817425)) (node (lf 1108007568553951382) (lf 9298140911126400680014) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528305946681) (lf 1098953083653816328) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1237127) (lf 131952334995496) (lf 801734199408476202) (lf 1237127)) (node (lf 66524279136297) (lf 864786790262095912) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 105015708942348) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 990866690986934280) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 1008913531800387648) (lf 990893079266000952) (lf 1269911)) (node (lf 1613893) (lf 8855274919476792344620) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1004413778584485924) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 101160975794188) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 9002893894868871446548) (lf 2483200005)) (node (lf 129205167038635) (lf 837748701165731856) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020456222141603906) (lf 8265006138411358617658) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332435) (lf 1099000917913403462) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 963877532305375248) (lf 909817290588504100) (lf 11745239183)) (node (lf 1089973376418857106) (lf 7084387479601361141788) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104575551798932480008470554) (lf 8265123247394833252438) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284664) (lf 7748371176069194350600) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87970997764232) (lf 981891932693938220) (lf 882803389405626418) (lf 87970997764232)) (node (lf 138001260109979) (lf 1080966172666970152) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304993) (lf 127558314950668) (lf 15101304993) (lf 15101304993)) (node (lf 8658034785) (lf 945837291111350284) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805813393) (lf 117660831105108) (lf 8560199085085080240196) (lf 10805813393)) (node (lf 1908935) (lf 981879282807242796) (lf 1908935) (lf 1908935)) (node (lf 13282196222757368004648) (lf 1004400584578973734) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309863) (lf 1044943972181000204) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9003056024455457079316) (lf 9597689991)) (node (lf 59926403964941) (lf 1008885487811330064) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972369429) (lf 927847081992372288) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131109) (lf 115455969452114) (lf 8121131109) (lf 8121131109))) (node (node (lf 1187977) (lf 819744752848519196) (lf 9003056033251550101540) (lf 1187977)) (node (lf 7852204069) (lf 7896134290838605381660) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956382669815962) (lf 1004392885984198664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 8560054936911655288840) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 107214061338670) (lf 945853784188928050) (lf 12550627467)) (node (lf 8389091357) (lf 117653516222504) (lf 8389091357) (lf 8389091357)) (node (lf 1892547) (lf 882810540257738772) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 1044925280483049484) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 1080987068958376032) (lf 1098986069003436100) (lf 1466531)) (node (lf 1053955576127045770) (lf 9298276000423524368428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 882803388063408178) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 134148203937804) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188972292932182020) (lf 3277173) (lf 765702102512386084) (lf 1188972292932182020)) (node (lf 11745419407) (lf 837755296490520604) (lf 11745419407) (lf 11745419407)) (node (lf 64327135043605) (lf 8265123235300205346880) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 134148204101727) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 8117450189224807006246) (lf 14161240211)) (node (lf 135802102669479) (lf 9150593952646429409308) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321693) (lf 1098983321566609416) (lf 6510321693) (lf 6510321693)) (node (lf 139105000128732) (lf 828737105475076104) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 990879889489084564) (lf 963877535123947578) (lf 7453367412465659838520) (lf 990879889489084564)) (node (lf 1564859) (lf 1117024657037197352) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 81371108990996) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1044928579017981964) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 819734300642836496) (lf 1098989367538155594) (lf 88859811120682653817520134)) (node (lf 1495254456089477132) (lf 963865983540953134) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7584211023) (lf 1044940129259290680) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 9002749779680795328532) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 8560036929110215540756) (lf 90119)) (node (lf 1035927981531652258) (lf 1080943082922639376) (lf 9003056054142271029322) (lf 1035927981531652258)) (node (lf 13893198023) (lf 1135002771931168814) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812045835) (lf 3506553) (lf 7231925407792333471780) (lf 1812045835)) (node (lf 131403384971407) (lf 1008892084880736284) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106488855) (lf 9150593972437638709312) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 765686706262343688) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704491029) (lf 95668450738216) (lf 909818391442309158) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 819749693805658152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 122605478772748) (lf 8389369885) (lf 8389369885)) (node (lf 1007735) (lf 882780301003620360) (lf 1007735) (lf 1007735))) (node (node (lf 270351) (lf 1135009371618508858) (lf 882806689282687032) (lf 270351)) (node (lf 12953526433) (lf 783720898799976492) (lf 12953526433) (lf 12953526433)) (node (lf 15638241445) (lf 1004393987374891044) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 909824986230177804) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3342675) (lf 7748461254658811691028) (lf 1335443)) (node (lf 1400875) (lf 7895990169053459496976) (lf 1400875) (lf 1400875)) (node (lf 16175079569) (lf 1080963973643927606) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200706664) (lf 1098986069003329604) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3020038157) (lf 89619861667856) (lf 7453367401470543560740) (lf 3020038157)) (node (lf 131954281660560) (lf 6715398554930970476572) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526963769431) (lf 1135024762163740756) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 7231790284410349322248) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159239) (lf 783720904101576748) (lf 909820590465564714) (lf 12282159239)) (node (lf 12953526455) (lf 1116988373152940072) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 122608834625548) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 990866692060708872) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 1116999922857476160) (lf 990893080339775544) (lf 1564823)) (node (lf 12027664488512300269574) (lf 8043645201829859950636) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 122606553071652) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 891820483057057804) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 909808495837659156) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 864770298930003984) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410953375891) (lf 981886979388637242) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 1044946177043005514) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 1080971122617221136) (lf 945846087607533604) (lf 13892968591)) (node (lf 7852204083) (lf 9150422815860589019164) (lf 7852204083) (lf 7852204083)) (node (lf 121510733439131) (lf 9298167939321234718810) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 9002749773083725561864) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 1116987276527599660) (lf 7453376416366379712562) (lf 1269787)) (node (lf 1126004372998013082) (lf 963875879145439272) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 827427) (lf 134148203995148) (lf 827427) (lf 827427)) (node (lf 17249050873) (lf 1098959680723648524) (lf 17249050873) (lf 17249050873))) (node (node (lf 1843361) (lf 136352529055828) (lf 945863681135755332) (lf 1843361)) (node (lf 1908873) (lf 8265105209906579554348) (lf 1908873) (lf 1908873)) (node (lf 16712016103) (lf 1004411579695415334) (lf 16712016103) (lf 16712016103)) (node (lf 3195179) (lf 990902974870536204) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 7231871364596804927524) (lf 13355835527)) (node (lf 11611234469) (lf 8265105194513416765456) (lf 11611234469) (lf 11611234469)) (node (lf 46734814781461) (lf 9298086860234290741312) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 12818677848) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570224147) (lf 878307490923020316) (lf 7231925408891845099558) (lf 5570224147)) (node (lf 7852040213) (lf 963856087936303132) (lf 7852040213) (lf 7852040213)) (node (lf 53332555816989) (lf 882780300131205128) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 7453286321284087955464) (lf 2072701) (lf 2072701))) (node (node (lf 1946378253) (lf 1135002774548742190) (lf 990889780731117618) (lf 1946378253)) (node (lf 8389140525) (lf 138546787287080) (lf 8389140525) (lf 8389140525)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 828753594659684364) (lf 3285391) (lf 3285391))) (node (node (lf 3020201989) (lf 702640709391581200) (lf 9002920943954426413126) (lf 3020201989)) (node (lf 5033730061) (lf 8264979110216524578862) (lf 5033730061) (lf 5033730061)) (node (lf 68727060930667) (lf 1004418177570586674) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375425) (lf 1099005860212703244) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 6789203541226405904404) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 7084324422609508073488) (lf 1098993765584666706) (lf 31338833174565)) (node (lf 13893165199) (lf 9150666020136072118318) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 945863680263340100) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 3309947) (lf 801730899531415588) (lf 11476787339)) (node (lf 11745468561) (lf 6420241642551826022428) (lf 11745468561) (lf 11745468561)) (node (lf 103367511432038939215052822) (lf 9298276011418640646208) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 891787497707765768) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 105564055535656) (lf 8560280133385698639910) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 94563637493800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218653) (lf 122606686879756) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 909801897425715208) (lf 909407) (lf 909407))) (node (node (lf 778255) (lf 105558753960000) (lf 909828285704781880) (lf 778255)) (node (lf 581699) (lf 819749695819005996) (lf 581699) (lf 581699)) (node (lf 1099005867796758692) (lf 1004403882979688484) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522833) (lf 1044932977064558604) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3178841) (lf 9002839851673342902292) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 9150368766067990708240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 63227757764691) (lf 9150593966940080570422) (lf 63227757764691) (lf 63227757764691)) (node (lf 17248952553) (lf 945864779774967878) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973579) (lf 819744752043212816) (lf 8560172045895129923620) (lf 1140973579)) (node (lf 3691405331) (lf 8855220867485170778140) (lf 3691405331) (lf 3691405331)) (node (lf 1549304248486510676) (lf 1135026961187029076) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 136905775456441) (lf 9002677715489687502856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416376981) (lf 878307491996762156) (lf 7231952437086679138354) (lf 12416376981)) (node (lf 136352328261814) (lf 1008906378532012072) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 122609640030220) (lf 1843297) (lf 1843297)) (node (lf 1827007) (lf 1098953083654602760) (lf 1827007) (lf 1827007))) (node (node (lf 2214830097) (lf 113262784577614) (lf 1098979471933669432) (lf 2214830097)) (node (lf 13893165191) (lf 9298023798844391161900) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 90167202013220) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 990899676335603724) (lf 3178789) (lf 3178789)))) (node (node (node (lf 882795696851320965) (lf 3514795) (lf 9002956945263654748180) (lf 882795696851320965)) (node (lf 8633913991695749628042) (lf 8855301925681393827856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981902380672499858) (lf 1135009369000935482) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 111057922941002) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 1135014318145765392) (lf 1044925280483475492) (lf 18143082815497)) (node (lf 3422855189) (lf 7896071240443822080028) (lf 3422855189) (lf 3422855189)) (node (lf 120410684874907) (lf 122606552866852) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 7231871349203642138632) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 819750800632234030) (lf 8560181060790966075442) (lf 6107389979)) (node (lf 4362559517) (lf 1116998268757737512) (lf 4362559517) (lf 4362559517)) (node (lf 1892581) (lf 860278798225293332) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 828752495148040204) (lf 17249018097) (lf 17249018097))) (node (node (lf 303139) (lf 1080981571400237142) (lf 107759388000324) (lf 303139)) (node (lf 6107521035) (lf 8855419034664868462636) (lf 6107521035) (lf 6107521035)) (node (lf 16712081641) (lf 1099000915765919782) (lf 16712081641) (lf 16712081641)) (node (lf 3359023) (lf 115454627168268) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3441009) (lf 8117315080136474017828) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 9150566924451595370512) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076821) (lf 1080969471202066496) (lf 51133264076821) (lf 51133264076821)) (node (lf 136355885498596) (lf 1044956066809110620) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10134659219) (lf 107212853379100) (lf 9002812839971183280166) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 1116978477548601372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 945830694914506760) (lf 8389369947) (lf 8389369947)) (node (lf 8389501021) (lf 8560090965708674318344) (lf 8389501021) (lf 8389501021))) (node (node (lf 6241361941) (lf 981884785264377910) (lf 8560280139982768406578) (lf 6241361941)) (node (lf 1024029) (lf 1008926169741606952) (lf 1024029) (lf 1024029)) (node (lf 7315726437) (lf 105013293285396) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 1044926379994693644) (lf 3350935) (lf 3350935))) (node (node (lf 125355399856260) (lf 7084252365015470014480) (lf 1098987168515063878) (lf 125355399856260)) (node (lf 7315628101) (lf 8265006131814288850990) (lf 7315628101) (lf 7315628101)) (node (lf 68727060930605) (lf 97863783407666) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522881) (lf 6789140490831622602772) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 7748434233061047418900) (lf 1335429)) (node (lf 57728185999399) (lf 8043555114444149587984) (lf 120953527566424) (lf 57728185999399)) (node (lf 1974479) (lf 9297996782744185028662) (lf 1974479) (lf 1974479)) (node (lf 1974385) (lf 990899676537126980) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 3359103) (lf 7231952429390097743908) (lf 13624500363)) (node (lf 16174669969) (lf 7600833263271384809500) (lf 16174669969) (lf 16174669969)) (node (lf 135804116066455) (lf 8265105228598277226574) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295513) (lf 990866690986311688) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3691175943) (lf 123151745089571) (lf 1098969576329019430) (lf 3691175943)) (node (lf 8120639543) (lf 1080958476085461032) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232520860) (lf 105015306240012) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 9002920909869565952008) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 981891934036115520) (lf 945857082723811384) (lf 1319055)) (node (lf 1630403) (lf 837764094328520748) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 891802892548751396) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 891813885987192844) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 8117450179329202356244) (lf 1409392645)) (node (lf 96218878664843) (lf 8043600150440423374864) (lf 96218878664843) (lf 96218878664843)) (node (lf 63228026216531) (lf 7600923351756606799930) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 108858899685446) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 878307490117713936) (lf 891802893421166628) (lf 5301985295)) (node (lf 837769598262853778) (lf 7084369465202851627036) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278219) (lf 1117024657037197396) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 6789140484234552836104) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416360585) (lf 107213927120940) (lf 7305793456577180106802) (lf 12416360585)) (node (lf 8254873643) (lf 864793387331960872) (lf 8254873643) (lf 8254873643)) (node (lf 12987084341976450695200) (lf 120952655151116) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 828743699054886924) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830161) (lf 1080977173353726030) (lf 7748542345840383574084) (lf 6509830161)) (node (lf 127007486173319) (lf 8855364991469339918380) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642281) (lf 1099000915631702052) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 909835981346619404) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3228003) (lf 990873289130475540) (lf 4764852231)) (node (lf 59926403964965) (lf 8043708236831480463376) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133264076883) (lf 9150593969139103825978) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727329415253) (lf 122609640079442) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1224996691971768328) (lf 774708756574732316) (lf 990882085223497764) (lf 1224996691971768328)) (node (lf 466965) (lf 9150449837458353291292) (lf 466965) (lf 466965)) (node (lf 8191345281055680184474) (lf 1004384089891045384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 8560036922513145774088) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 95663149137955) (lf 8560199075189475590194) (lf 14698127515)) (node (lf 1024059) (lf 1080977167783411752) (lf 1024059) (lf 1024059)) (node (lf 1876131) (lf 801722103908155412) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 945846087204503564) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351843) (lf 1080983768276009050) (lf 9003002007648207601732) (lf 1351843)) (node (lf 129207314768011) (lf 9298167914032467279916) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742763) (lf 122606955888682) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 120952453791756) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1188959098322862084) (lf 3539313) (lf 6789167521225479897124) (lf 1188959098322862084)) (node (lf 11745452199) (lf 774704900767809564) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045637) (lf 8855401031261475225664) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 127550597431391) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 828753598149492774) (lf 12013723795)) (node (lf 101717107957911) (lf 8265123215508996046876) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057749) (lf 105012488142856) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 828737104132898824) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 864793393975787578) (lf 9003056040948131495986) (lf 121506840682645)) (node (lf 516151) (lf 1080987063388209192) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1044916484390510612) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 882798990016725004) (lf 3211529) (lf 3211529))) (node (node (lf 30239321546759) (lf 9297861653864642740240) (lf 9002956974950468698186) (lf 30239321546759)) (node (lf 1495254456089526340) (lf 927837186387722286) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1957999) (lf 882806688410271800) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 738671708655091732) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 801722104780570644) (lf 1597575)) (node (lf 57727112224777) (lf 9297933711458680799248) (lf 1044956067077619804) (lf 57727112224777)) (node (lf 16174932113) (lf 9150449851752004452406) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 1044957722250641476) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559941) (lf 3473791) (lf 8117396144929766834212) (lf 15944059559941)) (node (lf 105564794618000) (lf 8264916049926136627228) (lf 105564794618000) (lf 105564794618000)) (node (lf 1108007568553853078) (lf 9298239990318203011150) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621024345) (lf 6051198663690790535176) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1499287) (lf 136347495235619) (lf 828755795830571050) (lf 1499287)) (node (lf 4362543145) (lf 927837185984806952) (lf 4362543145) (lf 4362543145)) (node (lf 794719) (lf 101161445556236) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 1044909887320686600) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 1080969474624847936) (lf 1044936275599753272) (lf 1269903)) (node (lf 11953940565910645915652) (lf 9150422824656682041388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 945846088077295652) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 990893079265738764) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 8117459186528457113620) (lf 4630683653)) (node (lf 129204227498123) (lf 8043618164838932889616) (lf 129204227498123) (lf 129204227498123)) (node (lf 102157552558725185994768402) (lf 8855301948771138011194) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 1004418179181199434) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 981874338628845584) (lf 8117477209723059650596) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 837755298235498524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 8855446079352376918102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 738665111585325064) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101165808402580) (lf 1008900885470511148) (lf 8117450195821876772914) (lf 101165808402580)) (node (lf 138001260044443) (lf 1116994970222805032) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564941984) (lf 12818677772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 81369766199308) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329821) (lf 119859854393428) (lf 909834884116725828) (lf 12953329821)) (node (lf 1630345) (lf 1008900880974118956) (lf 1630345) (lf 1630345)) (node (lf 13282196226605860044840) (lf 860288695038050342) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326247) (lf 108858899480588) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 1098959680724369428) (lf 10134560903)) (node (lf 3020201997) (lf 1080943082922999824) (lf 3020201997) (lf 3020201997)) (node (lf 51132995625029) (lf 8043708263219759530048) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 122609640243282) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319057) (lf 837759151358033948) (lf 1098968476817391652) (lf 1319057)) (node (lf 7852204053) (lf 8043708243428550230044) (lf 7852204053) (lf 7852204053)) (node (lf 1810525) (lf 1004393985495842824) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 765686710691774472) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 963877534318641198) (lf 8117513246216660074546) (lf 14698111115)) (node (lf 532525) (lf 119852807913512) (lf 532525) (lf 532525)) (node (lf 1892515) (lf 882786897200971796) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 90167201529868) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 1117015865977405536) (lf 909835982286176326) (lf 1351717)) (node (lf 1053962173196812426) (lf 819750795330633774) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 882810542271004722) (lf 16846250187) (lf 16846250187)) (node (lf 3473719) (lf 1044956066809085964) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9731907719) (lf 3252619) (lf 8560054952304818077732) (lf 9731907719)) (node (lf 16040452263) (lf 864776894657396764) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 8855419045659984740416) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 134155384815724) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 1134996726765027356) (lf 8560172046994641551398) (lf 14161436819)) (node (lf 100617327796375) (lf 9298167905236374257692) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 1098953083654496264) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468896988) (lf 9002839845076273135624) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 120957017759898) (lf 1008908582051905594) (lf 7748515317645549535288) (lf 120957017759898)) (node (lf 1564855) (lf 1135039055815114792) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 122605479493652) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 93465736462348) (lf 3326217) (lf 3326217))) (node (node (lf 100617059360903) (lf 864770297587630096) (lf 8560280153176907939914) (lf 100617059360903)) (node (lf 1695823) (lf 981880382318870574) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 105015709368376) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 6567788569145960087572) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155655) (lf 3162443) (lf 747678909252026388) (lf 155655)) (node (lf 1035923583015338118) (lf 1116971880478474256) (lf 1098989367538319434) (lf 1035923583015338118)) (node (lf 16040714443) (lf 8855446057362144362542) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 1004411581708681284) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885787659) (lf 3539321) (lf 7305712384087305895972) (lf 2885787659)) (node (lf 131403384938639) (lf 1080949679992406044) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 9298167925027583557696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880279) (lf 801715503818178568) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046450943836164) (lf 100059182333987) (lf 990883183661350950) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 837764092583575592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 105014366601228) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 9002893888271801679880) (lf 1007727) (lf 1007727))) (node (node (lf 221207) (lf 927847087293972544) (lf 9002893914660080746552) (lf 221207)) (node (lf 17248559289) (lf 7895990184446622285868) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 1004396186398179364) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 945853783786012684) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3424597) (lf 828743701202665492) (lf 1597587)) (node (lf 32438747504683) (lf 8043564121643404345360) (lf 32438747504683) (lf 32438747504683)) (node (lf 131956429406352) (lf 1116992771199762486) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194345) (lf 1099000917779185732) (lf 16175194345) (lf 16175194345))) (node (node (lf 3020136461) (lf 107212047712272) (lf 7748515306650433257508) (lf 3020136461)) (node (lf 131954281644176) (lf 7084333436405832597532) (lf 131954281644176) (lf 131954281644176)) (node (lf 66526963769429) (lf 1008926169741606996) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 8117233999950018412552) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429642887) (lf 819749701120606252) (lf 93465736839210) (lf 14429642887)) (node (lf 136902151184567) (lf 1135002771930857512) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 111063492804620) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 9003001974662858768392) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 1135012667535654947) (lf 9003002001051137835064) (lf 1826967)) (node (lf 12027736546106338197510) (lf 8265006130714777223212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 990882084351082532) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 909834881834975244) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 945837291514511380) (lf 11074183301)) (node (lf 8633913991695816810658) (lf 7896071233846752313360) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605092909203) (lf 1008908577555513402) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 1044946171204460618) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 1116982327450206224) (lf 8560235096289913225252) (lf 7600842263877932630150)) (node (lf 417829) (lf 9297996768450533867548) (lf 417829) (lf 417829)) (node (lf 138003542139083) (lf 9150666047623862812768) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 6272640657369000624136) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 1116999921515298860) (lf 7748524321546269409330) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 981890277923356712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 134155384815628) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 747687700647411724) (lf 17249050865) (lf 17249050865))) (node (node (lf 12953329809) (lf 138551552344148) (lf 9002956971651933814852) (lf 12953329809)) (node (lf 127556637982856) (lf 8855401020266358947884) (lf 127556637982856) (lf 127556637982856)) (node (lf 136905372803301) (lf 1004413778718703654) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244331) (lf 1044946171204288524) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 7453232293481722200100) (lf 11208417415)) (node (lf 11611226276) (lf 9150548910053085855760) (lf 11611226276) (lf 11611226276)) (node (lf 64327135158293) (lf 963875879145603136) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 7248535640) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570256915) (lf 927848736091652124) (lf 7453286337776762372134) (lf 5570256915)) (node (lf 11363716797751540088852) (lf 981870486714220572) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 6241869909) (lf 1004410478170505224) (lf 6241869909) (lf 6241869909)) (node (lf 8389615725) (lf 7748434226463977652232) (lf 8389615725) (lf 8389615725))) (node (node (lf 18143888187405) (lf 837769597188259894) (lf 1044932977064869938) (lf 18143888187405)) (node (lf 8389140509) (lf 1008923970718318632) (lf 8389140509) (lf 8389140509)) (node (lf 1990819) (lf 1004413777510744084) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 882796790993436684) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 6346382602065745772560) (lf 990900775847395398) (lf 88255274378863047984037892)) (node (lf 7315628107) (lf 9297996778346138517550) (lf 7315628107) (lf 7315628107)) (node (lf 68727060930661) (lf 105015306551346) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 134148204101644) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 7231925398996240449556) (lf 1106053)) (node (lf 22542605918217) (lf 7600833256674315042832) (lf 9003002015344788996178) (lf 22542605918217)) (node (lf 16040714383) (lf 9298239972726016966702) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 1004418178778546244) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 3391869) (lf 8117369123332002562084) (lf 13624270987)) (node (lf 16174669997) (lf 6715389547731715719196) (lf 16174669997) (lf 16174669997)) (node (lf 103367511432038389123694614) (lf 1008919572671791182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577650871) (lf 909801896485683208) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 105557613084712) (lf 9003001991155533185062) (lf 1237015)) (node (lf 1515577) (lf 963864884028997672) (lf 1515577) (lf 1515577)) (node (lf 138553499295962) (lf 105014769303564) (lf 138553499295962) (lf 138553499295962)) (node (lf 115457138689183988937637950) (lf 8117477194329896861704) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 107215269298240) (lf 8117477220718175928376) (lf 86441664369572614215221262)) (node (lf 614467) (lf 8855256905078282829868) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 882810541331480612) (lf 1892455) (lf 1892455)) (node (lf 3391763) (lf 97863783038988) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 7453367392674450538516) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 9297942718657935556624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026200147) (lf 9150666024534118629430) (lf 63228026200147) (lf 63228026200147)) (node (lf 1974505) (lf 108858027212870) (lf 1974505) (lf 1974505))) (node (node (lf 1140973575) (lf 837759150552727568) (lf 882795694166409252) (lf 1140973575)) (node (lf 102816619585683) (lf 9150368772665060474908) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248956297302) (lf 1080987063388209236) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956283625) (lf 6125057697579801018376) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416376969) (lf 927836092177694764) (lf 8560118010396182773810) (lf 12416376969)) (node (lf 1531963) (lf 1080963973643681832) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695256) (lf 12818513932) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445859000902036996286) (lf 738671705165299724) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346525) (lf 963883583041880142) (lf 7453376426261984362564) (lf 4362346525)) (node (lf 15503909063) (lf 927836086876094508) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243881) (lf 122606553235492) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 1044942872669356044) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3539297) (lf 990873288056700948) (lf 1105927)) (node (lf 1417261) (lf 9150449830861283524624) (lf 1417261) (lf 1417261)) (node (lf 1089988771729391762) (lf 8855401027962940342330) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 122609103372362) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224988445433233416) (lf 89620666974236) (lf 90167201955876) (lf 1224988445433233416)) (node (lf 7852154917) (lf 8043645193033766928412) (lf 7852154917) (lf 7852154917)) (node (lf 138003407855771) (lf 74773166129160) (lf 138003407855771) (lf 138003407855771)) (node (lf 114248065300118170422165562) (lf 7453232278088559411208) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10537361555) (lf 837765199141748782) (lf 9002902918560800620594) (lf 10537361555)) (node (lf 8389140539) (lf 1135012667535654952) (lf 8389140539) (lf 8389140539)) (node (lf 1925349) (lf 1004393986301149204) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 882795691481792524) (lf 17249018081) (lf 17249018081))) (node (node (lf 319523) (lf 1117010368419266646) (lf 1098986069003272260) (lf 319523)) (node (lf 99740291233317385788735498) (lf 9298140892434703007788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465828) (lf 882798991828877354) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440943) (lf 1044950569250865164) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1122313) (lf 3457393) (lf 8560036937906308562980) (lf 1122313)) (node (lf 11142328850567594852390) (lf 9150593946049359642640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327403610181) (lf 1116998268757901376) (lf 64327403610181) (lf 64327403610181)) (node (lf 138554908754148) (lf 120953527591004) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 7231952430489609371686) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1134992876326518812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 74773166751752) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419804) (lf 9002812823478508863496) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6241361933) (lf 1008906383028650038) (lf 990889781804892210) (lf 6241361933)) (node (lf 8388976669) (lf 1080983764853276712) (lf 8388976669) (lf 8388976669)) (node (lf 7852597349) (lf 81370236518420) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 91266713174028) (lf 3482023) (lf 3482023))) (node (node (lf 1026915284114751620) (lf 702640712344371216) (lf 945866978328461386) (lf 1026915284114751620)) (node (lf 6241689613) (lf 8855301942174068244526) (lf 6241689613) (lf 6241689613)) (node (lf 7584194605) (lf 122607492759602) (lf 7584194605) (lf 7584194605)) (node (lf 3547567) (lf 7231862348601457147924) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 801722103438393364) (lf 1597573)) (node (lf 57727112241161) (lf 8264916043329066860560) (lf 1098999263142838360) (lf 57727112241161)) (node (lf 1695889) (lf 864791189650931766) (lf 1695889) (lf 1695889)) (node (lf 62129856946281) (lf 1004423676336767044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 909820593553129611) (lf 3383707) (lf 7305739405685070168100) (lf 909820593553129611)) (node (lf 12953428113) (lf 774704903452196892) (lf 12953428113) (lf 12953428113)) (node (lf 1108007568553951430) (lf 8265123242996786741326) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077785) (lf 1044909887320064008) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838921751) (lf 123156241842216) (lf 7231925411090868355114) (lf 5838921751)) (node (lf 35737953558569) (lf 1116987273641295912) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297944732) (lf 97862910623756) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105567) (lf 945830694444744712) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 1008911876090232867) (lf 945857084065988664) (lf 1564833)) (node (lf 1663171) (lf 8043618180232095678508) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1004411579561197604) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 909828284765110284) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 8560172037099036901396) (lf 2483134469)) (node (lf 129204361732267) (lf 9150404794865009737744) (lf 129204361732267) (lf 129204361732267)) (node (lf 63227757748243) (lf 864793388674187322) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679219) (lf 122608834936902) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 927848735286345744) (lf 9002902910864219226148) (lf 9731956875)) (node (lf 1089973376620322978) (lf 819740899725983772) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626206978123) (lf 1135039055815114836) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315284712) (lf 7231862342004387381256) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12416458889) (lf 963877534184423468) (lf 7453367409167124955186) (lf 12416458889)) (node (lf 102816351084699) (lf 102260219002920) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450662432) (lf 122610311200780) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067553) (lf 882786895388639244) (lf 8658067553) (lf 8658067553))) (node (node (lf 6510092321) (lf 1135020368882270286) (lf 909834882774548548) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 9298086849239174463532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 860285396503117862) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 108857557303308) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3309923) (lf 9003001981259928535060) (lf 4764917767)) (node (lf 3020251149) (lf 963849490866536464) (lf 3020251149) (lf 3020251149)) (node (lf 48933972369477) (lf 9298167921729048674362) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867093) (lf 1004423677276291154) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956873) (lf 878296495806578716) (lf 9003001990056021557284) (lf 9731956873)) (node (lf 958521) (lf 9298023790048298139676) (lf 958521) (lf 958521)) (node (lf 9224371956933029675162) (lf 860277697908342792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 747672312182259720) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 95668451049518) (lf 909824988512075826) (lf 12550627475)) (node (lf 3959791645) (lf 1117005965339246632) (lf 3959791645) (lf 3959791645)) (node (lf 1925351) (lf 1004400583371014164) (lf 1925351) (lf 1925351)) (node (lf 9482761497348356702400) (lf 90165859352588) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1368227) (lf 1080983770423492698) (lf 1044942872938086468) (lf 1368227)) (node (lf 1053962173398212802) (lf 9150666019036560490540) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255266891) (lf 1099000916034355242) (lf 8255266891) (lf 8255266891)) (node (lf 3424565) (lf 127550328864780) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061023700435124228) (lf 3178869) (lf 7231889378995314442276) (lf 9740061023700435124228)) (node (lf 11745452175) (lf 783712100156768284) (lf 11745452175) (lf 11745452175)) (node (lf 51132995510293) (lf 9150548936441364922432) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 127558314983528) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 9002839861568947552294) (lf 14161207443)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767837) (lf 74774039224328) (lf 53332555767837) (lf 53332555767837)) (node (lf 140754468946164) (lf 8117396129536604045320) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 87971467575444) (lf 878307492936286266) (lf 1098976173398786098) (lf 87971467575444)) (node (lf 516143) (lf 1117015860944044072) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 81371108728852) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 945849385739436044) (lf 3227913) (lf 3227913))) (node (node (lf 56628540153895) (lf 774698303698042896) (lf 1044946171204403274) (lf 56628540153895)) (node (lf 1495245658788495372) (lf 9150512897748741242926) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7584211051) (lf 1004410481391730744) (lf 7584211051) (lf 7584211051)) (node (lf 3293509) (lf 8560027921910960783380) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3195219) (lf 9002812830075578630164) (lf 1204363)) (node (lf 57728185999369) (lf 6715398548333900709904) (lf 9003056064037875679324) (lf 57728185999369)) (node (lf 1974497) (lf 9298023804341949300790) (lf 1974497) (lf 1974497)) (node (lf 1657386792662171752) (lf 107759388057668) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140957189) (lf 3539327) (lf 8560118002699601379364) (lf 1140957189)) (node (lf 131954281660588) (lf 8855211860285916020764) (lf 131954281660588) (lf 131954281660588)) (node (lf 9076798001593970114710) (lf 9298276019115222040654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 6124985639985762959368) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1761431) (lf 136350381572136) (lf 828755797172748330) (lf 1761431)) (node (lf 8120705081) (lf 95663149137960) (lf 8120705081) (lf 8120705081)) (node (lf 778331) (lf 122607894986764) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 74774039166984) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 1080971125838446656) (lf 101162318233656) (lf 1564827)) (node (lf 125357547602052) (lf 9297996777246626889772) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 1004418176631062564) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 1044936275599491084) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 891794097328144404) (lf 4630814725)) (node (lf 102816082649227) (lf 9150422809263519252496) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 9150449853951027707962) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 111057050468426) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 981891930814890000) (lf 8560199067492894195748) (lf 13892706443)) (node (lf 466995) (lf 7896044218846057807900) (lf 466995) (lf 466995)) (node (lf 104576584825608357357895706) (lf 9298167937122211463254) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 8117306057544056471560) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165137297544) (lf 1008913530458210348) (lf 8560172053591711318066) (lf 101165137297544)) (node (lf 855786745484361882) (lf 1135009369000722472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843877) (lf 7248535564) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 990873288056143884) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813469) (lf 123158389325908) (lf 9002920942854914785348) (lf 15100813469)) (node (lf 15637995657) (lf 1080958476085788716) (lf 15637995657) (lf 15637995657)) (node (lf 13282196226605860028456) (lf 1004403883113906214) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375401) (lf 1098987168514752524) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208302727) (lf 3260777) (lf 6272640672762163413028) (lf 11208302727)) (node (lf 7315234853) (lf 1116971880478834704) (lf 7315234853) (lf 7315234853)) (node (lf 64327672045651) (lf 8265069192104676802624) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566549) (lf 1099000918718709842) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 878304192388087836) (lf 6567806593440074252326) (lf 1204243)) (node (lf 303125) (lf 8265069172313467502620) (lf 303125) (lf 303125)) (node (lf 53332555817045) (lf 860285394489851912) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 6789203534629336137736) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 1008913530592428078) (lf 8560235103986494619698) (lf 14698373275)) (node (lf 532509) (lf 123151745450024) (lf 532509) (lf 532509)) (node (lf 1990891) (lf 1004410478975811604) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 1098968476816801804) (lf 3219847) (lf 3219847))) (node (node (lf 3020234789) (lf 1135030264486920288) (lf 8117477228414757322822) (lf 3020234789)) (node (lf 8634058124478159274122) (lf 8264961095818015064110) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 882803389875388466) (lf 16846250155) (lf 16846250155)) (node (lf 3506487) (lf 120953527566348) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122439) (lf 3424633) (lf 765702103854563364) (lf 1122439)) (node (lf 16040452239) (lf 927827290380107804) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 9150566950839874437184) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 666607512983797768) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 882796793678037030) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 9298239962830412316700) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 1099000913752653832) (lf 8389369941) (lf 8389369941)) (node (lf 1056891) (lf 7453367386077380771848) (lf 1056891) (lf 1056891))) (node (node (lf 120956816408724) (lf 1008913531397734458) (lf 882806687940509752) (lf 120956816408724)) (node (lf 1564847) (lf 1135043453861691432) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1099000914557960212) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 1098971775351734284) (lf 3244301) (lf 3244301))) (node (node (lf 127005875364007) (lf 79170474672144) (lf 990902975944425546) (lf 127005875364007)) (node (lf 12322920488879339946054) (lf 1008901980485746734) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 122607895412792) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 7231871355800711905300) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155659) (lf 3293515) (lf 6567806583544469602324) (lf 155659)) (node (lf 1035927981061849222) (lf 1134986279256391696) (lf 990907372917162066) (lf 1035927981061849222)) (node (lf 13893197967) (lf 9150593962542034059310) (lf 13893197967) (lf 13893197967)) (node (lf 16040943823) (lf 909834883244310596) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 3187075) (lf 7453286336677250744356) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 1116978477548240924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 9150666030031676768320) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 828737101985054728) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 102265520603176) (lf 1044926379995103270) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 864785690750451752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 90166329114636) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007711) (lf 7453376393276635529224) (lf 1007711) (lf 1007711))) (node (node (lf 221199) (lf 927848738507571264) (lf 891813887195267128) (lf 221199)) (node (lf 1153027620231119008) (lf 6863008545114027376684) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547813) (lf 1004400584444756004) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 97862440861708) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 8560117993903508357140) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 8264925050528321617936) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 1135007169977679926) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 909835982755938374) (lf 16175194345) (lf 16175194345))) (node (node (lf 80999653353768227677749252) (lf 774708755769425936) (lf 882795692824231972) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 783712102706954268) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498068) (lf 1080983764853276756) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775554793) (lf 8559955857719852957704) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429905047) (lf 837764099630121004) (lf 1044928579286925354) (lf 14429905047)) (node (lf 16711622839) (lf 864791188308672552) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 111057050353676) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 1044909887589253128) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 1135012670153392192) (lf 1044936275868319800) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 8855301941074556616748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 1044940127917113380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 945863679390810124) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 8117513229723985657876) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 8043645186436697161744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361344659) (lf 1080966172667183162) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 1044957722653294666) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 1116999919636250640) (lf 9002956954059747770404) (lf 1187857)) (node (lf 417813) (lf 7600923335263932383260) (lf 417813) (lf 417813)) (node (lf 121510733373595) (lf 9298276037806919712880) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332443) (lf 6567788562548890320904) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107144219) (lf 1135001675037114412) (lf 891810588660383794) (lf 6107144219)) (node (lf 532539) (lf 1008911876090232872) (lf 532539) (lf 532539)) (node (lf 942115) (lf 738671709124853780) (lf 942115) (lf 942115)) (node (lf 17249050849) (lf 765702099425329164) (lf 17249050849) (lf 17249050849))) (node (node (lf 15101075617) (lf 981902379597906006) (lf 990899676335767620) (lf 15101075617)) (node (lf 1663051) (lf 9150548925446248644652) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 122606687453222) (lf 16175145189) (lf 16175145189)) (node (lf 3309867) (lf 111057922768908) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 7748380198661611896868) (lf 13355901063)) (node (lf 1433647) (lf 8265123208911926280208) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 981890277923520576) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135043461982863588) (lf 134153237332056) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570453523) (lf 85767544397852) (lf 8560090982201348735014) (lf 5570453523)) (node (lf 1499191) (lf 1008892084881096732) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 1004411577682149384) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389566573) (lf 801715506368626696) (lf 8389566573) (lf 8389566573))) (node (node (lf 2214830093) (lf 878307492667850806) (lf 97863783350322) (lf 2214830093)) (node (lf 368669) (lf 1080981565829988392) (lf 368669) (lf 368669)) (node (lf 8929278100447367282850) (lf 945837291984273428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 909818389160312844) (lf 3318163) (lf 3318163))) (node (node (lf 94569074278532) (lf 6420169578360718196752) (lf 108858899628102) (lf 94569074278532)) (node (lf 6241738765) (lf 864786791604420654) (lf 6241738765) (lf 6241738765)) (node (lf 7584194661) (lf 97862910935090) (lf 7584194661) (lf 7584194661)) (node (lf 3473729) (lf 6125057704176870785044) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 7305712375291212873748) (lf 1138821)) (node (lf 57727112241189) (lf 774698306382430224) (lf 1098993765584830546) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 9298276001523035996206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 107758515585092) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3416479) (lf 8560090981101837107236) (lf 11476885643)) (node (lf 12953444497) (lf 6862963500321660567580) (lf 12953444497) (lf 12953444497)) (node (lf 135804116164807) (lf 1135020364117213262) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 945830694041518088) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 107215269134376) (lf 1044926380263669798) (lf 3691175955)) (node (lf 4362543159) (lf 981879282806915112) (lf 4362543159) (lf 4362543159)) (node (lf 123160135155868) (lf 93464864047116) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105595) (lf 8560199052099731406856) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 963877535526600768) (lf 8560199078488010473528) (lf 1319067)) (node (lf 680003) (lf 9150404810258172526636) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 882795693293994020) (lf 7047274567) (lf 7047274567)) (node (lf 3424531) (lf 1098976173398310924) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 7748515297854340235284) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 7084369458605781860368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033483997203) (lf 9298239977124063477814) (lf 50033483997203) (lf 50033483997203)) (node (lf 2105585) (lf 990900776048754758) (lf 2105585) (lf 2105585))) (node (node (lf 3154255887) (lf 878304191582781456) (lf 9002893903664964468772) (lf 3154255887)) (node (lf 133603213631667) (lf 9297942725255005323292) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248956297300) (lf 1117015860944044116) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 141303956283577) (lf 6272631650169745866760) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805747849) (lf 927848737165393964) (lf 828760195219259442) (lf 10805747849)) (node (lf 3959840811) (lf 1116992771199516712) (lf 3959840811) (lf 3959840811)) (node (lf 12986944728738600517664) (lf 6376062988) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105473) (lf 747678904554258444) (lf 2105473) (lf 2105473))) (node (node (lf 6509830173) (lf 1008919579315667022) (lf 891820485607211076) (lf 6509830173)) (node (lf 14430036103) (lf 7896134299634698403884) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642341) (lf 1098983323445657636) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 107759387836428) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 81371108933652) (lf 2617319431)) (node (lf 3020251173) (lf 9298023783451228373008) (lf 3020251173) (lf 3020251173)) (node (lf 1089990970752647314) (lf 8265123232001670463546) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2007157) (lf 1099000918181838922) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784716) (lf 85766403588124) (lf 1098968476817227812) (lf 1224996691971784716)) (node (lf 7852154901) (lf 8265006121918684200988) (lf 7852154901) (lf 7852154901)) (node (lf 138003407790235) (lf 122604673400840) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 747672310840082440) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 864786796906020910) (lf 7748542335944778924082) (lf 10537361547)) (node (lf 483373) (lf 113255335444520) (lf 483373) (lf 483373)) (node (lf 1990885) (lf 1004396185324437524) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 891802890870751244) (lf 17249018049) (lf 17249018049))) (node (node (lf 352291) (lf 1135024766928781398) (lf 8560280149878373056580) (lf 352291)) (node (lf 129207314800843) (lf 8855446056262632734764) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 1004410480452206634) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 115455969345548) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541129293831) (lf 3482023) (lf 747687705345048612) (lf 22541129293831)) (node (lf 11142328850567594852366) (lf 9298167898639304491024) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972254741) (lf 1135012667535818816) (lf 48933972254741) (lf 48933972254741)) (node (lf 138555110105316) (lf 122610311331932) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 828753596807315494) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 8265105201110486532124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 990866691188293640) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 7231952413996934955016) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127537679366701088780) (lf 1080963977066709046) (lf 9003001997752602951730) (lf 85837127537679366701088780)) (node (lf 532543) (lf 1117012562409111592) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 122605479329812) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 1098969576328445964) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 8264843985735028801552) (lf 8560235117180634153034) (lf 1368103)) (node (lf 7315431437) (lf 9150449847353957941294) (lf 7315431437) (lf 7315431437)) (node (lf 8389500973) (lf 1099000916571226162) (lf 8389500973) (lf 8389500973)) (node (lf 3178821) (lf 7453223277486374420500) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 8117369114535909539860) (lf 1138823)) (node (lf 31338833158153) (lf 8855211853688846254096) (lf 127550597431384) (lf 31338833158153)) (node (lf 16175079631) (lf 8265006136212335362102) (lf 16175079631) (lf 16175079631)) (node (lf 70926084186217) (lf 1044942878508122180) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559947) (lf 3408255) (lf 7748461263454904713252) (lf 15944059559947)) (node (lf 16174817453) (lf 7895981168451274506268) (lf 16174817453) (lf 16174817453)) (node (lf 999917328870719638) (lf 8855419053356566134862) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 74774038544392) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237139) (lf 123151745310760) (lf 801734198066298922) (lf 1237139)) (node (lf 66524816023607) (lf 1135001672419213352) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553499295900) (lf 122607492284428) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105535) (lf 8117513223126915891208) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 1008911880586788928) (lf 9002956965054864048184) (lf 1826977)) (node (lf 1728707) (lf 8264979109117012951084) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 909817291058266148) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 945857082320945164) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 882786898073387028) (lf 4630618117)) (node (lf 102815948431499) (lf 7084387473004291375120) (lf 102815948431499) (lf 102815948431499)) (node (lf 63228026183699) (lf 8043645209526441345082) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896979) (lf 1098987168514957382) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956871) (lf 107212048072720) (lf 7748542328248197529636) (lf 9731956871)) (node (lf 1089971177395601554) (lf 9150404801462079504412) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961290) (lf 1135043453861691476) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445854497302812360888) (lf 7453223270889304653832) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 828750302433935496) (lf 981879287706239020) (lf 7748515314347014651954) (lf 828750302433935496)) (node (lf 138001260109995) (lf 1008908577555300392) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821469) (lf 127550328922124) (lf 17248821469) (lf 17248821469)) (node (lf 8658034801) (lf 909808493555515404) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319069) (lf 117653516222499) (lf 8117477227315245695044) (lf 1319069)) (node (lf 1630405) (lf 963864884029325356) (lf 1630405) (lf 1630405)) (node (lf 13282160193960349040680) (lf 801731999512805414) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227943) (lf 990900775847247884) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 1044916484659019796) (lf 4765048839)) (node (lf 7315234859) (lf 981863889644453904) (lf 7315234859) (lf 7315234859)) (node (lf 64327403610195) (lf 9298276008120105762874) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389599349) (lf 1044950569250971730) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187983) (lf 783715955829489692) (lf 1044925280752042020) (lf 1187983)) (node (lf 3825508373) (lf 927827290783072284) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029609626) (lf 738665112055087112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 9002758780282980319240) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 95663149309998) (lf 9002920932959310135346) (lf 14698111123)) (node (lf 8389091373) (lf 1135020364117164072) (lf 8389091373) (lf 8389091373)) (node (lf 1990887) (lf 1004403881905946644) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 990882084149297164) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 1135026965952036954) (lf 9003056050843736145988) (lf 1400995)) (node (lf 981897982089117834) (lf 9298239971626505338924) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 1004403883919212594) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 7248478220) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188972292462395396) (lf 3195253) (lf 7748398213060121411620) (lf 1188972292462395396)) (node (lf 16040452267) (lf 819740897712603164) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045589) (lf 9298122889031309770816) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896951) (lf 1099005860212703327) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013756563) (lf 1080971123422527516) (lf 7453367402570055188518) (lf 12013756563)) (node (lf 101717107859607) (lf 8855446047466539712540) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 122604674187272) (lf 8389402717) (lf 8389402717)) (node (lf 140754468946140) (lf 8560117987306438590472) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990879889489084564) (lf 107214866645050) (lf 7305793459875714990136) (lf 990879889489084564)) (node (lf 1581247) (lf 1135030259721961512) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 105013293449236) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 93464394285068) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 783705503087001616) (lf 111057922883658) (lf 88859811084653856798556166)) (node (lf 1495254456089526284) (lf 9298086850338686091310) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7584211047) (lf 1004411580903374904) (lf 7584211047) (lf 7584211047)) (node (lf 3342661) (lf 738671709997269012) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3277139) (lf 7231952420594004721684) (lf 1335435)) (node (lf 10920940896786378440740) (lf 7600842263873569800208) (lf 1099005860212736104) (lf 10920940896786378440740)) (node (lf 1843345) (lf 9298086854736732602422) (lf 1843345) (lf 1843345)) (node (lf 1657395039200723052) (lf 122608700719172) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 24740957921293) (lf 734172510832263184) (lf 828752498637864996) (lf 24740957921293)) (node (lf 131953073684624) (lf 9150359765465805717532) (lf 131953073684624) (lf 131953073684624)) (node (lf 53332287348821) (lf 1008923970718318676) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943320) (lf 6567707497755597504520) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159251) (lf 136347495456808) (lf 9002893906963499352106) (lf 12282159251)) (node (lf 8120639529) (lf 981880382318559272) (lf 8120639529) (lf 8120639529)) (node (lf 778327) (lf 107758515421196) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 1098953083654438920) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 1116998268757737507) (lf 1098979471933505592) (lf 1826971)) (node (lf 1630279) (lf 864785692092792876) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 105014367027236) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 101162317971468) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 9002902902068126203924) (lf 10000343173)) (node (lf 129205167055019) (lf 9297996761853464100880) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 9298023806540972556346) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 122609103208522) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 1008913528579162128) (lf 909817291930681380) (lf 11745222791)) (node (lf 3825623077) (lf 8264979100320919928860) (lf 3825623077) (lf 3825623077)) (node (lf 121510733439179) (lf 9150666042126304673878) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410180968632) (lf 8560027915313891016712) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101165808402568) (lf 1080958479508570156) (lf 882803390747803698) (lf 101165808402568)) (node (lf 1126004372998078634) (lf 927847081589604392) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876645) (lf 14966161420) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 1044916484389896204) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319057) (lf 131952334995540) (lf 945863679793578052) (lf 1319057)) (node (lf 1908933) (lf 1116987273641623596) (lf 1908933) (lf 1908933)) (node (lf 136905372803303) (lf 882796792805621798) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424553) (lf 945866977925742604) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 6567788577942053109796) (lf 13355786375)) (node (lf 59926403915789) (lf 1134986279256752144) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995624981) (lf 8855365002464456196160) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 120952655151192) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3422724115) (lf 864776894657355804) (lf 8560054953404329705510) (lf 3422724115)) (node (lf 958501) (lf 8855364982673246896156) (lf 958501) (lf 958501)) (node (lf 6510321755) (lf 1004400582565707784) (lf 6510321755) (lf 6510321755)) (node (lf 16846119099) (lf 7231925392399170682888) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 1080959579020197934) (lf 945853785531105330) (lf 8043618171440365453450)) (node (lf 1024065) (lf 131948912214056) (lf 1024065) (lf 1024065)) (node (lf 1925315) (lf 891794096455729172) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 765703198936973324) (lf 3227907) (lf 3227907))) (node (node (lf 2751766533) (lf 1135039058432458864) (lf 8560199086184591867974) (lf 2751766533)) (node (lf 6241738821) (lf 8855256906177794457646) (lf 6241738821) (lf 6241738821)) (node (lf 15772246187) (lf 1004410480989077554) (lf 15772246187) (lf 15772246187)) (node (lf 3522871) (lf 1098999263142838284) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122437) (lf 3449251) (lf 9002776810074652622884) (lf 1122437)) (node (lf 96218744414351) (lf 85767544438812) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 9298140903429819285568) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 738665108095467528) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 94568939094056) (lf 9002893904764476096550) (lf 1220629)) (node (lf 135801968418967) (lf 9298275991627431346204) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241820701) (lf 105013292728332) (lf 6241820701) (lf 6241820701)) (node (lf 1056879) (lf 8117450172732132589576) (lf 1056879) (lf 1056879))) (node (node (lf 120957017759892) (lf 1080966176089964602) (lf 8117450199120411656248) (lf 120957017759892)) (node (lf 1581121) (lf 6862972516317008347180) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 860278799299035172) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 828760191729549324) (lf 3260685) (lf 3260685))) (node (node (lf 127005338427527) (lf 981863889644093456) (lf 9003002010946742485066) (lf 127005338427527)) (node (lf 12322920488879339945998) (lf 1080959575597416494) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 1098983324787834936) (lf 16175194347) (lf 16175194347)) (node (lf 3260743) (lf 7453232284685629177876) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p33200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113278bc6d506813c5678a8f1708b23c6278ac46b08be3c5294cc74525310e1e3a48386a62b0e5c22653138b1e01442dc931180ee4c3e42f8779907e1de2986c11b06114c2e0ea859b040549961bb81c1070d1f2e93287caa61302bc138434386f20d0a983c3790daa0d0a982c15102f54c0e2ef8093049107b60e9858703d94c062b785b8a5ff18343048566a5fb11fc25552f9839e02141174fc3878a10241da4fab9f864be47d583e11fb94be67e192f907be3eba97dc56f07354be61f28fc39f8e3f0c1f58fa4a5ef1c6438786bca5eb047424c52f386f218fc3218344a3a30f9c1f191d0a5e3063c0cc8138a5df0de431f8643067d1fd641f87f4a5db063c0cc813ea5d7162402481eaa5d3161c3334795907e1e52973c62b0c4e1cb2972c1d9023203cc1038557056d4b8e3fb87978fc21e5a970c04924994b7e1f583ed1d2d1dbe2d2876e90a71c7c38d81ff050d1f1625285308f6f0ddc3a981c7070d1e7e3a486f68f0f06cc39e851b0bf60dd4057832d1082211c44a886f0f3e1f2c449878710da4b7413880cf01a2187c31082230b22013c042802b0ba615ac11787c70f8a20fc43d876510a61edc005854903f2043c33b818d0e1a050c3608342a5bb17ec1ba80af04dd21a6446888f10d14b6e28d873d0a654b6695c87430e594b5e1c985290a4e0ed296ac6ab0d661cb2969c287011a030c1ec52d183a601140f552cfa59e085c1089062a59f43b41069092828305042bd857723b105068568573215d04f609e819102814b3607d845085db0dcc17652cb8ee61fc294fc36f253d4b261c9806301860ed2102c1d500d209ec10252c785e21dba962c153029e0f5a961c8950f954b0628d853302de210c3cdc88f0f354afe0e092bd823a04fa94ec67525394aee932880ea5731b443678566a56f0754102476f83aa1dba95ac377070d4ace2bf86b10b994ac636985090ded2e16958828f052a2e12958ca2305122842957c14709794ab62fd8620a55717ec0f88270a553142437c52a78e861cb436785db0acd4a9628d81b5253e14cc951c7e91093212c42452a186e60c5494fc1b507014a761b981f10bf609c40c482eea537046c0e08323027d4a662ff872ca52714941bc86df0e5905fe32680fb056d05f60be818f02fd4a462c98057074d4a3e0df813ea51b0834944c1e5250f01d4942c7ad0ee722243b947598eb2466c2c0928aa4fb426416f919ea31749f484c511b80a201da3acd2911de6446c8ce875923160fa47cc5281818e0a7a35fc6d50e591aee35f87110d75446e018802f252645f23acd11b0aa215343ac838b230e100c1ec47f98e8a1bca3acd11b25223bcc2b485510a9a4a048be85892132467410d83d90eb249f40f247598f561d643fc9286a5034a3c8cf911b25223bcc94087ef0eb21fe42a8854d25114a062b485510a9a0e6c2398461250a0f6a88dd11b233949fe10d81e4a2374a349488ef31f3200ac049911b2502073c00e928f233e15a42c49099233a086c2e981e50f561d6442783f1233249fc8c9838f0c6615242c783b7230d49fe2a8854f24fd4a5e93187eea523467494890990b124a3294ac1b70275218e43d8862a527162484c529183b64a3c2d483c10b154a3e2c2928ba2fa4a2c8ce528da2fa4a2e1f78f98a5130f64943c3fb0806461c2c7805107494a168cc84bf23254a0e3468127060d4a0612c919ca4ff12fc227527d84be3e6293dc12f0252069a93cc64b0dbe0ae293bc68d024e12623c9c8650f2549d635386ad0e5949ce2c181e8a4db0e5493652718b360bdc0328206a4df04c409581a6a4db177c04983d8a4d7159c308863f0e5903ae07680eb034d124e249868e8df714a4307840e8df31be438786faa477076491d526990b216e23ddc5830b0e475a3b5c76b0f751ee63dc8801907e2002933c70d0c42224c932c89510cd20164438804a4c71d643fc439d872216241ce52618ff2221c42c47c1910e1f0292fc01d0215207e08e81a68ec71d8c40f485b8b1e0e923aec75d10b549762dc85450cbd1fee3ae87faa4b7160c926525987220e7292bc1d303d549563998620a4a70e442c2839c83cf074c0f3480781de042a3b3c767100d494639b86a28f6b221c3da524f90f61f12926c1d303d9492e2c885b8a49303c4085524781a64916423924390de1e1a920c121024a009a91fc123023e009a91ec119022e009a61bc6d302a613523b7c069040d1db62fd873d0a3a02bc0d985331082211c3b7876d106a1e1c43684bd019e0fa430f4ba5811609d4125466f81de0ada334c66f0a9e19a2597cba5063a0c3c18d8b2e974b2e9460d831116952e96189831f164d2e565d2835b068e2e545cb84dd17252e9691e8c37069e2e8c26e8ba4986f30e426e8c36a47b2e7c1a78c3494ab297452c84a314a948ee0778643056d48e60c8819902f545e68bc917f07c646328bcc3e707da45e291bc1b7023604fa91ac14f02a60f6a919d23323220fbc8bc523387d20f8c8c152318e2e1c540b88173034d48be0c9819b02f548b68d282df213507960e581e4a45707542ab82af041148a691482d5057a0b448485229a4520b2416f9080a45342841629130a44f018403281a6a44b11542339046a44700e4911802b005e3cb2911c0391d3600d473e4039805a00cc01c8e7ea44348847eb83ed242548861f783eb1fa5) (ReplayFast.packedGroup 6 0x4dd60d0813ea6db4a7c9b3d24501a14d56022934b8b06495a923c1b30146491c299405b80b2016c0d353438eca1e9299cc0ff026d4cce923929ea663033c30f93298f1621ca992c3a909354c76361883ea63302c4068530d8082079a984c0fb0c9a0ae297dc00d25cb0064085478786f21e1a969c37d26e94b060ea9332a54f0e54953428586fa0a12957c39526614a960e79328a4bb15b492e476d89be1db2950c1d526f14a760ea9338a5330dec986528d83aa4c928e8c1af258122761ca92d291370c6494e4899805e4a3244bc1d526cd2256252934a912741149a1488f8a3a4c623e2c7390f8922361b792a491170de49b648898a3a4d52443c3e923a121fe01892fa90f71b4494c486f86ea4c2242dc37d2639212e08d92e4907f1474957483b8716216a3f6c74125410e061b7838084df0dd4137422f839e08ba116c1cf04590f361c683cc8a67146c29943a187160e821d3c38b074d0bbe1b982ee83f307340fc41f7839a07da138c37504e10bae1b982ea85d30dcc174426d86ea09b2115c1cf045510f61c7843c87470e2c1d143a587160e9221cc38f087111061c7844088770e3c21d44b98a3a12e225ec51d09790ffe29083fe896f147425b478f8fda1e3a3f5c7ed0fd51f7e3f687de8fa71fb43e9478b8fda1e2a0c6c84b03191e76425879c901b212c40648179096205a3f0c84b10751e26425878880171f8400547b38fc21eca3bdc7e10ef51d9641f8764906320fc4184821907e2082436c86f10d9205643788148f9f21bc3e740e990fe03a2412c87f10491f5643f87d4904f21fc4134769911e1da243cc88f111920de44788369017223c405484f912a213a41ac8951069203e44a880e8faf22543eb486590ca21e2417c865105d1df643d877c905b222441647a9910e1ea23abc8870ead206e443881a8e1b226c3864857913a1c3242ac8970e19214644c870c909f224c38646cd91161b322a4c8510a911ea642785488f4f215c2a447a590aa15220c6c7a703191e8e3d2818c8f1f1ea40c6478d8f460632074c78f01d11da63c680e880171da400547658eca002a3b0c76100151d7e3af800a8eb71d6c00547578eae002a9c1c40307b94e0602392588977147425d44858a3e1212244c51f0911123628f848c890f147c243448b8a3e122a1fec52107f910062908400887f0e3c21f45318a3614c2296c51b0a5914be28d852ea44b11bc912536983ae4da29acc1b526b14d4e1bc9352870f0ddc1c3532b8a464caa991c1d526454bd629392f49e2f0de478b5327872e4c9a963c5a5258d4a7e0d992da90a71d0494f40bf817e214a962c39525894b3632692cca4f3076493c527383a649ca948c38b252130de2848c368f7716243dd537f808a079a143c37d050d07a60e981e8881f14a4207424383ae090a123c1d7048d09160eb824489a3149426843dd872a0f721ebc39507ad0f561ca83d48cdf0764337430586f60c12184c37b06110c2e1bd830a88930e5c224434586f20d1219fc379067d0cf61bc833c840f0754103420383aa080a104c1d5041109260eb8248974b075c5d242b383b20aca15bc1d9056d11461cb845088970e5c225420183aa080224ec5270939126e293849a8933149c24c430386f60c0a183c37b060d0aee0ec82ba856b076415a42b983b20ae2125c1d704950ed61c983b487b30e541ec43db872a0f6a227c397089d12562938494892f149c24b453b8a4614ea26cc52509b1135629284d489a7149426944d78a4a135a91ac39524694d861c99360a6b70c9c9ad5321872e4c82981c1d726054df62c392d0a5d7074c97552778a4e49da0bfc1d902fd4a0e1bd9282a4e30754938537b808e494a9bcc76f040e166c1e253778536108414e42058b4a08123d0c7a103194dd607880eb25ea4b229b9c03b07354dc62bf85cd26df155c33347bf90fe1efa99cc11d267204e2414c84b10511f6643f87d8a6db08c419e536b82a205d20f5c201040600342a581eaa6d309d40458246a6cf01849af92b6a6cb070c09f536380ba01a41e242858e5a0a140d3536180d216941da535f817e02ec013439b87120e6a9aec0150aa2493200dc55900364ada9adc37b0d06046c18353598a361d042985045a08a115c238846d205d4116822846508c240c2822d04508f246fa226c39708994cee08e933aa6af11948e0535582961b2c21484baa6a71b5419f5351894a128463845358a3614d25b2c4a509422d929a7c6010bfe159a9a6c37b02360c0a9a5c1af09ea146c39c87c50d3e4d26422887d90fe21f29a3c51b035e13d42984e7da68e05ac0b68e7ca68f3a940b48e92a68b166c2e64fc987c20fbc7e452e18b124b829a1d039239a11648e25341a0aa474c231920c889b19342265001a0022b4c5618349153d4cfe0a78174a67b1d1437a533b8a4e1a241d6849aa673149c3b793230d12126a99bcd7d1cba118c7125335838604ea226c0fb08994cce3a29299263e159a998c3c508060ed298cc147085212e2800d31917520d2c5cd4f69a00205a47b4532f8a46070c3a3853a86830de41a0532d831e066409b532b838614ea994c5d3010a152411688570f931f843e4531ba63606dc0cc8178a64f03c42275325a63e4c8e02e8206a64314942938448a63f168c2cf872ca63b08c419f531b836e04da98cc35506c230f298bc39701e2)) (q (ReplayFast.packedGroup 6 0x7daa97c59b2a2d3b6e1288edaaa5b54b416682cf1d3554b674f82e31d611dfe3c9877eaa571b4c2685529883a145aa93c65f0bd216d2a92c5df07b503969f581e481070e3c07280830ead548e28681530a2d5486286851702a61362a8fc1b702e93fbe1f48feeaa3b163ca8dc051074954662e9825925f142e61f490b8aa2f0bc410355158daa1bd20fcc59103f1544e2c785b8aa230bc415b550f823a125aa34c68d28d1543601a802f1d11542e11b81590679542632081f5897e4c9a0f9c1cd03e607d49a1550787c234ea442c7eb110931466288c5509c62b12a82c4bf07ad53a62a694e899ff33fca538d04aa070d6461a55018f6a07daa7fc39b26f210f267fd4fb19fe53f41718d40a9fb0de41bd94b2a9f70dec1bc9446a9f317a499854f786fa0ddc15154f584be0792a79c58f0b6d530e32093149a97352ca6094c2a9e3157412552cba5960e6aa62c8010f49385e0d1819525a204e26d3cda70ae215bc6c64da79c2e15f46d3478d8fb21e32a61cd4b298a530aa77d48f0f9621baa76c315184953ae25f8448a987530ca4983c4a9d3157433354a186f60ddca5054e786f20dec1be94e5856a0acc2ab94e380320822710c37906f63884a598ddaa9ab0144a6a528580a24a12a70c05129bf1dc403b54dd86f20df4a6dc5df0126092aa6cc77b00ed535e94281e4a9ab1de403b54c59a960dec1be94c50a96080aa69c5d30f5153460089258a98b53146a554cf874e151421e54cd8ec61ffa942d28500ed532e94281e4a99315b434a9312a98f1fec3ad54c586f60df492c800d0401530e1bd837d0b4a01a410454c186f60df498554bf8b961ad2a5ec40324d9328623f8ca0a977163c1d054b986960d9462554b781f6193415d47d38fa6215aa5ac31514e552ce32182b4a9630cbc2e992f8a95f163ca56c051074d52ae31d80e7087952a61269376a94f0de41bd82b5056652962a794a38022495aa50cd7f0655527e2c2949d80864962a4ac5812701372631682a29b7719049934db58346065409c4d7f8e2e1c9435a4d4ba92a36d46a582c51afd352ea4a8db50e2e0dec3928377293a372416782c31a9636ec968832b0b921ad2a4ec1a3032a4df4a4dc58724ae010409c54998082525e2c39256a92b0de41bd82b50566511c2a786430022352c92b8dc905c635faa49c37b06fa524602e8200a91f17ec30f548d86e21b1442753d3a7a60792a45c44509394fce32593f2a91319d4154831305d5521e0e1811d0a761c4424d543d8b5250f41e2548581664fd2a41c11d027152060ae86df09a951fe3a686b8816b02d405b8026a8fb1a2c185547b8e6a13842995479837a14eaa3bc1b3282951d60d98534a8e713ec5b154718afa0e6aa37c5f90c3d51b6a3691a70d32487aa36c6950d3a46aa79dc16b02da3ceaa35d30303ae136404781570492157c01353938b664e4aa34c1270939519e33986a2a3fb05340ba51b79f56221c8db83ef23f903d607c80f5034d47de8fb8fd707c6472aa32c5ed0bd22f62a31c17b260a053c1245221a442471aa30c4f709f213c4576545f86f205440d3545d82a20d0a40cc1151031516ea239228a7831b2c9e0545982a23c5aa2bc6430cd54f860d5873301424f82a03c84f280d4f6605081ab27b2515692280cea8a70544a08545184620d0aa05d40b019d512ea258157056507e602781f8a89705fca2582b4a89f06bc9ec544da7ae1e1aa25c64b09a949e638c9279060d512640a8846a88f03bc1595445824e126aa21c11d09352fd605880af17e951061cb839509a5206633d82ec8f1f1e3c40c543f82ae069aa1ec06d01a150ee9c680d0a87304749925437828e12eaa1ac75d0fe150ce36e8239068550c601f805b004d50be08d813aa85b054c283817aa85715342ae866aa853161c0f4542783ce07a4007854d048d50964138844a8474f7c1ff542184460d0aa0fc57f0cd55076436861ca83706dc0bd5419906e210aa0bc3230f6d505605880cea8271bdc2c286cf0cd54f862f493e0a82308c4983540f829a053c013540d8c824c5aa05d2430f45502641b8810a80f219c30f540582a24c1aa01c5850cd51db60a586cb0ed9500638887190ded4ffe1258264a7fb1d1c36a86f6a7f71d1495853f98d0a1cb29fbc3c927eb17f41ff53f38c8e1cb29f8c5fd04dd4fbe0dd9304a7db011492653eb8eba1eb29f4c7e9109214d29f3c5dd04954f9636e8342a7c71b4c28286f6a7c302bc2fd9330a7bf4e3406753dd815e033a9edc721050d4f6627d87350a654f5e423886d2486210496180af0bf64ab4437821501a1207e293881ea7ab04240838026a7334e6430f53d38f661fda9e8d2450a694f3e9618780a79b068409b53cb8d960f2425e53c9816610029e3c6df09b14f1608d8306a74b17e49d253c39eee097c89253c1829612f29dfc193034204e29dec59b2777017495b53b98b364ada9dbc15309ad4ed60c393b38bf20ffa9d8c6c30979188e390849a8c3b188c37f861ca75f1e243f453ad8082495a9d5c8490fa14ea609e93a782360caa9d2c0b107fd4e8e0589366a74321b4310539f8fd621ca9cec7570fdd4e6e020934aa7334e3c29a5397828e1b0c9cac42909754e4e2fc8620a72314cc9c7c84910e120f63c5883ca71b203c3c0538b8bfa09c29c4c59b26454e1e0689385a65218829bcc7630fe5) (ReplayFast.packedGroup 6 0x334e178832a886710cc664c0ff2aa910ce1dd8cd31b2a33242d482dd0865336e178866e99a7334c2a593ac99a716a4ab78cd319ce34d46728cdb1b2a185ca4c82db1c71336e6698ce71a6a0b446724cd3aade370c02e81a50e460a9c6698307040d334eab78cd319b63654a4c82cf1c71336e1658cd38b523442628c5a90b1a16442c78cd319b655bc691861718a234fc1628ce69a7f16342c8858f19a6336cab78d231a6a34fc6724d35aade34d2691c5910b1e334c66d858d1b86348c62893ad2932153c71c82db059e33946a78ce69a470b2c16b8ce71a463392669c06d034a065c66980ff0271353e6e18d4d85e20adc00c951699a716a46694ce78a4e14a46734d3f8b52185c1688c509a6b370c691c05d2a2d344609984b299ef0e746644ce79bc24d846dc4cdb8a4e14a4673936119b5339629385291bee4d846de4cd3873a34e42c8858f1993149c2948d2299531ed43b84ca18c2e0e746844c518a4e14a46b84baf85a20b146eb46178c2e0e74681937d2ad918e60d993328c6f073c2b594d28c2f1c7438a86f7073a185c69a86eb1a7d185e259839d26fe011438e8523032e067c29282631a6a0d0c688817b18a20cbc68b861581de0ae42a792568967340c1cec39d09661854ab383ef1ab9185669c84b30ad60e7472385250a52559caa286150c2e18dc6e78e6f1c1a073c12c85d3071e152495287fb04ce0f5c1ea80170aaa4b5c702847f25224adc6e045e38bc616d231bc3ef0965185e72383ef2a8a1c740cf8e0d0c6618ec7128ddf068655e230ac3ef1c2112ce2198d391af636b4259856d0c2912ce69c839d1af610cc6d695451cb6391c6e986170a4a14a41ea85cf0a9a559c70f803709661fbc1cd84610c2b4df473d44b3839e185412693ec88670e7469c8ca1086635ec30b84b32a8a396a30bc5270a5216442c78e348967185c72384b30ae2072c29285290c2a173c1ea46179c8e12cc01a85710f56079471d821919ee04cc6fe4615871e1f043d492f90c7618cc1968ded2af239ea219cca1073a391c2598d3919ca353c6cc85290a4e0f1c6648ca91ad210cc6a693611ac2021401a85190c2a086c66983ef0782357230ac38f0ba615c40e581e50f561eb43e092630f521d7411686390c6e16dc30a86170e1a1f3c40a8271290a014c1d24433871e174c04280350ae2072c29385190a4a14a410781e50f561eb43e087a90eba08b431c86370b6e09a413586170e1a20549fa8bb108662eba6ccce4703b6099244cc04f1131353eab4839c99cb32841ce8e47096634e429285292ad20f5c1ea80170aaa153496b83ef270200d42b881cb1c0a39bc706838b1a9e1eaca7a8e3b043233926a7c5d30f821ea4a8c863b0c660cb46ef95791c4932861ce8e471a9e374c72385250a520f542a6938107de373a259c25f04a2374a1cec4b3194238a470a839d07d23662672cce5026637d26ccce151b3238fc1f795471c1138fe16f8e4e873b32847148e15073a0fbc1f48e0883ef1644027821503ed0e76022839c9c2b385401b80351c3e4bac6d64e15a6b233dc7268d391c2a1fdc3d98e3b1b5a4bac71f4e3b8ae249fa70ad35919ee551469c8e151b5a086c71d4e15808a4df492b92eb0ad2385470f4e3b8ae207943d887791c7601da9acce4d078238fe1f18e1e9c77149c2948051009e38d671a93611b8d38a6650824d04c2096c9bf8dac9c2b0e6c1f18e3b08c2393a6b8c5910b1e35be6c193611b2935960da874107024a8c9ac44378eae10dc3d44ca1aad612ce0cb819f1aca12cc6b88177194132a629385290b22163c6a693611ac132866be8d390e2a148c3918d6f0d6a1a542348ca9195e138c57544b39c2a359425983e71a72393c7148ca10d2a38fa714c7150e461ad2650ce4f2a8a38ec22e8e3f2a8a38ec29383b7194238a23c7c78f07fd4f4605881b327a20342737c5270a5216442c78dc126c23812259ce151aca34e438a87230d6a39bc7048e251c221a542348ca9096655147064ca98a4a32a2737c3ed1c2938e629385291b964d8471c4e418c26109270ace4107d239ba6b2cd6526f655ecabe83e31c2955f61f3957b9c820fb47044d65aa92065c0cf85251ae235940bb8d69096655ec57284531add55ee0b68d70aaf3190cabbc0ef057155d691d8decaa8f148c0cb819f0a4a4decaa3557380ae164c1d247618ec61d82ab8d3490d4955be02f92d6aadb1c7438a85230a4a1bd428654d9878204e23d3d4d90f4d55ae2918197033e1494aa355698a4e149429483d707aa0074aa9c55d08a139d619192b49c8f149429480930bbe0f7270dc643057134e673a95531c36559c69c8e46aacf149429483d707aa003cab2c54d24b1558e432865eaac3149c2929542aabf190c33653f181664fc2aaec04503d9556e0d794cb0a654b8e9718104aab312a4aabc82d0fe134e61f48d38aaab06940cb8138aaa734e41f78e74aaa31cfc2fc81b127434e841c0554f8e7a4a7ca65d38f0c414e869d087e680f3532c03c554d88aa5514695554b81e21142aa2c5270a4a5512aa4c6412641551e0ba850eaa8b03c42255543872e4b32691cd2326c2342aaa0c7470a1651e2a9fcaed09c22b92a9ec6df02ba0d0aa9dc53d073554e628d84f30caa1f14a9bd3490d4554d63a586bc8d7f1d1435f55338d3a084c2dc522b85e248ac15b553180ae))) (q (q (ReplayFast.packedGroup 6 0xd4456855e58e721cec64040b7816e01aa944c02f251130a633986751851578e2ec824a98f313a463c55df8a96577a898c2c72261578656a84e318fd56beadb95ae958b0d1c1ae835f15893f0e7e1859d0789577e2a68610abbb0d741af8afeabb719d4a9b55d986ba0d1c56155d786ba0d1c56055d586ba0d7c57e55d38bae0f62ae8c00d001e0312ae7c5d9048d20661548818ab9b023c0d355cba71e562aa9bc4a52a6d572634b9214ab8f13e48e855c5868e2c12ae1c5570aba184242ac5211ce21b2c42a52c18e521c6c3938721269e4b040eb81d92b850c161ae8347151d048e183830502464adaae1d5c30615428e39b86570bd2428c35055c383320d12ae0c1d503b20c12adfc71b0e261bd242ac83710a956f62ca85cca50f00bc9438e3a8c0f182c30355bba092115481b55b986d62a42adbc3970726125249ec93b127a159aadac11b064e4a3aad9c2e1219d56c6365814b097556be920849aab5b054c22755ab835e27aaa9bc7390cb613c4a9b55a98cb6195c5b155a787e23ea2ac9c49b2b261252ad2c08b048d568e73895a1a81249faa9bd5370a59567e2c4858723b1567628493b6ab371ce429a5599803a00640625597824e0c2aacac1150911562638987210d6954b639c8b789b9f373cac4959521b153fea9694feab2b0b3c171908eab270484227477383320c2a3adc7730eb5135e26b84d102ae4c52ac8d32725e9563e39e8534ab1b139463c558b8e7a14b2ac4cdcf1fe9561e28284d6ab0b1ca4393872106160cd40d3558389ee2f0203cc02f00f156069198f9f1f220f847ca46eb8dd61b9c8d2557f9e4e3c3c1f48e94aafb05740aa844eaaf700bc71d8051250d55be0938308aa0354043d555318b2654c2ab6d2011fc20f8c8ea51c9a42e3f541f791c8aad703d4227552d83b654b475582cb1dd9306618c8c18aad32d2418b8b2caacf0194103554da6120c2aaa3d0ad1eb60f8c85f553f82ba0d12a9cc069256d534603294d0aa1b0fac7a654ffaa5a3b0aa7ac6751bf953be2f680a507923f1aa69cfe7059e417aa68c2f7040d52c61f483fea94b17a45d554938cea1a8a851d0a31101522e00e83d8a8931a5c90c54459782195c5df543f81ea1142a1ad5710a6950b69a48534a7ef21f443550a390da18625ced0a306be0d1c5ce50a397220d4c5d54f519ea2428c1f48f4c9ea30fbc1f08f50a7eb197432d8bd8a40b476490283e31fc94fb607982b6a79706e40ba5397962617bc5bd5373969a0db453d5359962e29cc1b28b06a667005c12352a584b24a92708c6851c2128c626e8a309bfb1cc46fe53218bf653ba946d493251922761be889ca5f311b470f4dbd836636f296bc03529e94b362b793728d7f0de435f52ab84ae52c293fc0b327ed39c60a593ca9cdf06c49ee4e5b89d24e5a0f5c1d303d5223e274888e8f8b146c3e24e5586ea4aaa714c2591c5138ee0178e3a83f308540fc4e53807a5432723c685291538fe0de942c9c73070c95e487f871221fa71ac0ff0c2d30de2928c369c5302142e9822c9c3f15e41cd4e15897e0f6a708c5650ac6490401383af09353836075810a9c131a34a224e058b2a165c3964dfd894a54e26fbc67505d937d6118953c9bc714cca24840085b70b5c16d8ec29bc3018c0d34dd39ba640541628ff29ba70b74163908a9b9f373c8b982e32031373e16682cb20b1371e9be92d10b0652826e2d31f244e081a6e1d3f305711a4e25186929b83177c049850907b5181e30385669b7b02bca2a929e911b1d044464d99816217e42004d6f838e1d4c29d4d2b8122131c1ed4d238e861ad268ec525287d342e0dd92b499cf17e4aa74a31893e2224a0c852e8d3706cca3d46938e72519a259c2e3059e361a029c05300ab16149bd81a5032e527409c40538b52014c1ce8d3100aa16a402984b32a8a185c1ce8d6f0ade10cc68b8d2b1a12553431d80e708fe00f4a7f44ab88fe52aa02ac5a900a612cc30b839d1ade342c91d82f11a6215bc6288d091a3a553401e82190d3a0e6ca1a930080a7014c664949905ba368a029cd0b199201b46b78ce7086615bc01d839b0fe620bc3fb87970fde498c07f80d900a611fc02a94991a4655246ce82cb1bc501560d281970275014e67380ff086631441d384ab0952001402a80530d361a4c34e8105035e13e40d28527032e22342998845108e1f6492182ef01a228c45228d71864604ea5accb5909462d726b7c1a5032e35bc07f81391ade526416e8d909adf384421985a90c2e12cc6c895451c1a11fc219839f0b520f1470887150a4e1c8c2d481330d7a37d434e821916d1358632186669a9f54fc5734d3f84c60d0a69ac2c705ba361a691c71d033e190c17882b7056a00646914d0b9a1634fc6e08d3507c6371269fcd0b034a065c2d4839d01fe536269ad5671b8e342c1f78dc09a47080467bc2730685339e6918cf719ce34d41718e249a6b33dc67380ff0a4e149423c9337072e4b341658dee99ef339c67b8d231a6a364423c8db29a6b03fc29385251a7e11e469a93369a7f149c2928e0d1a6b112ca5293209a4733dc67395491c1a55242378e5299ef339c23184591c21339e67b854f26421614ab68ce699ef149c29292eb19ee53442254cf785ba367422c8da299cf339c73884651ca9339e23b845f1cb9339629385291add10ce2d4843319ed) (ReplayFast.packedGroup 6 0xaac17656878b865a1aac9c6d30d9e1c6469186632b260eb495c54758e7a51d2b45c3d1081d5a1e2e492b8abdb1d0c37947cb8b661cdc05792ad0f96395271cc6810652510c1dd8e38ab533cb41678f48aa9b007c1ed53db8cc2348a83dc6810935111e22384d894d716843964a578a9a157452b4a53ab52294a534d2f102ed2986084810706fa4d7c0d3814f27a9295e36895ec94a72d8432e8b7c947707541434a33a7b60c2a512c35306be30d2509c5fd290a5a1c13847d38a420dd42fe87d304e104de08d813693ff35bc15248bb84ae41ea428c19b02f11cee2ed83d483171b4c39d8a470e1e4994369873b148e062c1948a6a83171b4c39d8a4703161b5451d8297069e284a3edc5c10b8e4ae20c5c6d30e76291c0c58a68824f049c70492772a7255320c5c7370da628942fd86d514760dc436087e3064627fc51981f10cea52243ed87d90f9e21440c58e548fc707041c3473b8e760dfc151473b8da6289439d8a6b13fe0c6c36988bd11765a243f18a5314ce22342788a5694a71c3c99547e38e321bbc691473b8e761b4c19089fe8e771cec36986d514760dc4360841d0826299c529851b10a617f43f487e3102e213c9e486730cea0e7c5308e0914655a262e285bf25714fc69f894852d0f205c3e8405380a634e2aadc73d2ab55a161e485f90e6617a427586c30c3221c43f08817097a5a0e0c383fead03038406f9136acff0d3453c567d880a49b2b3ac3932ce9588653d8b4d06b22ccaaf7d6212bdd59ee39e87351911593627a84dd159913be5b58b7709de2a0ab22c4f52c994fde9fb869eac4715f4b2255e58e6e5792ac3c6d32b0d4f262fe93c8a5f300c497c52d78aee4b5aacec6d32b3955be346956eaa731694a9c4e478242391a21bc38f086d1e3e290878e9f87588c7e1562fac5e563ab3cd19b2132083c8775677acee08641099068acef432c1059106aceb16742b3507384be41cab39c7390a6112462488450ace3272c4ea8429138159be2eb83d4a24f435c8938fe09e8f098412b825d1e8d59b609681a68b2b1654308566ba5863952b34c3a91c11599e449904508de1154825566598d22b242718c66acc716cc657459f80ba167a83bc4ed09f232927bacf731eea41dc12a8f5308c23d727bac25b049e3dd42308f7cacc311947d350759e8a095482e4f7984b6093c7af820f1ef13dce83a824f04b63dcab20d6612c823fe2b30c46108f23fc281acfed1ffa083c81a565f9eca3d341078facacab487486a820f221941e627a84e916d53c9e83c8f26a2170c5c5944c2bacaa0c541908c2aa0d705742874ed19da241ac10d820d22154e4639e93910c3d4e7e9cf9628a7974bc49e5565d84b63deab2dce9504263a02b2cc4db0ded595e2c195bca787595c84f93c31d81595eb2b93c304163b52b2bcef9041a43ca9e1c217042241ba88ed09f1f3e094488e4eaf9e363b3c1078eba9d073abc7415079a78641e412c8f549d5f096412f8eae9e4f44947eb825121993afe75f910f21ae08347934ebf9d7e3b041078ed49d7f086c75f44098b3a1024308565599060c6460b5653968e2cac18b8b74ac4b06d40d78a7aa73f4e7cb12565188b211ac906504788e211a422b9046a0eb41d412a8f4c9ebf096c1278f5ea0ef41fc83a846120ed3b467688ebd041e3c82b27cf59041a3daab26c4dd1501592e10b820d21e9592610890709d8b3b1473f82551d5d591e02b93429d8b43c41288ec4a1e33a041078e94a0db3d6410a8f44a0d7434410a906a9da715e486c4ec9a17a08548324ebfa0de085486b4eada0da3b2475f8ead04263aca764cec90432082c7694ec99d923bda836d0f1043a084410b906ca1e343c48308215213943c610d820d21e159162ba856f21ad590e2b885770afa47522cfc59f256d3b261078ec8ac83118c8634ed9a156418c10a8eb49d8b3b641078ec4ac7f42947f68465215d58f67799099041a43bab1dcb4715060d2c59b5639a1de466c10a8ef2a1bf437c10a821b20b9437e83d820d21bd3a0e74182531cfd449e12891269db73a5c76d8ec0a787094c9e15637a47a04fab1ad6352396476422b91c2ac6b58d422a846d241d58d690c8461241158063269600ac6715d40a056318e361c4c37b562f8e7a532ab16c7290e4e03d4225562ba08e118481956298e7e0e02b13c67505d5589639f861eab17562c9c7d38f0c394fa69f48852a7331cf49cc562387260e441e25621ac420d341b28abeac4331541a58afaac3f08c4a2e561d8d86051c27784baac37202c4215619ac320d341b28ac2ac332bfc1a58c56a85b13dc29946938e72128ca168692ac2f582c52756158e2614ec28291baa3f306640d08095247946ee2eb840507a946de39487270bb2092caf8808b034d3eae7ec83e923f1221e7d591b7110e0fc41f691baac270dac52753b787fe0f1c9db560bac1627ac1ac8a36ac230d441a98ad493d30d741a389e8a76f141c9db560f8f9e1f6ab06c36b18a9582e1a6836513d15826ae195df0cd5581e2708accac0b06d429a560390f21bb2a1ac7390ce6128ca1a560181f6113aaffc7351bc557f61af835d13e557ee2f48bf0abf30eac03555f786a230f2afac237012957ce8d38f9d07de4602af8c08f2bc557be5678c3906b23212af6c66b0de557ae2ce83b4abd30f8c81b55e78c860adaaebd5d71876)) (q (ReplayFast.packedGroup 6 0xe9c3ff92630ff6219442c85490bc6197a3cad0891dca097c9f591610d2a45622c0c43f07d20fc42c0856b07820edc770900f2292450c8a3938126f6153c2c4914d210a1a5412f821b1c761ebc3d688650eba16f42f4925d08ae07d48a24581877e0edc8a545478c66163c2b9847f0d2a10f440e881b0eba21d4a93454581c20e3c019805108fe16042a38545074e200c3cb877b0016041404b80728b030384019805108fe10f4b608822887f0fa41f892eb087e004400e92590a9a16142c0879505c6455c70a916e8f2b423470a90868b0310fc00892590b02153400e970b25d60fa43ca914fae1a45923cac43f00224bacb8592590b020edc2c280330f2a11648a7479581fe1e546e7443fa50a10fcb8592eb077e0edc3ca82dd211d5c3e2c2866c8f2b00cc3ca908b22b25c5c8a3479580661e54842908900a211fca5780e110065b063cb877b020a0284039443fad8210fcb8592eb07d24c54b66847d2e215b0621f970b07e2458cb60915b262a11f4b8756c1ae1e11fc1db9148a50b10fc1f483f12e264a14b8592eb0066422c8ac81cb04be0e3c07096c1076e38ecb8a9146ae2f072c12f8e3b071e0384b8ac0511ad61eac04c8756a50b4544b669162a2bb15ac98a847d22ba5b34942908ca2bb15ac8ae9086ae2710fcb8592eb00660fa41f88459229e4c5423e970f2d9a5c468438577077e0edc8a9915da2ba450ab87d2eb211a15dc1df83b722d64a168a4915d84365aa4a57514fa5d6422412f83bf076e45748a28e3b04364a1221fd70b25d60fa41f8855d0a9e4964007970f087e11c422c83b7229e0efc1ed971122d612fc8ae514fa29e19048ab57118aba0f641ed83fb2e22190425f916eae2315ac844914504365aa4a8e570f87d25b04b86c56b076e451c845915104360f64b5483fb2a395b061df9164887f153c92c800f0aba18c4b8583e907e25c341df83b722d6454c8a58e1507b20f6c028915d07f612c4070847f2d8210fab86d70b0a9e4964007855d0c624bac1f483f10f2a423484383db076e12c4842970d1c2a4222b86c0e1087e5334b6f47958ad600cc12f8e3b04361ec403c87950ef2028403b800502095c2e97583c105ba3ac2b83c6412d9b12fc227568d8afe16048a0557b85ba0b1480e543788521c14a1b54fd8d065a329fcc4a10d494ebe9d780cc9ccf1d3cb664de5835e138c96d94190975367e2a6855d0cd935ae10d957a9a5b367c6968d6b058e53f46f24e63958a584455c4d9f9a5a35ac1708e669a5b34b46ac8e6325d6367a731c37906f6511c1628de49a5b34b47314e718aba113a696c3ef1a59205629393f883071ccca7c414b87921b2c0a58e712e0e20e40c1881507fd5c262cd822f84f24ada069c03f045d0336066818301a550ee058943b1b315c1e299941909795bee36a879e838b1d3c0e292b484db17ec0f896fb04d95c162a585570cd94cce10182010aaa4cca9c7d38f253d5c0e0cc8174ada71d3cb69570182a614240bd556b81865a64ab556ff8302033aae6c24301165732b7ec00f04855beeb0782eaa79f0c84429486f83e202bc2fd886f279e0342393c71b0e4e1c4c70292b2adf30c94b7bc6830d795bd62fd96f38e7a532ca3a56f18aaa157415c8122addf3d6c7bdc24f1ef55bb60eb81d304c95bae1308f4a9da715bc769519388aa11b47e85025a2fa464c2319024a8cb51945ea85ef198d5ba62aa854d0b995b9e2ac85510b99529e2ad85530b9928ee0eb8a3a9c4349dc3b74df18d060c1a6edc68325313636a0781749ab337c46c682c51be236341bc837b1bb63884a2382e31ab137c6a538ddb2dce0af46f856e79b8e3564a5382c71bb55b961be837726ed56ee01f8e0d02e249ea904d5bb209e472c2319208ab7756ec237845923855b8e022925aadc3073c0428756ac8f0734b2356df88fe52ba9f5c571043638ec9f59512aa0354040f252a3a8ea4a8cb1441bd82a606f42838178a86f13a4a1b56dd86fa18343964e859d0a3a641668e7eadb7190497a56c582b65b12b6cc08d07b15b5e08e96d5836e04e2b69c3251a155b3e0ae93c7089a5b3ab68c15d2d9f1b7c1a056cd86524992b65ce5908c63872992c6812649221644286a0ad930ca415156c79cc211c46b956c582ae009a72fce5f08da11a422b8e13097e382a72fce0f08c211cc72884bf1cbd5536aa68566a78f05749e356c38dae1b6c2b356c1a99a0e8ab5fc5e91c39165e2cb86850acd5af61399538ad635ac4b5a4007800e029a6f3d6011bcd5aee3a596b98d021ad2b5bc4bf003a113ab5ac51d0a3e18cc21c56b384365aa2b58c81b105552ee290851f29755abe41784a8ad5b147428f80e1087508be0788026829301441d140898f82022411781490ead5aae261844f08961a14a21407b80f64a3a03ac02b00e95a9e3d596a6ad53200c93187b32d4f216471d85ed29e55096ac7942509155a963a6932a942702cc50956a3a75a152c9dd56a18cc2198c303569f86f61a0c396552581265492913c5c50b7e159a104d22704113e267ab82cd1f115a76344849aad374fcc15a56998c921914396449d8d0a1cb4324849c8c7f166c103463d8c7e18f439656978b0e19b29c5c0b327155a562fe969383e221ba9f4c741036a4fa2b48c67f0cfa159ab47c5072655467e8c9919f08c245f2b46c32725310bb62e595348557) (q (ReplayFast.packedGroup 6 0x445407490e30b2601a4063862d010a073c1c583c31dbe01440159139226e11fc1d388030f92002c714968104ce403414f935504c903a61f781cb0c5a02140e783b922660e2c1e18edf00a200ac89c80571ab2377c1f8913b07d244d407487c7100220843bc876501ba048c13d8165096212fc26291370b1a11fc180c63308ae10e20b2c59b0c5a0ee489983c31dbe014489c81652542559c00b83d707b60fec2ae96e9074641ec23f8451226d05966ef8d590c5a048c13d82790b3607541dc913307863b7c028816524e20c048958077042e420c2c185cd254e120c2e7c00f24ad120e1eb84110a1905960d380911a562194b7492d51be1048e2cd930b256e005c032806110ca069c2638d2b23765ba4b4f86b31be103a62cd8069018e0fbc0e5862d00ae35646ef83f122760fa489a95191dc2354419682a326164adc00c806500c2069c2638d2b02be5b4cb7440698ba6021412c81cf03960fbc1dc913307160f0c76f8051005644e46ec83f122760fa489a85cf0ee21dd43e0926301121d5c3be8e292a3203740538267065a058407490e31426166c985806907463824091847f0d0e17c489b40e9aae64a44134826b290a120c23f878f10260594074406980ae0fbc0e58d591bbe0fc489d83e9226a166c9388d5100d24ada2e7c3ef03960ee489983c31dbe0144015807287a30184b84406980c2069c263815e80af0fbc0e5805707a2438c034805d0b9e0f122f8c4bf08a1173e1f781cb07d244d41f8913b00ae005c43283d121c601a4899805d1dbe3ba406d8539084a10142c6800d05be4d2c841458d9ab2377c8a0968d24ea4d121e8c3ef0396036c1f8913b0a720fa489a83d122660eec1dc84031dbe44f4212802b0ad6184c80343d183de015c00b83ef0396036c1f8913b0a72064c0c883e9226a0e7c2c9806b078644e489e856b07a2200c931876b10b254cc895838304c21524202841305460a9413382872a62098c10790828a9310941eb83d92ba6184c31784bf0b9e163489b43d1a52255cc23f83fb2a0a44da02bc1cb07de0f4476f83bb226615248718057078644f42c7856b227217c41fd83a524c62164a9990168be3072c1f7854921c60f4476f83c3227a0eec899913901b60fc489d85391ab2377c1f4913524da109488a86130c5218bc12c85d30b1a44dc25f96992d6e0f5a2c6c58f0ad635646ef800908fe4504948863d0ffa498c43188590be253cc2da86e3041e1a4497490828a93072c1f780db1ab2377c1f8913b07d244d42a4858d256e104c3178555263e13141ea454983960fbc1e88edf077644cc1e1913d0b1e15ac1c5913901b60fc489d853907d244d413382731dc244543e387c3254a20043ae86310a920fec21286130b6a1a7480bc135225515262c783a108fa11fca75913687a30fbc0e580db07e244ec29c83e9226a405c21283fb080644cc02883d1001e00442a490e30b1a3b843e38801074611f489c847f226e12fcaa98e148b1b421c100454983960fbc1f4913501b60fc489d8539084a100c8998051080a0fec015806d032607bcab988030ef61ecc2a4804b222e0a1c80e826322560e0c15243d183960fbc1f4913501b60fc489d8539202e1094201913300a210141fd802b03260f44ab988030ed61dec2c6911781b6407489583830545407610880768b1b07bc13382870f7254c489e820d2106098c92d43d183960fbc1f4913501b60fc489d8539202e1094201913300a20fec87183d10402081c770858d0f8e20041d243d183960fbc1f4913501b60fc489d8539202e1094201913321c601440c8901d07a2421e0c892b70546168c1c1830687a307540e583ef07d244d4201913300a20e2c20283fb00560e546ac8ddf04e63b8488a87c7039e021440087652a3a0e8c06e913d004e0f4489c847f226e11442a796990c8a4d143598306a03b072c1f783e9226a036c1f8913b0a721094201913307f611f494183a30706200c15187c91dc1405e015806d07de072c6ac8ddf07e244ec1f491350c2618b431484130c5e44f42b58ee92266401c871936125421a3493b872d097e1cea803c591009e08542dbd3110b6d3ba60e5862d00da3b9e1cf83c49dcb284ca8e4ee38ad6086cb5496a72a3a1f045094d5388fa11423dcd51d0f7207da509c3e907de072c89a83fb142649b46a94ee183960fbc13382731aa738a488a4d5187d20fbc0e59135002e024c95b911504ce38a2432c5db098a0f6a3d7c34129b51e5e73382a28f2b5a6422745e3ad5e1ffa2c0c08d080e0f5a2a4c1cb07de011401f90831dbe151e10692d6887f131439d41cb8b0210fc1f483bf0782072c80891531dc645449c0937b0b12455c843869504be4faa0e5c3c1077e160421f854720323a7c80a856b0396404c00496df203a494c02496b31fd1072e2c08051005615ac21f83f1202e354c6a8838b084e12fc97595251fd2401c0e5825f043602142e98d6b2d4e5aa43ab80cb01920224a5781110ed21e822a3c3c1077e16041cf83e907e24dec023854722de3ba48b591630ae600248ad80f125d649642a7915c8a8f4dec1df93810ad215342a7858903ea151c84782df22e5151e1e083bf0b020e2c1f4858f0f2a151c8b4908b1dce453c319821b01265a9c31b91168a8f00248488eed04365aa4b6f400988fe163c1c5869508ae18cc2a38009000a) (ReplayFast.packedGroup 6 0x259c34d911590da17a430f4967933a268c2d996848d371ccc03690e3130e17e42908397222a124434d898f064e259c1b9867b0e19438e30790e28d371ccc1cb8491131e147c03683950bf21a6c4cc8523078621a497b86bd0bd25a7c338946f12ce219c4368373291a1c344ba86c3278e264a34dc0b1036603449218847253e1a6ca2784db1326422c4715115872a0e5c38787130e9a1d0c87189991352261c0d980b101a2490c423929f0d36136c2688992a1c70e4c1ca80c3081d42b690391c708c24852848c393072e543a845c1532881421e1c88395110d1bee06186faa1070b7c845501d8c92112280bc5cb2d75401e193942e9f9717a49c84f51836e517a774cf512a8d3b9e369844e9dc73b8c772c2df2af53b8e7718ff905923fa2771c2c705c24242277d64509dd3b86191934c82ef49ec0bb4edf82b257d2572c4df09f213c45724e4987de0f8c7244e2989ee13c45b14e21816617f46f148218afa20826f8c6410cd937963a186bc9bb303ec93b4d53a14e430c2318ff29aa31d0c3364b698242120a5a7c641089d284e045808d0bc121a639087130d79218eb219623215a15ac85548238cc2198c2b34821807a4f4c1cd4813a892485a3fec74f2df11f0e0db8a6102751ee60c9813a8f530df405d8091034d1e3e1b58c3e8ee3129424f8b688ed71d24a8a475fa2f6115c8c24637a07211a4819461b8c36413c236905a8c3711bc23c92188be33f5c22a8fce8b1b464c7e584611fb115262ee83408933168434083b4888b3fd4163908e875b0e4c1d68121093211142b3454793f60c5c4fc4545a6124a0a248c11d09071a0424c444b84620a1a21ac1471bc90f4e0d784e30a6509ae2cd813684d306ccacd41cb8dda21a430d41378236559a091c68d2b2d032e25f96008113070409b406984721b741a2405787de072c6ac8ddf07d244d4034913d01123b7c1dd91392266163c065913708fe048c1358269011a015c1d383a1000a0fec1ea84b107a6208c21d845924f640321e9c1cb07de022476f83bb226601a489e858f2272032c89b847f00ae0e8421a87c91425015e0e583ef086a438c09180571ab2377c1f4913504d202340d380891dbe016c40187c907a510d6091805707de072c6ac8ddf07d244d4134808d034e022476f83bb226644e4065913708fe10d2134c26b0246072c1f780891dbe0eec8999139019644dc23f8069227a163c02b8d591bbe0fa489a83d907f6101c1d081a724c62164225826921c5112e0e583ef01123b7c1dd913300d244f42c79139019644dc23f83e9226a09ac1ec83fb0742200c3e4812300ae35646ef8407034e016c1e9cee102360802135c12303960fbc0448edf227201a489e83bb2266032c89b847f0b1e015c1f49135072a35646ef85550ac2177c88a826b09620f4c22590e32776099c71487c7100220841d3800508761164806943104f203aa225c3e907de072c89a826b07a60f3c2ef911504b2176c2eb855d0a9a022476f913900d244f42b583bb2266032c89b8009228211fc2c78d591bbe0fc489d929124c6036442c85492a6614dc282912b0e5a1aa4332426b87d20fbc0e591350aaa356402b80891dbe377c09183bb226644e4065913708fe16040d3826b21c610d6948926104d109ae08d932284d30fbc0e580891dbe01a489e83bb2266163c89c856b2a6604b4895412383960fbc0448edf227201a489e83bb2266032c89b847f0b1e0fc489d83e9226a131c0488d2b2a4a0f5c2a6911507f6104c20a83a110061f247148267053e4eb413240cb87de072c02b8d591bbe0fc489d83e9226a12fc2c080f5019639c469540cb83960fbc1f4913507e244ec6ef8d5900ae12fc2c080f5034e0474225408980d2015c1f781cb1ab2377c1f8913b07d244d40368089226e12fc2c080f5078a100c1eb83d50122157424881a6811300ac1f781cb00d244f41f8913b07d244d4213838f02464504044913300a2032c8718ee321064df4806968104d244540e780850ebe002c92788031dc909a62ef809304e634ac43287ae8197072c1f78069227a022489983f122760fa489a80cb222a177c049926d1a5621941fd87af04ce1ee2065c3ef039601a489e8215039a0224899802b010a120ca708051071e498c3ab8435295d02260e583ef024645041c78427005601a489e8dd907d244d4a5e8403222a0c040e78259010a174c8718215009e120ca6f87c101121d5c714968101c610c41358269201a4df48418b4f250e032c3c74483809e08542c8838f005618dca6f4123871e109c1f781cb00d244f42b583e9226a18cc0919133297a100c89c91150d2a0c048718591042a18dc93443019c424d82091c06d03963b9c034c3ef03960fc489d83e9226a0f0c1dc8edf227244cc02880690bbe024c93695251c2a0fec258913708fe0e8c3ff87630602072c1f783c31dbe44e41dc913307d244d41f8913b00d2177c0498e15226e03a4806926d07f6014423f83a310061ecc20988652cfa45042c6937d21c6151c84140e988b21512034c1cb07de0ee4899838b07863b7c028802b00ae35646ef83f122760fa489a9115039e174c3168069018e03a48718593024612fc8dd8581050e03d41519707228215cc241912b203a1dc493187a9252218c46a944839ab2377c1c29699264e0596170900c8247072c1f783b92266))))) (q (q (q (ReplayFast.packedGroup 6 0x12944dc409f87220e541cb809f139e09444e389b9083e104445c89ad01420f248a18fa4813f027c20f88b8813f24044e593e106ca027c4ad490186da0d944808934928342444a089cd10230d74408494192a225041ae8020930f0e441ca839723e60f8c8e2497787220e4c22a845708fe46c24bac391072e25168c98fa708ae3ec24a0c1610ac6009400a87b70216250419182b69283250416e894492a342444ba8161072a0e5c4c389c31cce00841a5895112ed261e0b08395072e127c4ed8e6700420d2c4a8897c92eb05841ca8397139a399c010834b12f225469e3850e897b46cc23f91ac897302846de43fd897a12e4382847f07f925261e4931c928b0e4c1cb908908fe42124a0c393072e404c23f900e927b0e441c98397226e11fc8994939833e1cb22c6c58d1f5124ce0a8833c8883147c28e84409013002c40483cc925f0e441ca88e292570b7c16e905092030a5c01048e3a3ee238c48091b4921f158c2a8866c91c70f84471490187d23ea2471c3ef1f81006e00d94fc91ab154400a925691974a5c1cd48b38e321c3c35c48119cce00822f8d05108c6482a268c7190de9106626f95a28043134420a802113520e541cb85f10832264a2f8c5f1130e266401089a9013e254426f83c924fe568c408880f12ea20dc42088b311c6501411193f0916720fc37e83d28be3107c268c09f054617c4459841d133206cc84384db004226a404f89510ac60094268899324fe0f24ad18811101e25d441b88410a6614bc37e8739107e268c4719459131a0adc34188ca89a300844d48395072e10669e38c3711c60d444ba414b8366033a010c14b11c6106426885ef12560e541cb8153278e0082268d08709a21b8c28648cb893e56dc4c745f18826261a2afc1b30ab3515429940218296238c04f951f0042157c125855125a20992268c41d133a17a420cc98d0dc6158c2a88391072e19b4b1a429389f606bc39a849f1cb65064298414b829605843718391072a0e5c4438513278e44e20a5c09f12a20e541cb835912ea4f1c0a58987082e26749f084191165052e4c98503013e25441e495a12639027e04f828f013e107c0a542518a0a44f20a5c14b11c6438c4c3809f133206bc128892b09f210844ce85f90bda4e42128c28b013d052e04f828b013e0a4c04f828f125609444d4899d21c6261c0dc8395072e243c9ae84d1278e05444c9814b0bd615641ca83c92d0a393485f821904e6452488e44d1925626a41ab897484a3027c14783952b3a264c49590e3130e0a4c4ce890f26ba134413985ed079242fc89182511f8d13461ca959d132603642f683c9220642fc1068f1082974d74487899d12560e442ac8397135217ac06c8ebf27864accb1a898c813f1344843809f0522232c88b814b21c6158c2a885070a160a2433688d5120227144e085eb0be1240646a8391072a24044f0865d0bde4812480c5ed21c617c605185f091ab0e441cb8949128224cc468c5e92c69232e2a880150512493446a88d103ba0e441ca8ee891871cdc46148c7a486211c29948c3816217e42d99386917b0be410348b583664e42457c1c106460e1a452c2910849027e2689087013e0a240a583670142438c49780b1129206ac14889410bf2060a04fc4d1210e052c26d809f114a0a443f190e30ac615442af855906ce24bc4a0893d1202339c2d98329128922a6836821b2c9d229614484d0813f052c8718291051214141c88395072e027c4978939226a24ca04fc50507220e541cb809f114a27544d989c107924452452c09f0a0a17b42f8c3911f5e0e547e383970be226ec1e489aa8297438c1ca88b5029622fc14888c3051222a49ae88a5114222bc28294ef117922be45488c3119617ac45b8391072e02942f88fae914b22a41c883950a16141c46588bd0bd23ba41e4825b1f8d052e0a582911185052e0a58e67118d052e26d814b1142438c45a85f9114a16ccaad414b8522136c8a68563004a0adc87188b5072a230c2fc873d229e5164ace88af029622f28a7c8cb05120da4454514da29a5b4c463514d87260e5ca3488b90ce6128c39c88a5063e0a4446185b32ae214b28a5d4cb0a5945261be827929a2069a8a3c1bb070d451619192649f133e247ef513d872a0e5ca95513ba766502441f44d189a226a41cb8395227a264c9e3835312e913461cb8395227a264c9e3897509a230dc47183552275450e22a8fbea27b438c4c383c909a222cc1c88395051a24ac9ae80a31dd209747e3513b851a24aa268c4d1121d422e283908a8d3702c41f183ef27664aeca3744d1933a13444d4869b21c6261c1c88393072a0e5c88b83c50b525b9cb42874d13265a3c9e388e322730d644ba5117a1c61092268d0e3072a0e5c88b89930da613442828424a22f1a6c4ce88b321c6261c1c88393227226641e285a9222e339a89cc8b307220e541cb932f131a142c47191358792028488acfbf1f8211547d2469b933a22cc8718987016201b434d89a9222a264c89a89992a82238c0d583c901a24e349d95135a22a264c0d980d12486211c94f911789ba263288ac395072e567436988e309a2136c282899912cf028431c469b933a438c4c385f90a420e4c1ca83970e66259c4c993c712ea0dc436291150d361c344d186710ce6510c4c751158e6644524b3c99d21c6261c39985f90d86) (ReplayFast.packedGroup 6 0x242e1a7835111a522c6458835306d2249a458c947069e260a1aac8b111ae232400d894b03aa075c2128605051a0a1c1aa922f09b6223418d8347120d22c64bc88d703a607540eb88b11216266c146862d1252028c7a38f791eb525e646b894b003639024b1c11d20f5258639e85f9270a51da452c8d71296006c452495f87e23afa4aad0f3234e083c84f43559192255449488e106aa25ca4aac95511a60d2c493495586920d8446d494f836258a24a6d41d110123de49f899b069225fa475c3210b6623aa464c1d903ae0cf419f819b0e3628ea00dc8d7083a006a460c1d303aa229e45490f11cfd227e7b18f4b041a3a1a00dd6ed083e15844a5801f07b2232400d88f72a82227c45388d301462302453c94b014206ac460892d126e17e405883c92845227e453889f014a23062f688c091ef154c009850524b2221a460c1d31eb6075c7bd401b8ac2007c1ec88c1136224fc05185650046074c2a981d7002649644df88e3110e3dcc22a850513a6113c00d48c983a6075c46488c1127e277c05185ef2ddd23264a688f703b2075c4a788c906da227c49983571159253e0e981d701465bba47bc94d1296229c496894701621ccca378871102e4ecc1e4893711ee249c1a689290ea65a3c1ac88d2929b17b42f489469297030c3078a3a92070f2489d48d79296240c4a78963129a0d9446b494d92c6240c4a78955069a25324aac1d903ae24ca4a5c903129e07640eb9353068e2532491c7512569240e4aa8979129a15940ec8553130e0d3c491829712be240c733832312c2529c4a585b3055219ac8b9498792f225341a8835311ae451c4b149559cce255432d896092fb18b42e6497983b2075c49988d726a60dac4b148f782ba23da4bbc609050d25d6194866892d3183cae9495d842a086c834429d84e60a724adcb6516b125662c88571041e16e2449c03b1125254633f85a6928300ec0708893a5c60e6a2f8d0451126599c2f848518326214249ec50f110d24d610a9066925f005436c86dd244d243e2c99646920311b422b91c088a711a42338453238923f6274850109ea330a47cc1af035a06ac52448f783b2075c36f83448537074c0eb8265053523ce26c84d30da6145a477c015034202f4060813f01a604ea476c35f06ba2bb2475c73f27412396194914691bb13c444648d58e9652fa3f0c67b0fc123467418eda917f1ce429648b98daa4cf245bc0a328ed22868bc8f9a90ab48147e491bd07d23ec21b8c3710e6e21523adc75b00ed21562fc885490233d7c83a47e1885256523afc3e9019d19960d993668ac71d446854551902e1f841e496832761005600a892e897b580c42143fda44a40cc22c91c0802b0054843439788a640ba1cad66b0f010e4e3af846d08aa465a1c8c1b702ea09460cc813a804b06dc9b5402187861aea00ac8d5002a0e441c98397004a008412883e9072a3e9a012c393072e00944a083e31f9e11fc7dd439588fe3e8a128c39107260e541cb84bc80430fbc1f08020804b0e441c98397238611fc8d7402187260e541cb8fb308fe3efa00dc3c91f7d005684889b9002a272400d88ed083a55044e78391072e243c4e5401b802a272420e89cb083e22e400d84111359006e0d580a10bf202c40c180cf139e1e04128880f138e0f249d94015937212944e68015102223b200ac9b9094a273400a82a726b625a41ca839700364f1c1548978803714ac00d850c802b424400a83fd11da006c010898f139d00864dc89cf0ac615441c88397139a199425289c9083a23444e5401b9372158caa089c9094a27347338021004a0d6c1a3893512f2514ca2c801b056d0ff6848801511420e541cb83fd116e127c250850d13b627749e38e67117e25f245bc3fd002a424445088b7138a263c4e148bf869a00821fec0152122228448083fc916f128c4de43fd872a005484888a111ba567426d8391072e0ff424f89db13a210a4733802111ca276445b83c9135e105445f88eb07d20f847d348eb83620e54ace89d1079226bc871895d015e17ec39f8563004a4cc4990939f07c607bc186893d1bb60ada45bc391072a0e5c45b48e587220e541cb8413135e0f2445bd1b31f7e0fbc8f843fd87220e4c4e189bd1376399c01081b50e820ff42e583c50842104c0368533116e4e8c4d543fd80421d040da89c125b62104423880f106a490c43688e511d626ac9da83fc91d700840da89c125b6211c92183910726438c20a8959116e17ec057943d2a9d23961e489ab21c610544ac88b7291e0fa473748dd91e6127c47548a187220e541cb88dd2a82094447588ef094210a447c841f083a104473388a111ee239401083c90e7e46cc34d8fbe91bb0e441ca839711ba23f44e2908b13ae10a420889b5079246cc7df83ef1281237646e84a111d6422c20e89bb12a210444ad48dd8ac6154446e89c30cca25d44bb865d130d23761ca8397131a145473393c700420d3446e498f9cce0d7c010498da1160e441cb841d082225444ad89bb13aa243e2f4890f2c69256e1c88397079226ac4d984290bd23f3c1f191c292a30e441ca8397128217a4b388fbf07de46ca4a0c393072a0e5c8f8847f23c1027e191866e802b027c4a0869102c20d7401087b70ac600942a88015021619ac19182b71dc5027e4a0809f1203128c25089bc813f2504848809f1392)) (q (ReplayFast.packedGroup 6 0x59b24bfd5391c1125ee23f80e1095220ac931881b299d2466a9e82ba82432464090849692e715fc3588d6092e305fc9e3496f9e963e841668f7e92db1ccc2f4948e92d7096486d49658e7a18824a5c6b1283d12e627c84b8929319e409c49478afe19b24a1c0671bc124fe2e485c30acd24ee0ae86df290211341a049398126177c1234937836e24c69968174925b07bc98f859b00a524a60608026924f07ec5194925836e5c0a490c1b326d924762bf86410d6219aa48cc4951c121a1415b43a5a98a0e9248ac9070676057a2a8c6d30de913ae27585f90aa116f627b8fca8b77528c70d453d8b7a14f42dd4911805a01da3e1c59d14d5005600a87c29047005441140d3802a034a483c0152d85165e00a859692030054b6248ff802a363247dc015281d23de00a968691eb0054ac948e1802a5a2246cc0152d21232600a8a60918b0054b5047db802a1f6a460c0152c6d22c600a91f88c0f005430348ad802a4b0205ac015016922ae00a93d49147005497f4897802a50c2448c015112d215e00a934e9023005496c47df802a4ae23c5c01524d51c9e00a923e8cf3005491e4677802a4902013c015004d159e00a85668ac313ac2fc85e90e661b0c2a888910dd9142e2838d6e888f56a47ae442387d20fbc87b441b8b961a04a9a43579ec6083c7ce4355833a24e21a4c46912010cce275894886631ca439342e9836a4a8a155c10f05550a6e3a09604853315f476940898646022203dc11900f509b60ab8446849f19f49ed42298e8259ea113c01504ce006c9af41df89fe41da0e4c4712ca106e61a3961083030304afc401fadda007c2b081d903ae0d549a98927116206040dc801b031a136c28489372b4610544964023a27e015c7c0401f803e074c2f68357049e09547ad401f8046072448c8181116207640eb835526a6007c2b0842308360a641ec959d120e006c1a48997130a10644c841c980465bb40c088b103b2075c1aa93530036007c2b08927127e108c20d893b125a0f64ace84191221008e458818103720d542b280230aa6158400980d9031a1424227925903be142c0e441dfadda22c40ec81d706aa4d4c0e9855b11ee24fc4df914711824acc7ba41c9802a074c2b2855b0aa615841aa88b1030206e4b76818d0a12553400992591dd203640ea81d7053218b47bc8ead125224ec498830d11b906360be817b246a221c9bd86f8830307240c08297031a077c1a788fe83bf060414b818d1cce077c00d81f10aca07640e9855303aa0aa482f82df0cd643aa0efc34f119106360c681c98036099c14d418d86aa06040ec81d726a6006c0e981d5052e25cc493890712ca07c4408418191b2060400d81d903ae0d549a988ad12fe241c4b989650f96399c4c0418186aa22c446c9147030224640c6897312dd063600d81d903a607542ad82a903e2417c16f82dd21d63fec95990e7043604cc763418191b20d544589147003607640e981d50ab60604451897311560aa40f8905f05be43ac95988c521cd060600d88b106aa23640dd9701030225cc4b5876d2a8225b20c0c015003602bc2b2855b0aa61584aa683551162451c18682a904da06040c689110eda550448a418d8552006c1ba81d903a607240ea81d703e239546db90dd20be43943e687d10452089c19881e103be0e343ec818d05d6044c08786790cee4d0a0c0c01b015e0d544589147061a060419981f11caa583c17443339cce2472136c01b0bf60dd439b867504da0ccc3c5885703021f7c6fb4333803614743e5891084db006c365833304da24423c5c6750e6e006c05785fb06ea076442b884f0f16219ca478057019d236e3a393e291b3006c13382a291af0b147fd48c58b66399c46248b1adda22c2466c1af25b523264b98924916307640eb835526a6236a3b9c6d30f3d0d5e0e981d72cba41f21aac35506d20d5a1aac35706aa07640eb89a706920d84466898286af0d5c1aa96ed1252251c1a689268bd7046c185435786ae0d544d381d903ae0cf40a8835d11f50d5e1aa81d903ae0cf40a8835706be23821abc35503ae074c1b2826512510d560ec81d711ae0a541aa88ff06ae0cfc38788c886af235c14a88b086ab1dcc1ab88d7052a006c0e981d503ae23d42f5835503e2236247ac8f50ee6006c0e981d503ae24844c181f1044a438412e905c91eb006c3b988d7052a0d5c47a892103e2075c0e981d5102123d60ec81d712660b9c0e981d50bd6250c46cd06f049e43823b9c8d7052a07640eb88f512661dcc46c897106da249247ac8d7052a25cc4a5892486af235c14c829513be0d5c49f477383b207540eb833f067a1c643b9435783b2075c1ab897f12660db447a48d7adda006c13388d7053d25ce0ec81d51dc1252e4b8835712c9250e00d835506da07c446c48d791ae0d5449048d78ea207640eb88c906d222c41b388cd926623ea464c01b0aca07640e9855303aa251c0e08e67256a250c33383230cae24940f890eb058a41c2452c41d053d0d560ec81d711fe0db41ab89071266233200dc3550036235c4a588c912f622944cb834912760a2c1468424914b235c14788a486ab235c1aa828b051e23244c68929069e25ca4c6c35b068e249a4c3d6772cf125e61089068921716cc31048c183a607540eb88c086ab22941aa48c191823b1412a90de91b7242c493836711b5) (q (ReplayFast.packedGroup 6 0x14f24e8d2c92a71273e0c993cc93270dec08d81a68c130c9c34187431bca1ae42e185c91046148c3048992939b06fc05c81a69397119c254453b8e8e141429d49c9aad20c8460c49c78386271608e813a9387089c14349c184e624e2032c06500c2069a4dfc0fb0c9a54424ddc56d249526deab7844c936b01040f649b1936226d48258473205d26d622d845d207126c6b159054935f023c0d344d587b20f5c2ed84d485030a04af149438d021af224dc3bb0935014e02989428f87014c3e1498180a626024d4c0532d351ea602987a882ef014c0bb479580a61e524a5c0531ea100560298014925b014cae648c980a65b7244bc0532b751276029849c90f7014c6e1481180a623223fbc0532d3118f6029863c8413014c10447b580a65a7a3c6c0531c191e2e029927a8ee3014c6e2472d80a63812395c05325cd1afe02986be8e47014c9f9471d80a6517a07ac05301e91c56029889680b7014c02d461780a64b4a142c053050916e6029887a8a53014c98f452780a64a32292c05325a9148e02988108a33014c93a44b380a649ba219c0530f1503ae02980ea873b014c39641a780a6069a184c77116c10c1e0a9850928350b9e0299699287d07e619084a51ac906963a696b8801315b4004419f8f5a1d74a79419784e60992071c54f0b99020e9dc828d268901562ab866a80a7065c071819f00a60b746884053834a020c071819f19420c2402980551b3a368c22c83bb1b3a36546d68d91133215d401d88ca833f020c2bf819701c61ac40d289af28ae34d40998d5481c7020c0d28197135e038c66c8cdf05ba190c667894b0739038e071819f03f20b741ce8d3083f306946d1419f81c6067c6648ca0833f038c69c808300a6085462889af0ae255540cf85b910b221843da87b303f238ec173825d2ae9067e10a85230a4e256a071c083034a065c4d786b10afe038ca2b8d8681c7020c071820d0afe065c35889af28ae26ac6dc40e3810615fc0cb86b1135e038ca2b8de881c7020c0cb86b11351020e0d281970866020c6d982dd1afa39a4183819f026633f4071843d077e389221ec4551041067e12e8e7a81c7020c0d28db3060e0b746be89af1bde065c38e819f041a038c6e5430785ba0e746a24083886618cc0d2819705be0b846a484b31b2215e423080831a72368c099869519b24be46d687f30dce558a041c1a505be12cc6c882e11a9226bc6c381971b4610f43f79263060e360c2cd82f12646020a21ec19725f204cc66c4307834a0b7c6d1843301060ef44cc8d9481070b7c0d28cd9010610ca071c2f1261633dca23408385be12cc6c8803108c226bc6c38ccb0c660c240cb83070a46149c28c8d091b464be43f787f70fe6498c40d877b105e14946728d831386014497e82f1136e308421e83a3193e020c039867501c60aac05881b30f1914964cc89c089670b7c1708d491a1252541ce4433834a0c246ce82df1cb90c2621395492a8a12ca0d2c9af034a0c24aa495611bdd0c2618489af25d6377c68b83ef1bd90c260d2871d033e14942948309068610cc2c192eb24ae003c00882b91c3615746a28e2507ba0f8c72744338e3a067c1848343034a1c54975861700661c8c69c89b10b7639746ea8cfd1c4a4cdc1c780e1039e0214219939d10fd1c8ea4c92eb1c4a0fbc73d47158e3a067c1848343034a35142ddc5870b750c260d283091a72185c38a858704c607a238acd4502d226c472e92eb1c4a4cdc2b789408613098c93941a585c226c49758d5d1a060fbc6bd4197860e065c70082df05c2362c4dd8d56832f0c1c4d78dd7034a1c8c0cb805303de0c2491d89b5060e26bc6eb86430e4606940cb805303de0c2415b8011056a161c395924c832f06940cb871502751cae38e819f1a7d1c562bf8307135e375c32181d90e561c740d28715033e1c8c91d9579125a0c224d7c30705920b1c16289bf138a26bc6ab49bf9afa36cc4df8e34938b32840d28197138a4d54a4d49c5994215fc3588da3138a26ac6c149c5854e1c8c0d281ef06161ac46d6857f0cd615742ab871d033e0d0419592b313520a4414b82451b0a095c1978b7f03e22e1a4e0c3b91b2926fe9aa8db293774d5430b497d8d6215fca0f855712f926a629185271352256c3b8c77116e90c1e15e83071376160c92b8011137e1c740cf81e904c60d0c70d937d05a635524dfc2d5060e26ec9aa82d31af926ee18382d30c2d24b64969456860f26fc18681a5032e1c8c18381ef06122702183c9bf061a014c2bf89b5137e0c34395871d034a1c540cf87231376570418383090c86515cabc892d925a159c4c9823f0685270e6ce847f19c927064dd813a937f0b4416a8db2937b00fc08549bb861a48ec5d782bd1b0d26e69b18206936b26d416e82d11aad26d66c582d31a9126ce23f8999299a52aa4d8d3551c69266623f92908967149429384b32a8626646b449afa6fa362a4d6c32129d926ae31693449353148c293895b16c1269e5738ae309462baa4d1c4a3196d267627984dd1799266e14b8424933339741718d9c896712cc6be8d49059a3552259c4b31bde0b2c6d94433809e0144219497b80a225ea4cbc4a5268d264e193868329fa1af42cd93bb256e04f491b92fa93230ae4185498f89ee22324c6c60f0a520df4ab549858432085cabf498389be4b6a4c0c08f026a) (ReplayFast.packedGroup 6 0xd9453f434d95762bb41a68ac8a26b1c6438d85a6a26716cc561507d85ba0b1480c4ee7a17a454c16590409bab4ef46ea49db8e96276a304c37b0c11264608d89909283118c4a048ef832623ba367c6cf1dcd23fe00f88fe902306dc4084f8189f241f2182c35b060937be6f78f80892716842494d3588e234d26dcc1a31b7127462d289d091eb23dc47a4615808a18524cbc739132d449e01e94709ebf192c7af426d8dae09b2891c4bf0a9a0f6c00e854f089d14a60f7852890130e34404511d81b2257288bc7372725445627c955aa21703e4b5541278d1a049a534c1b714d1440e27e8afaa063518483e8ae69baf0b7416f902a85633f2c5d4415582aa0ac2698c4671bad18de8188d310c6d40c68e391cd08ee40c2811d023203e11648bd50f7aa7a550a4d6c9ad182a0c646364981811626026ebc46d1bad408e22a846f2045423616f82c9211943ae64284fd18d1439600f88ab2a3d0fce1f9961b0a65438e3f7839a9afb0c6c18f8ad288bf117c6be91c4a1c3005c95b50df98de0dac56450dd8c9a55f49844fab9f564862865d31709b142e68c38ef300a242e285fc4bf2a8542e68ce8ef3213215dc944509b96c2442c5a04ae39992208c57142b1803e0ac41a1509181ee069a68ccdfb1ab20fbc68c4ab395a60c64559508b9dde0fbc77c508787d24632842d08721094226844835d06a230e2844cacf068e2afa843d62106ca0d2c59e5085951259fc53d507d89fe140c658507b86be0d7457d5077a1723d523c7c6f90aa2143a398c7310cae1a82158c23905620d020dcc1b90f1d35ae90890c923ca35ac78c50758aa2057a746d0751d1a0f8474b507587de0f8c7885073811e092a836c67327f135ee9a08d7b26ae26c2834c0f50f2938863a08e20a0cf13dc27c8ad4897b1cd425e8532a0c713dc2788c6ea0bb258c08e83bd027d205640a839c9f033e04adc8baa939b04dc0df8065139a4ada825c7450ded411618f831b1751410e04883d6a05f019495b45c78b8e159a809cf7b17752f1e18b874110a61fa44248bc6a01f18f4a0f4fcb953e0d945ec4fc9aa723ab2757c6d307392576757895d220e08348654f8186be0d745504bc7932e2c2a5e1ce09176d165e38c8596976f2edc5e38bd109422f0a5e3cf81093e2f1a5dbcbbf176e2eea7e3d2cf1ddd3f0684c919b04363bca7d9c21704163b3a7d4c1ef040614a66a585289f0312945dbc4a3176d3dfe3a586270d56276a4bfc97f02453dee27895829793139c5e44f79a1da08547774f75803e05ec0be803f11f53dc6a398a7e9ebf0ce407b82ba9ea30d0c0aa8a3b067d1f4e1bd8727004e069c07b830a816702cc3e94f399dea468410d909a9e6f07c49c54ee189ea13cc5444edb89f213c453f449d893a5a742b346898d12169a769d0ed2126083c8c04ec984260864831435786ae3d2a762c379034d3a0e00f88230de939ee5438a77062e29ea734c4dd15e9019e033811d076939761848f269cb73b2475b4e55adde095412d907c93b327647aa4e4f8a964dba726c679004e03ac09d490f8716243a4ebc9d72199391e12d8f9e9c83075c09580eb008e069c035808f004d22ee10e82171176449a71ac50f0aa2145a712c1e903ce153400783d89c23432c10e8eba9c1b4474706825920e538367a582531ee138168c5919c9c033afc12e8261115239fa6f8c4f9111937be1ad836706d22b526f6cd1727891ee60d087b89bab07041bb929b25da37526f4c48f073937860478248875b38441d68e468dbb1b7436c893e9bbf1cb49594ddb8e6e1a922bec5790afa58cc86d4dd98c7a19aa6ebcd3120a937562cd82089b971c8438986b88bc3376494145978bc2165a6e2c8d90d69370e27d96069b7303cc51d4db78dbe54fa4a1c74f128536ce02983b48a8b151493b4dad9faa1a5c7ec4da38c7a4ba26cec01d0189256e31e866b0a961a3a184c95b06113656032820089ab13544434d91a9c60ada6c6cd170739362e03082069b0f1d0c3da4ce583ce07a40068ce49b0b14a4103412182fe04826c1cc6709be31a26bec475136135ee4d884792681205640a86890acd35a62ae8248995332a403b4a3994be0d4c51c4d6588264d826b0c4dd09e631fa409d46d10250f967cf8f9507ca3e6a6aec46308f23f426abc7f71aab03d498a4d499e6a3d0c2308f389a8b3e6434a8f9c9a7f57a48214d399e6a3d041f08f369a6b11e423b91c69a6311bc238846b23a5345e34586870acd34462ed839c9a17186c8e54d098d521abc1ce4177836e05da681c7230cdd33f604580c499ef100c9624ce58a96081a45ec5a31179337e479850e99b31d0c37a4ccf8e321c3c35b4ccba6e60d841b18a8893a706dc40f47f1a5f21a544e987f085630ac42b34cc991b2148a650c40f08493146a7994d510bd1c0e31e8566890f04d409681a6890b23ec0d34185908a21044138835090a121c3818185097530de2c28df0984330847ad856b1eb130862b885771fc130660cd81a101f92f363ef86f2975f19e494a4b878122069a5bfc095004d2d9633b849696b320bc2534ae38e4a1c5c35c4a6b812202343c54a61866a099251dc723056d278626783dd8bb60f72266c4cd06a90cee19d824893bf0cec12549dd8da6057a4edc379125e0e724ecc25d13af096c7eb415982b2055401349d58d7219f415b49d38eba)))) (q (q (ReplayFast.packedGroup 6 0xa9414f81c10c1e04fc135828693633844947811d0c5a16a405c89b116222c345898b0916161cf42fc84f1093e452a4d8c13d062e5b8c72a43179c2201ec450813d062e56d40eb96e30b861724733937704ee251c4d888ab047a516a4d8c3171142170c2e492ed027a02e431689b11c2210541df8e6726ee09dc4a388b324da075c72e8ecf1992332c5884ecfac4a49b40eb8e5d1992332c5898b09162e17e42de4e5d8aba432c49e494783ae251a708c62d062e2f0e73382a4936318b408e92bf251e0a92450c195034604fa18bc13d2dc616a405c862d11420a94947811b023a26c472e8b11162a2c1c5818b0d036a0c5ca1a49b18c5a2284152928f023a02e420a83bf24da22ea4bccb1506262c0a450c8a103821c4c95a48a191424a6c0e0813f023218fc316813d0ee24afcb7180b9050e0a7c06383b906123c9c58a8b03062642e2450d2bf01720efc450828f127222ee18488e2914304f494d92bf2dc616a405c830913ae2c4458a89f516062c340d983132869227e18489d68ee3064c9ba45478a8e28122d1c3af00d507169769237036e04fc3b888a12acd02e609e85a30172071435d955d1d5a178415295b500f64dec95045e18d76106c9bd8d64838b0714b72813d25da178403d928f139a046c2a593812541178609e937f0b464ddc0e2889f03fa02e470882a504f609ccb7288bb0c5e17841db8bc28bc3046c0ea813d1aca17843469277073a26c42c592791b75227e0e280b9027a1dbc1e28047113e06dc09f92590a96559a44fc0b9038a1dbc1e2813d113e152c9c0489f8172071409e876f078a011c9728206838b04f405c937f1d5902e62d196e5027a4bb4b7180b912f2166c4e691e0817302e42cd92ed2dca27342d191e081730efc2d1813d2dc6007c76785cb054a4bb49e181c5082a227c7e3926d0172482c49f8dcb0cc24bcc5ce4fc79dd2082c10b8e8188463a020e2c13d2dc6172c7e3813d2dc60712767cecf023a2edc09e96e320fe3f1a767c5a3251e47822d1c13d03824a6c09f81190b4648147088ecf25c24a82902d6e30c7e25e22d1ce670b45090612082868b474afc2d18bb6971f0c7c1888b8e8b4704f42d1937f2409481e28b8886a40b4a6c75692411175168e1df85a3038204f4b71813f02324a6c31f907e8b47070409f8119253618fc09e96e30c5a038c08b92bf056e0ee4a0f93170726077483085a32101422e58893e9160d3de6af992071ef2422c1f7821521e54496913901f08e24612883c72d0acd25e64bc963c9f83029405189e29d9f58e4108c2111f823b3a78dc60f249d084610982111e353f0610e8211220d3dde7bb826104aa44927bbcf7704ae3f5a708cfc11c220864902524f81860a1a903d2071c1b596c10e82111ed535966b283c4917722ec706524b878a104c1da524184e64cca91fc39d0f861a3a91ec01702be01920e2ce55038a41fe9e1907f04c239fc1088f44838b0a7413981c4a0ff082c10b825f1d0125ae7ae896b20fd469e01880728aeb15bc2ba91a681734ddc05c82a4a44f11b4237902aa44b17642ee8518936f26dca5b52079f3a3a1c10a8f629c8f481c723909e857703cc15d520b854a4ddc06b828696b31fcc34a8b58a40f0974b754fa1a8de4aec6cc4d459a8a3e827e3d3c3077e227e7e383ef113d481610b8f1aa3ef4d841e25097aaee48a284acd9901624f7a7d9c2772b9d25e67d98978817302e44bb48d1ac96428245dc8bb11a107160e2829e9d7701949dc49478d5a1a9c4a345a3a12a26cc84b4495a4ee1dbc24a84970b46559a4a3c5230c7a251a3a7c74f23ed25e64bc8ebaa3f303dc1a151f78e960a928f9c2d105aa433a8f2c0f30571478631682a4a38f17b49cb51c5a90205fcb684c5786a20dac62b4e69883e10741524cc5ac520e04af28cc491fb23f42798e68a2f31b7419f50dfa2f230f41ac8c8a91db23b486f43fd84ee09921cbd22507fa11ac1cb51938d5e18f48c94f3d87de3cf2698cd310c6d470612d8fe0869b47041a6950318dd30e664484e118f5276661c83531909246648c960093af275c13089d8a1d3083c80282cb21d14706a5c834ca36b5904b1f51b188ae11c47f841df83be2b9a8d7c9012085430e76f802688cb430c7f98465219d465e2a593229e8f2e7c4468bba9cab3d1c72a51938dc234228a0c2c5228145e6b0c8ad2a2b70a1c30795eaa1235b442884f95920213626bdcb4127d22d72079c0f3212126c63ca8907073911de39287170d79117e6bd89b108ee117a6a8c74d2ded22862a585571aa11ade39287170d6d0f7e8bc88a122b60f7c7ca502d831e561a69ccd391a7f34fc1f483ef2059463646483d4a31717a4658516b8aba0f528b2ce150aba5b32834c4c30a1d13362669068a2c7579c3218ec581ee03cc76282b48baf175c2ed85252dd145863a186b69d5f01049a593ad0b0e1aea688c7491d5d2566ae1863c9193175c6884483969e120a072c9590ae20392142c8c929a20a128aec7b51b09188e2ee85d91a111276311849ca2b745e47c851599ec2015c8745157a1fa108c7b251538e9a1ad26c6c37b1b194546b689524a29f574c1ec83d70db634227e9cfd302d241328a6c33529e20aea8a4c68b2775450e0a89072a27b1c6438786b4a2775494b6894daa2732c2c2d98bbe81c7155c071445b88b6482a89bcb4116c6) (ReplayFast.packedGroup 6 0x116e229845b23993156805846708d2450485749d993b20d7c1a38c549ee33dc45ae41df95ca077a8e9d363254142b62489277065519262518c64867f54f4b00833e869342b41a491d308aa483219fc33f067a1924abe524b8b66187291ec5b32559489e27284ff15e5139e57d84e715e5437ea7390dea40b4d8c10051f382f6053c45551bf8cde0adc08b8138a297452cb00519f82fa4c14abb516f8cde36e409c514baa7a4c22877c1b327ad437e1018d951ebe14a2868cec321b2085483850b99d860b24758509b81420332846d6011bea4c22845cff505c24362532c4492b862992841d083056a570c4d4508386863d440cd95c3048141fe34a8f58982754f428a4be597ca2cf40f88c12957f2bec1a98abea08b423486a82c522dd402e80582c92105402e8b482c5219d3b1676282b688bb11748df4fc795d62ba455a8aa713da1f2c53f49a39946268c6584f9fab1228ec7714f9b87c60fbc9004a6d94da028457c4a3d947a0d2c4f84e21a08a38824eec2030a521b544ee4ded8a9615542ab95771bd927760f78d4b040608046ca8529002e00644ee4f79a5be3c0c1f88e889cf7085c10e90d09abb023c19d4d49a47204fa559cd491aba59847d849ad956639ea2dbc9ad2135164602785910b6d3dde53d80a113f52ade2808a8295672acc1908315156d3c9e7e283e11f593bfe34c869d1fc53b3e9bb8629050d39a639c869e9cbb02bc9ec4e21960e0c7458a4e118fbe1bd268bc053034e022c0134b8f9a2e4a624d7c08b135d25e65c789789c1b03bc43d46eb880e069a374c6eb23561ba48d1449d866e1272702d6d10a19276e3a5801f13b621ea6bec3ef1dfd2d46afe961313d52b8e1b4835b1699274e702868b8d160fb41f791a28d173e7c1f58f9a88ef5174a9e873a84230b24170900a835306a431680b9078a0a34a9c41a983521d2c31686bd0d0219fc23b92ed027a0f149258053036e4bea0d4c41d13a618b46be821101720a5c57188a10ee204f4976828d0842104c0d48b5125321a2c97d924a96a3594c73d85471db65894050852f248a2d420d4c81f2ade06a4b298e7b1db614bc42392430a8e02845a84d7d81720a5c57188a10ee24bb414683c508260e7c6be8309103e55bc0d496531db6426c2528b4b164638845aa4d7d81720a5c57184211c1a384452a80a11af93846ab78b2e96a3052ca3b80af1635274e05c8297051a18b4210928b25da1dc44508f7906120f1420989d3073e37c47088a8316a22d1c5008b2101424f249c68e6e9c2323742528b4a9be329fc5a08df116b938168c1917f07e23e421c9c393233d2f1e77d82e31d4129963fb844894ab29545328a63094229b25e1cbc305b20b0c7584bc39dda0afc7614b29869a57bc25289b095c748dc5974a65894a127c53249b1ac32437a45dc01924791b9658985e9162d02e605c87b71cd1135605280a313d912762ee86e084d714a4817424181e60ada0e2c11d102a127439096db2ce90436023878c81731b9408681b7027e046409e81090ee2228497689d3246e1354135801f118202e435d886925ee071491d940d06824ddc905824128d605ec2868de50cc619fc571472fab8a2c1a05cc6e5027a04349bf877111424bb44e9923701720c2459789d721151b960869147027a4dfc3b888a125da274c05c8e670cd20c248f9927c8ac72ca41878b40821b09ac08688690ac61b9409e86bb2b6a48ec03d92f709aa228405c92ed06821cbc905915d0e864212397d2ed027a09ac08686bb0ac656d491d92f706824a3c08e940d2606136439787430a1e1bda397c56304d6043437292ed25ee04f435d95b524760d0405c90848dcb399c0864563821a13545e1455992b60e72086c4d50ab2158c08692ed03824ad43878343070e4afc05c86e506123dda372ca73162e0d64582406780ce0f12086c4d50ab204342b1c415054904360e0813f021a0e1c95f929b0ab2007c26a826b017204f420a829f0ac6227c5888b15162629cc5818b0d162e27d40d9867509460d64a128b05073e08f41e285e1808e23022b1d2e1078a100c45d455989aa09ac05c813d0ab20a94947811b023a158c44f8bc68ab3135413580b9027a070494d92bf256a0e1c09f872f0ac615645888b1516262c245398b03161a2c5c28d85f9035e0dcc33a84a3289e4e6442086e5109d158e9708045249a0f142a580668ab34afc05c889e89ab104c2ac84d504d654d4340867f10d21aec00f8771027a17842b18287001a005c9bb81c1118113562ac826b2a6a1a0433f813d0d7613540db813f0232158a26ac559027a09ac35d95350d02503433f92f725da158c936801709b21aec9bd95350d02503428784d48ac74dec9254559884222843b880b9027a4bb42ac923713a60c249bf85631e4e2c4458a89f516162c0c58681b30626196c3494563827a4dfc05c877111424bb44e98309246e09ac920856326ee2cbc1338e051de6466c84c90ef233a15ac0178591009e54022acc13d26fe0c5c4d880b9084239545888b1513ea2c2453996250ab126c609e937f062e4ddc13989b0999312945a049b188421dc405c92ed1362264cab781a9113e2c4458a89f5161229cc2acc739016213e40508558936302e44d88bc796222c545838a73178e2c0a4d8cb2f1c8d248e66f8886862f0704491426b862e18b44d884150ee2)) (q (ReplayFast.packedGroup 6 0x35a604783351ad2479263ccc79159d090607982408eff1dfc08253b5928246529d9c323274f4a649d1c71125694e8679582e11d514b2e9659036a73b0cd495352cb85c247628d3d1a700624b2a9cbc13d26aa4e5c968539984ca08dc8a653978a96019a120c2412b8628ea90dc20b21f5111683e8444a39f131c8214b9197220d445484cdd90aa0b7c7744cd599ba33e41668cd49fb746e47d68fe107d63f6a8dcd1b923aa0fb490d51b987e20fbc8e74f27aada3c9c7cdc3e91f350aa615480569f373e6c8dc51058d3a57227e5cfcb06c60d8457f465f8ada197a864c5710ada15ac86d4f5f837e1084191828f070a3d7a841cfdb24360fa48fd4f19a20a3c6444c90c89ebf15ec7af90828c97192c8df539384c23d62700ce5524823802832d06520de0fa47a24db9a37e570c6dc465f8d2a197a865c71f0de915ee0d380f3219501a600f834100d215ea9c6c1a101fa24a251fc62914750d3e1a78369147d11469988a7284a7094c7be42e785ce5664228538ba5260bd4b685387859e008a9c2c62b11914dd639a8534a6e7291c52484e1149d370e6e195e0a6df132c1eb495f9da2257c4534efd87c2396a744cf031dfa0fa474441219c1204828b4d00b0cde24aa83fd07f1eb935862708d6118cd43ae83190ea998713dc6614a3ba2d228ea9b6c2c905c23fea7bdcf7b09fa2f4a862c857053d3ae672d821b041e3b3249ad0c5126a3ae29b3d33106d22a229afcb0506a62c5a7c3c367069e29e2587cb01160a2c24ad18b0e9b6f36dc17a92929dc33f647c382cd1ea9324e28d851f0a42324a6f6d3bb1bda524255bcee1156e2dda9aec07d12913fc622a8ff0a6af17042d283c49987137c63f44e79986139a9a7d2f12a3d4d1e0d983f284ff09fc67e4f218e9a1af275ec19b28a139ee73d8f2104323af260cc2871832270a9a0c3c3027948b691682d505a2435204ac095092d4c7e25284a115dd425e84b8dd692f711644bd491583ae24528a6d45b1bad330e27c8cc288ef49b423b50cb811e4532305d31f17390ec630583b09a230ddc68842838bb20a0a4f0c09113c13a0e26d88869c831cf4a264d83826639026a7c9072195256e388895a875b153c1d643a587160e922cbc7210b2d2456047891491fb1d0c74147278e4e360a409c30d1025139e6a788fd09cd4cde5b784e316e94cce6eb866f245102560cc81a101294cc61b58367162d4cb61a88b04a64323ec0bd4ab986ce0c141a78ab8a63f0d6c1a78369187d47e615b91f905694c76077866f241a0aca97fcdb51b650ba65488a9b153a0ba44f252fd8142283a6d9d2f1078a520c6d952f3856e0ad407b930685070a0cad252e9aaee19bc08d894aa5cf01f447f52e580fa4bb2971c9290849375e6eb92df85a20b541698ff89baf375c85082e11fd54b6603f807d004d3f267e483c4a21b443459e835115114b561dc840ea5a7145c22f496789f2259a967c2312aed4b263078424a58306ccad54155856e055415a51a5878a10441da51a19f6e3f6c7ab93eb1d2546668d291990d2a468295fc2270545019e033813e8c331cdc30c52b986420c6451752ad808a1e32953c0f3056524ae49595b31fe5330e2818cc2a54b585cb058a3f069627ca951c1ab01424cc294ad3a720a94a3e9649361050d4a369789306a36346c486384591ff141560e18138a08f070ca41445d876e38220e4c45d0392411c82a50f7803e0edc87b8424a51347cc917806a99430edc6504a3d947a2932935c011226b54442ab95168af744d42b342998af60a64857856d21553dd60dd8f74a2d30de415944ef89de3dc2828c3371c19330e2768cc292e325c415a42af855e49aa325c2b30c960d0a80ac70527213b867708f7098af405482882c722d12b0e62b8aff06a62b0a55fcabf06a258328f9c01f23e629a286cd08f05924362943c0a114e9405617082c920294a1639b861ea5071ce4351527d950e0284502527b83f60caa6ced2fb0f1a367408546778fee19da6e2c74d1b8949e60bd930520e508ae197822aa4eb548c8728516a4e30bc4a72522792b219aa0efcae5244e077a937c34714f130d661a83511591117e47681b9067e117a935d50b061547de0cd819302e9102e20583c486730bcc17a833906aa069a888d1f7222144361b5910c929b1cdc2d9894d0d4149a633a8370a4b70e7c6cc511185be3ca6794820d222147de16f90b98436083c76b4eeda4b63bb416490b920be08548474e9d882247da731c20f1d3906e67318ac5037144361a98a78a1ef24a42074f259e4a4354106910c925302f44944cbfa1ee4c22614c1691fe917ae2f5832a8d1330a4616867b197d0ec61d88688a4cb17ec2fc8b1aa4b73bb486846eb9a561baa927cecb027109b613682b29e0302844534eb1a11e417c10a8eb09d9705cc0b881a69bd3048c8a5927698a70b7416f9038944b3b2c1078f008cef4c9c2608de91449025604a867696ff314c641834b15f10eae1d5840b08062dfa62acc5520894836325945c8e4f13c4ac64339834e0ce48f2430b8e4e0c2a80ec6d3203915ee14c857b0ae2475a8b9d36313213bb616282df1dda086c8b95141856626a415a80f3081a570a625cf1b05452bd64e182a2944b1fdc98b445389fe13f4544434988a60d2222ec4fd09fe139457a445b944a31bc1a38c4a88a7114c22d847308b9) (q (ReplayFast.packedGroup 6 0x2e72104c60d0256004c0df83c501ae069c7658cf7110d01ee00988fd083e06fc3aa92bd00f64bac9c0923725da02e42a5828b052a08245978ead06121d6203dc01311fa105420f81bf0eaa4af491b807b00ce02e49cb92a10aae015414a8ead262e2cbc1c984c291fb1d5400981bf12611d56009860d020e0424095841f037e1d5497583b727024dec2a6854f0aa602d44a581a71d964ba40a99289089e125444f8de111e739545db900a913f0a2c9e94755802618340958415037e035c0d38ecb0c474b14443460da796004a2cec8550afb0b8469c454990aa34e423c938689870c246bd43dfa0464092181c30322924f12147d5a50a9224b2009c28f2dca004a147c0d9051d0d561ef846d06a90f7e6ac83df1a950a3e21081bf0026068c1478db5292a156c12684c28ab704fc35880552565130e6da93551ab253ec6968d4b018e05041aa846d07bf469c66a43559a9633e444c8dae851f036414781bf0026068c09f8db51b8e09346a580c7076e0a766d3826529ba3a32147c0131b6a34b438f83790e2e0ddc20f83c526f635fc37a8b288027036400941c98daa012e3a386f48027012c00980b880d31aec6f2866c8027012c20f841500d207241df81bf027e046c3b892bd25da04f4210878d001e004c1458295051e0994936829d244a1ab44ac893e853b22cc530428f81c65ba45978d5507b223cc28783de8393105420f804b0ee206fc09f811b257a4bb409e810d0f1a019c1e2800f052a15542ab85a107b23554479850f07be2cbc35d8de52e0901a60258771037e4ab409e404b80960efc06c804b037e01a406b810c80d307241948323082a107c034804b25d60c340df8421290604e49788119051e0e141008db927aa130c2ce41c981ae012c1db8415083e01a4975830d037e1084086948302724bc408b811b26ee072414e89cd10960cf42a585550aae49646aa8e55001e0f646e988f303be3d1c8448305093e2e820e4c26700360cac08681c904ee25441aa44cd8b0a1abc311870286ab0cac6f787431f3e188c41141c9a41625dc38d860d11fa37ba034c295009606fc034819b021a4bc2034c1bf00964bac06b89930656069c08c828b0402045c40f810d049a031c20f8415076e01a48df817f254e579c12793c30a2e139c6b581c911d901a6975830d084213342c294c30d5e256492c8069001e453c47981df0a1e3b44b1d8df12c4a22341aa44cda27a0d044bf4301a9fe373c10d821529a64342025c0d900950716a43910b2a1d012e21081c506020ee420a841f037e49cc06b804b06460ca4147838501c65ba4120941f1dc604ac97d878d01d6069c007907507b249d4443404b884206fc025812b0f1a03ac0d3800f099a0a747d9855b0b92170c48a85248ab7038c2be941f0e221c6437a8dee899b4ddc133801b099a1ac435985c90b8638446f744cda4e6108419596e91c120f6472a8bb711c5012e9bb8267003649cc09c804b022e046c4a4832b0d62133411e82b31dc5133609c811b022e4bc43258ee289872edc88e433b9c02227a180c415083e07140df855b02564bec06b878d034e003c18083851ebe0a3c0df833b127224f4496433b837e2b94431832325420a3c194830d0842031c72a859d114e3afc77692270a9a0f644c84301837e1e34007812b034e4bec1e2842106020a746b48fb309060cac24c84c31a12188c19d44c39a4637ba241c12328fa0ed2180c1bf0f1a003c09581a701d64bec21083012b6a4a8490595891f86574c24184910986221a180d377034e2b941e2832b18aa28cc10288bd06024dbc266875512464cb444349239caa248a62ad0dd05e242b47e1920a924728cc62a9069060116765858b031622576c58a455b837e071420a8ae5078a107c210948302724efc9788db326c2045c08c811b0aae156c2ce82b71aaa012c0138923065201547714923a416024c4914ae5a6fe07a42a58db294c33364903499187de4cda49ec15d127925fe66c81b8816f4c2c1dc80b6838b105420f8081037e031c14592d3052a035c4bf95b5038a1ac435985c90b86007c1328e1124da481a0e2c9912906124440f80eb0f1a003c009936f04ca481c34084911a461d0c36781c49323218c90283c5061a007c132926d132204ac97d81a7093257ac0478743240d264612692f1009636cc4a485571dbe355484488f315ca22342878f19072e30d24bfc081037e0a2c210832b0236264c09c80ed25f61e34007897f13220f1407196e9283e09941258a6102ba143c0ef90449323046ca9c83b50aae1684a3e8a61132125fe93b90dd12fd0716331862303894b4e04081bf082a107c21081d3052a035c13192ad290604e4978811b06564f6497f858325661acc70892d2a7b3152c2aa855724ae355400783d91245162e00f858b1c214f569708e551dc6161433492591e2e5bf2809c00f24a5315637c904518aa404a8acc2c522b14cde7469156a34f013c8d34e8d9dd22264744ce8d1d113da699b8a86899f4d246ed435596862ccc5188b44812302442678354982b0c6c1888c1493bf13ec7b4408f811e0d542ee89dea7a741cc132532d8de21bbc1aa457d9ad217aa0a0c57d02813e1e7c3932d14e54f3604883d89e733dec8094e7b9cf63ce2267c4cf07b54f2618d8311171101562a5805489af1b4c26b53c38a2e520283ac76b20e9) (ReplayFast.packedGroup 6 0x7c47b4599802616642c1857f2b7e29841dc8a6494e706dc03f92e694c317242ccc62d1466004c53085cd0b3256f4532c62d04ca5ba4aa0860d25525494212840f0df62e943b582a294c3399c009862d146653dc132801f054608d413b88d90b86148a2b1cc150ac528ce9cd9355269d27961318af4939b1bc4377863d220d2646027820d11f91c0e02a85870e0525fe37c86f700aa161c3ef4945a0220f84806458d928a1632469c013053d21ce98a8348904705b40c1475f8252204219cc3391d891ca62a7854b1a99154e0be855303051c4e389846f1fe11c4e85284591fd91a7e0bf948128950a6e0a3939483072a540c18a9b0536107454e469b87921e0440793a485370a6c182c61305d3004c152429b952a060c54d829b0bf21044549429b92fe273439b8a9503062a6c30987530386004c4f2862110e2205c2088a93274a0f2454c853b256a2a8454a830d153a1ccc0c18a9b002627945398411152617a42fc946f10e61fac4a78a9106460ca45468a9f0cea16cc85141f987924e920c1c01313ca06cc29581f9094a127c54f8a970d02258c08e9325073e2a4c058818315423decaff85f9153a0bb41948dee83071a040c188d30e8623d41ce837706f20c1454841f9802627940d982e9153a07e4550937510824b0c14d869b002627945458a8d14e65a542098a928d370ba454e869b05222a4234dc29b151a004c4f281b303f22a849ba884d0fd61fb4539429b83f237bc1748a9d03821d4473a41f985d22a743a2869b03f2451454841f98d3629cc14d93e910820c8441a81f9153d1a6e5468a7306224fa45488e6713222a7a174c2e9153e004c4f281b32b1e21343f58a73279e264454842e9802627940d9958f108220d4309852b0d362a347338a91296a0ba234dc1f91cce37ba0fcd35b0306361c36a86d3152a2a3c54c960109ba22242488a96838f1ccc2f4946e83071c4c39088d303062a742ff8601083a2a6c0e38a9f05da235454a830d0652208c530888d1521071e0c18a9d083a07e454d4183952a004c3898a651536070c99586130ebe1cdc5198a9313ca1c8434f87290a0a5854a21811d25ea2a641cf83b9076e0f247d081830936520c34d8dbb1f36238c34a91bc83071c4c5328a9b0e42184c34f872928860edc97a81c32c2a4cac28280130ebe27940c181b11522071c066806d290636ec32d88548d3f184c3af873714662a4c00989e50e422a8434f85e928860e7c7d041c78026299454d86130ebe28cc54989e5016217cc3c08789101e21c41ff92850bd2071c550418394ca2a6c5198a930026279430980b10be61c840c180cf15421e04394880f24b6510a532c61303f21d7a394c75f152e12845198a930e521c4c99581c30a0a585454c83c9085247b4532827d2c591a7e309875f0be62a8432a869f10d617a49424a6189b64cac7bd469f8c261d7c54b84a10e6e19cc43e89cd0d3d071e0e383c90a762a623f3d39f0fd21e2440b94b1019d1d7e54f8a9d0ebe298454a475f953a2a7c38d87130e42004c4f286bd061a0ca45488a950e7e06c44a787e90fce1e2440b886d0ebe2a6c44684db0dee3dea3afc01313ca17cc2088a9301620ffc3af946e94c316a400989e514c2104454983c301720c3419495511521298600989e50b5217cc3908a9b036658bc24f8a970772510a519c6030c1e4a0400989e483f32a542788991152207e453949cd8b6629ca4c8c013038227940d98991153a1d444e68aa1256a0c341918a8d29ea2a524c8c01313222a844e6ca73063e1f8c1918a8d0cea54dc54a499193ca13dc39a81b30a66211c43685e914e6492c4bfce67153d25464a8873d2a5925465b9873716e925262ad839c91ef23dc66c493d93323e5a49ccdcb2b7924c672495071a49249691089252b4e472a496cab71ee1178609e81c30bc124961f683eb1fad248e07a9706922b0e7417a89a8921f00d40f248fd805e535a44fc1d70cf20924123822712952266139942680b30164062475583364e32372c2f9040519160d580a102dd188e03288bc8ba3471c37245a19d12086c774455b8bba091a2a9cf3b1fa5127678b909088673f3c8e183e323e10d562a5854f1b210a767e58c8b06da2b4a0dfd64d18f106761798d69034d036604385d1121d02de1828ab917210206391849d0739019e24785a10c8a1a3a009c0d9016e004c03396e5049a10840df81a30ab64df46a580c726f60a72009c08100ce004c05b837906f6511c0ce8d2d02124d2c06394952dca3564126814106a90676033837b06ee52846bf8b2f1bf237fc2b680671a96338406396e5049a22646c492eb1a3102de033819d2a3e004a033c067002606fc2108081082a0efc05b857f0ab6066408c801f0aa6439405c9397051618342e186a70d5a10cc11d82648c1b038ca0f40b780ce0efc20a8081002606fc05b80b901ae154c0d3924f0c45154e00984c38256249205bc0670102004c0df84210516035c2618a6923e605ec91c930526aa02dc44f95b52dd1130e040801300ce06fc92781990232046c49290e526aa04ac9cc406781b2019a104d27b26ed02d69c1888680f75164702406780f606fc20a860d016a1aec9bd8067078a152c2ab85a100d102d6009860d020e042403d81bf065204ac10492eb27024dec2a68553227a02d44a581a71d96227c6f095ed1caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34fe1dc903c9367088c2ebcd771a7e219431685d7209e34ac1ec8e150686101482492090a4a26cc07182b920352d469a5800d24e6160c0e9859b117a4ee4041828b051209ec2918b5082d73b3c1678ddf02d64d549cd8db5139b160c0e986b11e760cc69b883312dd2273279dc6b126aa4e6c6da8f198c4e18ac8074ecf85c23b3c9aa939b1b6a4d2c008858302d622b46efc1691fc922b6117864312e6579c70d86f10dde0e744568dde9d2b004c74a4f0fa2a24c0a12bc25704c23df2773d2f106793b7e10a89ba9dbb128cb39416b82d605a47ee4ecf82d23e32764c2a31d2a0a1a755c1bb02e93a5613182a49a6b18dc69a8d3108ea4852738c14d099639c491a4e4394f244cc56042f785ee36526dcc5a101d133e633a8b8c923339fc1308ec0922317ec138490b8e6e242a454c7450f1d164e3ef86f685970b2c48c444da2464964007801122c90e9e046892907b10b5e07788072aee11dc49492e8859736e47ea83b71f720f0474a805103b60b5c7ce83a710061dec48882cb114d0e9e1db8fb907823a541d383b71f72164c7b582d71f3a0b2e1718fe3059616147c592590c860044a8843a780a20e9c23e847f1f9a11341658f8a81d333e412e80e907c20fa47d68cf90aee22a46dccf3f26f60b7c7f148a983b60b8c7f192530782003400883b71d2a3ee402888fd05ae22a47ce82cb226a3e2a681d26310360e8c1e4843899f303a41f483e11f5a03a41f48919a5d63d62074cfc51f3603a497590bc81d303a47e28f9b0aee097c8c78919293e3c3c1db8db900a2477a48cd18f05b2480a074cfc51f360f047e283f123f63e6c7218f0f01d24e04098812b25d6152c2b490bd04be26448808061249e0432074cfc51f363c3c97590bd04be15dc8fa904125d642f41db899123be440407491ef1232448413986e528861134773491984463b9c07d82f10c9a246263cc5370de2145a2b2c7210ac90eb62ae83ac8e4b53ec68145d9803e31e2274c5d919f10a6e274829a8c471c943114c1583824eca117c72118290186030822e817b02f4b45427f80c209fa746c1b500264b02720c1b7251133160d98e4090a7214c6624d838262360a157c01f055d345e0eb8d169bb30de47a8495b8b0a37622b2c72512b50eb62b283ac9c93007c9904e11803e45e24a3c57f128d138636184e1096d381600989f49bff06cc0678739118d20fe0588147079219143cc880f106a0ffc382883e848f26bc1234df9803e06dc9904b0d961a2c543398b15162254dc5854df1808e49226e7cfc1030602844fa4a97952e2d341ae8a889b8f12945764dafa43642aa6d3d05b1b4e36ba44cc2631131369e1df8da707823aaa6d3d05b20b2369c6e7856b1b8d373e1db903e9b974e142eb4dc784ba2a7a6dcc21711f936ce1488323292136be81c83ef1e85369e9758ff892e315c44c842bf857e2a62136c17f12e24f1c1364d8980a2531ca574d4d9a9a0cf26c3c4d1037135fe3a586b89af75004b1885229ad7004c1514d53a7de0a241254bc99d9e0a924cec99d17922f4a6a6c379031e066c0a892ac9a5b0114abc8587100e024ca2b4d2580265b22460c1b70e274cfc323c1b7003e547c8fe92d925e113363898d528127024c012417786520ba2049c8c1012604ac1bc8109003e06dc083815102ee345c193894b044e3654099864706821c6438d913d0b4e13341e2492f914e3afc2d08f9a8c8f0c9c1948133036e004c8df923b0c8e1ad43a582a29183024c095894b0212041c113832906f2004c00f86ab054624bc395455b81160a0c2ad852482ef024c1938932812705441bc809302ee48bc3c5417782ee48dc4994177836e0de40a88107021208f4049808b046e05dc05c423d803e1c544604093847a024a4eac0130ee2022c02c493382a24c7419e423d8212041c0a88379036e004c00f94fd246e264c0328227125233f49de92f728b9024e7338109020e05440db8013003e275469689290e3a19e404989332a1608f4150409386f248ec15b931d1b96155c2a7864701263492696c01f06f211dc696923b056e4c746e585570a9e191c692c5231a4927563a58d4d068248ec4ea4d4d925e4bda696c151003e0d0436ec6dd25ed34960bf923b056e0cdc323947f2a4134667648ed299f309dc2ca4cf79df60b3476e4ce1a0fe3d5219cc72306712e1e12e8b8699ab24042274b8784b63db21b7c37306de2e2217dc03501cb083c07241d583aa03cc17d90c323c90bee0ea80f305f62e1c0134c7982b24c1a116c003009a08b413392b698ab0c344c746e58e321c4429486e4982b1c4417a8a3a973b0f249d292bb222d2e4618b829e9653065c1514af58da24ffa572d2f710d2457255cc57713212ade03680b8833f15c410d819f1c752a862b88a9f8436014447e4a9da5d606a254dc4bf2a492a6654c91748b131624a4e4a9980ae3e3a54bc36b06be29ea54ac32b28d22a4e984812295231c443a885ea951f00ec01b8f42951b4ebc4a74211842244c48154a8b88060f12530d3ab25b9035e0d482a28087035c530858524b2010c9a74a61a6f6035eadf86f925d609946e08a61270215342a780d714ca04ac08d933281af011caa08ba501ae22e4a2c80ef21ed299637c8ecb2462432a530d1f70df24bac1328dc109a256fcaa080132a3e32843a2828d011d134638884d091ef) (ReplayFast.packedGroup 6 0x5ac572491582d6245219cc16b0671248e0b58922851f05ac147455982d615624b9c16b2739256e0b58d68821b05ac086424182d609024acc16b2559253e0b5924e929305ac953494782d640ba173c16b05cd15ee0b5857a8cef05ac33b493182d63b2a481c16b1b3923fe0b591408dd705ac37548c982d6383245dc16b1a2d22b60b5895a84d705ac13548a182d648fa44bc16b2325224e0b591e490f705ac45d481f82d6251a079c16b01e520560b58d54900f05ac46447f782d646323fac16b12b11f9e0b5914e8f8f05ac6c147c382d620523cac16b1c991e4e0b58da28f1b05ac6c2478b82d634223bfc16b1b2901960b5806480a705ac029477d82d61f0a3bbc16b13011dd60b589a88ed305ac3ca472d82d6225a395c16b10f51c8e0b587f68c7b05ac31e471f82d6347238bc16b0f191c560b5881e8d7f05ac3c546b782d61cb2358c16b0e4503d60b580f48ccf05ac38a405b82d6016a2dcc16b0b7114960b585248a4705ac291451982d61462075c16b01d50e760b5839c834f05ac0d3459f84f6167a2ebc16b1aad11d61e080b886f711d41bd45bb82d6570c3fb459582d626bc1254335a5e64d4a192c00f24bd0a8600982a0833b0c941938683033a3792192d35b064a190c19a455b9cce0ba2192ce6706490676733819c866b0cd433644e9807e201a19ac57f1cce0c9c34180132a6a0a92192c683064e004c6bf82a483af06c42fc80b10fce253a0d1c2c70592369a0cec01323c102060ce80810346067413b81d6834704c40b5819d010203bc117832509d21acc2eb840d034604ac2bd408182d61acc2928e0d0daa02020d1c2f305e256148db408182d603bc11787251c1a4e2c040419d82d603bc117813103460bcc0ce855b0bae16ec07196e92aee0cdc19a839d034e10342ca464d9eba3a641068f6e8b7705ac31390510e55156e077822f0262068c0ce80130c560e1407192cf0545068e2dd8385065506760b582f3033a26bc9b48275034618acb74432582d6189c4ed41d782d6075c9bb855b064a0e0c00992a71efe0a7a2ebc16b046209dc70645bb8cde1c9431380e2890b05ac0db8484802b046c00a45798c9e1daa2a1c0bd004d14fe236846f1b4d0a662b493ad053112ce0db88fe88e705ac25944098e52495a1bec16b201d0dee2398da686f30de412d826121b50de67ae825d1fc9095e12b912904aa3f92123c16b048d026e16882bd05a63fa204bc09b012e4d0a1bbc4d525fa060a198cc6f0bd231aa116c4ed120508ae3148408834705ac1418948832b1814964416b82d60efc1e081a3032a228409c937b294105aeb72822d02d635641bc837d0456161c70b422d82d652646ac837906fa08ae115826482d705ac67f8331045a3412198c7170e3e1bd46a5837906f60df41318d131a76350468686e7065e2f92116c2df1a8108aea6d893082d705ac6ac837b06ee0fbca5086b7165e37ea0b6c0131d9105ae1be8377002637220b3d4c11d75058e37786f10a5104463268cda81bf048465f40c98e920e0c13989dc8107020c0649037058e4b2c2dd913e8107032404180df23b2567ca4c949725de00440888327251a199a088d5e71dcd037e06482e1206d0326968959f0a9e020c00191d5059244fc30a87290cde43f4064940502660c9c781821514a5032607780a7808a042a041c26326fe50a49654075809e1a5403a930f1dbd000e975800326aa4b2c975800324e63564088934b001a160c3588083014e0b1c89f4003a6aa4e6c00193a100064e6c74b83ed1e4633cc4e64003a6aa4e6c6da80030d6218343588f188007000c088802985c2001e1638a988007037c0039355273636d408880c924e609349a580290022058c13180a72432186c00180c70c5a059c0b595bf277e3b241c2876b10f505ae0b58a3311d905ae9aa939b02d64bc4755416ba4e6098c9a580110646304c15941678df205f4476838325e20c8c325416385c2044206fc00726aa4e6c6da8111058e3e3405382e11fc9029e9a58011045e160c9398263115a386c4b980132c625bec98386bf03363b22003c1112696003493985832a5e001c7c682cf1fca1ac40414007a69600349dc9355273636d408880c924e60934014800f25d6160c06f8003124a238c43289690a4a020a001c46f000e01cc00180050efe029a003c7770eea1e4c3be80070209037e9cd858326aa49cc9a5800d0052032408883ed07c622f4a97859b1b6a0e24126800f0132058c23780df1126041429f85430af21e443ab87c1045a4d2c00692730b06098c04186b12251037e06f80e122da45548af8dcb1c29058ea979167059e020c3589218822349cc131934b001a4d54088900525d640dc9cd8ea924e6160c7a09009010a4ee4133952f2036093411580830f8e1ac43fa904f25f2369a088d35525d64d2c008800f24e62d447a0903704460fb41dc90530bae40f2064d34b005249cc9759355273605ac6bb8ea9206e3d041c4816302da059c82989b30192098c3169009209e0cc46d3861b1c3e1fbc9318769200a013cb7081111a7d1da69aa816b1e8218b49a58d7702da414c1988da7001a54bc164901a822335e46ba9291133204443d082c90ed10cc62c181d30d620cc24d9d35502d649cc4d98b5184c640224d9d35502d63d040b6905325d635dc0b0934b0022003c5a890051366)) (q (ReplayFast.packedGroup 6 0x115c23493811cae448c73548ef877e5ad472b844d07e239aa461ce610a3e146cb6384a8914b386493982df1b1d21361db83b91c3109663e38659109a22941db825908e2115c2348d5b1c16384c45b83e91c0d22de2018e5f22d607d212cc8a5076e19643e3884d0d2a148428e851f0a36129c415881b07d25ad47038e0b080652f46e683f104b2384c25f8bb0914b19643e3884d0d2a147c28d88a51c0622dc253882b10360fa4b5a8e271c5611341f88e2e916f196422b84691c5638bc22683e91c4d229642686950a3e146ca5d88518ffe20bc256484d9c1e0edc1e08e2d19da52ec40187b325c236843f6c25f1c751f1e32c80370fda1dcc3e347ed8cb21fb43f580370cb2387c3f7926307de39cc71983c30ffb1b3467a47eb87721ff43f583ef1ce51ff632c87ed88da1f1a3f5c659006e1d4c3e3c3ef1cc91dce23687528ecb0e8c0288cf08ec313041ce47538a3e146c3a9475fa52e52ea3a9cb591c3d1c4eb5680e10ec1196632c8e788dc352ec401877b223519666a186591b620fbc9758e228cb3196471183ef1a851b36290851f029119666a18659077e39da32cc25f0cb2148471d87ab24c654741db8e368cb333ec6a183c107de388a200c80f106a100438284ba8ca301fc03e88ab175d150e849837187de427a122c54306e219441e093810a9e15341228109020e5164a0292e90116227a122d3810a9e4c9c9bd84d125ea15340b894950212041c975804d036e55dc69180b90256069c113824511e519461e0934e8a870f042a1804714d1150e1b892530df10dc61e0804d0a1a06dc2a1837127021534a314543809a143497581b706e24e049bd854f1caa467c4ce904486e301342868a6885574ea4b6a40bd801a005c9ae404d809a06dc15580bd25d60dc4388874d082214dc9cb817d0656041c08492d126aa37e4982854f22e50dc602692eb08220aac0db9397098651e405e82ab002610740db9055129e041c08492be817b0aac0268543083a55040db801f0ea635bc2858e6705121edca0b8411269e136c0b892eb04c602f4968812b2bbe041c08489330a9a153c0d387690dc20e9c1ce867106e2158e2c6963511c621541f483ef08ae46ca1b8c0131472158c3288353196a32dc6478371195519466218c49188e2e74620456396c60d4c59a42ab94e601f400f875f055501360db8713036e150c009841d2a82099408381090ac605c406c82ab009a38fca9282a31cce19a466e42ab883a004c09987b70545036600f822704660aaa026c1b70a86004c20e954104ca158c0b8810924b2152c32881071c7e153c2278569292a494ca92824d0546399c3db941708220edc33787c719fa013406c8ebf14a6196206cc0d90dce03a416f90770d2a3bb45be40d995320b1476190c721823d7485a9071005618ec07380d88cb3436c47e8f2a8ca309cc4a34563821238fc2a182652a4a06dc724922f02f601f4976888724b20edc3e3854d04e649e22a1c013083a27fc4608109020e150c4988227002622922a1c8c1096b04ac09480b886af29ccb6a42ab8cf2069a0f9c9db14d5030608e849b257902f6aa08668815310441dc83bb25fd021e00980870f2e021c0098a210b9610745fe81b30152300c39a841317e613dc2998847248602f445b8b82817b004c51081b30e6a13dc299884d0fd6021c3a5829717ce315435e8683163a1fb45ed40a9883a2ff4043874b0b96006c0548be70c12158c446835d09be02f2054c08700260ca447282970ffa02e41bb8b1d29223abc1ab40878026288404380a903660302054c0a917ce021c60080131442107414b8bfd17061ce42098bf3014651dc92188470a66136c26f84f717f61dcc60140a9810e02a4060c41d17f902a60548087131e223460184f909be1d1405ecaa725622fea054c30d010e02a418b8be6810f021c6b540a9997e3002043cbff1802021c2088bf30f6e17e40098a2103820c341918bdb163a19d42d98b9d21462fec29d8c02810f2ffc600895312ae004c5108bfd03662c742d988ef061a0c8ca1a8bdb17f2021c5f994390e4202a2043c67506e616cc0d9851b0e6e17e44b091171186339c933802b10d621c403787d910fa205c15586a10e624e9432c8651010e12d42ea81f30eca522436640a986464cec101811d0152030403e85a281530ea4a8781210d0a1c4408e933b17fa07045ff801b017a04e4036807f0152150c22740a98026288407a844301522fec49084e309b6214455340bd97fa004c510801b02664c9c07880bd004e22ac0238045154e0f1495980a109f238d47c448ef98022ffc58e85b3002628840d981c100360c7ca1a8bf9023a4af409d806d00fa230c5f9943907521c84a8788ef135e034a477c11d092e23bc2074cbf86422c72614c39d0da61fda609c0650f192f965c38f4496a31834313837d8c1a1d141be4ae5a8862eda2d3c63d0cd5164ea0085a70b2527766c68a3a835b060c0d681ab14150d5e4ee835694d73b4c68c8dae946729ac1058219221d2776519820b04323daa4edc9dd13b628cc1f78a6ba1ae084c8374a339eb2084c7a249dd92aa0fbc1ab49db841608647b583ef221d27366148f5885ef3cbc796820f1e7d05ae0b582f6890f05ac24342bb82d60aea11ec16b047907560b581d4936705ac6bd49af82d629aa4d4c16b135d1c0e0b587029303) (q (ReplayFast.packedGroup 6 0x284533403980ee387403b8e0f000201dc01c81cf065a06f41e784130882052428e851b08b2329465685092315116600080770072356c0e7832d08b2382c738951e888301dc0e78001007205f419643cf837a000401c80771ab6146c290851d192a38741f881491c2612fc7058c8d08b2383a0dec001007201dc0e7832d0a421474208841d2a8238740de8c970bd23262196cd5b065a104420e85210a3a05a456d8adf1c3a0fc42f48e130a0a2b82196c5210a360cb40b48adc865b007c209800b0a3a146c0b48af315ee38741f881490bd2384c20283cf098a2bec37887c30b0e0b746c741cf8002147c28d81cf04b22bbc64984150142298a12cc5210a3e107c2088ad9014229420e7c0770a42147428f81cf04b210442838c9084b3147428f851b1972324c2848413197a5afc65d41cf80ee00e470984db02f901de01c80770016494c00780390c8d01de1df83b700161614a4e92eb244601dc6688d5f1ae609646a34077839e0b7400592530022003497583bf076e146c6d48d931b4202144bd86cd00a211ac6cd88031b4a2d3ca61877b18f2130422e8077042a1e346c041cfa5d6002c2c2949d05ba335a01cc00b000200e41db81cf065a0934aae825b1b1d0cb600583b70776338c4268e3b094d073e1db87ab0f82110470381cf1b1e52f46e68e1d001634b49558ddc839f0edc3d584411c0e1f04a5e8dcd039e546470e41cf80160cb4abc82c51bb900e6005803926f6380a01cc039039e15cc40187b3095a38722b9c6cd0ae512b601c84ad0ae70f0c67144ad8072002c316937d1b1e097c2bb890f042e08346f98dbf0b364aca0e7c039095a387470c94bb10061ecc2b581cf1b1e097c4878219026637ca256c0391c3252ec40187b30016338c70e87ed094f4df46c7444187d2387201cd37b0015000600580391a0200049bd8d1e800334bc0008d3308ce147c28d89cb105e1fcc8938d07007234040e7d37d00150006697851d0a3e110469b856f094e20ac417881b0fe6073c69484550736000421d41cf807234040e7800a894f002c01c8d011a5e147c28d84a908aa34a40e7c64103ea073c693444188820ee4690444188823334253882b24c652ec1e18d36894f00e46808441199a04cc68d812f007e34bc1cf800b003e147c28d84a9095a115434e8d291a6e503432080f1221615fca21871503ea08f40458596888334bc01c8d010016147c28d80310d9a200c3ff877b105e446c254845526fa34a468382170436346c48e8d3681cf18ec0738440819715bc1cd40398016032c68f949f077e4bac1db8ccd007234dc6838d2104b3086c37040cb819611bc69740cb84b2347c0658ccd077634841e18d3708d31d7c966438b887e14dc1ce40cb84b2347c28f851b0196348469784a9105e1fcc43f83b91a6d0966005949f076e333469080cb810a34ba005c6590016032c12c8d0125d60e2a12cc0cb001611a4683825907823332234d2eb0195096600580cb292a34dc10d800b0196525469b86591a7a15cc69783b70d2a3484a8992610d99032e065800b1a3e002c69e83eb1a65032e00586591a3e032c680803b08f234bc3a98d3704b233349cd838b85c6341a12cc4790a3e146caac92f88197002c0658d0705be1962065c00b019634a432c84612d6a206c43a8633001634f437393551a6e197c69740cb8016032c12c8d268197002c28e851b097e2a6c06581f52376343c19f8d150e460cbc29b8c4e84b3002c0e7c3e11a7905261f483ef1c0d0216290851f0a3601442f183a280170964126800b010a387401b87eb1c66399432c846d0ee6387c73987ef0786498c3fe40858cb20edc1df83c11c6639cc7328cf50d2a4fac9758daa8017096412686590a3e146c00583b7077e0f041c5814908d2021434a84a71056498ca5d83e907e2073a042c5210a3e38c467880510746200c3d983e907e20212234c5210a3e11a43ff85d30eca38c22e9c51f0a361a54a5d84a72d6238aa234c51f0a361d8c41796b5094e1a5472b414988ae05247158ceb1cae4bac34a93eb1b350e2e7168e6119da52ec40187b30fda4bac6d0414988d20524677844d07d233a20a4c46907d2148428f80850f56498c0a481cf9c4e11347174085810a39ac3f692eb1b49021622692eb1c8a1fb46cb400b8cb2148428f800b07860ee41f78e0f19c6380c02883a310061ffc3e4882f07d2381c042845708d2397c7058e132c022a6c6ee92ab1b99021628f851b0951002e00583ef1c31002e1f786590a3e146c0058ce30776380c70794bb0d2a2142005c659010a002c3f68d8e810b147c28d87ab0f62498c41894bb07d2380c7038e0f0d2a129c238845708d2356c70588b71c25002e01586590ae6096429086351c060e2ca5d858f00a2200c3e482631b9a4aac0e785d3010a54646ee83a500160cb431880dd057118d632c82590c6a148470786950f8e1aec1f48e0708062d523e3c6950c6a00ac3e38dbf009e4c444dd4635805615cc10a821d1b7e37cc1318dcd039e174c04286351c061f1e96382c91bb918d628f838b2976163c6c488010f4a037431886352a22377212cc7c70cb209647328e1d076e0efc1e08e331ce633d4a5d856d0d2a498c42c951304364b846d542598f8e1964290851f04b2213445283bf078238c47308cf100a20e8c3ff8763105e0fa472288c311de) (ReplayFast.packedGroup 6 0x215c1ce47b1877e0f043d5c6bb0f474dec09e446988d2096c48c47a18c6e11bc2a9479585ba154a3c6c787253d1df67c0910320610b0e1618f488ef71dac91d8f168ee74bec07784e9109644d409f45c7aba2240a2e0c5c10b8d1d960dc86278462099230dd1250c6d180e685861b206e11c48ec400b8c4e002a01bc0371ca63ad40158f4c8c031814300860321c2574a35bc5830d6e173235cc39d25ee207c35c45bb8b76113a3b1d59901e91d7e30286032b311d669fa94448ea7004c5c8440fa4da177c37540678e42019c207472b8e56470486b472b84ba4e4a394c041008a04f2389d37d293204f2386c72926890cbe19787cf04dd1c2e08d93ec8e0f070428487b922c51c0614493fe82b301f403f81588dc304ac09882468d9b028405181828cbf1874994909a8cb33a3447c8ace8c8f19a432e8da68c771c4438c872128ba1caa16ac2d505a70b4c6d34137826e4d9231bd19d1f3218dc1f7917c8c6f18dc7798759293918de31b919b077e4a2a31bcab7049a4a2c1db918715424bac84c438b88220e2a31accf71d6503e607c95ac8c630acc90682b6807300e46eb45e39c522ddc27e8b5c8ba754e476842d985ba0b7c6d342bf85b20afa158c3c301710a7614e82b08a8f332c9ac43158a8e4ae418a45b990f6081a2cbc2a5046a0a8a18aca05149a0c5451a45878082074c09789af0f2915ce34a95128aa740a42b9901f0aa64bac7f545538b0e3ccc813856b0ae6407c1e0825f0aa63a822c3c573077e407a2b9d02907de3cca2a9c3bf076e408454f9026807b1a9c403800a806f00dc018803d1cfd0b6e16d82d1178d0b6e75982db1d35150637786f10739148e96196948a432f94130906e8a3f128ca3a451d83820ca482e89428a3708c41524251831e0942284c1c1023635c20b1c1632e09130e5be8313166112b6ae58964894f134469144999dfa3b6223cc629073911a674b825d1cfd11667f98479219d11067968fef1fed10ee83b90cc8873251480d4415880e01621f6c1c313250f8e6a7954a8573090c53d83511665090e1ae926e83b30d745cf417993ae154a0a6d033206e0fc479a411f87ce0fc478840d78a524ada012c275048500663218025056a0ae408f814d00320074abc81b7132605e437886ef1cea06dc09d891504fa0a8c30180c4804b0544a0283e30b0a190c0ec802501de0fb48a381b725d2022c13a866701ad0fb6012923b0daa5014321813105e60bd438e8275233e1bc41ce88af0c520a8a1f1c0bf28ad0f3e92294748767007c42b43a3a4a60044a6141ff801a005c00c823c82e7014c24c401b84ce006c45140bf812607fc1c8937d03fe007c33086630e860e8c0b98013021202fc377839d1146431205fc1b7228e007c3a186f7136637e40bd86d11bc202fc9bb4173874607fc00f86630e321c8446c940102e605c40838109047a284c25a8930874707fc00f866304ca06dc083810907462364a00823b02e208f21d1c1ff0b321984331806883ff0e8c0db80130d52007c33086630e86130c0ff96c910ae16e41ce85950dde0994968817c83ff130c1d180130d521d0c00f86610cc65504451828d073a148c377817d245e04cc1d081ff00d60ecc21243a391ca06dc354801f0cc2198c3a1855b26ee215c2dc839d0a461bbc0be9463017e0e86095881080030004a0343898002502a1bdc0010f410cbe00087a2865b000438641cf8002213a0e5c1b71352227a0a4c1090909039e710819d27922c1c1878b02810b019410340779a6218dc69a837b209900e619c8ee2801715fc31e8566800b0704a4140018072039c19681cb001600046b684632d5a11a440e8e610ff61b341e18cec8003002c19681cb000200e401b85210a3a147c22a8077087610e4002854111960e8a03bc039065a072c0058455000200dc290851f103a1d8c3fd87f32a760e82005c32d0396002c0e7814900ee14e416b80e70072359c728846f010a11a467583c31cad0cb60e7814900ee14e429b80e700720e64201843f0efa02a216bc4bf0b02248a0e5c03900020fbc71940778a3a146c0e582d715e6148464a8001082a01da16bc00105ae028401c83ef0292039c1cc851b0026073c6bc84bf2d96296216bc1cb0a42146c56e82d7082a27ba16bc0010072146c0e583ef0a422b74478851f15de0524073803707320e2404c81cf075212fc6bc8e591c665b2c389846900a239cc1e18cf48397039c0be80e700720e64000851d0a36072c1f781cf1af254946e8850d280a329462796cb08de0cbc6f341cb839e142416b841309b6000401c8403097e0fbc07380390732002c327870b0e0e1c0428d8d791c665b2c2348cad039632c216bc0e700720e6400085210a3a146c64a82d707de052425f8c8d2d9635e216bc51b0a42039c01c800107c6358c646846f1c7909661d4950e81cf039c0e7c03900020f8c1f78e4a81cf039c0a441bd809a4bea073c0e70822002ca8480390002147c28d81cf01ce100c00595092a1d039e0de800b2a12039ca87825881cf00e400083b907de000401c80371cb237ac7328e7301ce11549bc80ca84b30004290851d0a3e3244649850704b106f601c80010016147c28d81d92476190cabc81492a120b5c00781bd08061044a3481cf993e0fbc72c84551cc906f68e783d924da4f920a4c03900020fbc1f68e6c80ef)))) (q (q (ReplayFast.packedGroup 6 0x152c9be807b0c2a4d549758107036e0cac0939317078a05440b8818d8692116a0a8c12b003e251c239892900a6120a03dc05d009a004c0a881cb031a11cc03d8209245e0a8c13187c72a7a1432104c013003e041c0848151031a11cc494805d041209fc13242098126004c03d81cb054601743e3818d0656041c0848151025604cca19824d009a06dc1578209262e19a400f85c1046e0c2475f911121a21b9c4d18457126908de334895d14a60a0a104ce09117637a203dc107021205440c681cb00ba50cc02681b706460a5c499823704120cdc03d8d528507433c78f921915724422104c323003e11cc4948133068246fc2a795c3070a27720c6c1cb031907ee0098424839701740a88107021206dc113961f1116264c36c8ec4831b01740a88107021206dc0c6925704c635342a589330c76251c94c418d80ba099402e8151020e04240db8237047901760838109096a063402e894b044e168a02ec4b5036e041c084805d034e089c0c685a280bb063408481b7003e23ec0e58753256a1c4402e81fb2531017602e81cb1cce19a40c6937f28b5072e305805d831a12d49bf8107021201340db8013003e451c9bb82a5044e204430287c70e8a069c498801702a61be4a0080bf06fa1e1c5e48e5500ba1cbc5ca8e7a831b082419181cb031a05443bd418d84120e140db81cb065212d4141893114ae0632141c2090646511c1c281b703965c041948133020e042400f819b044e1dfc46980251252089c0cd937f02f6395426d8b0f050650ac02a937b074e002c4974283a67a1f6c77641cb84120e141918329026612d49bf8107021206dc33481cb0336089c3bf88d3050618c472a893326be18b4776428383360a0c51d828e839708241948669064612d49bf804d036e1c7449894470396490472a8f392089072e25a8931036e1c7410483290cd204cc9bf804d0396395479c87591e4a4d7a0e5c133096a042400f848500d608241918473029e0e14194810703963ecc2ae85dd024b04944504209896a041c08481b70026007c9bb82a5044e0e84239871d1262188c1048bc903960b0c2aa854d28562a445e6860a8c47041c0849377044e12d431180bf14c9188e25a81b7020e04249bb82270e3a182a2d1c75326ed15be1e2956507b106d60da81b3149912ee00f811911624bac9574181820e042400f89290302121220ad46d102618da1d6c35d06b6060a135c62304d5035606a8414824b04942d1416b833205aa108c2d504210246403809081171a141d6402581160092210c58326890c160cd83048587066c161441f88421d7a20cc7f50acd07560ea8ec4882f4bac9cb41d383a625fa173c72305cd0f4e0998dec879748e4720437f8d6245ba1b1c1d30e050a3e14781a6850b0dfc429426b850a09aa1b0c4ed107d0d2e51989548607046c18142af8d0e0aba182c18f12e50b0e0c7895a857f154c15f821904263f9a15fcff50416400a0ddc96f057e0b0c7ae40a58d9a286405289f0819b23fca9e858123760ce2018c031162a0c141b14031819a2df40188b75009a0dac54340cd837603340188b752a822a1c14a8a05035649f41448b23015e033c3c1879b16c213fc46d8645028e2dba0ddc03116ea5504543810316c103363b6803116ea107c0188b7503762de450288db16de03343cc880f03f210445aa40cd80622dd4aa08a8716960d8458a88db16de051c1a58b3b27fa136c93e8a050daa06ec5bc864501fe1044066869b16a9033673780cd164601b49789450860b00c40268b74837700c45ba81bb009a2a1a0ddc1bb0fd62df20ddcb4b03762c541828b55084228140b0927d00622dd41468b231cde1e04407927f11b62dba182c031082e2dd20ddc361169500c60dd8b7d00622a1c182836d16290c1618281bb00620f2c50282950ff50f2e59181bb16fa00c472e8a86860b06ec01882890ff506ee0188a870a5606ec4a8830507962c540098a0508322d2c25d94111bea050c0c7819916de3da41e9888d1086211c186879b2486426c322806d267112ee20c81bb1ad510660098a0507962c540dd8b7900622a1c14484b916450f2e018836386ce2a1a182c031150e0d4459d41bb83760a5c5a5803106ba2a1a112c15925d906ee0188a8706ce2c52018c1bb16f21cd40188b4b08322c543ff836316f906ee0188419060900c6009880116fa106458a822516f217b40dd891b140a5c040d980a30ffa2dbc9c892db0c724e3c38285f70bea21044218847106a202c92183f907ee052c980856f00620f2c0c380ad10b210dc25d480188320da458a478784ee0924368839c883310645be878716f2200414a8289140a2c8c401c1b30bf616f2400c4190edb1db45be478788322df414b876d86be2d2a20cc801002606dc591876d05465c043e38b6f167610642098b548edb2c8c50281b3049a247c48d829716f25c045b789830f0e1db459d48018512514c5a5834716751ffe8a38013140a1ffc5b78b1516961d0405c806d248e13745b047ff8026451c9fd82a48ffb13c45b04735861a08945a588dd16c108962108a05036606ec14b8291162a2c8c05180af27ba1e0492192c3108e1cd45be970116de137c29986ff04de088c112940516751cd639a942c8ff72df454387eb86ca2d2a3e4c73724791f1ea2c8421003222e23e1c681202e1d2c47a824f0cc6) (ReplayFast.packedGroup 6 0x65c152423b81de0174085423788120034935417d80260a9411d8183009a2f3c02e8bbd048a08dc0be423b977a08f45e2827f179e08ec5eb823705260d645e5893b173109fe13f836b17ad09fe0b08013142e1b340d58bbd047a2f1446d8bcb08222ecc05883c9019e20f4447423b8026285c0d58bbd047a2f145e784f5093e14bc422887d0476070445783871cce1a24186827f17a908ee0b0823a847b08f402e82811be20edca87423d8502047411e8bcf03865362141c8c721350a065de823d179e0a0471c823d179e01340c1810300260a040e18a1717aa196c3db832316260a0c6d3929d0c1a50a436682f6850708f45e7828117aa1edc58983230cb6004c0268a1725f604cc9bf8283009a4cec4dc86cd114d0a0e191804d0c1a18fc366864c85032e9c02683ac847b2ef411e818309ea0a045d3888d05060c745ea4283833a0c3c5c64281850214745ea428182060a0427a8997094a196c422882508f6109c97a42818ce21a343408b8d17aa265c252884510fa0c4c13fc65b250508f65de823d05d20916472914717aa0c341918cf92a6d08f65eb823d09e62ef211ecbd7047a0dac0c1423d8026285c0d9823d061a22345d3832906462f545c694f5177908f60db805d138908ee1d68ba6844b007c11242378a56145ca9180d88413193c103c4d1287107fe10e821505dd07aea30877c83973ca4868418d8ec616ea0c0c3210b6623ac1c08709110905ee0bd81812a82136c0e58b5d09be06345ad41cb82f60604aa084db09e213945b5818d82a6506a0c0c17b009a178a0bdc17b08a629fc2818b6282f73b6c0c084ff02f62d720c0cedb150605ee26d932e82e34bb43b883ec82a32c4426d8151160e039c446415183062c440d7801313ea373c585810302a2033c0c380af2b8e2c0439e8291162505469218847132e399c018414f80ba24da0a4ca531b4e0b7486a413f84660992047cf611f16083c7a4404380ba547c0a981b723fa05f4009804d027e31a40a48043029e2d3c00c80bf285634ac04784390046015c2318432829f0174a8f804d18d205240a980430be239c486e85488293013402e81b726d6276209fc013009a06dc02e951f027e0f04978413fa6d62764634814f02a647f409f8e7121ba2d3c2a4413f9566006405f813f28560f6a021c043048904fe69c82c71f1a008c1f08f82825320a43c4848903125bfa084cf790211049e78d88d2824b09e4a9c41099d2635f47914107a182086c78940f98946519c9a48edc817b007c05e40d980ba547a047c2c71a7101ee02e88c080d70b7481a406580ba0e42031c643057500a60148da70592406202fd34f00bb004c00f81070212017c494805d00c60a5c026842480bf0174031828900ba017c132801f021201ac47d814f02e201ec0318065182a511c733805f2be241cc9f3855d285648a40998385024a0f2a035c07b00c6019460a94471cce017c23991470cd248a2032c05d00c6017c03d8107021206dc132828900d6450c032824a80d71554101832327465bc2031c07b036e007c031806b011e03e413980d881f3017402f826481b30f4c6a4408f811e0174035805f00262ca2047c13300d6041c084808f1122152c9c09356811f0174095805f00f606dc0d38265029e0a0413986e50c5e023a035c05f00ba099402e8107021201340db8013003e01ac06c819911f60a3403e8181084901ae031807b29b601ac09983cb076e221a035c1b700c605ec08492e51bf1019606c89a902361dfa031c171020e017c02e8109036e007c13280d900c601943bf88ab023626a2031c01300be017408381b702e2042413280d9054601ec026801f00c617fc11d85dd1156199c029806b01f21e2ca1540f98aba55dc13285dd00260a8c2a6855529b64cf480580f91b923bb207cc0f9152a0c2207cc01f12c60f8ca90406b803e041c0848171036e017c02e826500c608ec33c81a7125203644ea40638026017c02e8107036e05c4084826501b20a8c03d8ba50e5a11cc4c981a900864534334970f0cfa0bb202fc10924ae152c9be801300f618549aa805d020e013400f805f0df213440b8806308e6348c4948061133617aa031c05d26fa017c37c81710212495c00984d12b7e152c03d861526aa4bac08381b7228e45849e28b2f03fe08f410389e52b0226bc0d4405f82124df49aa92eb020e06dc009801f00be399c35d813300c6066c113892905461d2c35a81730789018e9aa937d00be1aec095807b1cce042492b854f25d611cc49880f90319017e08492570a9e4df403d92eb020e06dc031806b00be4c5c093872d0319049e0998615044e0c0c597812680bf01ac03181330212495c2a7807b020e06dc2a28b2f024e04a4084801f0d7e121407c805f092d049e09992eb033608f4046958080d7018c0948133036e007c95a87110e1e01f432881491eea023424d810924ae153c02693172a41018e02e82630212495c2a59355036e018c09f92bd0975018e02e812705124a6c0f582970212004c083804d003e04ac03192e30291018e9aa92eb00d6018c1e2406b802e04ac08492570a9a4bac239893100d6054c05a412780ba098c03d8615020e042400f8127044e0544095832b124e0e820a8c05d04c6042492b854b26aa4bac0db801f027e4af408c92af1161049e9758013054606a408492570a9e)) (q (ReplayFast.packedGroup 6 0xf541eb854d0b9d09861738cd884ab098412a44638a1e344428b44578d2e00c2229c5e9191511468698f5707de42a203ac21500e910e67ad821b1fc1107e6a88683001651fa204c5a11e4d0ffe97d827904010fb6023823a87c70c9c98586b30b36007c13d82730a4a0dfc70889070b710f6e1788383070a437a1e9c53f1fda11c485740338c6e472420a869700650f2e85d90d307d23d5a1e4cf6321e60fbc876419d80ba04bc01f87171cce004c099819d1b3e4ddc9b480cc833b004c02e8133025e067491d803f0e2e042c07683c91cce03349bb43c99e2e00921d3cb2f0656186a0b2c1a302ca2a621d0d64911a10e462ef89768703150c7a5429f8bd213dc9c7403d9e2a3a92005c00b12fa4df49cd813c801700f45a8800b007b004c00f897d0b86172c35683c30ee20a7c01e881f25aa0e04143813708490e0600985cb0f2d0a7e2e580130f2e25f42e185cb0d5a1a9c14f801305120df214fc013053e033413b86b886fb0ff415140dd81ba269a1a4c7390d424d24299400b803e15fc72794e9001617321a2c5f90e6e1882145c3ef1d0d08f6439834901e201da0b3d2fb0c7d036e06d85830a9a059c9dc801727fd059e2c1819681b722e437c876b0392160c2cc823d0516036c835816685d7007c470851885870b0c6228e67068e31a2161ce6701262b9c1ae8c6883e30e04733807b15d20d141c88cb303e20e0403d8ae90026296c36982890142021c46d879f015e32b426d8dfe83e30e04129801314b601ec57481ab194e051c1c882c319660c7c1be87e3014213b41448323010e308c05781f10cea033c3c287830fb21e6c17582c70c890b0e1c882c307010e4603d8ae906d632d21c3c5152d490e0603d8ae906ba31aa1bec07b068a2ba21b0c4f90abd0d5e08e9324868b0d9c0be4341861a0192063c0c70203004c52140c78c5a0d14063862d0b5231a42128341077231ac39e80c7131626242d482a505462d042cc86fb15920f1c27c80a1253e4e3c31c8843108e179c03780711016490c1fa814b0736061c05587ef23a204043ab434598d616a42088c590bf202c41a29541159202840d580cf0f02203c1ff81f9078e319c816853a868b02c463585f918de0cc4399968524aa4a8c633887115925a3c40b870f276d0d066348c6b066243ac9c7433b8dfa1c14310433784ca0a7a177c05d09650bb602e8df085cf02dc36a8dee85af1b8c323400b8c56002a169c51b1e350b0e19487e2857b017453442bb80ba5b5a159c88d1505021613c8993010903f608b80fc8527083c7634255a23209547c6417983462a620a4c17900ba0a440e080130292011c209890282930a44191817900ba4bec100829726fe052420e875106520704009862d0c52104c3928903001e0a4c2aa942b0b1638d40f5904485274dfc43186e107b239547748e89132245620bcc179052e070431684130526104c314862d02f205243a8832903824efc97f824780aa00e20bcc149083a0a4414b83230652070418692eb0c5a02f4a41820106762edc4ae8b0c829304cc09683571b6601fc0968133052e4c3420e82910652070400982b30cd2145c0f5814902f2091c69883771fbe3f747ab825d0eb1091e33483bf24b259542a68759048e3952159c297025a04cc9868323065207043a882970522107403e807f0f1e50ac92982471caa17641228dd307762edc572950f28020b5c158cee9055f0b7469c429986a22e6a14ac35103050a4e98681e926fe152c97f428fa75a0c9c8cb428180ba26f213fd36708a10916122877484a7094c03d8a8482a706dc02e815302e9094e12983511671094e129828100622d7c32d810304fe2d9c2508013140606ac0b08b7312a213d43e2835d01f221145a48313104a2cb423d88af084e10a49e18b6c8503399c140427f84a6004c50181ab16be2dcc27a836b16f609fc147803112a21f1432d835d108a2d2443e8749038222bc95a8b2d061a524a147c51d05030d745a4427f96e604745af80131406007c2528031264a147447a87430d02258c5a98b49073a0e7c05887410be6378a129cb5f0206094c1b58b7a84a7004c50188db16da0d842088b52848b0acc20f894884230174b6a41058bba357206ed31f15f2127c57840cd817201fc15880b9033a1d3c03e80cd003e4bdc43486bb0c7a270c143801d03361ee4328866f068a399c05b40cda7122602065c96b04be094a019cfd907de4732003d30d05125a8c9868e670382098c144829504220e1419181331b4e4bac01985f102fe001a019c1d5275a01049a582450a9e4bac01980cb07de3f62019d11f1f6200cc3c887c1255621540668a988067369c0198169020a068c06e82b71531032e0ea8a8f01961fbc93183ef1ede0fac7ef827f07763ef213fc54f0a964a44ab9899908fa0fec7e8868f2bbe1d841734245848a1eea108d30d03824ad438892990e1e098c02092570a9e47e403d8289052a09fc108807d0b0e101c2e3427fa5d62152122c3ef1fc503d60d380f519a9075613f90db050201041e1921f24ae079c2a5854f026601f409791ab048a084c88982bd00c2075454c428185020a3c16991aa851f369c1cc827f21b6000c986829903462a641318fe502d225041dd80df241d0a061e091d884ff09fc8d5813305ba369a13fc30d0786487c10c8245882a1aec018423d8546) (q (ReplayFast.packedGroup 6 0xe7434286810f161ed400d8661017e02dc19a82230bbe08fcb6781ad06ce2b2c0d88f170332063c09d819d25d906c615b8011249a275c24f82a1083a2b3a0d6c18317020dbc31181ad17122e845d180af022a051c1bd82a3106e50da00dc663017e1d0c73387bb003606c45648c3506ce08e40ec435ba55e337a0ebc72924ad06c63d882390759006e3dd87432cb2198433183b303e2006c04386071cce02fc34d85c311ce23a45648ad703621ec439f835b0f822b9c0eb830f083e2ad23e0ccc50a651a6e73386610cc6006c1d981f1010e181c05f835d06ce262461a898b0202316434d87c105851a6e08088db18ce1a6c15a42398f6a0e746ec82390d091f0666288cc8f771b5473380bf0f7330d43d8c34706ba2aea304c0bf068e0d7455d849f0c121a1c55e4609817e1d0c1a3835d0dee182455884db061e22322e3c0a10abd03e639c80f88327064c2e3474fa50e193215ac1ab0569172e2e5874e8f331b5442d47978c9e068a06ac08d01a905ae0c8816a8f230754795441f864e107a3c3c24d1c011d963b28dee8e471c8c1744245848a23fa31acbc30c691a362768d4c8cb30f0c02f42ab80ba0aaa23cc62f08f112de9778334879f0f1c25b414b879e052a2a4c68d1d1a152432c47839cce35aa3bec4290a85199633294748ef7351477f8dac8d334664882921d0d3248422afd1d1030e157a3b6c0f116d1199e340866689af104c1d98c2909ae077a3b1c01b1ad51d86abf83c11e4d1d7e25285be80a7469402983c48a9306c42a44759806258ec74693e90d262d0a3abcea5153e40ea3aad22b24e11d4e57e83531581139607492168027004c272401f803e4b6225dc01f097508ce009823285a7004c16946dd803e1b7219bc013066d06d600981b4831b004c0c640f5803e03d220cc01f0831033600980cc8b8f004c2e3474f803e1f0a052c0130149196600986588e6b004cacc4159803e05622cbc0130b2d00660098018835b004c0d6437780260dda397c0131b9d121600f8484802b007c00a419580260652185c01f06151c8e00989e48bc3007c2f040598026016238ec01326e50d3e009834e8e0b007c3aa4095803e0252381c01314791bf60098ca08dd7004c53646e180263f1a1d5c01f07551b660098fc08d7b004c7bb431580260c5235cc01f171d135600984d48d67004c95246b1803e46ba356c01f16c91a9e00f87d28c13007c3044697803e24fa346c01311f1034e00f80d28d13007c480418b8026062a343c01f11e91a1600f88d88cfb007c4624679802627a2336c0132bf9199e00f95ae8c0f007c3034651803e1f7a062c0130189009e00f80268c9b004c4fb4647802627e231fc01313c518ee00989fa8c63004c507462b8026286a312c0131429188e0098a0a8c37004c50c461580262822306c013146d17fe00989e68be7004c50e45e3802628b22eec013144d173e0098a0c8b9b004c50f45c5802629022e1c01313d9170600989fc8b7f004c52f45bb802629722dcc01314a9168e0098a4a8b43004c50045998026288a2c9c0131455161e0098a108b07004c503457f802629c22b7c013145d159e00989ea8a93004c4f74545802628a22a1c013148914fe0098a488a5f004c5264525802627ca28ec01314dd146e0098a4e8a1b004c523446ba142086c8d440db8016036a1d0d5fb17d9082e756800b07423bec1058ec28743592c1d043df8c6e154c1ef846b0f4219048bf94eb2b01140e1f283f1210d13de05089ac850303c414044ed808a08ea272c2631895137e3a2841318510c7618d831d006112f60a4832a862f052418b44bb8e961af46bf85c50b7e18944838518849750ac3348f17049512d602e931a8967097412d8fae887310e474b446589ce144476841bf837e5992212c5ed294909861308dee86fb09d4118889286c709949bb432fa8560d8a15ac0a128290a9619487b685470dd4197424f894a021a04dc09b0aa60b741639080845f11b4257415f88e603ac0af417782ee1ec497583290096004c1df83c1045e44f4af682bd054508be3d886af0b0a0efc1db817725d60ca402580131a4a08bc336837d0c7908be357801f049e006c0cb859282ef05dc3d8404b80960fb421284650f62012c1df8327003e08bc76291630aba153c1278dc50a2d08be15a8465045e1ec40c781c3054a145a15ac4650f62012c1df832706520ad412781b888cb1ec402583ed064e06dc049842512910a9619480131a4a5044152422f88ca045c1e0821108ca004411744658e96012c3d88327147d08be1e0874b0f62012c1f6832702fe0efc92992590d6a4bc4209841d0a9a08bca458cde809712d400f87b108ca12cc02584d111a912d623287b1003e12cc02584b500ba54a225ac4650f62007c259804b07824bc420e951f0a2d12ce35486af0b0a150431e8d9f2e0a159a025c7b1077e44f402592eb1dc510961e093be85471d94151404b8026007c023805d026604c4095938105da042c97d83b70a9a00740768425082215bc7ca804b0a29109621286eb19bd11961df95890b0a1ec4314871b077e4bac9c0949f24a601ec978800f08ca30dc28b851509b210443f34465849e156c78b801b2bc60992119c01d001e270c11982a488b346c423243d387a61164853420b84163b5a244d0150979120e22d936b11d90bce179916288e3) (ReplayFast.packedGroup 6 0x9942ad4035843643ea011c04d045a00d401180e500f2029c099807526aa337203ac8550a563c9c08f869501063ba4204807521fa3a740d2803080eb1a5403a80a305f5029e03c80e5004600d4026822d0266070c4be83c526fa057c77488630812032c33480550a76469412d8dbb24ee2644219876f087a43f203cc0e5110e14dc0118035009a08b409983e907de04448d683b91e4e15ac053885526fa057c7748db904be032c03c89910cd21b3421181970dde035a053c3b91e4e221c29b81330256070c026852b014e1a542578833105e1ecc42e87ed1dbe3ba4211804526c63a742d2953925a222f424a86170a9e224407a411181ca008c01a8133038601341cf83c512fa4d54774963304be264421181110b920f8a088c0e5006a04cc1cf83c512fa4d54b1980231dd2097c4c884230b360184239804d045a10749a2839f07de0fa4443841d009a0714885856323660ddc0f8847f01b617a465140e5806a008c015804d045a10749bd817702220fc41f480e523fe0edc1df91dd01d2532410d92eb217503961f4937b045a52549c092eb01d2152c2b4822f04721a54072823f876e42c211cc3b723c508be07483e9005608bca6490c104be2a7a117c39f01d204cc083821b1cb6002403090b7221611ca088c047004600d4026822d0266070ca4a938125d6152c2b481110472435c1db91e900a208bc36c88fc8473070c20e8177008e04cc0268695006208be11c8ebe82234bac9bd921f21b6086c1db91eb0db22a7a011c04d045a008c088949526f63f9420e817702660b2c34a92eb087200c2088c023006a0134116852b1f5e04449aa8f27023e4df442a411180463ebc01a804d045a10742958111077225f47dd885508da4be43f9882f045e12a4348847d08fe038c98b8fce8223008c7d78035009a08b42958f270222215408fc69525f2555c11741118266008c21c83c51dd210440e1815f019619a402a853b076a36ec93b923b058a3e32065c04d047d008e01a804d045a04cc0e180cb0222008c42a937d1dd236e408f823f07c219a429d825d1b7610f47df411f819601341168035004621540af813302220f1420881c31dd236e408f823f8652004454b411f9e4e15ac33480550a760ed42598dbb132249dc3b78f64804704447938133078a221c29b804d0a561a5405384af106620bc41687b30fe6217443b92f91dbe3d940118ee91b7238ec2f7925c804708dc1648022814f3c9c34a864f110e04cc2b180f10cee56240538db900610446443812b083a070c026852b077225f49aa885502823ba4088856308da442c0d3811f049a3dcc13a88d2823f3ba44be814113220f447b2411183e217b41668991047e047c01181111ec908fe1f08f670ee63e0a08fcfa51f463e9c028847f0c6612a4681882a819752541db80e9006a0134116841d02ee4dec9c092eb0a9a032c7de8f4f0d2a039610d803081974bac2b581c3009a03947ae8a9f049a032c9b4810c81cb4bac00482ed07da3e141668f52806b013411681331d124dec01a8e991d2e0edc1df8e8b2afe00241768e8e806b070c20e81331d1205dc023937b009a08b408f8791292a4e04975957f0a963b0434a8035014a09340728ed50473018438b411f8266047c744804726f60fa47868f13292a4e041db92eb2afe152c2a78f071d6e1a54004825f05f63c2476680f1262e442c4488714845b04cc47183bf076e08b4119cf0b1d220fa478e422d91c64dec11692eb07da3b82116c4e511c64dec7d5856d005608b48f392eb219a086c55093130cb61352116c3e923b64bac83b825f1541080607482cb21060f9c90041d984da5b420ebd6d9034d06fe00886ba837b0234243414d829a24942338f3d20a5057e0e181bd017905564b183bb208d03f6b79958f0e12133a05fc0b1045901a6311830d06520524191861b02fa381430a865b0e6e16cc33a88950d421894440886d08220d142e7404982c20eb201ecf1b1ad5006e00888f7094d00460058e6702aa5a94008803d03f500460aa87430dee004401e86d50da6006c80982e915ea00440cb81550022075c05f82b91da225740df86092111006e97b8011007a156c69281970cfa1d0c36a92f7064e1dd40eb804925e2198c32883b1203a03f400d4049802200f40aa80bf0e8601a40988329064e156cb1886f700921b543698d2504660764061815e83b300f40aa96a503f5012697d8197040100463319257008a0124008801b82aa006c3a181d90ded00f633182390b96494c00894c30cc20ecc1758413083a003c9c092eb062e075c0aa801b017e1d0c37b94010daa1b4c1ee84d7007a420c1e5821b057108e6330866307660554a0084df110d075e0aa9631293e002c034878b0266075a0ecc6cf0361075e0aa801b0d0e40740d8c397124901a60aa86610cc6500403441559cce05520d6c97d268106763be850c82ab1984331815507661d8a0aace670cc61bbc3a1839d0d0219fc28c878b0f6a006c05f8155075a0d1c1ae8239157a2ac41878637093e42240e1804b0276014c0d683de82ab1bbc3a1839d0cfe1e2c3da86610cc606740aa81b103ae026a0d8c6ef0f1602fc3a187b50cc6067411c839d0cfe1984340813b0096146498b92fb035a46941ad41ad825e1cb40eb8d8b03e60ae209dc18f0332066c09d872d25d9067633186ef0e86))))) (q (q (q (ReplayFast.packedGroup 6 0x436a028c0bb0292035c30980a50dd60a340284073847e0fa48594051805601442c785b510b2217c93187792a3652b4039848101422b4c55687410165002607380d70c5a10e47ae8f4f0012111c1768f52805f02ec0a4815f01ae058c155841d01ce18b41868613006203641658c2119c21a5401783b718a23ef20b1c41d02be02ec0a480e70c5a1d2c193913d02c6012c15e86f302d60edc0b4416b81ce18b405d830d1bde0a347d4895f02f60364749416981ce057c20e8163006618b4025820121920af434880bb02920c340b5817b01b205a41e581e3234105ae3a5862d227a1bcc35a80e70176257c3b286e482d302ec0a4830d02f64c4c06c8fb682c7035c31696bb0066184c204803710c63c9c42a8e890fe216446b29156820f041c901415f817604cc1e080e70066215469c82e31dd1039e31480e70c5e053631e832f00365a5a073d2eb006618bc443841d00f638d206bc0d70066238a06bc62d0066184c97584e50876275c1e08233033e0edc7da91e707d2476a068c695006102ee20e803301a2035c032851700ca02ec01980d12b0204f49bd88a881af057c28191a281a302ec0d480e70b5202ec3d580d101ce08742d480bb006600c434e87a301ad039e01980e7077e08040a683bf083a00cc20d86bb037e4bdc1d19520829b00cc0738475052e0efc16580bb029a117418a82bb09ed053601980e7077e03a4272841d01760c244c292eb21ad039e3168f2681af3eac35d845681a300cc05d8e89077e55fc119869d25d603344c287ab006103360b18ec0817702ec1468065083a0c5c2a4841307860f0403680332b021d8447188871d061a7403f807d019a00c410c82131dd2098c06b85d916fe1c0c5fa80d10f02490c96188470a661bfc3a0827117dd035e289953d136103360df851681770c5c9bb83c3078201940368033019a09cc05d81bf04be07cc2a340cd862e0f0c1e0806500da00cc06695810ec2238c34e9001053a089498340bbab021d84471869d0062029410980b79ece3db41f08f648067104c019409180fe01f4358803b81aa121a019c03324da099405d809100760f0420e862d016e00cc12e831701ae274c21f91cf0c5e4ddc23c852704f20bf435f809a81af07cc06b403b84ba00ec18b80e681b305ec12d86bd01420aca05dc0910175035e0a889d2817700ec05c40b780ca02460a480d70c0a49b4048889d0bb60a3423c8711050e02ec1eb819b01b2053425e8db7016d0536936814901ae0a343028091113a176c143819b01b21e2c13040d7829200cc93683628123180406b875107060a44372816b100e02440eb40d7829a0cac01d937702d21aa433f80d704c105a601d814d06561d2c30087f718524a4c305414d80764ddc17c81fd01ae0b9c23c40d7a58a06dc042403b806649b413240338066035c1ec854d08e21b6c2ae926d029200ec0a682bd02d21f9c3354169a5a24bac3fc845e829b00cc06b83d90a9a495c00684710aaa052401d92eb097e42b431692ae81af00cc01d847125d6003c00b934b24ae152c0a492af078a42b4264848f08f100ee9d6854d07b24f340de4033a4da389401983d50e760f5cb3790430686007454e8589135e019420e8297078600ec3a581bf0ed2145c0d8834c80770a5c20e83c300ca143c0ef904b29d21a6403b8cb718da0d945754033a5d606a43168e25051a01b42c483bb0c5e035401980830c6e15d44e9843f239e12fc03e86bf01ae08b42a983c900760e6c3f79263029a05a41f793b4829b24f47c940339c4a0a5c936953d051a18b40a6862f0b12019420e94990aa226c4019877b0a2e1a748dc414d8b12019420e84bb0d061aec0df949126fa145c0f589d3069a42147ed8925029a084c23790f884bf18b44da86ba84bb097472a824d03d2079c2a6800f08260f6212ec41324d9096e31d888d0b4108e627c8282845f150428b422d8f42020a0f6c0ad01a107165499276834b1264074821b041e3a020bcc65b02f1058e73f83e91d6d031604680c482bf136c28183e507ce464207bc043159d039618480dd1e0216e2053cee31bae039417a80a72612580436f847901bd029e7718dd701ca0bd4193927701ee375c09a892b05b21164053804d11da07243dc40a7814e0d7400f933f01b903de07282ad01ee0b6422c80d90f7104461be826481cb375c0bf832b00360b6422c88ed0126116a06fc2e91bea35aa065c07b08c5029e6348c6d25ea1922041c0831f22039408880df010601e405380ca823f234c18b93768197032c08f80650305047e4e983bb1f2202848bb86370242161c23f90bf22f5044604180a722560b1484940e5810648ca06fc08300f2029c4e9826501be560493685df080e34ac35f40df8aa60b7484940cba12609748c140a7810601e4a4c80a704c6460c31b83bb22ee0f0c8c09185059244ac06f800922f5029e03e8f910c6e0f0c8c0804103da461435d869505de0292041c3c100f33be403c8eef01064bac759408383b6029c041864f0416032c13980791dde039477a9253001a058c95b40e587e23a1a065c1db04ca02e2041c1db05b601e4777804703b6020a053ce8701ca3bdc03c8eef0196494c05340cb80f2032c77740e580f20efc77740cb808e1e52053c0791dde0edc77892d70f5a1d742bb8efb0ae618da041c23b0c6901e61458ef880eb) (ReplayFast.packedGroup 6 0xec5468c6c80774cd43db811b0b6d007603684150ef60b541f78082800f4eb42a780412696098c0698135003a001c146828f227a562480391f91831001e09a807b061a03b40f880d303b601b401d84830512001c284808714a617ec03082210f7a1efc96187d710d602d444d86190dce309a05ac1f10bf616ecb498c2480c307c42d985bb184a2bac0d5886e807700ec131807d0082176403d80ed0f7100ee00e84d12b7e1be403e804101a616241448007070a02dc37a803b090e018420880ca80c327842be403b8e0a03142be401d826a04b403e93ad0a9e152c1318041229603d4030801d016a00ec26895bf1a2217aa01dc01d01a6162406a8007007612fc2be403b8512010409a807d025a4eb42a780f50336162401d888681ab098c19f807b037102d6131833f00f60b4a00ec041026a01f409693ad0a9e03d403d854d01a61624224844f003a035400d866702aa144405a40d5a75a152c03082631bd2066c03d858906560a2401b84112872134428880d5110d03b613180d30b12010403b85f1067e03b49d6854b0a9e01f403d812d026a03d40cd806105a605e4224844f1bd200741d382890a2a081c01b417981a6162413185f1067e03b402093ad0a9e01ec169854b00fa04b409a80f500c24c240bc801d0886089c1918d8706150b4e348801b05a5089e2f880770982066c1d3868f05120e1401b840d073905e62c480410be20cfc984822702420a341c2855102f22b0a076c0d300da0b5411640d384c604bc02e8041064a4eb438b854b0a9a018406980ed1e360f62076c71700b2042a069c4ed02664d3402e8041021603b403e832501a63abc097858905c61f8c95a870f05b6136428a42e3965e560216dc589110d0b4e0dc8e6715850b3612680cc846b08d44bb42cb84ce0482164c01b00ca151c8428121044a1b74a2842bd84a617e4399863b14f602c40d580a129f103060e186810181037eb3181f08013002406f4075801201d215bc0090ea50ace00483a0802700240094177801205da0f8c00903e10abe00482d2855b002419b42538012094a155c00928c90636004818c8543002420c40078012001a0bec00902f90a5e00486b6852300242cb428d80123492145c00906610a16004842085070024721427180123a520b6c00902d909ae004893884c30024391425f8012254212ec0090ba1096e004960884830024120423f80121bf2119c0090dc108be00482848453002461c421d80125752071c00901c50806004822883fb0024b2b41fb8012575a0f9c0092bc907ae00489c883cb002430841e380122fb20efc00918bd075e0048c4c839700242d141bd80122b420d8c009190d06a60048c80833f002461d4191801231ea0b5c009181505a6004854482c70024608415f801230120a4c0091555049e0048bde820f002461640e7801231ca072c009191103660048cc081af002464d40d1801230ba031c009181900f60048cc68033002405d80d100321414a928581050e035c19b401981ce035c00c8063029200f2031cdc104c90066004801901b207ec20180bb0a8200440838f16807b002400c830d01ae03640fd84070806002c06880110c9e121c1e2844d2a1e03944ae87588033039c06b80d900323c5c03281490012036400c8f1701ae07ec201800b01a200f454d80630f460f12031c011293e057ca8781628033002407380d701b207ec20384030016034405d8541002200640939579029200f454d813d293e018c0c8849702be058e0f9830882bf261c15c4063834e0bfc031403d801200f20a4c28929b60992093c0e701b250443f18121801235aa073c00901ce0ba2083c2f502421592073c00903f6101c06880bb0de21f8c1c183391e1e049a06bc0bb0de2035a06cc009031e066420780bb0de207ec69580d1080e0e4408f826501af004419740d18de2004405d832f285634ac37785290c7a15040688265032e1ebc17e8d9081a31bc400886ef285634ac06687e3038209aa066c00905d102ee0048405237614140fd40b78ed61d2419187748167002438640a580121e0a039c00903f50166203873480a30b1454c403380663afa01bc059090d00ce37390d12172072a017c8a71d7e03a41f48eb880130024017803300221d142c286290b4d00ce01783c1005e002461b80bb029200dc9bb824d26f6039c316803325e2017c20e851709a6139c02885d304020f2c2b882dd0ead014605d814900be2a5a01bc28d0176052403d8def0c0a002401785850e8a00442d3402f817600cc017862d01ce102409982b0805f039c05d80331dd200bc09982ae805f00cc0738ee90c5a3c9c4318009017605243098037005e1a44008853d10c21ecc57181e4805f00cc74486130c5a3c9c0738863006e164400480bb02920c3425e82ab083a036405b80330c52221c05d82f9045d002607380d70c5a00cc0af81630012102479380d110a9002605d814902be058c15584bd083a039c316803300120334017805100e6041c1f4879080e700cc07382df0199014687882f11d0900be31680332afe035c05d830d0062036434a8e9880130edc01780bb02c612f40af80e70c5a00cc00480e9243e435c75f82f1059a45c2004c02f017605240af80d702c60aac25e841d01ce18b401990c9042a086c83282f905e211e4360800900e6014434a810707d2)) (q (ReplayFast.packedGroup 6 0x1d842d980e503e2195433481d480131244b5280c102aa12fc0114001809200240768083083e104402d851b0a8617142b787330bd217e41b9867b00021b1406680430241016e07680830822107c004804d009200b402d84250bd22b5463b8c63183a06ac05080b1056a0dcc08a83890f0205149618c3f1e6e37d4159405b81da020c20f81c302ee1d34016812102e6055c0638119000e0f0c02d815b0046121c1368f271dd209e4874415b93020d2a08cc1570242033420f81c302ee1d340d381a10232175c95084d902da08d436b86970811055e0cc815702b6007c0d3d05500464d92063c0ed024209f438d87210106070c0bb84d9034e205408c81f70a9e19047e1826b018e008c301417381da048406680830e9a1044b52841f038605dc26384bf098a49b460981730e4209f44b481a7002e07dc7e1800b2c6a031a0fbc3c3025a3c820b9c177073a0a1c0b981f7000e09920fbc3c50d561dc2076c009009a0124208802d019a048407680e106b237d4306813b186503b639b85b315aa2b2c5638ac90ce6445c250865527ed038628d813b18c5002602480e5009a06f41ac8009033d010e6fa860c805b00b402140bf8d8602fa016c17b005a01ec53d402d805a058415c402d84a618ec94f884710da210c3cd82110e6e242448681f72a7a2d14076814712ce032c322802d015a02ac110843501c21d6a110c02d0d8e1b2419d85af0f4d07de11180cd042218ec1298231163233240fb40d781ae071a108c04304222d0c018863b04a60b241868327164e088453d8093166620643ee884928ea127c5a042218062006c1b58b4c8087010c5a38049169a104411042118062258c1088043168e01245a683a904430af459f42118062258c1cf811d0c76094c295873d03660ea459f80b10bf250ec6f1806d0422006c49641f794c251d20f6c19103e2039c518819e83cb099c0dd4193832625620ddc18d08d2488c0278b870a4106360c681bb1ca906360c6824d019a4dfc44c87b7285208dc12b879704aa07663cb82e11e61072613c916283770934139811e831b06ec72a824d019a06343b78007253506eeb5e818d831a093403986fb023d06b66eb8385070600e20c6c18d049a079c0c68045049a0334003808919c9063612689c11ca905e615585b304b905c616c91b482bb094c0c18e05161206ac84a415384ea047a06bc4eb10e100f61918049082200f4129836b16ae0ad406b8781101e07e49d28b71078e076206bc04906a22cf201ec03d01a301241b5836702a6034406b817d056a0a243c0852300c5054e1b3836b0276307c5da87cb05122fda09dc2b52652445a01ec2a500920dac1b38c9d186200f45ec828901620ad41ca8c0e825f4bdc00588b281eb01bc0f640ed8b5617dcaad40d58cea0c642d98dda819702841b040bb8852061204ac38d00d20f3440488050ece1fbc3d28431073501a621b87ef073610bc216934280ab007403c405384ce047a024d32f00a601242828411004616048e7847280a701a402a8053044a3c5a02ac0492a8248ec274817080a701a400d8049265e04ec02a805301761edc29c95792b022cbc0b8934d010a0c0a034c053009202ec3db87470036072426895bf11924f141714053809255041e083250bc1013e0fb804f1951012699785050a72136c3a395410036025402983c125d604f49df948302724bc408d84110176032c377942b24a6028c2ac800f1e2e0ff41248e55030603540818049088201a416280a11e6103560be8b8b175a2efc5c992691771032e997853925d6032a029c05301760ac2069c46f2cbd02ee9978019017613441c5405380364cbc00380d5265e4bc429c948300aa06b40294095a65e025497580d301ab1344adf838b0b39034e04a801b0e8e50ac02a814d0822079204ac01b0e8e0254069942b00aa161420882a081a74cbc29c809507824efc065c7472b7e00e204ad32f0a721d1c04a81ad0786072409c811b01a502563a380ed0b16025499786ef00361d1c208825b01aa156204ad32f0e8e032c076858b0032141429c89c7082201fc1dd818d0d5a1ddc04a40eda65e1d1c00d8055039214e406980d5a82e0482069c2451dc5032e00d932f0a724efc97889930196155c02a91bf1dc5032e997853929064bc402940c5874a122a05ac45107e25432051c1a105e501060518c8b00820d4c61e4041816a028c645815315a60db402040b58146322c29781b10106320c0a98ad306da13ec39e81b51342267c5f787c10146054c4d840a38106320c29781b1060e2b4c25c8bef2bee0574a0883671751020e0268ad3010630f41ac88db1915020e0d880a31916057436f852f01062fbc2fd80af12da219c961942104dd028e28293fc810714bc0d88c8b08a637d45d480a3053a141c7ee84fd18d901066fa8ba8807f001c96f801d804200743ca4021800e3d2c003806d06e2020a00ec021000e01b4041801d025e427c1409195224e1fbc40d8e471042017401f863709d21c5c89784ab2956462423e83bd13a20d2a01dc39907010086036808300ba008401d8041073219a400c9580808300740088e6711d900ee036868b0105008601f823b00da020c00383ef03750076036822d010618dc22a8281232a0fbc7cb4007a9324c3406980ed000e008403d806d0786007457585bb03e202844b38caf0f6e) (q (ReplayFast.packedGroup 6 0xb41b58ac9010a0f1c0388016810b1384213842909222b2a038c5490a6206f49eb8aa50df60e7c05d83a9159501be0238201000201a42a480271b8614c442088350082146c28685672c3a109c0808491033901a602382010002009c034871d0a5a211c436884310f2210441a851b0a1a1b0c166862300e201042f4861f2b161bb409085f90b52193c2e28091078e54949e093b11e3618340a181972c3e222c11b8cce80d301c40138047008200b4a3a8841101e20d4034804b18fe330c0fc8c6300de0f1c048406fa782024c61f4069804e011c6b0802d00e2011c01382cd00d22e8c0d9820128ea4f5c5f4884710da071c2f48c5b2b1616a41008091078e54949a382650732001c5454069805a01c40239475108e21b403781b3248603d410080010b7a17a42fa85f70912048403985e928ea210441a80850132027404883c709c24d1c1c7806908c22622048c6fb076e238a042c5e91fad01c6013804701ca06441148071078e00040398121032a030c11f88e280e3011c0e581b328f6210441a80412782024c0cf406f8b62179430e40278122009c03d8566804f0214016806f00e2011c0d980a90122009c020807b037a237ca3a814b108a210c0c480ab0162209c4058ac706ae419c56585e90b7a562c24483f707f21c242fa85f70b6202fc04a848c81530244042806d00be2b52048c047008200b4166816106d62eac0258df505a5012e10080e50a362fc48779474804f0214036804704020104000807b0a92009c29a884710da419c05081bd15aa071c2f48ac72b16484c2d4804b1516238a046cdf5033d009e0138566810b011c054802d00020244090807b04024f440d981bd158e2b5446f94750cca030c42380ad20ce21b404285e90b7a18e424485b10b5a17d404e808d078e100c1f991e7017f20ec1d292630ca6438a054c51b02420b343118df506a61832048c091004f0b343118161004e1aca048c0470402016a033c01b0081011e0008041008e006c64282c30a0205840d4853f0a2e02842f48fdc808f000407b40418002010429f8047035603da023c001008203dc0008041190607cc023802d0b6631a429f806726a2024462e911710d621c443e88171b320e7c7049443185619c438887190d42193c32a86f519090246000804118d2320c033935102c207cc023802d0b6614fca1c83a92cd219c43888c1718561f2c5f586fb078e0244438888324961a842f4864f0f1e3212048c0a109fe1e743c4880d019e0fd40c3846f0c89019e0208001008e00b46418c69132a14fc0338c710ce602441fd80bf1216492c2fa85f70152220c414878901ea179c0508129019e10ac0c480c481530004020802d008e320c634806718e207cc2d980a8817f07cc2d9886b10fa02a618f906c812314fc09d8c5c80cf01040008c830a7e011c016806710d621c443e881701aa305cb348e0924b63172033c04100020584641802d008e445c92587c918ba2faca1c83a90df61c4438c85e9190a1e3c00c86f68083011c39e802d0122010429781b518da31f426e929f10824f5c407883517de019c08d80a918ea2224214849f187a06141cf80b518c2030c37d894b078e223c56940b589ba4a7c420880f03f102a629796691c12496c6304067805a011c0488c6d036a1cf4297804118fa137494f93d717de210441a880f108a209c60d80b518ea019c0fc8c6080cf010463e80c328720964054871100ce263436186cb2a4a063c6459307187902d624f87e0815350e412c8067084e0f3a048c047005a16cc0488101094a02a445f884510fa12b425285b30e7a1c2418f86a4815313cc27a84dd0a36159c183850c8123000404884f121d61c9c27c83071591024601680470b664e3c67381b3012250d407e8083094a193c1458c59040e3192048c31f0059023630786fb047e0eec744408b81b626aa042c61d0bd2146c4b38ad4810716ccaa787090691016e0d98238808f016c02381bd00ba0aec08e807f00fa47dc242405b808e06f400081a9039606cc166817d00b60484a29830703d9016e0d880e70ce6011c0de81f1000206a40e581b301ca37f402e81b7061a50bc0f54047805a00040d481b103e607c427a81cb094a09a4422887d104a06cc18f81030cb61a4c23d86a301ce109c33892f480871294ab88996804f37d409040238bd2197a004c0cd08960482000c04d00120004024802d0822008c00b8027191631f429780bf18c1009e1b580e08047072c0de80e503be0644199883924860ad200bc1bd15aa2b1c06b8acc80130124000804d070d000600081c3023a0024006801700fa02f41d7808b034e521c0fa86ac801300b400080090082016c011811d0386010c82381a7215a12fc2218027290e011402383b9016a3f6c10d8108804f1a2438a808d004d010e01680010012010402d804900460a2c08e804d000e0f0c099804301d216cc0e581bd0142126c1e088bd11c6034c69c405b83864af418f801c8047000499d81c3005a008c95e8007078601fc03e834b0d12021409040238002002402081c3082201240168023008604cc85684bf0996110ca43871507720edc1d7808d124a3f6c08483d9004e1a5410d94e9008a436a021c11d2676070c2089047017a024403f87a907b2009c2a6844324b202a4a87402380020024020811d009200b40d3806d0786) (ReplayFast.packedGroup 6 0x25402c813305ba0b64005806b05ee0fbc82b40598266076c0e0832306520e1404a85a9012e0ab43bb801f041e04b416e82c5200a0bdc044857b07d201647ff409782660b6419481dd051205f42d9807b030625d430d817d00da01244b38bd0812b04cc2cf9491264609e412340938242065c0664089812641f2035c1db00d5021e144802281070544a1489d680e701240a896fb160901c6133804e804b39543a486f52b7e1dac1268025020a11cc0d640638242016e00b811e808713ec0d7865706b2075c0b1831301f1005e03d80430046094c00b805b00c618fc4018a8880c7010c00b805b004606bc12985fb00c616f42c140638972094a02dc0230b42094c5bb807b27c22a0a00bc07b0086008c3a487e3061a0c8c00b8a8300b62dac36985510f3e006413696d106a22cda02dc01b0062097c5ae8147096216840d580af165619d448b891304a617ec1ba865b20f2040c1a88b370ed612dc11192dd05461f343e887cf021e044c43e879d065a1a840b786c70d9216bc2d58096802f1f8c191830d0086006c12f80310e92008c12985fb00f60dd402d863f0c8e06bc33a801700c62114420887d039e1b0437a85c10c9e1294928401789b6138c00b4063a5b6094a02dc7e306460c3400d803104a601ec01180af00c6016c25c88ce80c7094c0e681d1120a2444b07962680b71f8c19180430e92008c03d824d04a617ec0bd84b90f1e36f445a878d14f229dca5982a880870a940248023009a1044129803124ca010c31f8a8914fa02bc4b6865710ce15849618a8104de088ca9e910c80870124021836b0b05010e1298049015e06ac9f080a116ae033c3c092c3101e09bc0fc822316e20d44a9e8b3c804701c40118043014a01ec1b58aac8087008c02d8043014a303c0248c0680b7008c2c9801b0bc5010e011812100861f8c194805b00f62ab202dc02302d61cf427c80a10abe040c0434043804604847338c0e8047010c02d85b300c60a7c0d980230e6e01b4090807b00e62abc05084f901964a7c2af8189108a03fc3ec808917c20c646fb82cf010501ce090805b008616cc03181b30151018e090807b0159016e021805b0bba01242f181210b66008c0368411253617342f985f90cea0c64851405b80b601cc02185b3004601b40908049009a2abc2f4861d253621ac551887d0cea0c64398405b804601b4090929b00b6048420880d080b70484011806d00860c7c94d85b317ba19d402d835117c65bec3b5864f00160064074894c80b7058404a4043804601b4090816900f60524021815f08224a6c068404382d2048403d81490142008c0368739036613e406585330abe062442280ff0fb202240938675063207fc02180868047018c011816902be1ce402d807b0291008e03185b30e6e048403d80ab0bba2aa4011909b18121e143c487e310fa21c418686210e120d44350857917c502ae090807b015602b62ff81af222a13e438485f925b61734423886d0c3a17a42f187e3061a50d41a482090b3102ae090807b0366259c14f8aaf01531f8c186824f01f9018e0318657063e0124348804d015205a40a480a1010e19a408182d700aa04cc74c40a98092018c32b86910bd219a43c840638092018c2f1804d155e04ec2088bf6813b3fd4801820d1d4d026697581930816256204acc0906d62aa2049c20f1ff502462f892eb05b21162046cee302fe05c2042c7e3010a0224003808d2776399c7278dd6811b07049d34085a5360c0c03d84e880e701ec5544071824201c4590807314ea01245928253054a00c42858b1f010e19542b08411163501ce0388b2100920dac5924071810e1934129873d00f629d427a81030e9e157a034ce6700d20482037c121019a3af400440698786002c9a085c901720a24968819704ca0a4411886b92299019e00586e300ce399c0008069226e0f0c25a406986361ba2033c00b0dd2019c000834106ca29fc1908aea80cf070495a871100d24a640334069801607c439986e3031a0a146eb80ff00ba37541448bbb0c623ce42e3818280cf038c005806724e64cca033ce67051201ec1b58232809707c465896f50b7d011e144877e8083006c28b402d84c609cc756402785b2422a00bc18b0f3d000602380010082005c033802d004e12c40d98201045207c424f80e70922258c1ab8427073e077c29980b11082211c2009243028e4c640de806d057500b602380010366019c100801700820b34013817d01ca06440f884f3093e039c4b18357073e077c29980b12bfe211c2fe924303c64c6403682bb037a0d640464027808e00040d98067002e010483192db108e490c013802d0bd2122432e88ec805b2b5463782b5093e318c1ab8c76804f011c03380170082009c637849f18ee0aec340811d0935009e0208067019a011c8318001036617a49c78489024216a4327913d2c3e197422d4001802e011c0008543093e0402000c04100020d5c039401780ce01bc0238201000201a42a480271b8614c44208835101e0104016801701ca269456a804b18fe31bc0388c770922258c2139601073e56c49ad8d99187e1dbc1578c6280e3211c92180f510da210441a829b111e02ec19d86c70baa16c42d680b50749005e0348027000214440238dc3002e06442f49212802f01bc0238201000201a42a480271b8614c442088350082)))) (q (q (ReplayFast.packedGroup 6 0xabcaa88ae0804f03340908041277e4bc4013805700360c9c00494b300d50026066812104620d0c38d800880d7222c0dc40578c9e4bc40668121252a19a4021c0010a9250440fd95d901460ae2013d3bf0242010437c80272b1205b43b24027804e4bac138845e804f0004aee821d004e16cc54b404180864bac02083c5024a01c2021c0410126010c1e2929b0edd010e1c1832307fe0432020c04125d60f143b7929b00824bac1e29363117a081411b88990086136c1868001111a015c03586af029901ae00d915320f5015e94a92f1067a4222020c0430126015c15280408087010c97583c50ede4a6c02192eb078a1dbc193804325d60f140928237113207bc0358071808a04c438b406b80220004186929525e2152419e822f0fca1efc15c821f00b70d1c1ae82828087024c19480931ade0e14035805b25361dbc1e282ed092a010ca0986688087004486c900b0df2411427391c5221a2b0c55f85b309460adc02180d880d7024c02bc383031a4bc409c83230efe212c1448273067a11140be81831f0e16cc14c40559d3608547f3405180e20482027c3ef1db100d63b7915a8023004401a81db009e002c914404f8022015402780b9029e0232027c011006a027c045806a8023013c00880cd065201cc028803500aa076c75f82c500ae023a028c0cd00a201d402e832302cd014608f827b019a0e1402a8051115a0c8c8e94011809e01cc03a8051058a076c13281e1049a00d402a805d00220a247338323012d0046162805103b609940f0824d006a015400081210eca0d1c1ae819704620044141809d1dd5013e027807392fa0142027c0a500aa01cc0448e5304a6076c08f80cd04ce399c19183c500620e7c3b78737009e017439780ff1c0a060c0ae817b0abe104458840a580e60174046c0a903b6099400081210462090a044c07326f60142039c07312fa0b62039c05525e2094c01a81db0112047c06682670706399c162907d02ea02340bc81bb052a01ca044c0a90242076c0444075806a3b9403a897d043641f2027c4690e56013c5c340a38e6e0602045c2170115027e02a8219043601e204bc097013a0a4c775409d806a264410d90e6812f04840648e4f040502260cb8088812b099c89d408d806a0b7480d408b858a44b2044c03500aa076c83e8075011225c40f294a8811300d416e88d680eb00d402a82dd058a3a7a028c03505be014202dc38505e20f6c13d8724806b016c32180352e1e0044a01405b806a0fb416c403580aa00d402d824d059a02e4733805f83820c8c07191be80b700d4005805b00aa076c02f807501c6022413980b30b36375c02e9097017254f404581370a26139c9164089806a017c03a80e30016076c044808c80eb01d473380cd00b6076c0cb4075806a002c0ed808d05b2020403a408d80aa076c16f820a80bf00d4005805b00aa076c02f80e30e16023413980b31bae4bb402e909726ca02e4a08953d09de1454916408d806a017c071800b03b60254044c2d9010219bc19180aa80bf00d400d8e670cb22a5a01ac05b00aa076c01a824d059a02e41c1838506460dfc13b8e54806b016c02a808900be03341c18385011a00d404b923b0e4a09ec888409785ba0b640e48096806b0234044805503b60bc475f803507de229a046c08900be033402a8323013a023402e944703061dac998409d819a0c8c1c18643237d02360ed808d1042314a02fc08900aa017c96383c480bf022402d805f00aa076c16e9111012e190c051409780aa076c04e405f80b60a24044805500be025c195801b152d025e02d828903b6022417883270062025c321809f014704c4088409f80aa017c02d92f10cd2504415c409783b6218c02d80bb0cb64234057963507de1632044c0550172016c0ed82890112025c3139578812f000402a81db0d760c7403c809705be11aa04bc06525da0ae4a088a9680b7076c04b80a50242016c00580b501020ab202dc0970242016c321809f012e04841c1805b0146015409c405b812e04840ed80a501620154888805a816b076c191808c814b015409080b5017e0294071929b0cdd02fe04b80b502420f6c08f824d03b6218c05d8643013d00d605f820d006902fe02a8a2481770b7c02a911110423c144c890fe816b02d400582d8816b025c09083db023e093402a81db10c60b7405a8821013b027410d8e62816b01547fe89911d4502c64df82f106aa02c40b880ef047600343aa40b1a8ae006caaf40af80aa475c782897121fd025e0448121012e399c07180850cdd025e0ed80551f92016a04ac1db0282015416882df00f2264487a407f80d2038a02ac055012a018c058828903b6025c057807d00fe0bbc7c3827f02b23c5a058c0cd00aa018c0ed807d00fe0bbc1328231057102be0998643015e018c0588509014252cc19a86688163018c09a8111019902be193828d065202840554097812e0252056c2c901530a2400b408985a21e5202cc19b0011015602c8089000201b418d805481130164090813503b6022403f807d01520cac66982f5015a09d43bb86a6815b01640ed80ab84ca0332054c0cd02420c9c13280a184ea0c1424340898142002c02c80cd024204cc0ed819705ba0b1404440a1826601640ed80a6812f04cc16c405980b20256036806b85a2015202cc1db078207041918329070a) (ReplayFast.packedGroup 6 0xc341c280050b52008400580e30006003400484d1077200b2004c01f004e00cc00d830d070a00142d480210016038c001800d00121294008400d805e06cc495900b01fa55dca8a80088007007c00d800500160084013800d0ed6000c00c805d06a200aa01bc92b1192402a00dc01f0066009c011801d0fc6002418f801a804f007c019802707060014010800b01c60c8c01c91bf1dc6017401b403987860012013c00100460074013807d002a00de1b5802a806b371c57d40339cce007a000c00100a500be000817c805b0004572402b8002060a013c00112f1008e00080b880430004939401f8002033200dc001162d005e000862a802300045e0400f80021892006c00117a500260008bd8800f000430d4003972e000600383c3000e002c0018087000e00043db807b0fc6070495e807f00d20efc2d48517047a019c4d1804a8007001c1e18007000201a4001828526aa098c0fe82cb139e00ca001c001000e01a41df801b002200aa000c007078600047338007000200249a5800f070a0a5c0fe800326aa0e0c4be83bf06460dfc0b283ef0b3a0fac0ec88651fbd00260048007077e25f4000808704ca020404a8cdc80130004003897d00be3b8a000c0070786000402e800712fa002447b82cb00024d540204009800e00049aa82cb001225f41868265010217ac268802280134d540494001800e19640038009269600340008327277e4bc4028806a8013001c4be800111ee0efc02188ec8003001c9df92f100020a140fe816c800325f41df8ee3008602cc00080090f61001e00f8e670042001400f87e3003a001c043803b002e00dc18f8311069630c42f48106804300140138021003e07043b880eb25da021c00b8ead25d60114131841707560f12013c005003e0704976929b008d008600f8021000a009c01f801d002e001c01d8707006e0afc160802d042600ba013c00502790086043801f8042001435d803526fa0084002801f004d00d60108005037e0194097813d04a2001c165809b006a00e402789b68073001c1a683c10071014697592a08047015c011401784ce005a01dc26701090046008803a809f065c011404380220f4a020c7650045005600a802280730044266403784ce524201ad451004500ce1438022805f0044847402d8022417a015c011212500a600890da8043006c00880050042053c09e8029004e098c394871302161a3407883930f7100a697580278022001484e8121004201e413281971e9600b4830802b00a1007e000831b0159006e18e8000803356fc05b8ee280270044774400580f6001400381330026006c0138777065200a4a15801f02a6006200fc329285625d43bb801f06460e1400382890e02056436a8487006e092c20680fb04b21562014c011000a001c009801b06460ca4099802700da3b8c1e980a10046047c00b823300c22732013c0111caa09940c189cd0652004401381031fee3cb41f78fec804f44e40be401b8782001200cc24902b2121a009c005025a033409a8121000e04fc00f8133014e0994148827504ee08c4079871f0026006c44b4013800e111402d8000800b01ec0098383000a01cc00c400580260ca400c8013004e010497583c5070a0e0c9df8323000a4bc409c80bd1f860ce4017806300521e4c31e84930a8100a601481a315320b849b682151d3d00be1c1838525d63f0c19c83c5051200d40f481e70a96153400791a5093a092200cc013065200cc0098027008200e44ba8019005e018c75f937b034900be0138039002625d400c804900820a24017803102a2020c1b38a83094a29fa01cc013064600cc1c280410072018c776866f0e4a0fb42ae822b078900e614480392b7e1dac05b8eed1f0d00e6008827f1d7e3bb445383ed009d00ce009832900260e141c18041277e0c8c00292f10066458c02a8063051209fc78b8f86806704e408b92f1277e3b8c495803902fe192cadf809104ee018c12080330822268a009c0410242033402c92eb002609c41e2804326fa4b44022854b00de562403889c280b3048402c806f8022010c07f8121019a0004020830d06560d7402b80490a9208bc3f287d510fa01bc32782e5054e17ac09187990ce20374aec908900b639a2037c30d0082048402b8049004e000426d95bf111a422436a806e8087010402193bf25e201ae00482d280870004020830d06564a549df92f10a9208bc3f4884900120d1c1ae81c503f6576484486790a3e2af2013c0270706010c0358073a6fe0a2404c406b8086009c1c2838300824bac6b783230652001405e8fc306fe074c3c980770052315c06e8309134639f406f821513bd010e01383290086009c6b7838300820c8c095806b00c601cc3cf96fb0da216541564073808219a4776869f08c901ae191828900d63b443c38823114d010e0138d6f070601049df8c150086018c02a869f22c61be4232405580220152021c289008601ae13f96fb1f0d010e00893bf182a0e0c021916300ab111475882c700a9010e1c18139022e4bc49df8c15070a0c0401c82770c95009e01380cd0242010403592eb00264df4968804504e20f142a580432b120984038c76d251d01ae01381210082010c02cc01b0ec9010e0668121061a015c02486f9280258c432785eb00860164abc405780020d7c1ae95dd043a19b45628a970b66)) (q (ReplayFast.packedGroup 3 0x841b4800d009201341bc803d0cb62bb2006c01f00060004002800b0042009400f80030002001473380e300160084191916900f60d9c1b480350013007c0018001000a00841b4800b1cce0d9c03d802515fd000600f800306ce001c00486910002008c00e831f00fa1f8c26180151511002600f800306ce001c0008023003a01f4019803106221f8c57f80151861001e1b48003803e00bc0018049054a006c00280210016002400b80070cae17a40144009803e013401e802a8007007c001800f00360e1400280010042399c00580e3000e009c00b95bf09a215443b5803709462e14ac880188007007c01380330036) (q (ReplayFast.packedGroup 1 0xd3c29284770025002e00f8003000200140058021004a007c00080051cce038c0058021064645a4004857f0ebe1472004c01f0012000c00080050016) (ReplayFast.packedGroup 0 0x18001000a0efc0108009000e002c024841106ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33200 : (runProg 6 (evenMask 217) (s33200,get4 s33200 0) p33200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h30 h38 h70 h76 h84 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33200 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7064,(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z4780 u84 84),(R Z7815 u118 118),(R Z964 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5492 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),Z6492,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3862,Z7215,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1168,(R Z5068 u84 84),Z1168,Z1168⟩,⟨Z2197,Z5747,Z2197,Z2197⟩,⟨(R u127 Z3050 127),(R Z6715 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4192 u84 84),Z7374,(R u26 Z465 26)⟩,⟨Z1387,(R Z5193 u84 84),Z1387,Z1387⟩,⟨Z2367,(R Z6031 u70 70),Z2367,Z2367⟩,⟨(R u63 Z3235 63),Z6845,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4506,Z7649,(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),Z5316,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2570 113),Z6171,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,(R Z6961 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,Z7109,(R u65 Z30 65)⟩,⟨(R Z996 u24 24),(R Z4806 u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5632 u106 106),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6566,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z262 38),Z3980,Z7237,(R u38 Z262 38)⟩,⟨(R u88 Z1232 88),Z5087,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2245,(R Z5841 u106 106),Z2245,Z2245⟩,⟨Z3093,Z6736,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),(R Z4250 u84 84),Z7465,(R u79 Z551 79)⟩,⟨Z1412,(R Z5218 u84 84),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6067 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z6878,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4547,Z7682,(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),Z5367,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6215 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R Z6981 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,Z7149,(R u65 Z64 65)⟩,⟨Z1065,Z4851,Z1065,Z1065⟩,⟨Z2109,(R Z5680 u106 106),Z2109,Z2109⟩,⟨(R u113 Z2946 113),Z6616,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4038,Z7271,(R u79 Z344 79)⟩,⟨(R u26 Z1291 26),Z5135,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2327,Z5861,Z2327,Z2327⟩,⟨Z3124,(R Z6762 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4304,Z7596,(R (R u76 Z617 76) u108 108)⟩,⟨(R Z1496 u94 94),(R (R Z5261 u84 84) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2511 49),(R Z6098 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4664 u106 106),Z7755,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5402 u106 106),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2679 100),Z6256,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3517,(R (R Z7011 u70 70) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,Z7176,(R u65 Z126 65)⟩,⟨(R u30 Z1096 30),Z4889,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2144,Z5730,Z2144,Z2144⟩,⟨Z2992,(R Z6679 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z4146,(R Z7305 u118 118),(R u1 Z415 1)⟩,⟨(R u30 (R u26 Z1307 26) 30),Z5171,(R u30 (R u26 Z1307 26) 30),(R u30 (R u26 Z1307 26) 30)⟩,⟨Z2351,Z5982,Z2351,Z2351⟩,⟨Z3175,Z6809,Z3175,Z3175⟩⟩,⟨⟨Z671,Z4362,Z7622,Z671⟩,⟨(R u30 Z1514 30),(R (R Z5296 u84 84) u106 106),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u113 Z2536 113),Z6136,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,(R Z6919 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z879 26),Z4728,(R Z7774 u118 118),(R u26 Z879 26)⟩,⟨(R u38 Z1930 38),Z5442,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2750 u118 118),Z6416,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3613,(R (R Z7034 u70 70) u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R Z7080 u118 118),(R u1 Z15 1)⟩,⟨Z969,Z4786,(R (R Z7835 u108 108) u118 118),Z969⟩,⟨(R u104 Z2009 104),Z5505,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2847 127),Z6540,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3868,Z7221,(R u1 Z211 1)⟩,⟨(R u88 Z1210 88),(R Z5072 u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2212,Z5751,Z2212,Z2212⟩,⟨(R u127 Z3061 127),(R Z6721 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4209 u84 84),(R Z7391 u108 108),(R u76 Z496 76)⟩,⟨Z1392,(R Z5200 u84 84),Z1392,Z1392⟩,⟨Z2384,(R Z6036 u70 70),Z2384,Z2384⟩,⟨(R u63 Z3241 63),Z6857,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4525 u106 106),(R Z7658 u118 118),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5341,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),Z6186,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3397,(R Z6967 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R Z7116 u118 118),Z35⟩,⟨Z1038,Z4810,Z1038,Z1038⟩,⟨Z2084,Z5640,Z2084,Z2084⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6572,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z300,Z3988,Z7253,Z300⟩,⟨(R u26 Z1236 26),Z5098,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5845 u106 106),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3101,(R Z6746 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z593 76),Z4270,(R Z7488 u118 118),(R u76 Z593 76)⟩,⟨(R u76 Z1439 76),(R (R Z5240 u84 84) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6079 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),Z6882,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z758,Z4552,Z7686,Z758⟩,⟨(R u100 Z1796 100),Z5371,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2647,Z6223,Z2647,Z2647⟩,⟨Z3467,(R (R Z6996 u70 70) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7161 u118 118),(R u65 Z71 65)⟩,⟨Z1074,Z4855,Z1074,Z1074⟩,⟨(R Z2130 u106 106),(R Z5691 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),(R Z6622 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,Z4046,(R Z7283 u108 108),Z354⟩,⟨(R u30 (R u26 Z1295 26) 30),(R Z5141 u106 106),(R u30 (R u26 Z1295 26) 30),(R u30 (R u26 Z1295 26) 30)⟩,⟨Z2338,Z5882,Z2338,Z2338⟩,⟨(R u63 Z3138 63),Z6767,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4312,Z7601,(R u15 Z630 15)⟩,⟨(R u30 Z1502 30),(R Z5265 u84 84),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u49 Z2524 49),Z6104,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),(R Z6904 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z811,Z4680,(R Z7760 u108 108),Z811⟩,⟨(R u38 Z1873 38),Z5408,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2687 100),Z6290,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3525,(R Z7015 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R Z7183 u108 108),(R u65 Z130 65)⟩,⟨Z1141,Z4895,Z1141,Z1141⟩,⟨Z2148,(R Z5734 u106 106),Z2148,Z2148⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6688 u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z429,(R Z4163 u106 106),(R Z7330 u118 118),Z429⟩,⟨Z1362,(R Z5175 u106 106),Z1362,Z1362⟩,⟨Z2355,Z5999,Z2355,Z2355⟩,⟨(R u30 Z3196 30),Z6814,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u30 Z688 30),Z4448,(R Z7626 u108 108),(R u30 Z688 30)⟩,⟨(R u30 (R u26 Z1518 26) 30),(R Z5301 u84 84),(R u30 (R u26 Z1518 26) 30),(R u30 (R u26 Z1518 26) 30)⟩,⟨Z2541,Z6148,Z2541,Z2541⟩,⟨Z3327,(R Z6928 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4756,(R Z7794 u118 118),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1934 38),Z5459,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2767 38),(R Z6432 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3618,Z7040,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,Z7099,(R u65 Z21 65)⟩,⟨Z978,Z4793,(R Z7843 u108 108),Z978⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5595,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2855,(R Z6552 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),Z3878,Z7226,(R u65 Z238 65)⟩,⟨(R u88 Z1217 88),Z5077,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2230,Z5823,Z2230,Z2230⟩,⟨Z3071,(R (R Z6726 u70 70) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z525 15),(R Z4234 u84 84),Z7396,(R u15 Z525 15)⟩,⟨(R u26 Z1396 26),(R Z5204 u84 84),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2397 u106 106),(R Z6044 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3249 127),(R Z6861 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4534,(R Z7665 u118 118),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5352,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z6196,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R Z6972 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,(R Z7132 u108 108),(R u1 Z39 1)⟩,⟨Z1051,Z4832,Z1051,Z1051⟩,⟨Z2093,Z5652,Z2093,Z2093⟩,⟨Z2912,Z6591,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z4006,Z7257,(R u15 Z309 15)⟩,⟨Z1280,Z5115,Z1280,Z1280⟩,⟨Z2295,(R Z5849 u106 106),Z2295,Z2295⟩,⟨Z3112,Z6751,Z3112,Z3112⟩⟩,⟨⟨(R u76 Z603 76),(R Z4286 u106 106),Z7577,(R u76 Z603 76)⟩,⟨(R u30 Z1455 30),(R Z5246 u84 84),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2477,(R (R Z6084 u70 70) u108 108),Z2477,Z2477⟩,⟨(R u63 Z3265 63),(R Z6888 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4638,Z7740,(R u15 Z766 15)⟩,⟨Z1808,Z5392,Z1808,Z1808⟩,⟨Z2660,Z6231,Z2660,Z2660⟩,⟨Z3495,(R Z7000 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R Z7166 u108 108),(R u1 Z92 1)⟩,⟨Z1082,Z4877,Z1082,Z1082⟩,⟨Z2135,Z5701,Z2135,Z2135⟩,⟨(R u26 Z2969 26),(R Z6655 u108 108),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4124 u84 84),Z7287,(R (R Z378 u24 24) u40 40)⟩,⟨(R u30 (R u26 Z1299 26) 30),Z5145,(R u30 (R u26 Z1299 26) 30),(R u30 (R u26 Z1299 26) 30)⟩,⟨Z2342,Z5959,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6775,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4328,(R Z7607 u108 108),(R u79 Z647 79)⟩,⟨(R u30 (R u26 Z1506 26) 30),(R Z5288 u84 84),(R u30 (R u26 Z1506 26) 30),(R u30 (R u26 Z1506 26) 30)⟩,⟨(R u113 Z2528 113),Z6117,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),(R Z6909 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4696,(R Z7764 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,Z5413,Z1912,Z1912⟩,⟨(R u49 Z2706 49),(R Z6343 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7026 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z153,Z3831,Z7187,Z153⟩,⟨(R Z1154 u24 24),Z4903,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2152,Z5739,Z2152,Z2152⟩,⟨Z3018,Z6700,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),Z4173,Z7340,(R u65 Z441 65)⟩,⟨Z1369,Z5181,Z1369,Z1369⟩,⟨(R u38 Z2359 38),Z6019,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3215,Z6820,Z3215,Z3215⟩⟩,⟨⟨Z704,Z4466,(R Z7630 u118 118),Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5306 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6156,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,(R Z6934 u70 70),Z3351,Z3351⟩⟩,⟨⟨Z922,Z4766,(R Z7806 u118 118),Z922⟩,⟨(R u38 Z1944 38),Z5463,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2775,Z6454,Z2775,Z2775⟩,⟨Z3633,Z7047,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,Z7104,(R u65 Z25 65)⟩,⟨Z985,Z4797,(R (R Z7848 u108 108) u118 118),Z985⟩,⟨(R u104 Z2065 104),Z5605,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2880 u40 40),Z6559,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u38 Z251 38),Z3883,(R Z7233 u108 108),(R u38 Z251 38)⟩,⟨(R u88 Z1228 88),Z5083,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2238 u108 108),Z5831,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3087,(R Z6730 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4242 u84 84),(R Z7421 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,(R Z5211 u84 84),Z1403,Z1403⟩,⟨Z2401,(R Z6054 u70 70),Z2401,Z2401⟩,⟨(R u127 Z3253 127),(R Z6874 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4540,(R Z7678 u108 108),(R u79 Z747 79)⟩,⟨Z1712,Z5360,Z1712,Z1712⟩,⟨(R u113 Z2623 113),Z6204,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3451,(R (R Z6977 u70 70) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,Z7136,(R u1 Z43 1)⟩,⟨Z1058,(R Z4842 u106 106),Z1058,Z1058⟩,⟨Z2104,Z5659,Z2104,Z2104⟩,⟨(R u49 Z2929 49),Z6600,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4028,(R Z7267 u108 108),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),Z5127,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2317,Z5853,Z2317,Z2317⟩,⟨(R Z3120 u108 108),Z6758,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4296,(R Z7592 u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1492,(R Z5255 u84 84),Z1492,Z1492⟩,⟨(R u104 Z2495 104),(R Z6092 u70 70),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3270 63),(R Z6895 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4652 u106 106),Z7745,(R u79 Z786 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5398 u106 106),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2671 u36 36),Z6244,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3505,(R Z7006 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,Z7171,(R u65 Z115 65)⟩,⟨Z1086,(R Z4885 u106 106),Z1086,Z1086⟩,⟨Z2140,(R Z5725 u106 106),Z2140,Z2140⟩,⟨(R u26 Z2980 26),(R Z6667 u118 118),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4138,Z7291,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u26 Z1303 26),Z5166,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2347,Z5964,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6790,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4344 u106 106),(R Z7618 u108 108),(R u79 Z658 79)⟩,⟨(R u30 Z1510 30),(R (R Z5292 u84 84) u106 106),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2532 113),Z6130,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R Z6914 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4712,(R Z7768 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),Z5417,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),Z6409,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R (R Z7030 u70 70) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3847,(R Z7197 u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1161 88),(R Z5061 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2156,Z5743,Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R Z6711 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4184,Z7358,(R u65 Z450 65)⟩,⟨Z1376,Z5188,Z1376,Z1376⟩,⟨(R u38 Z2363 38),Z6026,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6827 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z720 u94 94),Z4492,Z7644,(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5310 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6163 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R Z6943 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z941,(R Z4771 u84 84),(R Z7811 u108 108),Z941⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5488 u106 106),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u63 Z2814 63),Z6482,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,Z7052,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7065,(R u1 Z8 1)⟩,⟨(R Z965 u84 84),(R Z4781 u84 84),Z7816,(R Z965 u84 84)⟩,⟨(R u104 Z2004 104),(R Z5493 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3863,Z7217,(R u1 Z199 1)⟩,⟨Z1171,(R Z5069 u84 84),Z1171,Z1171⟩,⟨Z2198,Z5748,Z2198,Z2198⟩,⟨(R u127 Z3051 127),(R Z6716 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4194 u84 84),(R Z7375 u118 118),(R u26 Z478 26)⟩,⟨Z1388,(R Z5195 u84 84),Z1388,Z1388⟩,⟨(R u38 Z2368 38),(R Z6032 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3237 63),(R Z6846 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4510,(R Z7650 u118 118),(R u15 Z728 15)⟩,⟨(R u88 Z1649 88),(R Z5320 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2571 113),Z6172,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3393,(R Z6963 u70 70),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,Z7112,(R u65 Z31 65)⟩,⟨Z1023,Z4807,Z1023,Z1023⟩,⟨(R u104 Z2076 104),(R Z5635 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6567,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z263 38),(R Z3982 u84 84),Z7249,(R u38 Z263 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5089,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2248,(R Z5842 u106 106),Z2248,Z2248⟩,⟨Z3094,Z6738,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z555 79),Z4254,(R Z7466 u118 118),(R u79 Z555 79)⟩,⟨(R u76 Z1426 76),(R Z5220 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6068 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6879 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4548,(R Z7683 u118 118),(R u79 Z752 79)⟩,⟨(R Z1787 u36 36),Z5368,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6216 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z6992 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R Z7150 u118 118),(R u65 Z65 65)⟩,⟨Z1070,(R Z4852 u106 106),Z1070,Z1070⟩,⟨Z2122,(R Z5688 u106 106),Z2122,Z2122⟩,⟨(R u113 Z2947 113),Z6618,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4040,(R Z7278 u108 108),(R u79 Z346 79)⟩,⟨(R u26 Z1292 26),Z5136,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2328,Z5865,Z2328,Z2328⟩,⟨(R u63 Z3127 63),Z6763,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,Z4306,Z7597,Z618⟩,⟨(R Z1497 u94 94),(R Z5262 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2513 49),(R Z6099 u70 70),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3291 127),(R Z6900 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4668 u106 106),(R Z7757 u118 118),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5404,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2681 100),Z6260,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3519,(R Z7012 u70 70),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,Z7178,(R u65 Z127 65)⟩,⟨(R u88 Z1103 88),Z4890,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2145,Z5731,Z2145,Z2145⟩,⟨Z3002,(R (R Z6682 u108 108) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z421 1),Z4148,Z7322,(R u1 Z421 1)⟩,⟨(R u26 Z1308 26),(R Z5172 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2352,Z5991,Z2352,Z2352⟩,⟨Z3177,Z6810,Z3177,Z3177⟩⟩,⟨⟨(R u30 Z679 30),Z4366,(R Z7623 u108 108),(R u30 Z679 30)⟩,⟨(R u30 Z1515 30),(R (R Z5297 u84 84) u106 106),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z6920 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u26 Z881 26),(R Z4751 u84 84),Z7775,(R u26 Z881 26)⟩,⟨(R u38 Z1931 38),Z5450,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2755,Z6428,Z2755,Z2755⟩,⟨Z3614,(R Z7035 u70 70),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z7095,(R u1 Z18 1)⟩,⟨Z972,Z4788,(R Z7836 u108 108),Z972⟩,⟨(R u104 Z2010 104),Z5506,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2849 127),Z6547,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3871,(R Z7222 u108 108),(R u65 Z232 65)⟩,⟨(R u88 Z1211 88),Z5073,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2214,Z5752,Z2214,Z2214⟩,⟨(R u127 Z3062 127),(R Z6722 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4210 u84 84),Z7392,(R (R Z510 u90 90) u106 106)⟩,⟨Z1393,(R (R Z5201 u84 84) u106 106),Z1393,Z1393⟩,⟨Z2390,(R Z6040 u70 70),Z2390,Z2390⟩,⟨(R u63 Z3244 63),(R Z6858 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4527 u106 106),(R Z7662 u108 108),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5345 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2593 u118 118),Z6188,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3399,(R Z6968 u70 70),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,Z7117,(R u1 Z36 1)⟩,⟨Z1044,Z4811,Z1044,Z1044⟩,⟨Z2086,Z5648,Z2086,Z2086⟩,⟨(R u88 Z2903 88),Z6579,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3998,Z7254,(R u15 Z302 15)⟩,⟨(R u26 Z1238 26),Z5099,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5846 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3106,Z6747,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z594 76),Z4272,Z7568,(R u76 Z594 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5243 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,(R Z6080 u70 70),Z2454,Z2454⟩,⟨(R u127 Z3262 127),(R Z6883 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4624 u106 106),(R Z7687 u118 118),(R u15 Z760 15)⟩,⟨(R u100 Z1798 100),Z5372,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2652,(R Z6227 u118 118),Z2652,Z2652⟩,⟨Z3488,(R Z6997 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3763,Z7162,(R Z87 u70 70)⟩,⟨Z1075,Z4856,Z1075,Z1075⟩,⟨(R Z2131 u106 106),(R Z5692 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),(R Z6623 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,Z4048,(R Z7284 u108 108),Z364⟩,⟨(R u26 Z1296 26),Z5142,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2339,Z5886,Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z6769,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4318,Z7602,(R u15 Z634 15)⟩,⟨(R u30 Z1503 30),(R Z5266 u84 84),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2525 113),Z6106,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),(R Z6905 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4684,(R (R Z7761 u108 108) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1880 38),Z5409,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u100 Z2690 100),Z6292,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3536,(R (R Z7022 u70 70) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3828,Z7184,Z139⟩,⟨Z1142,Z4896,Z1142,Z1142⟩,⟨Z2149,(R Z5735 u106 106),Z2149,Z2149⟩,⟨(R (R Z3015 u90 90) u106 106),Z6691,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4164 u106 106),Z7331,(R u65 Z434 65)⟩,⟨Z1363,(R Z5176 u106 106),Z1363,Z1363⟩,⟨(R u38 Z2356 38),Z6007,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u30 Z3197 30),Z6815,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u30 Z690 30),Z4450,Z7627,(R u30 Z690 30)⟩,⟨(R u30 (R u26 Z1519 26) 30),(R Z5303 u84 84),(R u30 (R u26 Z1519 26) 30),(R u30 (R u26 Z1519 26) 30)⟩,⟨(R u49 Z2542 49),(R Z6150 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z6929 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4757,(R Z7796 u118 118),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1941 38),Z5460,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2768,(R Z6443 u118 118),Z2768,Z2768⟩,⟨Z3619,Z7041,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,Z7101,(R u65 Z22 65)⟩,⟨Z979,Z4794,(R (R Z7844 u108 108) u118 118),Z979⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5597,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2859,Z6555,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z3880,Z7228,(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),Z5080,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2235,Z5824,Z2235,Z2235⟩,⟨Z3079,(R Z6727 u70 70),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z529 15),(R Z4237 u84 84),(R Z7397 u118 118),(R u15 Z529 15)⟩,⟨(R u26 Z1398 26),(R Z5205 u84 84),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2398 u102 102),(R Z6050 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3250 127),Z6862,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4536,(R Z7673 u108 108),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5356 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6199,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z6973 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,Z7133,(R u1 Z40 1)⟩,⟨Z1052,Z4833,Z1052,Z1052⟩,⟨Z2095,Z5655,Z2095,Z2095⟩,⟨(R u49 Z2920 49),(R Z6595 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4008,(R Z7263 u118 118),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),Z5116,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2300,(R Z5850 u106 106),Z2300,Z2300⟩,⟨Z3115,Z6752,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z605 76),(R Z4288 u106 106),Z7588,(R u76 Z605 76)⟩,⟨(R u30 Z1456 30),(R Z5247 u84 84),(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R Z2478 u40 40),(R Z6087 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),(R Z6889 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4640,Z7742,(R u15 Z767 15)⟩,⟨Z1810,Z5394,Z1810,Z1810⟩,⟨Z2665,Z6232,Z2665,Z2665⟩,⟨Z3496,(R Z7001 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R Z7168 u118 118),(R u1 Z101 1)⟩,⟨Z1083,Z4878,Z1083,Z1083⟩,⟨Z2137,Z5703,Z2137,Z2137⟩,⟨Z2971,(R Z6656 u108 108),Z2971,Z2971⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4126,(R Z7288 u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨(R u30 (R u26 Z1300 26) 30),Z5146,(R u30 (R u26 Z1300 26) 30),(R u30 (R u26 Z1300 26) 30)⟩,⟨Z2343,Z5960,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z6776,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4341 u106 106),Z7609,(R u79 Z648 79)⟩,⟨(R u30 (R u26 Z1507 26) 30),(R Z5289 u84 84),(R u30 (R u26 Z1507 26) 30),(R u30 (R u26 Z1507 26) 30)⟩,⟨(R u113 Z2529 113),Z6119,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),(R Z6911 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4698,Z7765,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1917,Z5414,Z1917,Z1917⟩,⟨(R u49 Z2707 49),(R Z6344 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,(R (R Z7027 u70 70) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3832,Z7190,(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1156 88),(R Z5057 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2153,Z5740,Z2153,Z2153⟩,⟨(R u63 Z3024 63),(R Z6703 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R Z7341 u118 118),(R u65 Z446 65)⟩,⟨Z1370,Z5183,Z1370,Z1370⟩,⟨Z2360,(R Z6022 u118 118),Z2360,Z2360⟩,⟨(R Z3224 u118 118),(R Z6824 u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z710,Z4470,Z7631,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5307 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6159,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z6936 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z925,Z4767,Z7807,Z925⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5481 u106 106),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2806,Z6455,Z2806,Z2806⟩,⟨Z3637,(R Z7048 u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R Z7105 u118 118),(R u65 Z27 65)⟩,⟨Z986,Z4798,(R Z7849 u118 118),Z986⟩,⟨(R u104 Z2066 104),Z5606,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2881 u24 24),Z6560,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z258,Z3884,Z7234,Z258⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5084,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2240 u108 108),Z5836,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3088,Z6731,Z3088,Z3088⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4245 u84 84),(R Z7429 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1405 26),(R Z5214 u84 84),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6055 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6875 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4542,(R Z7679 u108 108),(R u79 Z748 79)⟩,⟨(R Z1736 u36 36),Z5361,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2624 113),Z6211,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3452,(R Z6978 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7141,(R u1 Z44 1)⟩,⟨Z1059,Z4844,Z1059,Z1059⟩,⟨Z2105,Z5660,Z2105,Z2105⟩,⟨(R u49 Z2932 49),Z6608,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4030,Z7268,(R u79 Z340 79)⟩,⟨Z1287,(R Z5131 u106 106),Z1287,Z1287⟩,⟨Z2318,Z5857,Z2318,Z2318⟩,⟨(R Z3121 u108 108),(R Z6759 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4298,Z7593,(R (R u76 Z614 76) u108 108)⟩,⟨Z1493,(R Z5256 u84 84),Z1493,Z1493⟩,⟨(R Z2503 u108 108),(R (R Z6094 u70 70) u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3271 63),(R (R Z6896 u70 70) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4656 u106 106),(R Z7746 u118 118),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5399 u106 106),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2672 u36 36),Z6246,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3506,(R (R Z7007 u70 70) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R Z7172 u118 118),(R u65 Z116 65)⟩,⟨(R u30 Z1093 30),(R Z4886 u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2141,Z5727,Z2141,Z2141⟩,⟨(R u26 Z2981 26),(R Z6668 u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4142,(R Z7292 u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u26 Z1304 26),Z5167,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2348,Z5968,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R Z6791 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4348,Z7619,(R u79 Z659 79)⟩,⟨(R u30 (R u26 Z1511 26) 30),(R (R Z5293 u84 84) u106 106),(R u30 (R u26 Z1511 26) 30),(R u30 (R u26 Z1511 26) 30)⟩,⟨(R u113 Z2533 113),Z6131,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,(R (R Z6915 u70 70) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z864,Z4716,(R Z7771 u108 108),Z864⟩,⟨(R Z1922 u102 102),(R Z5436 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),Z6410,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3577,(R Z7031 u70 70),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3854,Z7199,(R u76 Z172 76)⟩,⟨(R u88 Z1162 88),(R Z5062 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2159,Z5744,Z2159,Z2159⟩,⟨(R u63 Z3037 63),(R Z6712 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4186,Z7359,(R u65 Z452 65)⟩,⟨Z1381,Z5189,Z1381,Z1381⟩,⟨Z2364,Z6027,Z2364,Z2364⟩,⟨(R (R Z3229 u94 94) u118 118),Z6828,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4498,Z7646,(R (R Z721 u70 70) u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5311 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6164 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R (R Z6944 u70 70) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z960,(R Z4773 u84 84),Z7812,Z960⟩,⟨Z1977,(R Z5489 u106 106),Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R Z6486 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,Z7055,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R Z7066 u118 118),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R Z4782 u84 84),(R Z7817 u118 118),(R Z966 u84 84)⟩,⟨(R u104 Z2006 104),Z5503,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),Z6536,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3864,Z7218,(R u1 Z200 1)⟩,⟨Z1174,(R Z5070 u84 84),Z1174,Z1174⟩,⟨Z2210,Z5749,Z2210,Z2210⟩,⟨(R u127 Z3056 127),(R Z6718 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4201 u84 84),(R Z7388 u108 108),(R Z481 u12 12)⟩,⟨Z1389,(R Z5196 u84 84),Z1389,Z1389⟩,⟨Z2377,(R Z6034 u70 70),Z2377,Z2377⟩,⟨(R u63 Z3238 63),Z6847,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4522,Z7651,(R u15 Z731 15)⟩,⟨(R u88 Z1650 88),Z5321,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2575 113),Z6176,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,(R Z6965 u70 70),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R Z7113 u108 108),(R u65 Z32 65)⟩,⟨Z1025,Z4808,Z1025,Z1025⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5636 u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2891 104),Z6568,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u38 Z267 38),(R Z3984 u84 84),Z7251,(R u38 Z267 38)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5091,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2254,(R Z5843 u106 106),Z2254,Z2254⟩,⟨Z3096,Z6744,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z556 79),Z4262,(R (R Z7481 u108 108) u118 118),(R u79 Z556 79)⟩,⟨Z1427,(R Z5221 u84 84),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6070 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z6880,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4549,Z7684,(R u79 Z753 79)⟩,⟨(R Z1788 u36 36),Z5369,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),Z6219,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R Z6993 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R Z7158 u108 108),(R u65 Z69 65)⟩,⟨Z1071,Z4853,Z1071,Z1071⟩,⟨Z2125,(R Z5689 u106 106),Z2125,Z2125⟩,⟨(R u113 Z2952 113),Z6619,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,Z4042,Z7280,Z349⟩,⟨(R u30 (R u26 Z1293 26) 30),Z5137,(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2329,Z5869,Z2329,Z2329⟩,⟨(R u63 Z3128 63),Z6764,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4308,Z7599,(R u15 Z621 15)⟩,⟨Z1499,(R Z5263 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2515 49),(R Z6100 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z6901 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4672 u106 106),Z7758,(R u79 Z792 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5405,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2684,Z6264,Z2684,Z2684⟩,⟨Z3521,(R Z7013 u70 70),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,Z7180,(R u65 Z128 65)⟩,⟨(R (R (R Z1127 u70 70) u94 94) u118 118),Z4892,(R (R (R Z1127 u70 70) u94 94) u118 118),(R (R (R Z1127 u70 70) u94 94) u118 118)⟩,⟨Z2146,(R Z5732 u106 106),Z2146,Z2146⟩,⟨(R Z3012 u106 106),(R (R Z6683 u108 108) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4160,Z7324,(R u1 Z424 1)⟩,⟨(R u26 Z1312 26),(R Z5173 u106 106),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u38 Z2353 38),Z5992,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u30 Z3186 30),Z6812,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨Z682,Z4422,(R Z7624 u108 108),Z682⟩,⟨(R u30 Z1516 30),(R Z5299 u84 84),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2538 113),Z6140,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R Z6922 u70 70),Z3325,Z3325⟩⟩,⟨⟨Z887,Z4752,(R Z7787 u108 108),Z887⟩,⟨(R u38 Z1932 38),Z5453,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2764,(R Z6430 u108 108),Z2764,Z2764⟩,⟨Z3616,(R (R Z7036 u70 70) u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,Z7097,(R u65 Z19 65)⟩,⟨Z973,Z4791,Z7839,Z973⟩,⟨(R u104 Z2013 104),Z5507,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2850 127),Z6548,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,Z7223,(R u65 Z233 65)⟩,⟨(R u88 Z1212 88),Z5075,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2215,(R Z5819 u106 106),Z2215,Z2215⟩,⟨(R u127 Z3063 127),(R Z6723 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4211 u84 84),Z7394,Z512⟩,⟨Z1394,(R Z5202 u84 84),Z1394,Z1394⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6042 u70 70),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),Z6859,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4528 u106 106),Z7663,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5349,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z6194,Z2594,Z2594⟩,⟨Z3403,(R (R Z6969 u70 70) u118 118),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,Z7129,(R u1 Z37 1)⟩,⟨Z1046,Z4812,Z1046,Z1046⟩,⟨Z2089,Z5650,Z2089,Z2089⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6583 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z305 15),Z4002,(R Z7255 u118 118),(R u15 Z305 15)⟩,⟨Z1273,Z5100,Z1273,Z1273⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5847 u106 106),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3108,Z6748,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z599 76),Z4282,Z7575,(R u76 Z599 76)⟩,⟨Z1447,(R Z5244 u84 84),Z1447,Z1447⟩,⟨(R Z2475 u40 40),(R (R Z6082 u70 70) u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3263 127),(R Z6884 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4628,Z7733,(R u15 Z761 15)⟩,⟨(R u100 Z1799 100),(R Z5390 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2654,(R Z6228 u118 118),Z2654,Z2654⟩,⟨Z3489,(R Z6998 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7163 u108 108),Z88⟩,⟨Z1076,Z4857,Z1076,Z1076⟩,⟨(R Z2133 u106 106),Z5695,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6624 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4122 u84 84),(R (R Z7285 u108 108) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1297 26),Z5143,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2340,(R Z5955 u70 70),Z2340,Z2340⟩,⟨Z3149,Z6771,Z3149,Z3149⟩⟩,⟨⟨(R u79 Z645 79),Z4322,Z7604,(R u79 Z645 79)⟩,⟨(R u30 Z1504 30),(R Z5267 u84 84),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2526 113),Z6108,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R Z6907 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4688,(R Z7762 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,Z5411,Z1897,Z1897⟩,⟨(R Z2695 u84 84),Z6311,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3539,(R Z7024 u70 70),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z7185,Z141⟩,⟨(R Z1151 u24 24),Z4899,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2150,(R Z5736 u106 106),Z2150,Z2150⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6695 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4168,Z7333,(R u65 Z437 65)⟩,⟨Z1364,(R Z5177 u106 106),Z1364,Z1364⟩,⟨(R u38 Z2357 38),(R Z6011 u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3198,Z6817,Z3198,Z3198⟩⟩,⟨⟨(R u30 Z691 30),Z4454,(R Z7628 u118 118),(R u30 Z691 30)⟩,⟨(R u30 Z1520 30),(R Z5304 u84 84),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2543 49),(R Z6151 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3335,(R (R Z6930 u70 70) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R Z915 u90 90),(R Z4761 u106 106),(R Z7803 u108 108),(R Z915 u90 90)⟩,⟨(R u38 Z1942 38),Z5461,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2769 38),(R Z6444 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3620,Z7043,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7102 u108 108),(R u65 Z23 65)⟩,⟨Z980,Z4795,(R Z7845 u108 108),Z980⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5601 u106 106),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2860,Z6556,Z2860,Z2860⟩⟩,⟨⟨(R Z244 u70 70),Z3881,Z7229,(R Z244 u70 70)⟩,⟨(R u88 Z1222 88),(R Z5081 u106 106),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2236 u108 108),Z5828,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3085,(R Z6728 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z531 15),(R Z4238 u84 84),Z7413,(R u15 Z531 15)⟩,⟨Z1399,(R Z5206 u84 84),Z1399,Z1399⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6051 u70 70),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),(R Z6869 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4537,(R Z7676 u118 118),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5358,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),Z6200,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,(R Z6974 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,Z7134,(R u1 Z41 1)⟩,⟨Z1053,Z4836,Z1053,Z1053⟩,⟨Z2099,(R Z5656 u106 106),Z2099,Z2099⟩,⟨(R u49 Z2921 49),(R Z6596 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4020,Z7264,(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R Z5120 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2303,(R Z5851 u106 106),Z2303,Z2303⟩,⟨(R Z3118 u108 108),Z6754,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z608 76),Z4292,Z7589,(R u76 Z608 76)⟩,⟨Z1490,(R (R Z5251 u84 84) u106 106),Z1490,Z1490⟩,⟨(R Z2479 u40 40),(R Z6088 u70 70),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3267 63),(R Z6891 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4648,(R Z7743 u108 108),(R u15 Z768 15)⟩,⟨Z1817,Z5396,Z1817,Z1817⟩,⟨(R Z2668 u36 36),Z6242,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,(R (R Z7004 u70 70) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,Z7169,(R u1 Z103 1)⟩,⟨(R u30 Z1084 30),(R Z4883 u106 106),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2138,Z5704,Z2138,Z2138⟩,⟨Z2977,Z6660,Z2977,Z2977⟩⟩,⟨⟨(R u104 Z386 104),Z4128,Z7289,(R u104 Z386 104)⟩,⟨(R u30 (R u26 Z1301 26) 30),Z5147,(R u30 (R u26 Z1301 26) 30),(R u30 (R u26 Z1301 26) 30)⟩,⟨Z2344,Z5962,Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R Z6777 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4342 u106 106),(R Z7610 u118 118),(R u79 Z656 79)⟩,⟨(R u30 Z1508 30),(R Z5290 u84 84),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2530 113),Z6120,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3316,(R (R Z6912 u70 70) u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4700,(R Z7766 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),Z5415,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2717 49),Z6348,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3566,(R (R Z7028 u70 70) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3842,Z7192,(R Z164 u36 36)⟩,⟨(R u88 Z1158 88),(R Z5058 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2154,Z5741,Z2154,Z2154⟩,⟨(R u63 Z3025 63),(R Z6704 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4178,Z7342,(R u65 Z447 65)⟩,⟨Z1371,Z5186,Z1371,Z1371⟩,⟨Z2361,(R Z6023 u118 118),Z2361,Z2361⟩,⟨(R (R Z3225 u94 94) u118 118),Z6825,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4472,(R Z7632 u118 118),(R (R Z718 u70 70) u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5308 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6161 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,(R Z6940 u70 70),Z3353,Z3353⟩⟩,⟨⟨Z926,(R Z4768 u84 84),(R Z7809 u108 108),Z926⟩,⟨(R (R u38 Z1946 38) u40 40),Z5486,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u63 Z2808 63),Z6456,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3639,Z7050,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3699,Z7106,(R u65 Z28 65)⟩,⟨Z990,Z4800,Z7850,Z990⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5607,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6563 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z260 38),Z3886,Z7235,(R u38 Z260 38)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5085,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2241,Z5837,Z2241,Z2241⟩,⟨Z3091,Z6732,Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4246 u84 84),(R Z7432 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1407 26),(R (R Z5215 u84 84) u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6056 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z6876 u108 108) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4544,(R (R Z7680 u108 108) u118 118),(R u79 Z749 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5362,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2632 113),Z6212,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,(R Z6979 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7143 u118 118),(R u1 Z45 1)⟩,⟨Z1063,Z4847,Z1063,Z1063⟩,⟨Z2107,Z5661,Z2107,Z2107⟩,⟨(R u113 Z2940 113),(R Z6611 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4032,Z7269,(R u79 Z341 79)⟩,⟨(R u30 (R u26 Z1289 26) 30),Z5132,(R u30 (R u26 Z1289 26) 30),(R u30 (R u26 Z1289 26) 30)⟩,⟨Z2319,Z5859,Z2319,Z2319⟩,⟨(R Z3122 u108 108),Z6760,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4300,Z7594,(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1494 u94 94),(R Z5257 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2509 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R Z6897 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4660 u106 106),Z7747,(R u79 Z788 79)⟩,⟨(R u100 Z1854 100),(R Z5400 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2673 u36 36),Z6248,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3508,(R Z7008 u70 70),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,Z7173,(R u65 Z117 65)⟩,⟨(R u30 Z1094 30),(R Z4887 u106 106),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2142,Z5728,Z2142,Z2142⟩,⟨(R u26 Z2984 26),Z6672,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z406,Z4144,Z7294,Z406⟩,⟨(R u30 (R u26 Z1305 26) 30),Z5168,(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2349,Z5978,Z2349,Z2349⟩,⟨(R u127 Z3165 127),Z6806,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4356,Z7620,(R u79 Z660 79)⟩,⟨(R u30 (R u26 Z1512 26) 30),(R (R Z5294 u84 84) u106 106),(R u30 (R u26 Z1512 26) 30),(R u30 (R u26 Z1512 26) 30)⟩,⟨(R u113 Z2534 113),Z6132,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R Z6916 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u26 Z875 26),Z4720,Z7772,(R u26 Z875 26)⟩,⟨Z1923,Z5439,Z1923,Z1923⟩,⟨(R u113 Z2744 113),Z6411,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3578,(R (R Z7032 u70 70) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3860,(R Z7200 u118 118),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 Z1165 88),(R Z5065 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2189,Z5745,Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R Z6713 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,Z4188,(R Z7360 u118 118),Z455⟩,⟨Z1382,Z5191,Z1382,Z1382⟩,⟨(R u38 Z2365 38),Z6028,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3232 63),Z6840,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4500,(R Z7647 u108 108),(R (R Z722 u70 70) u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5312 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6168,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,(R Z6945 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z961,(R (R Z4777 u84 84) u106 106),(R Z7813 u118 118),Z961⟩,⟨(R Z1998 u40 40),(R Z5490 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2826 63),(R Z6488 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,Z7058,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3668,Z7069,(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R Z4783 u84 84),(R Z7833 u108 108),(R Z967 u84 84)⟩,⟨(R u104 Z2007 104),Z5504,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2846 127),Z6539,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3866,Z7219,(R u1 Z201 1)⟩,⟨Z1181,(R Z5071 u84 84),Z1181,Z1181⟩,⟨Z2211,Z5750,Z2211,Z2211⟩,⟨(R u127 Z3057 127),(R Z6719 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4206 u84 84),(R Z7389 u108 108),(R u76 Z486 76)⟩,⟨Z1390,(R Z5197 u84 84),Z1390,Z1390⟩,⟨Z2378,(R Z6035 u70 70),Z2378,Z2378⟩,⟨(R u63 Z3239 63),Z6848,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4524,(R Z7655 u108 108),(R u15 Z732 15)⟩,⟨(R Z1655 u94 94),Z5340,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2576 113),Z6184,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3395,(R (R Z6966 u70 70) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7115,(R u65 Z34 65)⟩,⟨Z1037,Z4809,Z1037,Z1037⟩,⟨Z2083,(R Z5637 u106 106),Z2083,Z2083⟩,⟨(R u88 Z2892 88),Z6571,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z268,Z3986,(R Z7252 u108 108),Z268⟩,⟨Z1235,(R Z5095 u106 106),Z1235,Z1235⟩,⟨(R Z2263 u36 36),(R Z5844 u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3099,Z6745,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z557 79),Z4266,(R Z7486 u118 118),(R u79 Z557 79)⟩,⟨(R u76 Z1430 76),(R Z5236 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6071 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6881 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4550,(R Z7685 u118 118),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),Z5370,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,Z6222,Z2645,Z2645⟩,⟨Z3465,(R Z6995 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7159,(R u65 Z70 65)⟩,⟨Z1072,Z4854,Z1072,Z1072⟩,⟨Z2128,(R Z5690 u106 106),Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z6620,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,Z4044,Z7282,Z353⟩,⟨(R u30 (R u26 Z1294 26) 30),Z5140,(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2330,Z5872,Z2330,Z2330⟩,⟨(R u63 Z3136 63),Z6766,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4310,(R Z7600 u108 108),(R u15 Z622 15)⟩,⟨(R u30 (R u26 Z1501 26) 30),(R Z5264 u84 84),(R u30 (R u26 Z1501 26) 30),(R u30 (R u26 Z1501 26) 30)⟩,⟨(R u49 Z2522 49),Z6103,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3293 127),(R Z6902 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4676,(R Z7759 u108 108),(R u79 Z794 79)⟩,⟨Z1871,Z5406,Z1871,Z1871⟩,⟨(R u100 Z2685 100),(R Z6288 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3524,(R (R Z7014 u70 70) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,Z7182,(R u65 Z129 65)⟩,⟨Z1129,Z4894,Z1129,Z1129⟩,⟨Z2147,(R Z5733 u106 106),Z2147,Z2147⟩,⟨(R Z3013 u90 90),(R Z6686 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4161 u106 106),Z7329,(R u1 Z426 1)⟩,⟨Z1341,(R Z5174 u106 106),Z1341,Z1341⟩,⟨Z2354,Z5996,Z2354,Z2354⟩,⟨(R u30 Z3195 30),(R Z6813 u108 108),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u30 Z685 30),Z4428,(R (R Z7625 u108 108) u118 118),(R u30 Z685 30)⟩,⟨(R u30 (R u26 Z1517 26) 30),(R Z5300 u84 84),(R u30 (R u26 Z1517 26) 30),(R u30 (R u26 Z1517 26) 30)⟩,⟨(R u113 Z2540 113),Z6147,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,(R Z6924 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4753,(R (R Z7789 u108 108) u118 118),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1933 38),(R Z5457 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2765 38),(R Z6431 u108 108),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3617,Z7037,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7098,(R u65 Z20 65)⟩,⟨Z974,(R Z4792 u106 106),(R Z7842 u118 118),Z974⟩,⟨Z2029,Z5508,Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R Z6551 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,Z7224,(R u65 Z237 65)⟩,⟨(R u88 Z1216 88),Z5076,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2229,(R Z5822 u106 106),Z2229,Z2229⟩,⟨Z3068,(R Z6725 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z524 15),(R Z4212 u84 84),(R Z7395 u118 118),(R u15 Z524 15)⟩,⟨(R u26 Z1395 26),(R Z5203 u84 84),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6043 u70 70),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),Z6860,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4532,Z7664,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5350,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6195,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3405,(R Z6970 u70 70),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,Z7131,(R u1 Z38 1)⟩,⟨Z1048,Z4827,Z1048,Z1048⟩,⟨Z2090,Z5651,Z2090,Z2090⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6587,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4004,Z7256,(R u15 Z308 15)⟩,⟨Z1274,Z5101,Z1274,Z1274⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5848 u106 106),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3110,Z6749,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z602 76),Z4284,(R Z7576 u118 118),(R u76 Z602 76)⟩,⟨(R u30 Z1452 30),(R Z5245 u84 84),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R Z2476 u40 40),(R (R Z6083 u70 70) u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3264,(R Z6885 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z762 15),Z4636,(R Z7739 u118 118),(R u15 Z762 15)⟩,⟨(R u100 Z1800 100),Z5391,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2658,Z6230,Z2658,Z2658⟩,⟨Z3493,(R (R Z6999 u70 70) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R (R Z7165 u108 108) u118 118),(R u1 Z91 1)⟩,⟨(R u30 Z1081 30),Z4858,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2134 u106 106),Z5698,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2965,Z6628,Z2965,Z2965⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4123 u84 84),(R Z7286 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1298 26),Z5144,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2341,(R Z5956 u70 70),Z2341,Z2341⟩,⟨(R u127 Z3151 127),(R Z6774 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4326,Z7606,(R u79 Z646 79)⟩,⟨(R u30 (R u26 Z1505 26) 30),(R (R Z5285 u84 84) u106 106),(R u30 (R u26 Z1505 26) 30),(R u30 (R u26 Z1505 26) 30)⟩,⟨(R u113 Z2527 113),Z6112,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),(R Z6908 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4692,Z7763,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,Z5412,Z1911,Z1911⟩,⟨Z2700,Z6312,Z2700,Z2700⟩,⟨Z3540,(R (R Z7025 u70 70) u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z147,Z3830,(R Z7186 u118 118),Z147⟩,⟨(R Z1153 u24 24),Z4900,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2151,(R Z5737 u106 106),Z2151,Z2151⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6696 u118 118),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R Z7338 u108 108),(R u65 Z440 65)⟩,⟨Z1366,Z5179,Z1366,Z1366⟩,⟨Z2358,Z6015,Z2358,Z2358⟩,⟨Z3209,Z6819,Z3209,Z3209⟩⟩,⟨⟨Z693,Z4458,Z7629,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5305 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6152 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3341,(R Z6931 u70 70),Z3341,Z3341⟩⟩,⟨⟨Z917,Z4764,Z7805,Z917⟩,⟨(R u38 Z1943 38),Z5462,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2773 38),Z6448,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3632,Z7045,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7103,(R u65 Z24 65)⟩,⟨Z984,Z4796,(R (R Z7846 u108 108) u118 118),Z984⟩,⟨(R u104 Z2064 104),Z5604,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2870,Z6558,Z2870,Z2870⟩⟩,⟨⟨Z249,Z3882,Z7232,Z249⟩,⟨(R u88 Z1223 88),Z5082,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R Z2237 u108 108),Z5829,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,(R (R Z6729 u70 70) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4239 u84 84),(R Z7418 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,(R Z5207 u84 84),Z1401,Z1401⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6052 u70 70),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),Z6870,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4538,Z7677,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5359,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z6203,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R Z6976 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7135 u118 118),(R u1 Z42 1)⟩,⟨Z1057,Z4838,Z1057,Z1057⟩,⟨Z2102,Z5658,Z2102,Z2102⟩,⟨(R u49 Z2926 49),Z6599,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4024 u106 106),Z7266,(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),Z5125,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2316,(R Z5852 u106 106),Z2316,Z2316⟩,⟨Z3119,Z6756,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z612 76),Z4294,Z7591,(R u76 Z612 76)⟩,⟨Z1491,(R Z5254 u84 84),Z1491,Z1491⟩,⟨(R u104 Z2494 104),(R Z6091 u70 70),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3269 63),(R Z6893 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4649 u106 106),Z7744,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5397 u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2670 u36 36),Z6243,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3501,(R Z7005 u70 70),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R Z7170 u118 118),(R u1 Z104 1)⟩,⟨(R u30 Z1085 30),(R Z4884 u106 106),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2139,Z5707,Z2139,Z2139⟩,⟨(R u26 Z2978 26),Z6663,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4130,(R Z7290 u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u26 Z1302 26),(R Z5165 u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2345,Z5963,Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z6778,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4343 u106 106),Z7611,(R u79 Z657 79)⟩,⟨(R u30 Z1509 30),(R Z5291 u84 84),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2531 113),Z6124,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z6913 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4708,Z7767,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),Z5416,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),Z6404,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3843,Z7196,(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1159 88),(R Z5060 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2155,Z5742,Z2155,Z2155⟩,⟨(R u63 Z3031 63),Z6707,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4180,Z7354,(R u65 Z449 65)⟩,⟨Z1375,Z5187,Z1375,Z1375⟩,⟨(R u38 Z2362 38),(R Z6024 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6826,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4488 u106 106),Z7643,(R Z719 u70 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5309 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6162 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,(R (R Z6941 u70 70) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z940,(R Z4769 u84 84),(R (R Z7810 u108 108) u118 118),Z940⟩,⟨(R (R u38 Z1948 38) u40 40),Z5487,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u63 Z2811 63),Z6460,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3641,(R Z7051 u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3703,Z7108,(R u65 Z29 65)⟩,⟨(R Z992 u24 24),Z4805,(R Z7852 u118 118),(R Z992 u24 24)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5631,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6564 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z3978,(R Z7236 u118 118),Z261⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5086,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2243,(R Z5839 u106 106),Z2243,Z2243⟩,⟨Z3092,Z6735,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z550 79),(R Z4247 u84 84),Z7452,(R u79 Z550 79)⟩,⟨(R u26 Z1409 26),(R Z5217 u84 84),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6063 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6877 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4545,(R Z7681 u108 108),(R u79 Z750 79)⟩,⟨Z1765,(R Z5366 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R Z6214 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R (R Z6980 u70 70) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7144,(R u65 Z63 65)⟩,⟨Z1064,Z4848,Z1064,Z1064⟩,⟨Z2108,Z5662,Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R Z6612 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4036,(R Z7270 u118 118),(R u79 Z343 79)⟩,⟨(R u26 Z1290 26),Z5134,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2326,Z5860,Z2326,Z2326⟩,⟨(R Z3123 u108 108),Z6761,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4302,(R Z7595 u118 118),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1495 u94 94),(R Z5260 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2510 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R Z6898 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4662 u106 106),(R Z7754 u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5401 u106 106),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2678,Z6255,Z2678,Z2678⟩,⟨Z3510,(R Z7010 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,Z7175,(R u65 Z118 65)⟩,⟨Z1095,(R Z4888 u106 106),Z1095,Z1095⟩,⟨Z2143,Z5729,Z2143,Z2143⟩,⟨Z2986,(R Z6675 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),Z4145,Z7304,(R u1 Z414 1)⟩,⟨(R u30 (R u26 Z1306 26) 30),Z5169,(R u30 (R u26 Z1306 26) 30),(R u30 (R u26 Z1306 26) 30)⟩,⟨(R u38 Z2350 38),Z5980,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3166 127),Z6808,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,Z4358,(R Z7621 u118 118),Z669⟩,⟨(R u30 (R u26 Z1513 26) 30),(R (R Z5295 u84 84) u106 106),(R u30 (R u26 Z1513 26) 30),(R u30 (R u26 Z1513 26) 30)⟩,⟨(R u113 Z2535 113),Z6135,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,(R Z6917 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z878 26),Z4726,Z7773,(R u26 Z878 26)⟩,⟨(R u38 Z1929 38),Z5440,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2745 113),Z6412,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3579,(R Z7033 u70 70),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3861,Z7201,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1167,(R (R Z5066 u84 84) u106 106),Z1167,Z1167⟩,⟨Z2191,Z5746,Z2191,Z2191⟩,⟨(R u127 Z3049 127),(R Z6714 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,(R Z4190 u84 84),Z7361,Z459⟩,⟨Z1383,Z5192,Z1383,Z1383⟩,⟨(R u38 Z2366 38),(R Z6030 u70 70),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3234 63),Z6844,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4502,Z7648,(R (R Z723 u70 70) u94 94)⟩,⟨Z1606,Z5315,Z1606,Z1606⟩,⟨(R u113 Z2569 113),Z6170,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3376,(R Z6959 u70 70),Z3376,Z3376⟩⟩,⟨⟨Z962,(R Z4779 u84 84),Z7814,Z962⟩,⟨(R Z2001 u40 40),(R Z5491 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z6490,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3647,Z7060,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33200 ok33200)
