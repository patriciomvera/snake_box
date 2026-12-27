import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s21389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086818356) (lf 57349) (lf 57349)) (node (lf 59926403964941) (lf 1008901980485648430) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332555816989) (lf 738665108095467528) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 1044928579018358826) (lf 16846250171) (lf 16846250171))) (node (node (lf 5033517067) (lf 79170474934288) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 136347495596104) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258149) (lf 1062924286098604040) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 8560235114981610897478) (lf 3383707) (lf 3383707))) (node (node (lf 5838659603) (lf 927827290783072284) (lf 5838659603) (lf 5838659603)) (node (lf 47834058006599) (lf 122609103093772) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930605) (lf 6789140490831622602772) (lf 68727060930605) (lf 68727060930605)) (lf 3424585)) (node (node (lf 319523) (lf 1080987063388209192) (lf 319523) (lf 319523)) (node (lf 102158438002440724053245970) (lf 107764085678130) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 882803394505752612) (lf 68727597867093) (lf 68727597867093)) (lf 3219847))) (node (node (node (lf 1335435) (lf 5637734435) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 100061195714612) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 139103322218715) (lf 8559955857719852957704) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 909824987169898546) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9731956875) (lf 819740897712603164) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 1135020364117213262) (lf 1515577) (lf 1515577)) (node (lf 7047274567) (lf 828752495148040204) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 9003074085033454960744) (lf 3293461) (lf 3293461))) (node (node (lf 10067542152) (lf 94562832187432) (lf 10067542152) (lf 10067542152)) (node (lf 57730333745161) (lf 107762072412180) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584210991) (lf 7305712375291212873748) (lf 7584210991) (lf 7584210991)) (lf 3342675)) (node (node (lf 125355869642914) (lf 1008900880973856812) (lf 125355869642914) (lf 125355869642914)) (node (lf 64327403610133) (lf 13154115672) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 107763146096676) (lf 2023543) (lf 2023543)) (lf 1080953530431176720))) (node (node (node (lf 13221798021) (lf 9150287701274697891856) (lf 13221798021) (lf 13221798021)) (node (lf 16174653585) (lf 117653516222516) (lf 16174653585) (lf 16174653585)) (node (lf 1827023) (lf 747672310840082440) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 8560280143281303289912) (lf 2056439) (lf 2056439))) (node (node (lf 1224996691971768328) (lf 8264916049926136627228) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 137451504287914) (lf 9298276023513268551766) (lf 137451504287914) (lf 137451504287914)) (node (lf 66528037642313) (lf 93464394285068) (lf 66528037642313) (lf 66528037642313)) (lf 3309863)) (node (node (lf 14698111115) (lf 4832264232) (lf 14698111115) (lf 14698111115)) (node (lf 1053962173196812426) (lf 1004400584444756004) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200706664) (lf 1062957274131955732) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3490145)) (node (node (lf 57728185999399) (lf 1008900880974020652) (lf 57728185999399) (lf 57728185999399)) (node (lf 9076798001593970114710) (lf 1062972120894373958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 8707908128071660404772) (lf 2039929) (lf 2039929)) (lf 10939170856))) (node (node (node (lf 7305658333200028598407) (lf 783705505637187600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3557187605) (lf 1080963973643829302) (lf 3557187605) (lf 3557187605)) (node (lf 1925349) (lf 8560117987306438590472) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 1098989372907094090) (lf 17249050849) (lf 17249050849))) (node (node (lf 12013756563) (lf 85767544537116) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 122604674023432) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 127556503011340) (lf 7315742763) (lf 7315742763)) (lf 3309875)) (node (node (lf 270351) (lf 123151745351720) (lf 270351) (lf 270351)) (node (lf 8781650092016033906830) (lf 1004400584578973734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 9003074038853966594068) (lf 1990771) (lf 1990771)) (lf 3457393)) (node (node (lf 96218878664843) (lf 8855446056262632734764) (lf 96218878664843) (lf 96218878664843)) (node (lf 104576584825608357357895706) (lf 1004423677276291154) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 945863685028069414) (lf 136905641238713) (lf 136905641238713)) (lf 94568939323436)))) (node (node (node (node (lf 286739) (lf 837769597188259894) (lf 286739) (lf 286739)) (node (lf 7315234829) (lf 927837186387722286) (lf 7315234829) (lf 7315234829)) (node (lf 8389369947) (lf 107761266425864) (lf 8389369947) (lf 8389369947)) (node (lf 8389615733) (lf 9002839868166017318962) (lf 8389615733) (lf 8389615733))) (node (node (lf 13624369291) (lf 927820693713305616) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 1117010363385823304) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906709733) (lf 9003056017858387312648) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 1044946171204403274) (lf 3326217) (lf 3326217))) (node (node (lf 1237127) (lf 1080949679992766492) (lf 1237127) (lf 1237127)) (node (lf 98531217821732469624815622) (lf 127550328922124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639725) (lf 738671708655091732) (lf 139104127639725) (lf 139104127639725)) (lf 3244363)) (node (node (lf 1368227) (lf 1135039055815114792) (lf 1368227) (lf 1368227)) (node (lf 981902380672499858) (lf 1062972119552196658) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329169461) (lf 801730899531415588) (lf 68727329169461) (lf 68727329169461)) (lf 3383707))) (node (node (node (lf 1089541) (lf 136352529055816) (lf 1089541) (lf 1089541)) (node (lf 11745419407) (lf 102259413696564) (lf 11745419407) (lf 11745419407)) (node (lf 138553499295962) (lf 6272631650169745866760) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153060609606910172) (lf 8560235103986494619698) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13892706443) (lf 963856087935942684) (lf 13892706443) (lf 13892706443)) (node (lf 66524279119913) (lf 1117010363385823316) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577798375) (lf 1044925280483049484) (lf 16577798375) (lf 16577798375)) (lf 3440925)) (node (node (lf 1269787) (lf 981879282806915112) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 1004413777510744084) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 8117369114535909539860) (lf 16175194319) (lf 16175194319)) (lf 3178841)) (node (node (lf 30239724216359) (lf 6863008545114027376684) (lf 30239724216359) (lf 30239724216359)) (node (lf 12544308438262711230484) (lf 127556503011423) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7986798647) (lf 891802892078989348) (lf 7986798647) (lf 7986798647)) (lf 774708756574732316))) (node (node (node (lf 4764803079) (lf 79169669365776) (lf 4764803079) (lf 4764803079)) (node (lf 32439284441139) (lf 136347495596084) (lf 32439284441139) (lf 32439284441139)) (node (lf 106390194929471084095537184) (lf 882798994580127752) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 9003074058645175894072) (lf 2023647) (lf 2023647))) (node (node (lf 1543675923) (lf 783712100559470620) (lf 1543675923) (lf 1543675923)) (node (lf 3959857197) (lf 122604673400840) (lf 3959857197) (lf 3959857197)) (node (lf 108807751488355205487820872) (lf 1098971775351734284) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522857)) (node (node (lf 1946329101) (lf 119852807651368) (lf 1946329101) (lf 1946329101)) (node (lf 7315480589) (lf 1004411579561197604) (lf 7315480589) (lf 7315480589)) (node (lf 16175194345) (lf 8707754996888236507156) (lf 16175194345) (lf 16175194345)) (lf 3228003)) (node (node (lf 57727112224777) (lf 7896134299634698403884) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332287348809) (lf 1004418179181199434) (lf 53332287348809) (lf 53332287348809)) (node (lf 66527500640313) (lf 8560054953404329705510) (lf 66527500640313) (lf 66527500640313)) (lf 13086818344))) (node (node (node (lf 40133315338245) (lf 819734300642934800) (lf 40133315338245) (lf 40133315338245)) (node (lf 64324987412501) (lf 8855401025763917086774) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925351) (lf 945863683014803464) (lf 1925351) (lf 1925351)) (node (lf 2105593) (lf 1062964973934575698) (lf 2105593) (lf 2105593))) (node (node (lf 46732801187861) (lf 819740898920677404) (lf 46732801187861) (lf 46732801187861)) (node (lf 614467) (lf 1098953083654496264) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 1044946171204288524) (lf 15906726091) (lf 15906726091)) (lf 3506487)) (node (node (lf 86441664369572614215221262) (lf 117653516222504) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15034073232) (lf 1004411579695415334) (lf 15034073232) (lf 15034073232)) (node (lf 8255332435) (lf 747687704002871332) (lf 8255332435) (lf 8255332435)) (lf 3178869)) (node (node (lf 129205167055019) (lf 9298239971626505338924) (lf 129205167055019) (lf 129205167055019)) (node (lf 138003542139083) (lf 120952655151192) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315186360) (lf 1044926379995103270) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1080958479508570156)))) (node (node (node (node (lf 1204357) (lf 1080963977066709046) (lf 1204357) (lf 1204357)) (node (lf 15906218149) (lf 1116988373153251374) (lf 15906218149) (lf 15906218149)) (node (lf 53332555767837) (lf 1044909887320064008) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389501021) (lf 107764085620786) (lf 8389501021) (lf 8389501021))) (node (node (lf 24740957921293) (lf 8043744265628499492880) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107859607) (lf 1080987063388209224) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443613413) (lf 801722100888010764) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 1098993765584666706) (lf 3440913) (lf 3440913))) (node (node (lf 12282159239) (lf 9298122869240100470812) (lf 12282159239) (lf 12282159239)) (node (lf 1035945575865442498) (lf 134155384815628) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1135039063399416036) (lf 6567788569145960087572) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408207)) (node (node (lf 29140078370853) (lf 783720897994670124) (lf 29140078370853) (lf 29140078370853)) (node (lf 51133264076883) (lf 1062972119954849848) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104933028083) (lf 828752497295687716) (lf 139104933028083) (lf 139104933028083)) (lf 3506559))) (node (node (node (lf 1409392645) (lf 1117010368419266646) (lf 1409392645) (lf 1409392645)) (node (lf 1433773) (lf 5637734452) (lf 1433773) (lf 1433773)) (node (lf 1826911) (lf 7305649318299359805448) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 1098976173398622258) (lf 1056879) (lf 1056879))) (node (node (lf 7600842263877932630150) (lf 1134992876326158364) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2039993) (lf 1080987063388209236) (lf 2039993) (lf 2039993)) (node (lf 16040911015) (lf 801731996492808204) (lf 16040911015) (lf 16040911015)) (lf 3490079)) (node (node (lf 6107389979) (lf 1135001672419213352) (lf 6107389979) (lf 6107389979)) (node (lf 58829174300683) (lf 122605479329812) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040714415) (lf 8707691946493453205524) (lf 16040714415) (lf 16040714415)) (lf 3391835)) (node (node (lf 819750800901554310) (lf 9150404810258172526636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 135804116164807) (lf 134153572876383) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 8560199067492894195748) (lf 16712130775) (lf 16712130775)) (lf 819744752848519196))) (node (node (node (lf 10134560903) (lf 774698304234946576) (lf 10134560903) (lf 10134560903)) (node (lf 1089973376620322978) (lf 1008926169741606964) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 140752589668572) (lf 7305712368694143107080) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067577) (lf 1044943978355294278) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570453523) (lf 7895990175650529263644) (lf 5570453523) (lf 5570453523)) (node (lf 8389091373) (lf 1004400582565707784) (lf 8389091373) (lf 8389091373)) (node (lf 1117024664621465828) (lf 1098976173398310924) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326251)) (node (node (lf 121506572230805) (lf 138546787024936) (lf 121506572230805) (lf 121506572230805)) (node (lf 12322920488879339945998) (lf 1004418176631062564) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177961) (lf 8707773011286746021908) (lf 16175177961) (lf 16175177961)) (lf 3178857)) (node (node (lf 1400875) (lf 1080958476085788716) (lf 1400875) (lf 1400875)) (node (lf 66526963769429) (lf 1004423676739420234) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643491687329514818043960) (lf 7453286337776762372134) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 136347495235619))) (node (node (node (lf 9740205152082650513412) (lf 963849490866274320) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638464533) (lf 9298140900131284402234) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990891) (lf 1062957273326649352) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 129755526299736) (lf 3162371) (lf 3162371))) (node (node (lf 10182981059645083369476) (lf 927827290380369948) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1663171) (lf 90166329114636) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 127550328864780) (lf 16846250187) (lf 16846250187)) (lf 3162439)) (node (node (lf 1237135) (lf 136347495596072) (lf 1237135) (lf 1237135)) (node (lf 16107962512) (lf 1098969576328912934) (lf 16107962512) (lf 16107962512)) (node (lf 16443662547) (lf 9002758795676143108132) (lf 16443662547) (lf 16443662547)) (lf 3252619)) (node (node (lf 8633913990596238000266) (lf 95663149187118) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 138003407790235) (lf 1062972122370768988) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 9003056034351061729318) (lf 8255135803) (lf 8255135803)) (lf 819750800632234030)))) (node (node (node (node (lf 1204359) (lf 1008908582051905594) (lf 1204359) (lf 1204359)) (node (lf 61026049810471) (lf 9298167915131978907694) (lf 61026049810471) (lf 61026049810471)) (node (lf 8389369941) (lf 6124985639985762959368) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180253) (lf 1098986073164251186) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 80999653353768227677749252) (lf 9298275985030361579536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1107986675685277862) (lf 1135039055815114824) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16443547813) (lf 1062930883167813644) (lf 16443547813) (lf 16443547813)) (node (lf 3391763) (lf 1062977062656868440) (lf 3391763) (lf 3391763))) (node (node (lf 12416376981) (lf 783720896249823272) (lf 12416376981) (lf 12416376981)) (node (lf 8486466157489704943750) (lf 801722101760671764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413930598572) (lf 6567806583544469602324) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195219)) (node (node (lf 88255274414891845003001860) (lf 94562832252972) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132995624981) (lf 111063828521034) (lf 51132995624981) (lf 51132995624981)) (node (lf 138555110105330) (lf 9002839860469435924516) (lf 138555110105330) (lf 138555110105330)) (lf 774708755769425936))) (node (node (node (lf 11074084997) (lf 6346382602065745772560) (lf 11074084997) (lf 11074084997)) (node (lf 1974447) (lf 131948912115764) (lf 1974447) (lf 1974447)) (node (lf 778319) (lf 9002749773083725561864) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 9003056040948131495986) (lf 2105595) (lf 2105595))) (node (node (lf 10035172900632860393480) (lf 774704902646890524) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8254873643) (lf 1135039055815114836) (lf 8254873643) (lf 8254873643)) (node (lf 1908841) (lf 1062940778772611084) (lf 1908841) (lf 1908841)) (lf 3309861)) (node (node (lf 14698127515) (lf 1008901980485435432) (lf 14698127515) (lf 14698127515)) (node (lf 129206509461643) (lf 1062972117538930708) (lf 129206509461643) (lf 129206509461643)) (node (lf 70926084186217) (lf 945863683820109844) (lf 70926084186217) (lf 70926084186217)) (lf 3375457)) (node (node (lf 31338833174565) (lf 927836086473392172) (lf 31338833174565) (lf 31338833174565)) (node (lf 1108007568553951430) (lf 1004418178912763974) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 1062939679261392932) (lf 16577781975) (lf 16577781975)) (lf 1080953531236483100))) (node (node (node (lf 13355835527) (lf 9150359758868735950864) (lf 13355835527) (lf 13355835527)) (node (lf 3825639475) (lf 1117024657037197364) (lf 3825639475) (lf 3825639475)) (node (lf 942183) (lf 8117369107938839773192) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 111063828463690) (lf 8658034785) (lf 8658034785))) (node (node (lf 12013707411) (lf 9297942725255005323292) (lf 12013707411) (lf 12013707411)) (node (lf 8389042205) (lf 909801897895477256) (lf 8389042205) (lf 8389042205)) (node (lf 136355549880550) (lf 111063828348940) (lf 136355549880550) (lf 136355549880550)) (lf 3506479)) (node (node (lf 14765236378) (lf 1116994970222805032) (lf 14765236378) (lf 14765236378)) (node (lf 13893197967) (lf 1062972118612672548) (lf 13893197967) (lf 13893197967)) (node (lf 17248952553) (lf 1062930883168370708) (lf 17248952553) (lf 17248952553)) (lf 3285391)) (node (node (lf 90067113590792198824411146) (lf 8855401020266358947884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12691792317210438565960) (lf 1062972121162809418) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775554745) (lf 8117396146029278461990) (lf 136905775554745) (lf 136905775554745)) (lf 783720904101576748))) (node (node (node (lf 1138699) (lf 9150404794865009737744) (lf 1138699) (lf 1138699)) (node (lf 7852171301) (lf 1008919572671742024) (lf 7852171301) (lf 7852171301)) (node (lf 8929278100447367282850) (lf 9002902895471056437256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 1098999268511744092) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 1008892084880998428) (lf 10537312389) (lf 10537312389)) (node (lf 125357547602052) (lf 122607492284428) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727060930667) (lf 1099005860212703244) (lf 68727060930667) (lf 68727060930667)) (lf 3293511)) (node (node (lf 6509830173) (lf 1117010363385823272) (lf 6509830173) (lf 6509830173)) (node (lf 63228026216531) (lf 1004411579963850794) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 8117333094534983532580) (lf 16846315731) (lf 16846315731)) (lf 3473785)) (node (node (lf 24741897609229) (lf 8264961095818015064110) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810525) (lf 1099005860212703327) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 891820489767960618) (lf 16980598971) (lf 16980598971)) (lf 1116988376039227438))))) (node (node (node (node (node (lf 155653) (lf 123156241842228) (lf 155653) (lf 155653)) (node (lf 3020201997) (lf 1080959575597318190) (lf 3020201997) (lf 3020201997)) (node (lf 6241869909) (lf 747672307484426248) (lf 6241869909) (lf 6241869909)) (node (lf 16846119099) (lf 8707908131370195288106) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476787339) (lf 963849490866438160) (lf 11476787339) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 138546787287112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852630117) (lf 1098953083654438920) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 1098987168514900038) (lf 3178761) (lf 3178761))) (node (node (lf 3691175943) (lf 963856087936303132) (lf 3691175943) (lf 3691175943)) (node (lf 98531217821735768226848834) (lf 6376062988) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584194605) (lf 882795696850501652) (lf 7584194605) (lf 7584194605)) (lf 3457353)) (node (node (lf 352291) (lf 1117015860944044072) (lf 352291) (lf 352291)) (node (lf 102158438020455122562727954) (lf 122608701292594) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867061) (lf 7305712384087305895972) (lf 68727597867061) (lf 68727597867061)) (lf 3391869))) (node (node (node (lf 1335443) (lf 13086916680) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 963870381587218484) (lf 11745452199) (lf 11745452199)) (node (lf 123709890977949) (lf 8707529810309797806088) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 8560199075189475590194) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9731956871) (lf 837755296490520604) (lf 9731956871) (lf 9731956871)) (node (lf 31339772813353) (lf 981902372551442516) (lf 31339772813353) (lf 31339772813353)) (node (lf 7047274535) (lf 107763145670668) (lf 7047274535) (lf 7047274535)) (lf 3326229)) (node (node (lf 12349259924) (lf 927836086473162792) (lf 12349259924) (lf 12349259924)) (node (lf 1477237858288345158) (lf 122608701046804) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 7449731119) (lf 7453286327881157722132) (lf 7449731119) (lf 7449731119)) (lf 3391829)) (node (node (lf 125355399856260) (lf 1080958476085526572) (lf 125355399856260) (lf 125355399856260)) (node (lf 64327672045589) (lf 14966882392) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 1044942876696182820) (lf 8121147479) (lf 8121147479)) (lf 1116982327450206224))) (node (node (node (lf 882795696851320965) (lf 774698303698042896) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1974417) (lf 119852807913524) (lf 1974417) (lf 1974417)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 8707854095871248138296) (lf 2056431) (lf 2056431))) (node (node (lf 1187983) (lf 8855211860285916020764) (lf 1187983) (lf 1187983)) (node (lf 137451504287898) (lf 9298276037806919712880) (lf 137451504287898) (lf 137451504287898)) (node (lf 66528037642281) (lf 990885382684229644) (lf 66528037642281) (lf 66528037642281)) (lf 3375401)) (node (node (lf 14698373275) (lf 113254932578344) (lf 14698373275) (lf 14698373275)) (node (lf 8634058124478159274122) (lf 1004403882979688484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107241) (lf 1098986071150985236) (lf 132507192107241) (lf 132507192107241)) (lf 3514795)) (node (node (lf 57727112241161) (lf 1080958476085690412) (lf 57727112241161) (lf 57727112241161)) (node (lf 53332287348821) (lf 1098987168514957382) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440295513) (lf 9003056033251550101540) (lf 66528440295513) (lf 66528440295513)) (lf 4496719912))) (node (node (node (lf 1122313) (lf 8855220860888101011472) (lf 1122313) (lf 1122313)) (node (lf 7852171315) (lf 1116992771199664182) (lf 7852171315) (lf 7852171315)) (node (lf 1990885) (lf 8707691939896383438856) (lf 1990885) (lf 1990885)) (node (lf 2105597) (lf 115461874974802) (lf 2105597) (lf 2105597))) (node (node (lf 14161240211) (lf 1080949679992504348) (lf 14161240211) (lf 14161240211)) (node (lf 2105529) (lf 990866691188293640) (lf 2105529) (lf 2105529)) (node (lf 7181262891) (lf 129755526299660) (lf 7181262891) (lf 7181262891)) (lf 3359031)) (node (node (lf 516129) (lf 131948912115752) (lf 516129) (lf 516129)) (node (lf 16175079631) (lf 1004403883113906214) (lf 16175079631) (lf 16175079631)) (node (lf 7852679251) (lf 6272640672762163413028) (lf 7852679251) (lf 7852679251)) (lf 3482023)) (node (node (lf 129204361732267) (lf 9150593961442522431532) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510733439179) (lf 1044950569250971730) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 1044942876830400550) (lf 141303956185273) (lf 141303956185273)) (lf 107213927022636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214598111286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234469) (lf 963865983540953134) (lf 11611234469) (lf 11611234469)) (node (lf 6241869853) (lf 891787497707765768) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366109) (lf 891820490304831538) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624500363) (lf 1008885487811330064) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 1008926169741606984) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443580645) (lf 9003074032256896827400) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 1098989367538155594) (lf 3293453) (lf 3293453))) (node (node (lf 1499287) (lf 1116978477548601372) (lf 1499287) (lf 1499287)) (node (lf 98531217821735768159698950) (lf 127558314950668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 8560027921910960783380) (lf 139104396091621) (lf 139104396091621)) (lf 3260747)) (node (node (lf 1400995) (lf 1135043453861691432) (lf 1400995) (lf 1400995)) (node (lf 1089988771729391762) (lf 107764488331320) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389332) (lf 8117369123332002562084) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3408255))) (node (node (node (lf 872488965) (lf 138549404860488) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 102260219002932) (lf 16040452263) (lf 16040452263)) (node (lf 123160135155868) (lf 6567779555349635563528) (lf 123160135155868) (lf 123160135155868)) (node (lf 1139548161054703836) (lf 9002956961756329164850) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11745222791) (lf 1008892084880736284) (lf 11745222791) (lf 11745222791)) (node (lf 1515703) (lf 1008926169741606996) (lf 1515703) (lf 1515703)) (node (lf 15638257863) (lf 1062939679260966924) (lf 15638257863) (lf 15638257863)) (lf 3359007)) (node (node (lf 6107144219) (lf 1008900880973791272) (lf 6107144219) (lf 6107144219)) (node (lf 6107553867) (lf 945837291984273428) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 8560090972305744085012) (lf 16175194287) (lf 16175194287)) (lf 3277145)) (node (node (lf 88859811084653856798556166) (lf 819749695013699628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1761367) (lf 127558315704424) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8560181053094384680996) (lf 7986667575) (lf 7986667575)) (lf 783715955829489692))) (node (node (node (lf 4764852231) (lf 79170474672144) (lf 4764852231) (lf 4764852231)) (node (lf 92487031301390908245950482) (lf 138546787287092) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12987084341976450695200) (lf 8560054936911655288840) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 909835989533933638) (lf 1958111) (lf 1958111))) (node (node (lf 1812111379) (lf 6715398554930970476572) (lf 1812111379) (lf 1812111379)) (node (lf 3959857181) (lf 1004384089891045384) (lf 3959857181) (lf 3959857181)) (node (lf 108807456308923179341512744) (lf 107764085309452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162411)) (node (node (lf 51129237020685) (lf 123151745187880) (lf 51129237020685) (lf 51129237020685)) (node (lf 7315628045) (lf 909817291058266148) (lf 7315628045) (lf 7315628045)) (node (lf 16175194345) (lf 9002902902068126203924) (lf 16175194345) (lf 16175194345)) (lf 3260771)) (node (node (lf 57728185999369) (lf 8043708252224643252268) (lf 57728185999369) (lf 57728185999369)) (node (lf 66526963769431) (lf 111057050468426) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943320) (lf 8707628905994274553894) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 119857706909736))) (node (node (node (lf 40134926016521) (lf 79169669464080) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825639461) (lf 9150666024534118629430) (lf 3825639461) (lf 3825639461)) (node (lf 1990887) (lf 107761267048456) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 1098993770953605202) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182836931262867980292) (lf 819740899725983772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 680003) (lf 1099000913752653832) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 115454627168268) (lf 15906726059) (lf 15906726059)) (lf 3522871)) (node (node (lf 1269911) (lf 119852807913512) (lf 1269911) (lf 1269911)) (node (lf 16107815056) (lf 1004418176765280294) (lf 16107815056) (lf 16107815056)) (node (lf 7718199347) (lf 8117315080136474017828) (lf 7718199347) (lf 7718199347)) (lf 3277173)) (node (node (lf 6862972516324592599178) (lf 9298276000423524368428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510733373595) (lf 129749620613208) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 8560280133385698639910) (lf 2056315) (lf 2056315)) (lf 1116987276527599660)))) (node (node (node (node (lf 1335429) (lf 1135007172595253302) (lf 1335429) (lf 1335429)) (node (lf 129753983303844) (lf 1135002771931168814) (lf 129753983303844) (lf 129753983303844)) (node (lf 8389402717) (lf 1062924286097981448) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419804) (lf 990899682107162674) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946296333) (lf 9150548910053085855760) (lf 1946296333) (lf 1946296333)) (node (lf 135802102669479) (lf 1117015860944044104) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906676933) (lf 107762071797772) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 8560280157574954451026) (lf 3457297) (lf 3457297))) (node (node (lf 14429642887) (lf 9150593952646429409308) (lf 14429642887) (lf 14429642887)) (node (lf 963883583311200390) (lf 1004392886789505044) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9298240007368016167084) (lf 882796796362145812) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3457359)) (node (node (lf 29139809902597) (lf 783720898799976492) (lf 29139809902597) (lf 29139809902597)) (node (lf 64327403610195) (lf 1099000916973879352) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028069) (lf 8117396144929766834212) (lf 139104933028069) (lf 139104933028069)) (lf 3539327))) (node (node (node (lf 2483134469) (lf 1008926169741606947) (lf 2483134469) (lf 2483134469)) (node (lf 11745468561) (lf 117653516124212) (lf 11745468561) (lf 11745468561)) (node (lf 794719) (lf 738665111585325064) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 8560280139982768406578) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 6420241642551826022428) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1117015860944044116) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 828753594659684364) (lf 16577781959) (lf 16577781959)) (lf 3178789)) (node (node (lf 10537361555) (lf 95661001654312) (lf 10537361555) (lf 10537361555)) (node (lf 99740291233317385788735498) (lf 990873288258060308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 9002839851673342902292) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490139)) (node (node (lf 1035927981531652258) (lf 837764093523214380) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118211661586583) (lf 134155385471092) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 9002920925262728740900) (lf 16712130743) (lf 16712130743)) (lf 837759151358033948))) (node (node (node (lf 11208302727) (lf 774698305577123856) (lf 11208302727) (lf 11208302727)) (node (lf 1089971177395601554) (lf 1117012562409111604) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 843877) (lf 7453286321284087955464) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 1062958376864809030) (lf 8658067569) (lf 8658067569))) (node (node (lf 82814444134824463330082835) (lf 8264925057125391384604) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8389091357) (lf 107761267105800) (lf 8389091357) (lf 8389091357)) (node (lf 1117024664621465828) (lf 1044936275599491084) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359023)) (node (node (lf 10537353364) (lf 1080963973643681832) (lf 10537353364) (lf 10537353364)) (node (lf 12322920488879339913230) (lf 122606553071652) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952557) (lf 9002920916466635718676) (lf 17248952557) (lf 17248952557)) (lf 3211625)) (node (node (lf 32438747504683) (lf 1116987273641623596) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526426865737) (lf 1044946171204460618) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445145505848) (lf 8560090982201348735014) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 136350381572136))) (node (node (node (lf 9740205152083120300036) (lf 1080943082922737680) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325255864357) (lf 9298167921729048674362) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925283) (lf 1098986070345678856) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 134153572876376) (lf 3187075) (lf 3187075))) (node (node (lf 83418980840616371454885892) (lf 85767544700956) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1728707) (lf 122606552645644) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 129749620555788) (lf 16846250155) (lf 16846250155)) (lf 3211591)) (node (node (lf 1826967) (lf 138546787287080) (lf 1826967) (lf 1826967)) (node (lf 1728595) (lf 1099000915765919782) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 6789167521225479897124) (lf 16443662515) (lf 16443662515)) (lf 3375481)) (node (node (lf 8633913991695749628042) (lf 1008901980485484590) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956933029675162) (lf 1099000919389798492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 882803394908405802) (lf 16980599027) (lf 16980599027)) (lf 837765199141748782)))) (node (node (node (node (lf 1335431) (lf 1080966176089964602) (lf 1335431) (lf 1335431)) (node (lf 11142112669538808283150) (lf 9150666020136072118318) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6241820701) (lf 6567707497755597504520) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719085) (lf 891810588660383794) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3154255887) (lf 774704900767809564) (lf 3154255887) (lf 3154255887)) (node (lf 1107986675685277846) (lf 1135043453861691464) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15369543845) (lf 1098959680723648524) (lf 15369543845) (lf 15369543845)) (node (lf 3178773) (lf 1099005860212703320) (lf 3178773) (lf 3178773))) (node (node (lf 12416376969) (lf 94561490010152) (lf 12416376969) (lf 12416376969)) (node (lf 57730333745223) (lf 801722103908155412) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135039063399366828) (lf 9002776801278559600660) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3227987)) (node (node (lf 88255274414894044026257412) (lf 927836086473228332) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 64327135158293) (lf 122609104093258) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885498596) (lf 891820489365307428) (lf 136355885498596) (lf 136355885498596)) (lf 89619861766160))) (node (node (node (lf 13221568645) (lf 702640710196887568) (lf 13221568645) (lf 13221568645)) (node (lf 16174669969) (lf 136347495497780) (lf 16174669969) (lf 16174669969)) (node (lf 1843423) (lf 6272640657369000624136) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 9003074055346641010738) (lf 2105591) (lf 2105591))) (node (node (lf 1224988445433233416) (lf 7600833263271384809500) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 138001260109995) (lf 8265123247394833252438) (lf 138001260109995) (lf 138001260109995)) (node (lf 66527500755017) (lf 1098969576328445964) (lf 66527500755017) (lf 66527500755017)) (lf 3326245)) (node (node (lf 12550627475) (lf 1116988373152940072) (lf 12550627475) (lf 12550627475)) (node (lf 1053962173398212802) (lf 1099000914557960212) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657386792662171752) (lf 107762072354836) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3408225)) (node (node (lf 22542605918217) (lf 94563637723180) (lf 22542605918217) (lf 22542605918217)) (node (lf 999917328870719638) (lf 122608834773062) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 1098968476817227812) (lf 16577781943) (lf 16577781943)) (lf 94568939094056))) (node (node (node (lf 11208417415) (lf 9297933711458680799248) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579221) (lf 1135039055815114804) (lf 31339638579221) (lf 31339638579221)) (node (lf 942187) (lf 8560090965708674318344) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 990902981850005578) (lf 8657969249) (lf 8657969249))) (node (node (lf 14161191059) (lf 819740897712701468) (lf 14161191059) (lf 14161191059)) (node (lf 8388976669) (lf 1004413776705437704) (lf 8388976669) (lf 8388976669)) (node (lf 136355549880548) (lf 115461874925580) (lf 136355549880548) (lf 136355549880548)) (lf 3162419)) (node (node (lf 14765236372) (lf 113254932742184) (lf 14765236372) (lf 14765236372)) (node (lf 16040714439) (lf 1098968476817285156) (lf 16040714439) (lf 16040714439)) (node (lf 17248952553) (lf 1098959680724205588) (lf 17248952553) (lf 17248952553)) (lf 3375473)) (node (node (lf 90068884478223274941366282) (lf 9150548925446248644652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794139) (lf 1098989367538212938) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 8560118003799113007142) (lf 136905775456441) (lf 136905775456441)) (lf 94568939159596))) (node (node (node (lf 2885787659) (lf 9297978747454954586128) (lf 2885787659) (lf 2885787659)) (node (lf 7852171285) (lf 117653516222536) (lf 7852171285) (lf 7852171285)) (node (lf 1876069) (lf 8560199052099731406856) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 1062977068562481256) (lf 3293443) (lf 3293443))) (node (node (lf 85771907383428) (lf 1080949679992668188) (lf 85771907383428) (lf 85771907383428)) (node (lf 125357547602052) (lf 13154115596) (lf 125357547602052) (lf 125357547602052)) (node (lf 68726792478765) (lf 1099008059235991564) (lf 68726792478765) (lf 68726792478765)) (lf 3342663)) (node (node (lf 6509830161) (lf 1008926169741606952) (lf 6509830161) (lf 6509830161)) (node (lf 63227757748243) (lf 1062972119015325738) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315699) (lf 8560054952304818077732) (lf 16846315699) (lf 16846315699)) (lf 3506553)) (node (node (lf 59926403964965) (lf 9297978763947629002798) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332555817045) (lf 1099008059235991647) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 909834888277475370) (lf 16846315739) (lf 16846315739)) (lf 1135002774548742190))))) (node (node (node (node (node (lf 155655) (lf 131952334995508) (lf 155655) (lf 155655)) (node (lf 7315234853) (lf 1116988373153153070) (lf 7315234853) (lf 7315234853)) (node (lf 68725718605909) (lf 765686706262343688) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298289549712696230074) (lf 9003074050948594499626) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13624270987) (lf 981863889644355600) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 981902372551442504) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315693605) (lf 9003001974662858768392) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 8707908146763358076998) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 981870486714220572) (lf 5838921751) (lf 5838921751)) (node (lf 98530627489893313900199942) (lf 122610311200780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389500973) (lf 7305649324896429572116) (lf 8389500973) (lf 8389500973)) (lf 3162443)) (node (node (lf 417827) (lf 1135030259721961512) (lf 417827) (lf 417827)) (node (lf 133605361344659) (lf 1004411580500721714) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528305913909) (lf 7453286336677250744356) (lf 66528305913909) (lf 66528305913909)) (lf 3416479))) (node (node (node (lf 1597587) (lf 117660831105096) (lf 1597587) (lf 1597587)) (node (lf 11745452175) (lf 1008906378532012084) (lf 11745452175) (lf 11745452175)) (node (lf 139103053766813) (lf 9002677715489687502856) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975724) (lf 9002920932959310135346) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11745239183) (lf 85766739132444) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136309) (lf 1008923970718318676) (lf 66524279136309) (lf 66524279136309)) (node (lf 6912794663) (lf 90165859352588) (lf 6912794663) (lf 6912794663)) (lf 3375389)) (node (node (lf 12349259912) (lf 94563637493800) (lf 12349259912) (lf 12349259912)) (node (lf 1477229061188665352) (lf 1004411578487455764) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16175194347) (lf 7748434233061047418900) (lf 16175194347) (lf 16175194347)) (lf 3424597)) (node (node (lf 1026915284114751620) (lf 1116987273641361452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12544308438262711230546) (lf 120959433171036) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8121147447) (lf 1062957275205697572) (lf 8121147447) (lf 8121147447)) (lf 1134996725959720976))) (node (node (node (lf 1105927) (lf 783705503087001616) (lf 1105927) (lf 1105927)) (node (lf 131953073684624) (lf 123151745450036) (lf 131953073684624) (lf 131953073684624)) (node (lf 12987084341976450695256) (lf 8707610875103090622472) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056415) (lf 9003002001051137835064) (lf 2056415) (lf 2056415))) (node (node (lf 1187977) (lf 9150359765465805717532) (lf 1187977) (lf 1187977)) (node (lf 137451504222362) (lf 122605479125012) (lf 137451504222362) (lf 137451504222362)) (node (lf 62129453998121) (lf 1044928579017981964) (lf 62129453998121) (lf 62129453998121)) (lf 3424553)) (node (node (lf 8043618171440365453450) (lf 5637570600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7315628107) (lf 107763146154020) (lf 7315628107) (lf 7315628107)) (node (lf 16175194349) (lf 891794095985967124) (lf 16175194349) (lf 16175194349)) (lf 3162467)) (node (node (lf 31338833158153) (lf 1116987273641525292) (lf 31338833158153) (lf 31338833158153)) (node (lf 48934106603593) (lf 1099000917913403462) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077785) (lf 9003074047650059616292) (lf 66528306077785) (lf 66528306077785)) (lf 102265520603176))) (node (node (node (lf 40133315338247) (lf 9150368766067990708240) (lf 40133315338247) (lf 40133315338247)) (node (lf 29140480991253) (lf 1135007169977581622) (lf 29140480991253) (lf 29140480991253)) (node (lf 1876163) (lf 891820487486259208) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 990907379896516690) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161436819) (lf 1116978477548339228) (lf 14161436819) (lf 14161436819)) (node (lf 2097336) (lf 1062924286098661384) (lf 2097336) (lf 2097336)) (node (lf 16040960235) (lf 134153572876300) (lf 16040960235) (lf 16040960235)) (lf 3424567)) (node (node (lf 221199) (lf 136347495497768) (lf 221199) (lf 221199)) (node (lf 15101190289) (lf 107763280371750) (lf 15101190289) (lf 15101190289)) (node (lf 7852679219) (lf 6567788577942053109796) (lf 7852679219) (lf 7852679219)) (lf 3506545)) (node (node (lf 102815948431499) (lf 9298167914032467279916) (lf 102815948431499) (lf 102815948431499)) (node (lf 138003542139091) (lf 1062972121699680338) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284712) (lf 1062957275339915302) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 927836092177694764)))) (node (node (node (node (lf 1106053) (lf 981884785264377910) (lf 1106053) (lf 1106053)) (node (lf 15906218155) (lf 1008901980485746734) (lf 15906218155) (lf 15906218155)) (node (lf 6510321749) (lf 909801896485683208) (lf 6510321749) (lf 6510321749)) (node (lf 8389566573) (lf 909834888814346290) (lf 8389566573) (lf 8389566573))) (node (node (lf 1946263563) (lf 1080943082922999824) (lf 1946263563) (lf 1946263563)) (node (lf 101717107957911) (lf 1080983764853276744) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638241477) (lf 738671705165299724) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 9003056054142271029322) (lf 3375377) (lf 3375377))) (node (node (lf 1761431) (lf 8043744272225569259548) (lf 1761431) (lf 1761431)) (node (lf 127008023109831) (lf 129757338238988) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091565) (lf 8707601874500905631764) (lf 139104396091565) (lf 139104396091565)) (lf 3391821)) (node (node (lf 1466531) (lf 783720896652492844) (lf 1466531) (lf 1466531)) (node (lf 1089990970752647314) (lf 122608701341752) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434528969722038816768052) (lf 8560090981101837107236) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3441023))) (node (node (node (lf 1409359877) (lf 117660831105108) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 1080966172666970164) (lf 131403384971407) (lf 131403384971407)) (node (lf 138553297944732) (lf 6789140484234552836104) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609204256988) (lf 990889780731117618) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 13892706439) (lf 1080949679992406044) (lf 13892706439) (lf 13892706439)) (node (lf 16711622839) (lf 1080983764853276756) (lf 16711622839) (lf 16711622839)) (node (lf 15638257831) (lf 1098968476816801804) (lf 15638257831) (lf 15638257831)) (lf 3408159)) (node (node (lf 3959644179) (lf 1080958476085461032) (lf 3959644179) (lf 3959644179)) (node (lf 7181295691) (lf 1004418175557320724) (lf 7181295691) (lf 7181295691)) (node (lf 16040943823) (lf 8707664924895688933396) (lf 16040943823) (lf 16040943823)) (lf 3293529)) (node (node (lf 88859811120682653817520134) (lf 819749695819005996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48934106587207) (lf 129755526299743) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 9002902910864219226148) (lf 16712130803) (lf 16712130803)) (lf 89620667072540))) (node (node (node (lf 4765048839) (lf 1080943082922639376) (lf 4765048839) (lf 4765048839)) (node (lf 92487031319405306755432466) (lf 1008923970718318644) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12987084341976450662432) (lf 8707628889501600137224) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153058960071049438) (lf 108864805208134) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 3422724115) (lf 783712101901647900) (lf 3422724115) (lf 3422724115)) (node (lf 8389091381) (lf 1004392885984198664) (lf 8389091381) (lf 8389091381)) (node (lf 108807751456828358694338600) (lf 1044932977064558604) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244331)) (node (node (lf 6241361933) (lf 131948911951912) (lf 6241361933) (lf 6241361933)) (node (lf 182526178721804) (lf 1004413778584485924) (lf 182526178721804) (lf 182526178721804)) (node (lf 1974511) (lf 909808494495481876) (lf 1974511) (lf 1974511)) (lf 3309923)) (node (node (lf 10920940896786378440740) (lf 963864884029325356) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 66526426882121) (lf 122609103208522) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943288) (lf 9002776811174164250662) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 123156241842216))) (node (node (node (lf 9740205138888510980100) (lf 927820693310439440) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3825639445) (lf 9298276005921082507318) (lf 3825639445) (lf 3825639445)) (node (lf 1892547) (lf 990899679288590344) (lf 1892547) (lf 1892547)) (node (lf 2105585) (lf 120959433146456) (lf 2105585) (lf 2105585))) (node (node (lf 10182981046450943836164) (lf 9150404801462079504412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1614019) (lf 81370235961356) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 1044950569250865164) (lf 16040943819) (lf 16040943819)) (lf 3350935)) (node (node (lf 1269903) (lf 123151745450024) (lf 1269903) (lf 1269903)) (node (lf 131956429406352) (lf 122606687289382) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691)) (lf 3309941)) (node (node (lf 8633913991695816810658) (lf 819750793317351470) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410684874907) (lf 1044956066809110620) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 9003001991155533185062) (lf 8389615707) (lf 8389615707)) (lf 1135001675037114412)))) (node (node (node (node (lf 1597573) (lf 107214866546746) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 9298122879135705120814) (lf 1433647) (lf 1433647)) (node (lf 6510321693) (lf 1098953083653816328) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245805) (lf 1044942877635706930) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3020038157) (lf 9298122862643030704144) (lf 3020038157) (lf 3020038157)) (node (lf 135801968320663) (lf 1135030259721961544) (lf 135801968320663) (lf 135801968320663)) (node (lf 15906676901) (lf 81369766199308) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 1044956066809086040) (lf 3490065) (lf 3490065))) (node (node (lf 14429905047) (lf 9150666010240467468316) (lf 14429905047) (lf 14429905047)) (node (lf 1035941177349128326) (lf 1004393986301149204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080994218402152620) (lf 8707610881700160389140) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3490127)) (node (node (lf 55528894308389) (lf 819749693805723692) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933972369429) (lf 108864805265478) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863588) (lf 8560118002699601379364) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 734172510832263184))) (node (node (node (lf 2483200005) (lf 1135039058432458864) (lf 2483200005) (lf 2483200005)) (node (lf 16174669997) (lf 119852807815220) (lf 16174669997) (lf 16174669997)) (node (lf 778331) (lf 8560027915313891016712) (lf 778331) (lf 778331)) (node (lf 974959) (lf 9003001997752602951730) (lf 974959) (lf 974959))) (node (node (lf 9346855575561) (lf 774704901304713244) (lf 9346855575561) (lf 9346855575561)) (node (lf 3959840811) (lf 1135030259721961556) (lf 3959840811) (lf 3959840811)) (node (lf 16577781927) (lf 107763279904780) (lf 16577781927) (lf 16577781927)) (lf 3195173)) (node (node (lf 10537361547) (lf 95662343831592) (lf 10537361547) (lf 10537361547)) (node (lf 129207314800843) (lf 1004423673115541524) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 891820488291565588) (lf 1974385) (lf 1974385)) (lf 3342685)) (node (node (lf 1035923583015338118) (lf 837764094328520748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804116164759) (lf 1004413780866187334) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 945846087607533604) (lf 16577880279) (lf 16577880279)) (lf 89620667236380))) (node (node (node (lf 13355786375) (lf 774698306382430224) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376418857106) (lf 1117015860944044084) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 876645) (lf 7748434226463977652232) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 1098987173883838534) (lf 8658067553) (lf 8658067553))) (node (node (lf 10134659219) (lf 8855220867485170778140) (lf 10134659219) (lf 10134659219)) (node (lf 3557138461) (lf 122608700948488) (lf 3557138461) (lf 3557138461)) (node (lf 131957033582820) (lf 1062950674377408524) (lf 131957033582820) (lf 131957033582820)) (lf 3440943)) (node (node (lf 120956816408724) (lf 102259413696552) (lf 120956816408724) (lf 120956816408724)) (node (lf 13893198023) (lf 990882084351082532) (lf 13893198023) (lf 13893198023)) (node (lf 17248952557) (lf 945837291514511380) (lf 17248952557) (lf 17248952557)) (lf 3260777)) (node (node (lf 32438747488267) (lf 1135001672419541036) (lf 32438747488267) (lf 32438747488267)) (node (lf 66526963769417) (lf 1044957722653294666) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955257345633878072) (lf 8707664934791293583398) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 136347495456808))) (node (node (node (lf 9731907719) (lf 1116971880478572560) (lf 9731907719) (lf 9731907719)) (node (lf 64325255864341) (lf 963883575726948424) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990851) (lf 7748524298456525225992) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 1044956072983199836) (lf 3195139) (lf 3195139))) (node (node (lf 10182981059645553156100) (lf 963856087936204828) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 15302435010) (lf 122606686879756) (lf 15302435010) (lf 15302435010)) (node (lf 15772246187) (lf 134148203937804) (lf 15772246187) (lf 15772246187)) (lf 3227975)) (node (node (lf 122056126677134) (lf 1008923970718318632) (lf 122056126677134) (lf 122056126677134)) (node (lf 50033618231379) (lf 107763548807210) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 882798996459175972) (lf 16577880275) (lf 16577880275)) (lf 3424633)) (node (node (lf 1417261) (lf 1116988373152989230) (lf 1417261) (lf 1417261)) (node (lf 9224371956933029609626) (lf 1062977062656868447) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 8707664936990316838954) (lf 16980599019) (lf 16980599019)) (lf 95668451049518)))) (node (node (node (node (lf 1597575) (lf 1116994973108994106) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852390) (lf 9298276001523035996206) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8389369885) (lf 882786899952041992) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719069) (lf 8560181060790966075442) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5301739535) (lf 783712100156768284) (lf 5301739535) (lf 5301739535)) (node (lf 1107986675685179542) (lf 981897974504915022) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9003074085041038983332) (lf 747687700647411724) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195157) (lf 1099008059235991640) (lf 3195157) (lf 3195157))) (node (node (lf 12416360585) (lf 819749693805658152) (lf 12416360585) (lf 12416360585)) (node (lf 48933166964745) (lf 1004400583371014164) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 6789203541226405904404) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 125905692565637) (lf 94563637559340) (lf 125905692565637) (lf 125905692565637)) (node (lf 64327672078421) (lf 115461875032146) (lf 64327672078421) (lf 64327672078421)) (node (lf 138554908754148) (lf 909834887874822180) (lf 138554908754148) (lf 138554908754148)) (lf 819744752043212816))) (node (node (node (lf 11074183301) (lf 702640711539064848) (lf 11074183301) (lf 11074183301)) (node (lf 1417361) (lf 138546787188788) (lf 1417361) (lf 1417361)) (node (lf 1827035) (lf 6567788562548890320904) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 1044936275599753272) (lf 2105583) (lf 2105583))) (node (node (lf 1224996691971784716) (lf 774704903452196892) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001260109979) (lf 9150593984532266614870) (lf 138001260109979) (lf 138001260109979)) (node (lf 66527500754985) (lf 828755793682972684) (lf 66527500754985) (lf 66527500754985)) (lf 3162407)) (node (node (lf 14698111123) (lf 100059182432296) (lf 14698111123) (lf 14698111123)) (node (lf 981897982089117834) (lf 1004393987374891044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723052) (lf 990899680093896724) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3440993)) (node (node (lf 57727112241189) (lf 963864884029227052) (lf 57727112241189) (lf 57727112241189)) (node (lf 1108007568553951382) (lf 990900776048754758) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 8560280132286187012132) (lf 16577650871) (lf 16577650871)) (lf 95668450738216))) (node (node (node (lf 13355901063) (lf 783705503489703952) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864371) (lf 1135043453861691444) (lf 64325255864371) (lf 64325255864371)) (node (lf 106994141370981130044981282) (lf 9002812823478508863496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 1044946177378549834) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013723795) (lf 837755296490618908) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 945830694914506760) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 13154058252) (lf 1925227) (lf 1925227)) (lf 3227955)) (node (node (lf 270363) (lf 5637734440) (lf 270363) (lf 270363)) (node (lf 13893165199) (lf 1099000915631702052) (lf 13893165199) (lf 13893165199)) (node (lf 1974505) (lf 8707908119275567382548) (lf 1974505) (lf 1974505)) (lf 3408241)) (node (node (lf 90068884532266470469812234) (lf 9298122878036193493036) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133398278219) (lf 1099000918181838922) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 8707691956389057855526) (lf 141303956283625) (lf 141303956283625)) (lf 819749701120606252))) (node (node (node (lf 5033271307) (lf 837748701165731856) (lf 5033271307) (lf 5033271307)) (node (lf 64324987297813) (lf 123151745450056) (lf 64324987297813) (lf 64324987297813)) (node (lf 7315726437) (lf 8560235080896750436360) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 1099005865581510760) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 1116978477548503068) (lf 1237015) (lf 1237015)) (node (lf 125357547602052) (lf 14966882316) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584194661) (lf 6125057704176870785044) (lf 7584194661) (lf 7584194661)) (lf 3375433)) (node (node (lf 1335331) (lf 1080983764853276712) (lf 1335331) (lf 1335331)) (node (lf 63228026183699) (lf 1004403883919212594) (lf 63228026183699) (lf 63228026183699)) (node (lf 16309182643) (lf 8707628904894762926116) (lf 16309182643) (lf 16309182643)) (lf 3539321)) (node (node (lf 3020251149) (lf 8264979110216524578862) (lf 3020251149) (lf 3020251149)) (node (lf 6510321755) (lf 1099008066416705644) (lf 6510321755) (lf 6510321755)) (node (lf 16846315707) (lf 1044942877098836010) (lf 16846315707) (lf 16846315707)) (lf 100066497314868))))) (node (node (node (node (node (lf 155659) (lf 138549404860468) (lf 155659) (lf 155659)) (node (lf 59926403915789) (lf 1135002771931070510) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133398294557) (lf 828737101985054728) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 882806693980209202) (lf 2072701) (lf 2072701))) (node (node (lf 11476885643) (lf 1080943082922901520) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 1008923970718318664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564517) (lf 8707908112678497615880) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 9003056051943247773766) (lf 3293449) (lf 3293449))) (node (node (lf 1237139) (lf 1008892084881096732) (lf 1237139) (lf 1237139)) (node (lf 98531217785703672605851654) (lf 127550328659980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091627) (lf 7453223277486374420500) (lf 139104396091627) (lf 139104396091627)) (lf 3195211)) (node (node (lf 1351843) (lf 1117024657037197352) (lf 1351843) (lf 1351843)) (node (lf 1089990970954113218) (lf 122607492595762) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329300565) (lf 7748434241857140441124) (lf 68727329300565) (lf 68727329300565)) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 123156241842248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 1116992771199516724) (lf 16040452267) (lf 16040452267)) (node (lf 139103322218653) (lf 6125057697579801018376) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 945853784188928050) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11745222795) (lf 85767544438812) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 1080981565829988436) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040927463) (lf 990882084149297164) (lf 16040927463) (lf 16040927463)) (lf 3391773)) (node (node (lf 12349243528) (lf 963864884028997672) (lf 12349243528) (lf 12349243528)) (node (lf 1477237858288345096) (lf 909808494965243924) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 16175194343) (lf 801722103438393364) (lf 16175194343) (lf 16175194343)) (lf 3424599)) (node (node (lf 1368103) (lf 1135001672419278892) (lf 1368103) (lf 1368103)) (node (lf 102762974726248130400632852) (lf 122610312052828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896951) (lf 1098986072224727076) (lf 7986896951) (lf 7986896951)) (lf 89620666974236))) (node (node (node (lf 2617319431) (lf 79168327188496) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 131948912214068) (lf 1466419) (lf 1466419)) (node (lf 12986944728738600517664) (lf 9002758780282980319240) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023663) (lf 8707908139066776682552) (lf 2023663) (lf 2023663))) (node (node (lf 1204243) (lf 9297933718055750565916) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 74773166129160) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66527500509225) (lf 1062942977795899404) (lf 66527500509225) (lf 66527500509225)) (lf 3457321)) (node (node (lf 1286173) (lf 117653515960360) (lf 1286173) (lf 1286173)) (node (lf 6241738765) (lf 122608701177892) (lf 6241738765) (lf 6241738765)) (node (lf 16175194349) (lf 8560181044298291658772) (lf 16175194349) (lf 16175194349)) (lf 3195235)) (node (node (lf 57728185999397) (lf 1135001672419442732) (lf 57728185999397) (lf 57728185999397)) (node (lf 66526426882133) (lf 945866978798223434) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077753) (lf 6567806593440074252326) (lf 66528306077753) (lf 66528306077753)) (lf 4832387112))) (node (node (node (lf 22541129293829) (lf 9297942718657935556624) (lf 22541129293829) (lf 22541129293829)) (node (lf 64324987412517) (lf 1080963973643927606) (lf 64324987412517) (lf 64324987412517)) (node (lf 1876131) (lf 909834885995773960) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 1044950575425060946) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220629) (lf 1134992876326256668) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 1062972116733624328) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 1044943972181000204) (lf 16846266603) (lf 16846266603)) (lf 3473719)) (node (node (lf 188431) (lf 138546787188776) (lf 188431) (lf 188431)) (node (lf 16107962574) (lf 122608701194278) (lf 16107962574) (lf 16107962574)) (node (lf 7986896979) (lf 6789149506826970382372) (lf 7986896979) (lf 7986896979)) (lf 3539313)) (node (node (lf 129205167038635) (lf 9150666019036560490540) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510733439131) (lf 1099000918718709842) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 1098986072358944806) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 981879287706239020)))) (node (node (node (node (lf 1138821) (lf 1008906383028650038) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 1080959575597416494) (lf 130303739125925) (lf 130303739125925)) (node (lf 68725987057749) (lf 990866690986311688) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566557) (lf 945863685833375794) (lf 8389566557) (lf 8389566557))) (node (node (lf 1140957189) (lf 1134986279256752144) (lf 1140957189) (lf 1140957189)) (node (lf 135802102669491) (lf 1117012562409111624) (lf 135802102669491) (lf 135802102669491)) (node (lf 15638241445) (lf 747678904554258444) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 1044950569250914386) (lf 3408145) (lf 3408145))) (node (node (lf 14429642899) (lf 9150548916650155622428) (lf 14429642899) (lf 14429642899)) (node (lf 118211393151111) (lf 134148203995148) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104127590573) (lf 9002749779680795328532) (lf 139104127590573) (lf 139104127590573)) (lf 3359055)) (node (node (lf 1351717) (lf 6862972516317008347180) (lf 1351717) (lf 1351717)) (node (lf 8929206034056095482002) (lf 1004411580903374904) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 9002812838871671652388) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3473791))) (node (node (node (lf 2483101701) (lf 136352529055828) (lf 2483101701) (lf 2483101701)) (node (lf 1071952929991475342) (lf 1116994970222805044) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138553499295900) (lf 882795696045195272) (lf 138553499295900) (lf 138553499295900)) (node (lf 1056887) (lf 1044932977064869938) (lf 1056887) (lf 1056887))) (node (node (lf 13892968591) (lf 1116978477548240924) (lf 13892968591) (lf 13892968591)) (node (lf 16711622839) (lf 1117012562409111636) (lf 16711622839) (lf 16711622839)) (node (lf 16040911047) (lf 765703198936973324) (lf 16040911047) (lf 16040911047)) (lf 3473695)) (node (node (lf 6107127819) (lf 1116987273641295912) (lf 6107127819) (lf 6107127819)) (node (lf 7181393995) (lf 81370236518420) (lf 7181393995) (lf 7181393995)) (node (lf 16040911055) (lf 9002812830075578630164) (lf 16040911055) (lf 16040911055)) (lf 3359067)) (node (node (lf 100617059360903) (lf 8855256905078282829868) (lf 100617059360903) (lf 100617059360903)) (node (lf 103367511432038939215052822) (lf 129757338959980) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 909817290588504100) (lf 16712130791) (lf 16712130791)) (lf 85766403686428))) (node (node (node (lf 9597689991) (lf 1116971880478474256) (lf 9597689991) (lf 9597689991)) (node (lf 837769598262853778) (lf 1117010363385823284) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 17248821469) (lf 882803392626704392) (lf 17248821469) (lf 17248821469)) (node (lf 2105473) (lf 990900782826750022) (lf 2105473) (lf 2105473))) (node (node (lf 5570207763) (lf 783712102706954268) (lf 5570207763) (lf 5570207763)) (node (lf 3959791645) (lf 1004393985495842824) (lf 3959791645) (lf 3959791645)) (node (lf 136905372803303) (lf 1062947375842476044) (lf 136905372803303) (lf 136905372803303)) (lf 3309867)) (node (node (lf 85837127537679366701088780) (lf 136347495333928) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1695823) (lf 945846088077295652) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 8560199058696801173524) (lf 16175177961) (lf 16175177961)) (lf 3342691)) (node (node (lf 10920940896786378440712) (lf 1008900880974118956) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 53332287332425) (lf 990902975072010314) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955258445950812216) (lf 882803394639970342) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 131952334995496))) (node (node (node (lf 79791760605864921497911300) (lf 79170474770448) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7852204085) (lf 1080966172667084858) (lf 7852204085) (lf 7852204085)) (node (lf 1892515) (lf 1044942874817134600) (lf 1892515) (lf 1892515)) (node (lf 2105569) (lf 127556503011416) (lf 2105569) (lf 2105569))) (node (node (lf 10182981059645553156114) (lf 9297996768450533867548) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1630403) (lf 122605478772748) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 1098993765584617484) (lf 16040943787) (lf 16040943787)) (lf 3547567)) (node (node (lf 1826971) (lf 131948912214056) (lf 1826971) (lf 1826971)) (node (lf 131956429406352) (lf 1062972118746890278) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846332147) (lf 8707610890496253411364) (lf 16846332147) (lf 16846332147)) (lf 3342709)) (node (node (lf 8633859947400709554314) (lf 95662343880750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 138003407855771) (lf 1044957723861254236) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332411) (lf 8707908129171172032550) (lf 8255332411) (lf 8255332411)) (lf 95668450787374)))) (node (node (node (node (lf 1138823) (lf 102265520816186) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 9150593962542034059310) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725987057693) (lf 6051198663690790535176) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 1062957276145221682) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3020136461) (lf 9150666003643397701648) (lf 3020136461) (lf 3020136461)) (node (lf 828762948696850582) (lf 1117024657037197384) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16443547845) (lf 1044916484389896204) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 1098999263142838360) (lf 3522833) (lf 3522833))) (node (node (lf 10134659209) (lf 9298275991627431346204) (lf 10134659209) (lf 10134659209)) (node (lf 1035945575395639430) (lf 1004396185324437524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135039063399415980) (lf 9002758786880050085908) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162451)) (node (node (lf 88255274378863047984037892) (lf 837764092583641132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 64327672045651) (lf 122608835657798) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 8707691955289546227748) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89619861667856))) (node (node (node (lf 10000343173) (lf 702640709391581200) (lf 10000343173) (lf 10000343173)) (node (lf 1433745) (lf 123151745351732) (lf 1433745) (lf 1433745)) (node (lf 778327) (lf 8707601867903835865096) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 8707908135768241799218) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143082815497) (lf 6715389547731715719196) (lf 18143082815497) (lf 18143082815497)) (node (lf 3959775259) (lf 1117024657037197396) (lf 3959775259) (lf 3959775259)) (node (lf 15503777959) (lf 1044926379994693644) (lf 15503777959) (lf 15503777959)) (lf 3260709)) (node (node (lf 12550643867) (lf 95663149137960) (lf 12550643867) (lf 12550643867)) (node (lf 120410416439435) (lf 1062930883168428052) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856946281) (lf 909834886801080340) (lf 62129856946281) (lf 62129856946281)) (lf 3318163)) (node (node (lf 1035927981061849222) (lf 8855274919476792344620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804116066455) (lf 945864779774967878) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 1044925280483475492) (lf 16577880247) (lf 16577880247)) (lf 1008895937198424092))) (node (node (node (lf 11208351879) (lf 8855211853688846254096) (lf 11208351879) (lf 11208351879)) (node (lf 8929061901273685835922) (lf 1135030259721961524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876647) (lf 801715506368626696) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 945866985576218698) (lf 8658034801) (lf 8658034801))) (node (node (lf 10403094675) (lf 9150368772665060474908) (lf 10403094675) (lf 10403094675)) (node (lf 8389042221) (lf 1004411577682149384) (lf 8389042221) (lf 8389042221)) (node (lf 136355080093924) (lf 108864805060620) (lf 136355080093924) (lf 136355080093924)) (lf 3457327)) (node (node (lf 120956816408724) (lf 1080966172666970152) (lf 120956816408724) (lf 120956816408724)) (node (lf 16040714443) (lf 1062939679261450276) (lf 16040714443) (lf 16040714443)) (node (lf 1974509) (lf 1044916484390453268) (lf 1974509) (lf 1974509)) (lf 3309929)) (node (node (lf 58827831894059) (lf 8265105209906579554348) (lf 58827831894059) (lf 58827831894059)) (node (lf 103972048137830297584173128) (lf 1062960569982378058) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775554793) (lf 9002812839971183280166) (lf 136905775554793) (lf 136905775554793)) (lf 138549404860456))) (node (node (node (lf 79174032212100) (lf 1134986279256490000) (lf 79174032212100) (lf 79174032212100)) (node (lf 3557072917) (lf 981897974504865864) (lf 3557072917) (lf 3557072917)) (node (lf 1990819) (lf 8707754990291166740488) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 1062970471492714588) (lf 3219847) (lf 3219847))) (node (node (lf 10537312403) (lf 981870486714122268) (lf 10537312403) (lf 10537312403)) (node (lf 13222035588) (lf 122606955347980) (lf 13222035588) (lf 13222035588)) (node (lf 1941613) (lf 1062977062656868364) (lf 1941613) (lf 1941613)) (lf 3260743)) (node (node (lf 2214830097) (lf 1080981565829988392) (lf 2214830097) (lf 2214830097)) (node (lf 63228026200147) (lf 122608701227050) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 765702102512386084) (lf 16577880243) (lf 16577880243)) (lf 3449251)) (node (node (lf 3020251173) (lf 1135002771930906670) (lf 3020251173) (lf 3020251173)) (node (lf 9224371956382669815962) (lf 1062977070374420584) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 8707691958588081111082) (lf 16980599003) (lf 16980599003)) (lf 1080959579020197934)))) (node (node (node (node (lf 1204363) (lf 1135009371618508858) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 100060390408244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 105181121531399715726983196) (lf 666607517547266056) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224653533) (lf 9002902918560800620594) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5301985295) (lf 85765396955164) (lf 5301985295) (lf 5301985295)) (node (lf 1107986125593821334) (lf 1080977167783460942) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892455) (lf 765702099425329164) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 8707908158857985982556) (lf 3277077) (lf 3277077))) (node (node (lf 101165137297544) (lf 837764092583575592) (lf 101165137297544) (lf 101165137297544)) (node (lf 57729259986953) (lf 1004403881905946644) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211023) (lf 882803393432010772) (lf 7584211023) (lf 7584211023)) (lf 3293523)) (node (node (lf 94569074278532) (lf 981879282806980652) (lf 94569074278532) (lf 94569074278532)) (node (lf 51133264076821) (lf 122609640964178) (lf 51133264076821) (lf 51133264076821)) (node (lf 138555110105316) (lf 945863684893851684) (lf 138555110105316) (lf 138555110105316)) (lf 837759150552727568))) (node (node (node (lf 13221666949) (lf 702640712344371216) (lf 13221666949) (lf 13221666949)) (node (lf 1974445) (lf 1117005965339246644) (lf 1974445) (lf 1974445)) (node (lf 1827031) (lf 6789149491433807593480) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 1098979471933505592) (lf 2105567) (lf 2105567))) (node (node (lf 1224996691971784712) (lf 7895981168451274506268) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 102816283967642) (lf 9150666042126304673878) (lf 102816283967642) (lf 102816283967642)) (node (lf 66527500738633) (lf 107763548373004) (lf 66527500738633) (lf 66527500738633)) (lf 3227943)) (node (node (lf 12550627467) (lf 102258474123304) (lf 12550627467) (lf 12550627467)) (node (lf 1053955576127045770) (lf 1004396186398179364) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723048) (lf 1044942875622440980) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3473761)) (node (node (lf 31338833174537) (lf 981879282807144492) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108007568553853078) (lf 1062958370959122502) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 9003001990056021557284) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3489988643))) (node (node (node (lf 13356032135) (lf 783705504831881232) (lf 13356032135) (lf 13356032135)) (node (lf 3557187621) (lf 100061195862070) (lf 3557187621) (lf 3557187621)) (node (lf 1892581) (lf 828737104132898824) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 1062960575888064586) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161207443) (lf 85766739230748) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 1004418174752014344) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 120959433146380) (lf 7315742795) (lf 7315742795)) (lf 3277107)) (node (node (lf 270359) (lf 119852807815208) (lf 270359) (lf 270359)) (node (lf 16040714383) (lf 801731999512805414) (lf 16040714383) (lf 16040714383)) (node (lf 2105585) (lf 9003056024455457079316) (lf 2105585) (lf 2105585)) (lf 3441009)) (node (node (lf 102816082665643) (lf 8855419034664868462636) (lf 102816082665643) (lf 102816082665643)) (node (lf 104576584825608357357961242) (lf 115455096979538) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 891820489499525158) (lf 141303956283577) (lf 141303956283577)) (lf 837764099630121004))) (node (node (node (lf 2885902347) (lf 927820693310603280) (lf 2885902347) (lf 2885902347)) (node (lf 1499191) (lf 131948912214088) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 1044909887320686600) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 1099008064604766316) (lf 3482023) (lf 3482023))) (node (node (lf 3691175955) (lf 1134992876326420508) (lf 3691175955) (lf 3691175955)) (node (lf 1630279) (lf 122608834625548) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 6567779561946705330196) (lf 8389533805) (lf 8389533805)) (lf 3408201)) (node (node (lf 303139) (lf 1117012562409111592) (lf 303139) (lf 303139)) (node (lf 102158438020456222141603906) (lf 107764085415986) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 6789203550022498926628) (lf 2007157) (lf 2007157)) (lf 3187075)) (node (node (lf 7315234859) (lf 95663149350958) (lf 7315234859) (lf 7315234859)) (node (lf 68725987057755) (lf 666607512983797768) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 1062957275608350762) (lf 16846250203) (lf 16846250203)) (lf 102265520603188))))))
set_option maxRecDepth 524288 in
private def p21389 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3da61798f689e4f12dc7934f9b82f63cca79fc4e31e7d3ca62be8f289df7121477d4edd830e3b72782c2e71e090be617682f89d6b109475a4f99807a067a0d0c18703410d86220836083d7062c0f541ef831607ba0f6c18b03d90bd617682f486870bc41a1433d85e20cf219dc2f10675167e0c6859e870f0bcc1c341b7831206da0d9c189036507c60c581f0849f06341274253831a094a1c7c2f3071d0e261798388836306240d8431785de0c5a1e0c43f07810efe21f83be877b10fc1de4257831a095a128c18d04a109560c6825483e7062c0f9431585de0c52188c2ef06210c4e1778312867f0bc419f434185e20d021c6c2f307190ee621f83b8877710fc1dd4451887611421fbc43d07ed0fce21e83f287eb10f41fa4ead85e23ab2055c2ef01553e261578f889ecb0bcc7b24f4d83163d327cbc4991e593cee0c38f3a9dcf10fc7734f09831a3c22761c03f1d8506d625b81b48d5b1ab40b44f958916134c7c9c46b0b2d1b163bb86c49edf04347b781208dcb1ddc3724f9183be0afa7c7c13702a5068e0d881b3001a117c0d14de19bc2379a7c6c225010607ba76fc6a10ed90c66283850b08f105060a08ede8157017c25b8318814f02ac05380269f1711b400e8f1c9f1316cc085829a9d5304fc7544d399f120e4c1d08d389f13398c1cd8d3a9f0f17dc212862687170bcc1c54de19bc20e6c6894e678736399a7c2c48909ad3e0e09885f106ea0f7a7c0c5f905811136219844c8a4f0f441e3897485f700ec17d45258a4e149423c429782160a5a7bfc73d0eeb1ddc3ba4f7d886605e420884489ef730440a48c209ef312b42694f77844607b27bac49504223afa79ac49b1e693dce6a18e73072a39aa677ccef19360e5467a438b8afa0e2a7b8c65f0a1a18927b7c43f0d023d9c2dc83be871703941c54f0d8cbe3c347b184789edb10ec33084509ed705ac08f474f89c201ec22e81db0e9e1b4637686d0983330640a48c0285fb010417e4f6981b60e327b3c053036d3d9621e843f070d3d8e25a84b10c99092e0c2824a9ec30bcc06d838a9ebf17e41614f0d8cbe3c327aec66305c93d6e179838a9eb312840248f57899a1d5e03887570d0f1cdc3434f5582160a7276ac189095a06ca369ced50da53d4e04d82209ea317e41624f4f826e05627a6c4f5011607c27a5c42706e106960c3849903493d260c1807b03b9337e737831f1c99336666f8ce3068a33627a3c10d07793d161a38e769e8705ac0904f418ade15cc1604f3f830602040ee4f3d82d6049279dc49b0082068a79cc0cf006a09f41cd8ee91e6f3b8c07846a18e6e1a82351c6ed0d453cd60208ebe8e9311a423586048d0312dc34046cd891212b478f46bf87a21122355c66f05c91a4e3318628825305ec32d84330a420b8404d82b30e721cfc3c487630d561b4c3c386930ec23cd411080bd017e14f429f81d10946011c03d802b09c211f40ee86cf0d9a1cdc3b8867b0e921afc005845d035a03fc2d381690c6e04a42f582c49e6b1484170809b043d3cce219865b08953cc636d869a8bc70bbc220843f0631176e2ed85e30c993cbe1d080f08db71dfc36d4f2d830e00f40d14f2b88f216442884f2981ca0e3a143c2df050d06d60c4805f045606d2793c28b0d013c963c486d29e4710cc225814f0e761a9e3c286a69e4304340924f138b4a3c4a78fc5f50be611e278ec18903691a060c486809e37122c2f084d29e3317dc21286289e2f148429f4f158a4206a411047418e861d02789c2df03521484110816705113c4608582ab02493c3e3008f0d8a4a1932785c43d0c06193217cc03f05f13c262be80e504a53c1e24081989e0b129402683089e0701bc3c0c6b50d0b1e043424f0184f208140cd4e3f9b2209e471f4eff809201c277ec1c9032d182e30583a30b1d3bee0bf8033040e066a77cc17f04f207dc0cd4ef784f23bd6306858e9de703141b54ef1818a01da777c017001e01da382c7050efe1aca776c11702e93bae1cd80cf01e53ba6243827d03353b9e2de811507793b960798ee38d6e1a7e3ac869e8baf175c2ee864c9dc3174c37187890ee53b7e2fb83f29dbb123c0d04ed985e23b6276dc11902e93b6627a808b067d035606b80d502e93b461768ed08c5b110429883608c5718ac31c862c9d6706347594ed78d821be639b86f89dab1e243ad46f18efe1c12339c6730de13b4e176849b05f91b2e3bf86ca9da3124c17e4ecf8de61c1a17bc2ed05ed1c7608681748cf319e438e475389420c1a33bc6770ea51b7e33c86de8de719dc3794ecd891e3afa765c21119c53b260c381a29d8f194c29f4ec585da0be2761c2ed092e0bf2760c55d09a9067e0c3819e8d7b1dfc35e46dd8dba1dc43664ebf830e069275ec0c11d771cfc75cc7630d25146e0878113004d145e28d84610a2d3ade0848107004d3ad62fb813907e51a0602f81b68cff148432d8435013605ec22587390e7e1a0433f872f0d261d841f080bd069214f22cfc0d904a502e604880b88b33167c23185989d6703642b982529d6305ac0ac4eaf82160492756c13502720d02755c16d02b1065e0bf81969d5318e40f282c49c133824137825904d6363a704ce0904c609e46bf4e099b32097c7044ea78c7e3a9602b805b02e93a8e7518ea5005600bc6464ea59d46305c0198bfe9d4700b401880351801) (ReplayFast.packedGroup 6 0x4341df46018b560a1a0f3c60103ce0b12529c0371e26009a527c03b05ed29262598316947f042c0914a3b83de28be23084710b35289e24c81a093eb067c0d0800f08c207ba1a8cf6f06a12696245859a929f1d8429d48e58e621cea1a9c2ab0d55058e04e80bc82bb0574121815d02c60d9451f8a3b0876296411b80c3047a27d44a789a505c2027c26285030a761d943ad87151e4a3e947eb8f151fa6293c5298a2703a60454517814302e9058e52c8a550cb605741a9816102c6031411b823d13ea253c4d2850310ea3c4451348758a423c54369853c86a729641a98a548ddb04cc09a802686a7196c0ae835311ca08dc11e89f5134a1484281853d0eca1d0418483f907fa3c8a1a9c65b082a0c2439f8761046e08f44fa89a50a42140c29e415d90ea3f3c0ae855f0a9a0d8c51d8a3f013a08fc1a9894f134a1a34035809501750d4e3878f25047227d42918fd306a60882327c13902b105767e7866f08a23f3c43a864f129e057452c8f0b07f2108c2138a53149229742f6865309fe28ec03584c50a761d7c3b2875d0e021bb43b5832707be0e4c309464f9f9e3f743278f0b14b2194c52e8fe3884e11427eeca5910ea3f744d280950a0628ec4a78fdf898a01ac29d876701813f767ee823113e919f675c867c8e231cc43884fdd94b2148443a809b129e28ec7a9c4c500d63d4a7e7cf0b10ea29541b8855f0aae3f744d280951fbe3f3c0bd809b017a1a3475c8f250e7e0c243188655043e29740e881d3145e3f8609b8f509fbf104c1fe8a5d1e32294a7eec23f06e119fe09885f10cfd3f6e31d86410c513f662da864c9faf0cac7eac52306a115de2bb864c9fa7148c10f4fd1807a3afa7e4c4cd0cee1ad27e2c4f303e53c8e79181589e1721d44728fc51f92157c2a68363147628fc7858fcf847227d2785c1770126027405e868d0e1e3c942918753043e0d4e1a9835106020cac5278f0b14a53f362fb84210c513c2e11f894f134a06a40e98a27145e16f47854fc994b23f2443a88e50462253c4d2850314763e0e0bb84c500d614ec3b38f829f97039c0914fc993ea296443a88e51f8a1aac0bb8093013602f43468f2505c2253c78a8fc89df3026c2908ef89edf3dbc05e4fc590ea23940498a55082a3f2c52c855f0a9a05dc11c823f13ea253c4d2809b017a1a3475c8f250e7e3f141848a5d0c62087c3a981d103a606a45178a270bf23d44160816f1eba0a3c3264fcb82ee024c20a8f9b0e7e3ae405e809b13ea059c3b0873d0dca3c1c32d8231129e269428182db0a7a14ec52e86350386072c7ae82851f930aac5134fc7813602f27e2c4170caa0c227e1c4eb03d91c7621f871c9f8303e407b80269f4b0d9451d8fa5147d3efe75d844c9f7b3c943464fbb8be20cac1f04fb9813e0d4a7dbc60307ed0ebe2d58105075d3ed60b881209f67014c78e4fb1895a3c727d7c49305e93eb624a81a087eb04e41fa4fab8a3e0d422a0c647077d14ee2a086310a753ea601c8ec89f4f122c26b4fa58a3e0c041a94fa380723caa7d0cf1300ed3e7e09585ed06ea0f7a7c1c09301813dde1848f738e821d927b7c70f0d193d6629182209ea702fc3b3853e9e8b05c40924f399d7602fa797c03d1e57123c7644f238272294a75ec17b012a3af41844f13809e01440ba46998cf61a62786c48909a53c1e75e8f9a8e9705a43a54ef9817a14f43b3c6970ecd3bde2448f789dd300e40cf4d3981ca15f412a4793801a006407d479183123c323a7c1830e9d1e3e2488f2a8cff0ff433f478d83123dba3c5c31f1eb11e260bc8f228f0b0a9c78947839a723dca016c02d1e5d1afe32c86be8c17120c305477f890e3bda05cc17701711dde21a8f828ee30d247a2476383123dda3a9c2e11ea51b360c486cc8e8705fc79c473785ce1d4a399c0351dd11bbe2438ef8889705fc783421f85c2087a0eec18303b9076e0c181da86670ba419943098866112a181c2e706050a261738308850b0b7c14441ad830206b20d5c18103550886170822084370b8410d428385be0a12126c2df05050876170821c833305fc0cc41d9830607620cdc17f033506160c2824c87030bac1c0430585ce0c12183c2e7060d0c2e173830a86ff0bac1bf43e1886a0f821a8c43906a11bae37786ea8d931bbc36446978dde1a5a0b4c74302d11c563a187148ddb1d0c39946958e861a52005c6ed00151aee37686ba8d131bb4344467b8e6e19ea396c7370e591a2e39b868a8e3f1cdc38f47618ec61d82389c7630e251c0e3b187028daf1d8c36b46c78ec61b1a392c7770e491c9e3bb87268e031ddc38040d38f0a034a3b5c7850f051cc63c287308e471e14391470d8f0a1c323a2c7890e891cbe3c4872e8e1f1e2438746e38f121b8a3acc7590ed51cae3ac872a8e131dc438446af8efe1aba338c77f0ce11c5e3bf87168c6f1e3c31b47878f2618da3a6c78b0c6d1d2e3c886368e8f1e3431b47458f0e18da22ec74b08b91ac63a3845c8d5f1d1422e46998e9a11720b4c6b102d119f6357816881a71a64069400b8cfa002a33dc67b001519d633a800a8ce319c40054f9d86aa0d0a780c17f09063c021efc43507bd0ebe21b83ae86a710e41a9438385d60e0a224c433089111162198444888f10cc2234f8d83163e320a0c43d02810bee17682fa9ecf06247b342fd85da0bf27a3c43f1e8d)) (q (ReplayFast.packedGroup 6 0x9f461544bd840612f238fc71f0dc1303e145824e981b09e4101819a9817010417a4bff84f63a523bfc4eb0a291a8e35981968c17155c28a44bd84ee0524772819a889713a419f43838b1613fc264432d89ea0d02020c03b008200fc014800f092e124c246808d065a0e541cd8c83001e00a4196839b06e633bc0078029065a0e541cd8dbb001e00a4196838307360e5474e4383801e00a4196839b089611ec0e48029040e065c35c86a1019e00a413b838288973a846e18cf904ee3bec35c86a1019e00a41c1c14901d50cb6196905f1aad0cb61968c250726307a196c46108f60cb42258383097a343c6a981c9040e0cfc0cb834f0d6619cc80783551a9512f6230847b0726342425e83931a9913ee2148139085d12f619f81c9040e065c3598673069e403c1c983551a890e0e6868d5107060cfc359834f0ce6403c1aa8d4888970d246b083931ab10e0e0e484fa865b326c1c98c94811b00a4008800f001a182c0468383065a32646468c9b0ac61dfc780432d88c6118423d845f05d612f46b08d0d0ac605fc0e4844b1a920c7c024832d0d061acc0378095032d0cb625086730d5e403c196834f067e3542225c1c90ac60c5c1d58bff1a5a13ec35186b31aa21c5c225834097ff07242b180d1207640e2351c1c902fe158c17584fb0d661adc38b875906fe0cbc35784a31a2a1a8c1398253051634c2351c58d0b8a356227dc203032d12f6230847b097a343c27d8d0520ba0d2468344fb8ac60d246838341067e0f6c1a7900f0dee19e41bf83ad1a1112f60e48207032e1acc33984bd0692354c19f8355069e403c6a544bd8ac60724103877f032d112e1ed837e8707308c60b8c2517fe158c13c9064811b118423d845f0052003c006808d1b5e0e0c61b8ee318010e0e2b180cf05d605fc13e86a31826112c1c0838307560f6c18b83411816303425084df07ba117460787590d3e163c7758607028e10b2225c27d02fe1c8433c87170d761da422587330b1e163425e84fb08b91a8e13e817f18ee1c8435186bb1dd6025c3994c77a0c6158c067838107560c5c63b83ad190136be23d8daf1b65403e250831f00920c1a77ac0cf201d3b8e13d8ee31de936be13d8daea05713841008f489b5f36bc771c76d0d423a560a48eea9b5f11ec74a8563019e1184810906b0ac6033c1c183db068236e41a48dae9d2b033c13e8e949b67033c13d8db31d2b07247714db384f632ac6d98e949e6f0a2c0db4e958ede3bd26d9c27b019e41a2410c5f90c4906b625181ac811b11ec014808d182a033c65681c904ee3b8a046c0cf08f600a40468dc51916072413b8ee31b890236014808d187209dc067906718710236067846108f600a400782eb1d2a0d246d9833f20ba0d3c6d684a1063e012418388210df61a8c005808d01d93a560678029040e07240cb82771e6d3a1614582528c17118c22f8029002200348158e850c163a846e18cf904ee033c01490668c17033c23d80290ac63a646db8cf102fe081c13e906d0e660e0c35c86b707b61a843ac8eeb0b1e182c0a38607085a3a52836c27d20d71c84834c6a301e140ae6ae8d5f1a16308464b902b07560c5c6a383ad1aad40ae6ab902b062e29ec18e8d46a057158c1b98ee72056419677d877f8d6e1d643bf502b84ce094c6954e8586e63a1418b83ab1dce41a4832902b1d4141a68158cf8a0cb033c8158dc320ca419e79b8efaa0cb09941298e38a057033c2b183810e421a8c078826904fa094c6c64e85a056339c6d58e851d0e418e1038742a057033c1d69063063a321c6448c351822158c0bf8207070240ac3995063875a0dcc53d9061821a0eea82fc3950726357a7f4c5bd1fd14176230845f06aa0c5400b833ea0b70f8c7b450598c42415e248859c94e7001c0c24a718d721a8407548ef94e229cc20088eea083118482050558ce21a6a829c46b08c6135a77ac39b0ac63bd2828c207032d413e25084caa09b003475f504b88d21442824c49f0365411e2488595208b11c42885043892218842ca504188e2165a81fc4f5011607ca818d031032d40f63438070a07740ac1c05039805e099c225503789c21aba81ac0111d8940ce234833ea05b11fc134902c9f9312047e4844aa0631e04038502f8f02065a816c565204140ae38f86b8a05315741b3502786aa3b62812c4a10605408e02a8316a04317141d0858ca03f00d4078501d891a0bd280dc4e90a2140660788edf0b19405e3108598a02b17140ae5013863e128402482889dc703c47718198a02315ac0688380a01f1a84078500d88c6402e0088ec8a013123417c5007891a0bea802c5711ed13aee75d8ff0a007126476480390241400601c8fff89323b227fec05303613fee290853c8aef15ec2bb4ff9821a114431d83be9fef168c1e685ca9feb027c7ea43f3821a0482051c1430c060fca050c0a10146009a7f9c66708a1058e0bd81629fe305ec2264fef8b5604141424fed8a3e14f27f5c4c113153fa608a83c09fcf168c2e74fe58266054a72dccd90ee2396a06fc0e301be05d27eec50309fe27aa7e7c13702e93e9609b82c48c0304143004f8d89d607ba7b7c1371ebd3c8e2b9859a89b705b47c682c489b3136422f84da9e273aec05e46e9820a16ac0b486e9050d19f633e80bc9e1712442cb41ad808e06b252ec0d9049d296608a83be94ab) (q (ReplayFast.packedGroup 6 0x12e42f2901516d918de21f8441171e02ac5b1462981322c2c25184a10bc710fc2208af48ad7085c04c8af28ad310fc2208b308acf09ac12f8b7c89f31a2437d443185f202647618afc88030c6c5d14217842e02645778f9708022fda215c17b1e0d10068348afc86f3060c23e9036842f191431f82170c52085c04c8379160a1844586437985f202647cc803d0c8a10ec0b7843d04162c141628af702b223bc15a8af90653036412a84631d910be604c8aee842f02646ac8aee813302646968099042e408459142179616085c23e8099207610f422090211b5e2e8c17c8b7717762e7c0c1820109c20bac358874f0de6085419e833b002e11a42f18b9706360eb47828f1d16cd0c1e27c84c885f340ec6d7864502de2e7c2b1856b17662e0c1628eea8433161455c4217813240845d7404b81322c2c200876300962ce410c82171b5e2f9210cc43f0882128c2508b34842f086481d842b090205fc21e8441042e137419d4219a07610ac01984810d66065c35181c715ce04745c8421785d61b2c3578f490ad6158c1598b891dd62ff2025c763013240ec200842b16160be43458b1700963f8c5918adb1649012e220843f06522b145578b2d042e2c540558b2500f600cc21d8431009607246988aca80970bac270848102fe065c35986b50d9619cc357867703b615a42b384cb0a6e14e431b86d70e2608847fa804b060d085e17584e100f600cc240817f087e10c421e8441037a065c35986b50d961abc33b81db0ad2159c2658217043214e431b87131faa272c1bc89c8962f40ec0c782128d17418c04c42f98ec6026481d840108562c2c21e844120c60cf419d801708d211842f182f9006612040bf8b9717762e7c1738b170d66414435181c70d152c5e27086cb0d5e40ac2b5856305662e0c7758bb28ec7026481d8b17207610f4220833b08c20be45bb442b840e07e45bd44019a5a02621eec0d1030902661ee84010ec62ca404c8b6f069210aa345cad5023a2e32215c68b01322d345da842b17352ed65858bdd1b5e2f242b1847d0c1a3c0413c86b70eb2163c1c98bcc96df10043b18b2901322dbc1a48b9a8357128c02381c303552dbe01e8ed28d1700a4019868b169a3b4c5cd468b8692026604c80330d162d62351c4811df902665da8ae717b22c2c3458b590392120404c86a28d173cec5d7409996de01f4174817f090219c40cb80c70d721a2c04c803f175d026621d844101f6051c04c80b306d12ed631f811d05c92dce01b8ef096df10fc2208049008e2cd65e080ab16dd2ca63b1840103ea08241018f9916b124162e3815c8ec710043b190691ab224123b1c3dd08021d8c6ac9069168d1d8e6d7843b087a2fbc8348bb3161612040bf8b2920d218fc3248b9b173e2eec5c182e901a215ac13390650d661b6c357818509ba138c1598b77041a1d8c5b381bd16692ca68348b0b0c8a05bc6a280d91f7e2ca4108820d058a2d1c0bf848116e61acc5cd8bb3173e2eec5bb82e90ac6138c3574b73806612040cb8bb5038e06f45c98c0f16e534c60628368976b09e48324b318946128459e80ab16912ca68348b291a622d1a594cb0b16522cc45da81bd039204745674bb59f7e41a45da4fbf8ae641625dac63f0c922cd62f2843f124e10ec495892f07962e8a598c63f05c92ca68348b291662071c5c6864502de0a2c1628a5c96632e6c21e892908820cac4914b298c7e088c7c6801703620a2c1724adb863e293c5654401a0ce0f760b783dd15b62cd40aa8400955f10fc22084a309422c540558b2488032cec585863f0876192459885e50b8a0e745578ab30802242a56dcb2907ba0d1c5858bdd176a2b6c2e28bcc976b18fc32485e495b72f746d78bc9072e2c2c5e68a8106420c6c56d8bab176902fe7df80be977710fc22084a309422d9c0558b96955f10f45574b6d887e11045b680ab17752f1621f844116e602ac5e2506b8a6a0db2594cbd1165241a45d34b2986922fc21eec3dd1d862e9c1a38b9a920b080c5a343dd9aa205bc21e8b351652055459683dd20d624141c88b30a0d7053459a5065890240be019819a9dd715cc06c8254841f083c7ba442b887605bc21e8ec308552f567bf85d2961740bc5ea8eeb1615343602a85e297ef191431f843b087a18942144bab887e11046864b0b97562c2a5f7c62108512eae5fb906517de419c5d5906989260be2833c43b02de10f42155065a05e0d1c5ea5063887e10f4220833d0676007c238838ea0bf0aac172502f9a5a40ba81dc43d0882022c27a8342a07315cc12a502f97ee2eac8108eeb17a9408621e8441067a0cec00784611d89351621f843d1a893f8e21f843d08820c441898469002e0d0a76fc0f11dbe163a7e9c09f1fa53dd601e81a49e6305e474a83089dd70d245854ee582e60482771c65b1f363a567b9853e80e740bc0394db3863e2e8c5dd83130622003422f8ec49b5f10fc21e8d4c9ab312541088fd09aa315c47b2442b82a610aa6a6c0db0711352624a8211034135161798f2895ff00e47ba4af595fe02ac57a4d31892a3f42696c43d08823456274833a9a1b01541894d078cc23f8a677c60302860b12207c433081e160435f8c999efe173a64ac0cd0aca09a40788c819e62061263bc47f2041313602681aa9847081c3994c1f83f2313260dcc1b04ce09a460b4c1b9836) (ReplayFast.packedGroup 6 0x275e1de83b902260c521efc27b1b7504c62f8813107bd27364e689e30792276a4e6c3d5079a275a317c62f079a0f144e9462f939a0f4c4ed45d58982131c49645d18baa18bc2e84713962e0c4418a83f300321c4c0a880fa993304e41c64c7b82720552222c6590b0a10342224c5b8b0a160c4b94bf786963372577c3bf17ee0ee256dc08303dd2a0e54d8a830b0a28f2388cadb0e222bba60dcc1b142231362c4815c9847160c2c089449837160c2c089f0888b32642224c0f898e0c9a5ffc49b093239fa1fac42507e9113632c844c976b024c45c4b91803e006405846858c6e1a1418f8b78971319644c346378c6e2e245da8dc296f32e445bc4bb584d209f46c646c18d822ed25fecc3504ce316a5fbc10f07192fce0b5829e97df003418a4be78cb611325c4c6371a151a163428b8897cb1b941424be199be31aa5eec31f1b352f3620989d480e700bc03946118c2218347224bc9990e31ec1a48c10978b12941854bc1828604ec1c64bbb805e1a8c18f80491e052ee608a829c976b12946264bab9dc23fba5d1c6e305092e7e06f838c973731c45cbce53063a39c25c8c18f183630941328c5c971f016c0db4b8d856213625c4cdad1a0a09a46c14b858cb22d325bdc05f1e392dbe02d8b6e96f3306c61c42198b060862207c5a5081d2dde67e82691ac91b0636086f91e092dbe14881b696db3a6c6ab82691c5d2dae27f89a696d316942e74b67863e394a5b1c99d13aa160c4e94b5181be0e3a5a6c3d516932f542264b398b4a174a59ac7750ebd2cc66ce834919452cb682a80f2965316242c289ea964b24b42828988962f015418a4b158aca03340c24af9802e07ba374c4370dd11d3e100874e881f194420744bd82f612f2370c4810dc12bde0bf8c2295eb00c45ff4aef813e3f5a56dc1311f752b5e2038f9e8347061c0d146bf88661afa567c2e11e2929661008a588d4700bc35141ad838606b2399c17f0e652b2e01c8ecc958b039c10b443d887a3ad252cc07b09c2076a4e5c3e30681272606a80fa920b16f452c44a9894e12a4326440f87a2103a143c5a5050d23be02e83128ec712bc18a47138c8e10fc08983bf0dbf01640ba468b8d16349c12f8d088d1709dc1308d888d0b1a1413382651a951a16690827d1c3d18de31b8e3904fa34aa31bc26704ca357a314c94b12820f3c4a245e79ec63a940db45e38aee09522b4c52d08f112f604d8f131f35114e3378450880302241f583408497092c1ccc4971d8605cc17d8120868710ec2208d3085f325a41e5896c849705cc17c80e702420e6417c824b019e40045a38481006a12f457e42f99746012c25c821705f22d1c6d78b9f075a12045d1804b080210ec21f834315aa07240178a8714f60f443c54343974618fc21f8649097204742f48b8d0b92071c4bc43318ae6165a17ec20b058909c613082771681092e22982fd006a12040bf827100960b9c068843f087a11045b38bb304fa0e6c5cf82f31e520e247b28b83018e007c00c846b0ac211c41a18b9b06622b547b3827f1e3a092c36f845d0446138c5bb4331890205fc17380490dc21acc33986710d5e0cc480742fd84e20bf45a3843f087a2e7c1c4900d1ec9114e17e8271073335445cf42fd84e20e545d1427185fa118c7b2849704e2124c5fb42fd85f6012c21f843d1e760bf481a838885fb0bf456f839515c10bf60738ea305fa2d441ca8b5285fb0c7c24081c91dfe1a1435a82770dc109c61388bf307362f82138c3a307322f9a055c6f90d71012e25c89cb0096039c772404b975609c45a485e3015611ac25c848100960bf413b803504060524538819a85fb10fc21e80c7019e0e3c3b142718156117c7d440ab8c7e192425c8d0d04e202ac17e863708a62d2410b9001178a179c13a890488a709c405582fd0c6e09ac25c89cb04e202ac6a2876305fa18dc01a81c70902066435c86a116da033c1ca80f084e334345b4805302e619241238271053606da138cd0d16d23d9c7d9827108a62d248008bc504d2091c7c48b6d200205742e28bc488a709c42408265042a2da41118b790bc600d40fc807b03361acc36586db03b6116c345427189722aba068c4b9093e128c25080d10c521c4c6868271042e15a4229825f0155114e24f84a3094218a43898d0d04e20bf4477863685fb3434229427189461284314871301a2127c5b482710ad23ea48008463178a09d41348637139202aa138c26504e202ac17e86368c53018c0b9862901ce04824e4cb6905170a2c12980191e6d18a625c8628815710fc22080aa91df034425c821704d615a2068c4a1094603445b646e183920662345c27f05162e14066824a81a3128425180d10d162f12229cb6905fb014c79b40d18942128c0688d510ec503465dd84971392034422982fd0ad11a76342869c88a7128c25087130642272422984b9005e07240cc86b90d421a1c0388005203e3b0c17c40d191de12842518459093e12e45d58b691ece014c79b827f1e762e142b480d104961b84350901f155f047417c49c98942128c4e48aaf1789272625084a309720e4c1d089c90ec52abe25084a3097235443b18395139523be25084a3097223bc4e5c0990bc527266d782f881572e140558b6091df05cc7e54763887e11045b580ab17711c4e21f844115ae02ac567468b8afe1284251863f0c92)))) (q (q (ReplayFast.packedGroup 6 0x10ec2208ba717a20d245f8855706cd2e9e8108ba6a1870eb480950c184720daa85fc1390846055a85ec5711e8d42ee042833ea173124428850b78286180c16150b585620b92859c49705e942c62458594a14b0bc424890a4a14f2cbc85350af97420e741c98ba507c62e7283ed07d08f142b60b683f69f6f050c7db50ab8bf617fc23c50a9844629f2853cb3307422fa2597c39d07462cba852c4e908f1138e2a3864c810310e421a808109c60cca851c4690a2942862d885e4a13f09f4370437f886a10dc2b1837ea13b1cac37b5025887210dc812509b8e560f62096c049060901fe365807f03ba04b4338509987ce0e341c485b514a901d603a812480df00ac037504f8d66413a84bc6fb0ce61aec827c7510d46140c82750958b82160407ac5991d35027e04f80f48b2700e402980768b2316442c9852e865b022c196509180be42526fcd09104fa099c68f4c499bf237f418f8c48976b02545da4bdd985e2f746d15095896e0c52849c5b9077d424668182691b01423e234846109ad42362bb825095072a0c6268a310b062a02626c5811899422e2bc85750c9942262da864d0af20f02843c4ad036d3d662b7856d0c9917b624c859c880b17b420286128b5f027c7ac45ad8b5e16b423c4b3588461142291cb350a4542161578f54a107196c7f846d38986195c04d8f170da62b3a840c5b10562043452a907f9e42048c01b906ea0fb00841a04f538b620efa1c2c38507ed2bbe290809b1ea5275e22f846313ae2bbc1c68019062941b6836895c9ca70c44729907b89661932838c4a909a117d623084710be9162662d858882ab3d0c0aa4eb581f203dc0538175026a3f022fac5f51d6916260ae89710b12262a7fac4c112993d360c4822e9e0f3d341174bef89822fbc2914a71898214848388ff68443148411086d30a47195c78340f58a463fd407a8220823f042c08f4199806a29c40cc50798ae20e1a83bc4c10ba520be1e2882ea0eb117c2348512a0e707fc6bd5071966a14fa837c05500ed41b64b884c112dd419e01f82f6a0cb13c419d424b89ce144a07ac7150db103be1258b0a800703d400180eea0c712ac26a5055891211a427385db09a53ee6106877e9e63196c7984e839d360c7c7414f9f819e03347074e4186ae3b626ecc2ef1bb12ffe262853a977312545ff4b7b8a463ee2370c02f0dc10fd62fb83f4951316f45dc4a7d896e2dea43ac2e110e929ee53d8a7d15260f0c544497592ea3e7a3b1c35b0ec5376625784789ae7081c6b94d938cb211226b5c1c1038e35aa698cdd91c8206f46c94a7d94f60f446984a7b94fa2a041e58a7a9aeb26b40d489929947328c10382011ae9328e65f81fb19453d966e08f6519ed327e10481ff040a327a64ac2b5192941462288366a07702241f681449a2732d40a48d12a06f0e6c66d5035993a07f46b14fcb9f9607dc1018cbe9a27340c68981bd1a7d32d665a8ca3037a338280acf670f0140361e983cd154d3dde1e983cd1205244e48388f907a6244a258c4b1036514f632d8f770a793f5e7a181529ecf3dcc7b38fd71b91321e1018cc6980730440e08c02988b403464381c1188940360e581bf1bdd37de6cb8cd503f237da7b3c2071ecd3f8e63f8c41037a30ca7ebc201187d3dce7eb8f729ecf06ec7b34fd78402081c61447818f0237bc6e081bb190d1e063c08c37037a31123c0c1c90f0114ce257835b0a653f5626384c5156d3f2e6ba81fd1945376e10181f7195d05060a0844a9b2b32a40dd8cb698fb31f46008d6d83fa30a26b3c04d0d3131f663081f91875318660181bd182130fe65481c3193930b63a18c7c8f0335bc0e18dc080db00bc03687810335309e6b38c3f186a309c0e08c2c987f30fc0e381b9188530fe61f8c609acf359c0e581bf038a35b26b3cddb1ace070c6ca4ddb839206ec6ed4c698902121473d4c3f837a30fa625cc1d18e60e6c6344c3b989606f461d4fbb8ac6163a416c3cd07a620b2698c3c7150d25d669883cd07aa25d27cfc9650a4e25727c4c96512ba0f444b04dc99b92070c0e48d629b9335ec0dd8dc89ee730140fd8c009ecf07ec6574f6583f2380a60fcc13183e30da781c02f1e0606627a4cda503ee37fa2beceb7024903962be80e49e53192c78ac0df07113c1e260853e9e0b191c25789d71ca53c062d282829dfb3dcc29d413f9f0204fc7af41df83be3e92766c6471d993a2e20983089cb713b41ab833a99eb192c27781f31d46020c0ba4cd999ea0d24745477199b2396c3b8834b1cbd1b5e36b86e69dc313942884b498cb2168c1e58b4881cb03941c646238842188a5e2c04d17892e160bd8b849da70c3c0304ecd86b629521eec56507b93a8e0438ea29d6b166c3114ea58ae6094a534c5a30b4a29a2751c4ef03e5394e25783109c3f117c23085329b5b168c5114d9d8b4a11126c1c4ed067d02c6006800f0161354602c83149a8b13bc0f74d3193060f244bc4d2d810e05d2389c63d0c8e295422884af0e2511161e8844497df2cd42e847e18fc61f8423c479183523fba253c4a709a91c4e5f787128a4b11ac23885328533190c32586470a4a1e440c5818d1a59044614d829902223c7209fc13f03dd34b614f816b058d34360c4818d05311d36321863d0c491cc6398874c8ad3139428a452f8a5e15a2682c62f13b726f44e283c71375) (q (ReplayFast.packedGroup 6 0x7c00b807908fa13e42c584d1201e256c0d8846b0df61bcc19b8115071e002c35686b0834b11f40e49097209e403c36584f8830301041a48e0d006e02245c1800f018a3e82063c35511dd023e25184a11b9e0e0c7054037860e010401b8dcf011e313c0e1804700560d24706834b1c2606946f984a308fa2dfc5c08e110642031c0c084cb099a14e429b85c90b8601c434186cb0d7a40ac0d686010dca1d1c3e385ef06f10606020808f189e0c1c7088321006e373c0e1804700561d5a063c041011e313c1838e11064200dc6e781c3008e00ac251847d018e38642e28f56818f01040478c4f060e384419080371b9e070c1a48e0d0696384c0d28df30402031c05a835506d20d9c1208920818f01045c1834b1c260d2470680c707c602dc06f8c54818f0d2c0208e13089e38440478c4f0692383418380371b9e11645c180b520ba0d547298f05067a3f6432684210b62165205ac0410642070c0158e0b016a404a047c307008200dc6e784a308fa0d2c70983491c1a0314047833d067e0dac1b483e308d211842388535084238447078b171c16013418d83ad00120a2470c86730b2a1d442e084c8811f010406283491c1a0d2c7098307006e373c0d28df300f6128c0c0834f06aa382c02680c705e206ac1a480411c1a0d2c70983eb02d6383c01b8dcf1c1601341738307034a37cc270807b0946060423e86f30d6238441dd831b075a2a14441837d011e19d2063c2e707c6272c2388f691a3e00c41bd86fb018e002a1bdc30b07560e1a178c041006e373c1a48e0d06aa382c0268359069e0d2c7098307034a37cc03d818105ce2e0c7768d1f00623e7c33a86f303571cdc18d8e10834b116423e84f51db2409c20089cb069e382c1c08e0f042a01bc6278e11063600241d68e190d8206f46c0803904160692037d00f1dae06aa01bc041069238341c18e0b034e0d2c7098459060e2e0c01b84691ec6100419f844f0abe0d3c1ac8371016603140ba8ea7189e0c7c024900f06f61bec36786890b1601bc0d881cb0522381a01bc30700820d2470683831c16069c17886cf0d961acc1bd8c4f00a603142c980771b0200dc77d82771a3d0dee37c84a105ce11f41a580411c260d24706802b0092403c809834f013e3b6419e8df307c6060c03d874f1c1e0dec33d42f1834e0d240208e0d0696384c22c858b1e3a06cc7d980450032313c27c82f11be613d4200838085e301041a48e0d0706382c183900f0df61aec379802b063e1284173818908fa0d2c7098183040201ec27086a30cea1ac46c085610d0e0bc41c686ad9c1e3fa41bd837d15090bc62b082f107c60cd470784790ac6126470c4687867a0f8c7078fe906f629d227cc349008238341a7809f1db213e22c5c041042a088c27cca591be513461a480411c1a005c0458f1d1be6085452c445989e20fa41a0438386aa42421c0c2c3207d0c1e0208e150aba010470a817fa1c61362080d08b0719034e84d86f6816f02141ac833c816b13e477f408d88d6118c268407f87d24192039c55d09b10106833807300824074695404186920d2c020847d069201cc1c08f3b07060c7c8338cff00fe072469290972186349a03fc383009200ac23e8073069634a458d8b1905ce0dcc1f18f3b065a33fc68c817f040e072403d84e11776413c84b8671016e02d403f90130202034c3564009875a128417385c50726158c0468009000a0a2437b86730de61d643a886b1060e162a1c1c07306920e0407690671a410e068338d2281db41741aa8ec5001a003c8198314811b158c2508483075a17141c087190e2e19dc3b4838280e701cc00882f680e71a1c0768c5900c63cec07384f7203a0bd485982f7011a389c6c380731c5103b622c868701da316479d8349069638846298d85203a388c039c32100e5116662c8f3b0696362c7168e2b04fa2bdc35b875908b24074719468781da0d241a586871c42389c1cd90b31c6138867108c531c591a1e076834906960e841ca86871c56314c8598e249c5742cc71a4687a16638aa076c46305e901ce23e8031040e1a8c0e486b900e61a84343809300e200140764c5986920d2c0204c558ae2314e1f1838c80830bd452782f708c23164629800f0082272c62a4459839200d42e28c77064211647e44d2f84ee097c69750858b66421283bc5a3079a41da77cc17701263be2871c6692169438623084710b392eee0e48bba818f031c1c650df8912153c2884fd9887e3f6280cc57704ad3036231851082c3158c06790188183121c60640bb8176058406050dd88920ea4391873aa1a317e4349421d8a4206a4868821ca1b7117c235859c95f306cc0d8846915f13bf677e8f9aa1b305ac0a950d78aae145a86ac139084a0562869c06b18fd2e7e057908b173d34b60f580831a59434636b82828c97190c325863d09523c6a156c2ad0b6617a274ac65b1d2a420a867c3e5070d0446234847104aa0442611cc2312a143362748340a19711cc2338518a19332ac663c1f7198d431e0c58187042543161048ca0a013063c6fc8e1904ca350a7eecfdd13ce14145614f4d88de119c2694f4988d211842684d6783163d32651c90514fa2a225d1cca31e912d367388d41072a39a259cc3d50cb2131c15381a916722d343b9815f17452fc60c1807b0ce12f460c08d66974f402404c4b05960a) (ReplayFast.packedGroup 6 0x164a13fc7150f16119c239801b048608f42898021030e06240c5827f0a0214440d4879884ff09fc38a846708e6006c121823d0a2600840c3818903161f5c40f81a903a6372c1028d6284ff008438a801b047a119c23982430a261e2c13f87d70352062c0c381890cf509fe0c6818b003a09fc0c381890a020cac3cccd6f03ee372a38ac01b047a06340c58715003a1e643d8881305b61f7238ac01b047a0a5c38a87dc8f17006c121823d106a1e2c3f44799831a06240c582c1057e19045f9478b831a062c168881b003a0b6c3dc474f8042026c0c3818b042613dc43a874f0c9e0a5c3d8474f901a0a5e0c68189052d1c5640982d110110cae010851105b606a43d840a5804211dc0c6818708ce06243f690e305ca1fac2cb87db0556160c3ee81a91bae097c6b8401b8e2a02943f6801b0e9e432c195401b8036004c03b47158e2a1e2c16d82d70f591e2e05287150f520b643ed4715814a06340c5801d0b2514460c6818b0f760b6c16887c5003a1e9a052c23f030e119c239818b0a22084a010c78b014a0082367c6cf0e2a1f7c16a87b28e2b0b2416587a88d9f1f6c3ff82cf0f59164e2c987db0ffe0b4440345938b260b3416b87de8b271fb4164881e8a3f04347a940218f161eac010859286a3377472381bd1b2d0cae0c3818b0d790b1e4a7877880431e2c11c8231004108ee2c58c611801008605284730f56008419f84670a2a08ec16387151a0e1e6419587a9012a1b3a195c7ab012605dc36787e50fce147c04e832b06a11e663cc8795012e1b3e28186ce8e2b119c00984211d8a1dc2367c1871956062c66342c788e6119c28a87e9030e119c0c580131d8a2e8a11dc187031608ec3d087e9106a025428290c884771ef411d818d03160b1c3d282db0f2a0074168879e858f061c0c58095219108ee3de87ab0f321f943f6809d0ca63fb43b287151f560cac3f382c70fbe19bc59a82d30f51029623987ab00420cfc11d80a504661b3c6b347bd8a0613fc3f646cf88e6119c28a801b030e11bc0c58013018a1d8c76284d50d9e2e8c3dd46cf830e13e423b846708e60624237818b0f023d9c3f487e1098a2f240dd86ce8f5702bc2988d668c4f17dc313479188ee119c7f9859a8f171e443c587f308ee063423387ab0fde0b243ec823f0fee1ef487182ab0ff23d343f884c30492166c71c47ab8fde1e2c3f982cd1eba1fea3c8c7ef21c61fd42c287f889a71574269478b831a062c00e87ab0fde3e0416c87fa858f050c1634777856216623acc5b114aa043412182b120fd149e0e181c91ad10be629382f8889b11347aa4757807601da3a8c1c31bc112962528bd08e9f1f5c3d2806b10551d1e1c98e6487230e741c88e6a858f06340c58603058d1cde2ab82128e63122428846f985623d7236ec55700491b3e6f1831f1bbd1b0631085188d7b3dcc60f46438c86189a358c5f91ee11ab632086268d1339fc730834919c91a1e2d187310eed1a0e32b8ef88cf7376c81a4675898e0a9c5c2466982e20d82300c5211e6111d632b8a7085e719b41724015802a0bcc871860108e918b615187908c03180441483c7104518061e6882e8b3b054c25ec16b024511d68718831105a2092236ccdb07263392232d0e302b90bbe04984bc85db05bc3264185856a061436e8f3e803b04dc15f4015802a031400e801484cb09e413b8d5a804b39c472c834919b9005623282ed08da0bbc00a8ec117c1005617688010c0231ac6d080150f920bb40c881c90fc61674737401585da200423a80251016094c708826704ca09247398d3b002a20522cec46508da135426b82351f16421200ac475004a119400a859d1ede03ea300c465002a3b222f7c6410c4917261fd86be8b8705ec05e444982f63c4c1844417882e05e432a83c315ae239422445bd9d721cfc184459585563d722c9c23906d9162e61f81c91b29007600e801500ed10ae049842a85e70bbc17990608ac302bc316455f84f2362229cc2af147d14de27f853c89f32cc46d244d19f1213444c183d312d913461ea83cf12e1132626482791a5d13262648d0f04c633fa264c26104f6363a251c61f0c32193222dc3d11521113625985bd20450a5e1558296875b169459c438f85562a221c1c4b30b62408a1c0c413081a25ca015cdf900550df627284e70c990dee2b8859c86f319742f4430798d2369423e8da2855b19a415642f187a20f0c4bc42898cc62082120cd43073a34f20d6c4f3058506ae22d8184834b342c1308d8c830315c485240c98192407a08ac3951de9031e15a8a7303b902d631090b8811f302c17b4079821a01062d883bc806f05ec226402ba012369a005cbb510a5002602083491c1a00dc0428089002e2e0c1a58e1302ea002470583550ec6031c18a83b708d20cec1f4864d089e157c1b34009808200246e78181189e0d2470680371c22007c183834b1c260bfc00585c51c32315470783ad0169002e0e1802b08fa1e2a004c0411c220c1c0c08c4f06420d247068037011202145c18175003e003c23e834b1c26069c1c18e0b034a360400581cb1c0e3ffc5b78e1908d600246298e0e801701040c08c4f069238341c18e0b0092384418383210056002c81e86ce8017010418383491c1a00dc0458df31c22060462783831c16012417381a7064200ac0448085170605d404784e10306))) (q (ReplayFast.packedGroup 6 0x126423941e9831a07a424c820b034107a679d8bb2831b09ec36b8f3b164503be12c80ef172609e413d8b43042e2c7a077c25903da2df40b98649031a03bc0d3829d1d661b6412c81ed16fa15cc3248173031a03bc0d3829d04a60044128849903d23afa0c6c173031a048a0f4c64502de0bf20c6c48b04b207b45be8573031a19140b9863f02de19247598eeb03d20a720f6c25904c6098412f829f03da1a6458f429f96762d7417c8ac483db15ac0b981ed1e5e400a0f6c56b091617845a981ed0d2e2cf20f6c2470c9205cc0d3829f0bc20d14582901716b2122c2cd847108d619140b782c31e360a6c11c823f03da2cfc0ff82b5131e06a44d442f99e5e2d7210bcf2f042d0bc62f0848b134a11ac269429b887610fc33d82f905e2260a12cc259053614442478ec90022159c322816f0342082c16290391f2e09b458e456784de0a6c2888f2f04da2cea288c29b04da085a0f4c1e91e450a6e36f82a102e6192414d81a7053a1ba214dc6df054203bc24586d90dbe0a8432281730c7e05bc32485671a1a0a6c14e85731e463bac0f4c511032a163c0f482c48dd3159c09146df84d609bc5ae456785423acc2b3825916811b6636c827704d62c7a36ccb4304da2c4a36bcf2f15891b3e26084c5115d1b361088f348d333e5c5a146978aba3de233dc43b087e0be44b84675879a2a92301c47108c614521a2c345087611041b3404b808e012402543458aae180c1a28b0d068e2f621a2c34b068a2c02301d021175e0d2c57e45b387a23df22c7c2af0b6642142f484ad1f663aba2aac2f705ea003422f831489c714c42208b9e821f155427140c78aca120c30684e10b1e1da436586db018d0016002810f07750cc624585e10661050e0a1860319de0b0c04585ad9e123eda204c413081229422d4c27d1a39169e03181268b2717844d242ef882a0bba2c8c17701223f4c7de8fc68afb28cc51b83c3146114f624485128a6f017436f452f8286180c051838b0585022e04584f503dd146e7b581528a23069c7b184ad01dd0a4e14985be81e302b40134005877224142da82528003000400280f089ab17dc3124479882614da23bc4ad09a911ce805903888df12bc83d4015802a42aa233c0150dd90e1600a85ac8633005475a42e9802a164216fc0150af90ae600a852e8533005414c40a1802a028215bc0151f810a5e00a8a5284ff005418c424d802a1b32124c0150f1d087600a8f1e83af005475b41d5802a146a013c015004d065600a8478832707ec1038cae82fb372461d8c2882d332cc0de8cd282bf0e743a3413d8b4a19d208fc65720ed03fe2bc90ce818300cc06040a78556047a03ac10900e9029609e83848043005410a8021014d008e766871280370b7c3744013802a03fc0c6818b00363e040af87df02d20ad42398467014a14d428a802308ee11bc0098103084a3b1483e8179997e37fc1a48dfa82d303fc2398467014a14d428a818d00263b1470b80091995057e052853501fe061c23384730a2a140c13f81f703fa32aa052c46700263b1405280ff0316061c7e587e8814b090c052410382b6056475687711d8618aa07fc23d014b029411f80ff02061eec16487c08207029411f80ff0042061c0c4818b21c6040c0d4867b004206a423b818d030e119c0c487db0492359413c859b1bad040e38a82c9052e1ff207fc01b014a06340c58f810042061c0c4823f052e1f7c3e28809035219ea052c0a5004206340c5801b1f021e7c40d87c5052e202436990e31039029600d8f5d014a03fc3e78103052e2042081c021031a061c0c4846f049206a46b2827904ee375c6888f1b1ba6072408e8c3c81ff006c7ae80a5004206340c3818908de03fc3cb82970f3a09240d48d6504f2375c78d853d1ba503fe01080230036435405280ff052e203433f8d07101d03fe00a8021013611dc237846708e641f400d80231eba0a84124817902be03fc3e5867f1a0e1f3207fc24900420b840c6818702fa06240c581a9159e2d7c6e38d651ba21b5436c81d703aa0adc0ca819305d21b940b48283020603fc2d485a70d31057e010809b00363d74150815f043a06a456786d70499087687187d282f3008429082e10cae169410e82b902f21e1c0af86eb050d0ae601084350da61f2a10ec0210be20ae410e87ca82f3169432b802101361484170818d0f0e1d1434b875b1ff6002405e40a580421e6c40287c1052e1ff43698464804706340c5801b1f0205e405281870d9e008c3d684c90f2218841094179831a062c00d8f8102f214443cf82cb0f35008e011801301f5144611e8592865719847e641798042006c0528661031a062c7c086cf047e05e416588050f820a5c19590b50da605720bcc01b031a062c7c08179052e20220bcc01b031a062c7c087c50ffe008401181870312004c0d4881701f603a467e825f1a2102960c6818b00363e042888179014a06340c5801b1f02206c3dc82cb100905e60bc87368a7b130c87187a282f3164c0bc823d0042148427b853d07f2196c20a83fd0f2a1d3c3d340a5814a164a288c8190a221eda0bcc17b02f208f43ca4737a18e164a38ac2970fb9164e0c6818b00363e0436745118596200a195c7b105961ff213fc1870316321c6be40a5830e062c39b401b831a062c00d823d04fe1eec19582c10c720292195c01b047a) (q (ReplayFast.packedGroup 6 0x369c6d083931b3d1d163a28da09027199c3308598902324844e284c3138513b66498d41069234da19dc4ed0675203e238833a901b272c2388c5287df0fbc06f480b9d4a037607080dd02e920260ae86ed1282130c51c46ed898e3fd2276c4ed0dd9201e1f18388900b438485c480389e613bc2ec454188be412a220c5410881200665880091ba91ffe1aa9033162d0e1628783848ffb3d6c3c147fb88b20d8232ec137010d0e1632e83848a27118c28946cf8d9e245426388ac8ff3117c85147f788e230323fac27704be34aa3e3cd8104c2340a063c263018d164e2818b6a865300f4194452d8a5a164a2d9c6590b6517ee2bd87c6814b17ec05247f387c611841a0801f08c60e32285c50b0a0e1fc600981948fdf12d40f44161873605823f6c0c50a4d139620a8f308747038c84c434589ca0d121cfc27704f234ca120c3a3073e09021d1ce6d1ce60e8c69d47eb84f2098c6c547e999b23a7233ac67515650b9e2b282e68143004c05047e78ca2160c2e647e5940a06a45314087810e07ca3f1c44314f602661e783d50131037e06f810084ff142c32f827f043a3f623a3c74703d10e161c285e50c2a07a23f0c08906791f7e3e689ce8f2f04e43cb47dd835226523edc3c913491f4e3e987db13820f4c4f147db879e0f444e245279fc6149c6f481bb1b6d1e5e17681370f2d1f6679085e68faf364471e81c918bd1f4e4dd89d307aa273a11ac46908e216fc11a47cf88de1e3a3e6c40d17991f2e65381fd1af11f2610181f71985162e63e8dc903fa162a3e3c2bd01c2095a09dc2c50276191416047c58f8a33040fb8ca48f8b07f41018d768f7b105420688a688831104849819482d305a465047bba19207f41018d7c8c7f18fc65244a588be3e4a173c2e7094918263048db88f73080c66a47b7839607148398f648f6708240ff87b3180a070c65747b3841207fc662431386220c4c22f904c8f631d3c10486e0840336dc0e58c3283f737dc0fd82011ae507ee65081fb19791eb63c087ab840a08242c58c008f4f07bc23082f48f4b197c31247a3876207a23d0c08703e11e7e17c8f1a8ba7195c2e9479d8792166a38fc4ab21250f761ee871f202117961c285e48f370374322479786fa18123cac3c91e151e462188f5a8f1f012c18b478b8792166c22f85be80b7016c0d847879e1239a22dbc5b703d11dbe6cc8d7f04d23402360c19f03420034360474f99ae338418f8c08800b3c2400247479fb216e40ca47459b360c6c6d14737911e21bc166887c8e2b037c7ad439f87420e7c73c471388de0c522ddcd3f183a0c7c69a45b78b7616dc0ca46ed89e207a2375c6570cb22a422ecc5d90bbe07a2374c4eb03290ede14f859e80bb01741db46e19cf62d9c63846df812e025441e46d986fa128c28c46d78b7e128a360c45f036d1ad624886c08d33186c1e446978792065233dc11b02e919de23381748c9b075c09141d583aa0eea324d09d07ad02ce059815c8bb716942ed4645853e094a253c54b094d0fbe1f782ec8bc7178c42845ff8bee0512059c5ff016518fe1028609840633ca2ffc3d5079a29322f3c9cd138a26f41e589c0876f0edc52445e39342265409e89988bb706a41538baa8baf042c0ba4593866a17fc85683608b1f153c24490628afb1984210845087cf0ec41f283e70af916365279067024115f60f4804b0ec515de08681228adf194431986090b9915ae010822e8acf088c045405b80b6015c0ba4537810e05d2126c24d138613fc4e3424d8a06141454c424b8912093412545118922415c870856d0ade043c28944d38b6217a2025c04b0a6d11be025846e821f012c08744cb809642321bec04b06f9040602581008947012c25144a9809634b2243c04b203111ce0258f148883012c844443f8096178a21dc04b20e10c6602583188863012c84543c980963d621ccc04b1f410d1602590548687012c4e442fd8096179a17cc04b09510a7e0258576853b012c7e740df8096037a14bc04b052d0a6e0258f6284e3012c2ed42598096175a11ac04b1e1d07b60258eda81ab012c06a41e9809619320bac04b02e90636025908b16a105ce02585370629034633390a0813f06a404f404b8686012a059ca37079628ca04cc3c91551012e0b981ed15c206345a9843b088207a404c843b0882034402581c90dc2120478186b5016619dc83584ca83db2b8421f8441046a36cc585417383da05cc57590b315a905ce0b98121031a2b3424380991b5e2b7c2b1839304b216343b786bb15aa0634566809920d22b2477d8ae684b336bc56f8393013210ec21f8a45079629020f6c1ed013210ec21f857c846b10ec220902883db10ec220832103d340a4585418d8dae3b920b7cfb1046a3de2077c46b0b350266077809903d205bc13b8aae82df05bc0c68399168d07a60c6848b01de02642f0816f03da3c8c138811d163902660c6816f01de07b40f48acd15a209dc2b98ac90b2602620f4c1e9031a3b94073843083d306340b780ef03da178424581e91e462d020f4c18d03d206ec24580ef0bc207b4791869716c107a60c6848b01de17840f681e91e462e1a0f4c18d01de178414d418d82de06345ae81e9203a2eca0f4c27701322c420c6c16f04f22d1c13c827b16262e9c579416f82de07b479d8b8282df19140b781e9058a063479d8bb3042f) (ReplayFast.packedGroup 6 0x189a136c095107508b61168ada83973454866853104da072a137c0a906d909b600b81b684d70e7c135826f04da343a1cfc39f1b3209ec680442b882a10aa1efc0dd049d099613283df1a111d5e7d7801c8e3f3d0c7a8405380a61d5a02bc6810ac2015a356c1551d56018234ece831905190e008863d9d0a11ac79b461999ea0d822efc0550ec5173e53f84c3150116b62d28dac8af71c7c7a98f0c887716b412842c5849e15ec16242b78c2a186c21d40718d3a01c20aac013056e05522bcc0931139143e32c85ce8a1322bc049884e85fb10c417e41d9856a0762243c16d02a5112e042844a857b1304552428d851a0a3c15e82ed02e9109e2138486858f195c26182c70b9912d613d8d0a890f09e464481bb1be111be54d82d911f9109e13c81c9037a311a1c2c4b51566098c4098d6503863632149c3b90525015e53e81b10962015c1b040f1990a36fc0dd8dec815302a407842e98c7a190a06bc63b0d59007600e80d7100a177c2f080130c424144174838487cb29a453585ab157d05060a08d1484531f8c1e983c51579035e00e8a7300571884823401da1c608c41558a73003a121c106821109b208f417186df06e20dac11483e506b60d7406b8a7d158a1fdc01582fd02322aa442488191096024c41f40d78026143c2848619084e108456a85790f9e11bc09d8f4301ae26f21f2c3f704f22f72114c4d902ba202447583d31cdd0076871823105c608f41558487041a084427b84d912d208a454187f70f2e298c25a896707ca0b3400e8954896b2acc5264229855608f4118896914e60dc41718487041a084427b8229084e108456a83e5096a1e8c53f4ad594ae132406d8d4d004604024b4c96902b92b4650f86d312812b3e47e83c711e9184620086108ceb19d41de4acd9092048225ac81504f212d2052c0a5049d206640c8814955312d4131868294bf024c11d484982a205d23d1c9ff11022a043698a5e8d07313c6e781bb1b010f964248963114a2594341893485fb3da41f287a3155108a622786810a12186421385ff05fa08cc115822908020d841b54ac98af63e92562c7f706d60d7443e42bd82ea0af44114ab384be09e462e81c91c7129ce2298a72955f093c265825101ba0d7c2924aa988623d821ffcfeb13110e4620d84191161057e1c8815e872f292c1ff8a4287230e441cb83911ce52a9616385d28af304341de863b0ce90b0667780e50581057e736815f1cf10b0616082bf0af22f02544c4c30a7512d66d38c730376379a1f7ca7d0366016c25884b502d605b41f783c094e708f41b842b782b204d415b4a71861e0db2531c59f04a6041c0904a5794c60392204c409081a295a3cbc1b300b606c425884b508d63d0c3cb87928133026453d4a6399de34e22fdc1b300b617ec14d4a5181c640ea526cc391b86070c6b848139872098c6154487890e2924248881308a24164310904492bb024c05d4487823a29241068211047a0b8c11882ab21c62e342298ffd149a13244ae8f4b1fca121a526c80902ba23ac73783d312d3287c51c894113de1b4c435495d86d613247848a510f06186441f8a4d12ba04ec265495d9d9a344c4ae8971079a25a2529cd0b04f6370a528c7f7085a33bc1284487890e3e3c677842c8fd71fac6df825f1c69157e52882630abd2946718825f1b7519d632086470e8d026604c8674949b09946d04a49818a0dc2485c7d70d0215821cbc3971cc523ae4f88945148e2884369886e907f242c48488eb119e20fc36988a68bff06cc14d85f9036606c402d829b002e00642ff4a3798e20d2c6044a059cfa399c69f43f798e6395418f8e7c802b00541fb49e38b12308c0ae49c9992640dc672421d843a1892429c04b02ea05cc05480268a6f020c29b42018402214c0ae82a7132926f618b878f002e051236fccdd18120c84670400b8dbe002a308c35902e910a63088e490c1e390a089d0b7085102b608980ad1da50b6e48d82db12a1142e34c861508de142a4d8c4631d7d0b6e16d889e9353318c6ee81c31c8d263e218838692f30f24858495b898a279a4a7c92d09fe24c2477c097012a20fa472c3b50e2907ee35581fa90fb03741294441821a1d1c2208647217a37620fdc1fb104b0bcc7ae851683f73d740938f991e8a3cf438e81fb21c616644ba86091236209471f4875864231921b4c24306d11f668718072840324bc48e82a5123507ee8718073024e3c4409282f310ea20c45c7845f04023f440fd42019eba41d20fdc20103f61f6243ac073024e3e64613485385520a8c4d848358a6215840578f06905b026c79c419585f20652415cf8d0f891f5e29881ca84031f5c10081c710551af6619831f1b51072e057822e837f20b460181cb037e32da0fdc6bd03f520c61118af8905f07a423785be905b334c60381c319651ee641687b91b2d20b610290c48d3b1a74001482b838a31fa3dbc4910c06166a113c2271a891af63db86bc87733b9c34083b9077612d45c7482981c20b12412c26b04de36ea411c0dd04a920862818b24890f121c12b84631dc1207e64e814919f9207606680cf1c4d206e1ca8e570692336a2ecc5df0792176231fc20319ed144e23885128c131824104863e8f7736d4684839b1b75181664f87ba8bb318142ec4817902e206613c825f1c31205e6d382631b010e162848384902b))))) (q (q (q (ReplayFast.packedGroup 6 0x62e0c581d703e207bc010829c87bb09a458a43ad844627d203bc011003201da189c54504fd0c3e2ab8370859b1b7c1018da0858b080c6b642bd8aae00720a7c1770126053a11bc821129d08ce48f8e9882ff212c0e484f882ab131456141258a422fba06ecced199a0f7467c40c389fe0af2050c999138e0b344d9409f8292338a046c3b1096615d42df4027848605fc0134075948e13fc525405d811a2692013c0c507ee419c1fb8155061e030c0138075024a3c8418b805d01ba03ba013c09f01f203dc08c80a102ea04d409c8027200a3e5c158809f053a05d411982a10b32341c1558237095220443028fdb1e8e0b12187c15507ee0c4c04f80f701f2046405086ad056203bc11b82ab036508ce121801d0426180423084711006166a0aac313013e0fdc07c80f70bb6030c121811901420a740ba813502720554013862f04660aac158823708a60b8c52e84a90c6e0c3c33a815f075a1f142c584d08ceb3da429281008c6f11cc4da815f128a13442af4233813e046406182328c5f3cb46ac84610c073e743b845db87ee030c1898f11013e03e407b81190142180c356829d14ba0ac4121823708a60b8c1f7869d0bb629ec2af4233853a090c119801d042640fc3b84603847a3e62089cf6f022502860508848833320740cc460184661f7a2ddc6030ff21b5a1fbcfd7013d06b656d81ad0951027e062809e86f317e43308624813f027c189c23d03f503761bc90da813f027c80e80c5013e08f479d90b305ee0bd42c690671f5e003c22f846108c605ac0b8810d02162dbc3c78715046e298c0f786050d0a1fb406e874313310b163f0892a81bb2de431b81c903862ddc526409f818a027c1218b8c813f08f412180c305560ac411b82e300260b141b2845301ba027c189862f021a0fcc011871d0e8a1e4c18a82fd08be11a433a43139f32289c0cf8fad13ea0fcc008831312421e0c1fb409f846e0b8c155824301ba0ac415085bb0c020d0c3c9800f03621b8411d89b1133226ec4e289ab138626e44c885850b4a027c1a482c68c03090c06e83f31e86016c37087ed13b61eb42c587970a2d16ee1218f99144e067c7d681a113ea0fcc0088e1f0f221e0c2e7895b12d10b1611b82b10556030c11e82c50dbe16ec3f183430f26003c0d88601137a1342300c2431b421fb410189250baa18023f1c3f312c2273405987e305aa244a2ddcf991f5a06841f98f430b76117c3c742c5846e0ac41558243058a26b41a18793001e06c437087ed137b1f4c4d8c7ad1f1a162a370c6e1128126b61f981210bb629ec08382651d4a1a2a162cf99144e067c0d089f507e63d0c0088463058a1c542ed8a7b0f06173c5b647459ff20e8c830462f8dbe090c4d6862f040608243a28da50ff20c424d6c6df12c3090c6d082030baa39ba495c91b124a24744958d9d125d127666b83491c950876009849d0439174e7bf85d291fb2a3c2618a8c8683316c2c0895085db0d84044834105d920a636788a511fa130c47d47df810e084a2e7c5cf20d9180644d892d1256246420886008b9f3f542e743ad937624941d689ce859f313459489a68313093c12880111361009e0c4805f004d0b2616782c91052226a3e6c089067d0fc63e687de86830fc41a043ad932626b41d689d292b726ec2818a7e92431c5429287908d0b2484342891a81df117c07740a3885e028a408c2430f6d03862b980e081bb0374408492385563d54482c63b05c91d3e3a78e7d090639ea3a7c47d08fe39fa375cd4104f639fa2edc15d1012287c519894113de02cc2ed46518ca2246a2edc6eb0bb51b8649082d511491a765f0869d016516ee2dd874f0dc2052410489bc902321f429286448feb25844918a928bab241440885d512b506963fa81a4937b22cc44d88b9118223141d688b68fdf1fbc16d49b58b161f862f387ec87d70fac3f0499f985e0c846d1499b8d1209e427c49699c0633dc6ae8ea11c6e00c464a49319cf63384475c3491cb90fde624874f0dc20fdc06380088d7b23ac698469d8d3a25a44cf831d13351a7634e86bd126236da35ec6bd04ce315c18f8e1a815b0ee4056499f97fa32224cdcdab1d0e099c70e496986360c8435e8c5104ce31e2498c2671c5d12d621384b51499248e26384c31521247e7008e9b018e38ba162c2c514c5245e1048ca88f5b181441887ac920b24bc2ea89208d7b1af4190831b18610b9e06682e68e8724143a1831d191230846168c34920b0c6c1908c0b18e9204e43e8adb10251d0e7438e811a8e1d0c6d548eb9b7a06e46f5483b816e1f8438e43ed9076226a19ec3ed0679228e6ff807b19c5215673e8e151bfa031c73d484b98e2319c1a48c08800b24140024711933626344cf8711132d1f363e6841913c920fe4ea899d059a26d23f7c83b05ae22c23a8c091122d1d2662587511409194648f82cd12610b2616a82c91145184e48c891f12461c4449444b18ca2184a204c1b309621d243f7439788120e5a063c1ff018d134e33384d2845b13bc11646e983161ba23c5c63b0f151f2e3039094872f0e5c522467d813a19f23e4c7c90f9520ee16c82d5126120a6165891e9027094c41482508fef03642cf8ac9049d072e19681ca8f9f024c42a479789d604fc7e146279236214452f88b4859f227c48d82cf127d0386129825101c23d421cfc6610842) (ReplayFast.packedGroup 6 0x2f432c85bc864b14dc0f7431f8cae194c54d430f81ba3ee2156c01d0a2d0a36013830e849732a40fe8d7a83f30ef41dd84b30629076e049890e83b33aec2e141b784160eb20dac51706e2341c005402f9a8640740178a4f184900be6af8c9b03b635842d3802f0d9a343a017cd33005e12040da81f5041a1a8c68d86b300f61b2c0db86751a9506de53e8f27042a076400441b5890200bc0da8d4b063e080c0db41db9abe326c14681f908fa0c7c0ed41f98692352c0768d5283b708140dbc1c90c4d06d68548d1b14fa08540db8c25036a357c0fc807b0d46155c35986cb03b6137406e8514836f06d46af805f096e0c9c7d98d0f044606dc68d8c9b03f2155c15685d4836b0c942a8824b1dee06d413881fa865f08e41558ffc864f3cec6a14325a00e350a146cf3b1a1d00be64d8325051a00bc6b08d4301da0d246a9402f9a2e0c94240802f1ab50c961018c9a805f06ec023802f06420c746af858f1a950296784843b1f6e0292191c4e907c6272c72d801f071a0404231861f0aa6406a17fc2b51b990b7e15a8996856f3d3c11881f2853f124424e82b6852f009c1b5428d8d0a352a032c065128105fe11d878102fe23aa114c013052e0b7a0ccc1370fee0afa098ce691cfe0e6c6a0409f813e350206fc80b0d15034614f828c80f308141018cb880d3123c23b406581a201944a58d0712a2251420c814700d2108c4a480792166166406f8e630ae204ba06fc373045101e603c8e73011e037a03cc949128a1f042c38c4d0cce04c403c894706ea398c79d906705ea293c3dd85391aaa118c5318198826304bc23884630862129c2f2412f804e0e341c38f6900ee0fca06fce731d220bd47d787f30fd101a66838ff30b32313474b406588ca110c03283230b8201ca032c945004e211c068817b01be111c39d870d0e721cbc37680650afe0d0432f8069025e24fc0988f87129104be35885f912361e9404a84f7069901a603284b901a2037c04782ff1cd901962e08945004e211c068817b01be111c39e8725074a0dcc0478065129210f42cc8e7280cb009c42380d102f6037c223873d0e4a25141d2865921ba033c37681470f861efc1bb80651d7a17c2032c0e7097e12ec0bd84470e721cbc39e877500c60194034812701d60a8434d850f0d5e19c4319832f025e0f8217fc945011e0344013884701be05ec223873d0e4a1ce4397851f08860c8c37686590e0215fc1a0842512920dd44a3810d05fe0c940318e4d159a0d7418942ff85fe0c7c1e08ebd0c823dc448d4323928a009c423894b01a205ec06f84470e721cbc39e87250e02133c193832305fe147c747808f19bd147e4a28373074a0d04212894901ca04c47b7893e899f037c73a82f7011e419c17a80111d26118c63d838c81bf10344a240d181a21a740ae40d18d7a1bf433289450c520f141b18b35128e034403c851f0046133c6a880de8dfb251431483c50cce2cd44a3802700f2147c011836b06ba037a35ecd070c511a761e989448d0f090c42380950be308fc48d428f8c760a3c322440785e6091216ec2dd080e17c421a8686817f19641ea806b017d169e15085a6801333440048faf1c311a16240867583920c7c313c049005d00260048e3a8bdf0f8c19645bb8c7617ba283cd070947009c1b841958c3a185c1e481948927011c0dd802e891303bc24c869688db21444cc806b12350a4e155887c81bb16c424980270cea141c2ab849509221224231846108be145c1b8836b08a615f427b85170cc602bc298828d09c61a1425182ab056216ec0e5829307561c7448587a10566047406e881508da080c40c862681bb173c40b862711de0372342c4c90f06291c43788e1128a3e0c518446d88da337233ac0270c6f155c317c6ab06e1172e6988d6b0d7916c62ab8543804e0912283c0270aae141c22983708a0f3d2c28b428d851a21f2145c46308be0a2a24ec65f0916185428385430d3206521bdc03920dd0da65cd884b063a12721b3c4510cd60daa189c36906cd034606885b100f2275c1bd43018d3a22f42e588c311720c4c46283010c5e0c941e28759117d18be33a83018b96230c31b88c1062623141b188bb11720bfc1808684862722f445c83d30d3a0c4c607889a86271c0c45e86371182172c46188b90c5e22ec1e987a90dfe1c8c33a8301117e04348308ff9212616341b983f9074a1604463857d062620ec01246758dfa1c3c31788bb0b9619d44614703917a172c46188b90c5e22ec1e9869d05fe0c9437e870f0ceb2dec11c88b28c5f18dc46085cb06c6230a2e5c8bd0c5e22e431a86310d3a22d487188c509820f4c19385850e061de42e5462f8c5e19d432b88bd0d3a14fc3af870111720c9e1e983268daf0aac651469d804e1a7441c4637a1c618dc462469d917201ac44d46858a3e22fa33ac4c3113518de013883902f618dc461866d0cea231c17282a1055622dc20788bc8c6f009c31b88c70ceb226c45a82a91eba0aac45b85a5088a22f231bc839082619540bd83090e7e1d8427f889b151218be87188c4859b0b3432d8b88859b260432b8982858b1b7c166820303fa0b141908d7a8c0320ac304458b8476162c1048f8d0f01176e4c687dd123514f612c8978868b0d1429e45bf9cda2fdc738422986ea01e44a34099813208a453d43f78066065a017c02f2061)) (q (ReplayFast.packedGroup 6 0x1e0c4ce880910de01d404a8cf682f30164084811d1f1d048e0328d0721ad019608482bf057a016409180390212047401384531f1e108c15f8d07090e084c0bc847109de078c279812f03060ac48208783013a08fc2e782ab0526069439b806502ba28843698a46830709c4847417980b2048c01c82130212046c08e8f8f046207fa091c0590212047401384531f1e07d415f8ef10732061402781231f52400423084630f063ab4411820b15fe13b40bc86888247042415f82bd00b2042408d811d004e114c7c7906f1de2013c1098423065a048c11f8296824715840c1410980b204240b8804f024603e4778410980b2114c08483290b390426009800d002e0424424864c8653004c07c81170ced0afe527805885670acc5f0405980b2114a0ebc1d702e90ace159831d063631ba159c8751ca1016602c8423004e004c3558fd7023203dc07c9067109202a405b86dd06d50166355842300b23c44683802700260ac43bb8fd7023203dc07c884901520dac11f80730aae34147cc87ad01b216240324059856604340098121159a03dc07c815100b202a442981f908d63da2159c10d07760efc2da812e813b438c01388610566282404e89ff14220afc506802710c205ec05f8936857f284415989ff004e218449b84c7052e08fc03985571326025415f8a130a0a33da15fcd07119e0b544f842b3942227fc15f83d5141a0d8c1e68a0b021a16341608a1113fe283c260802710c224dc26c806b00022ffc3b28695017602544c982b3003a39ea160c10d06aa0d643a28174857f27fc508802710c20afc50686591fe21cf4380893700d6303a15fc2bf06c6283a15fc9ff0a6a136450884c10d560afc6838a130b32306c74d42bf93fe009c430893700d6233c63f811d1aae0524678407980f2327214fc013053d0abe2db864484cf1dbc69782670b5105a61578168856b0b0452841c1838206e40e38dee856708fc31742af855e06e40e38cb6838337040e08d6e855f32a40e08c9c851f323c64681bd192d0a2e82990b0842f05742608a3083ff14dc0f941dd8356002413d8d1e83570984131802e832b32b460a81bb1975015601d8054830740fc30c416f85163b220b0c25f205d04c62ec859881e7396c1ab8421062503ae06e833e81b3036410182091b890366656820519f5033e0ff8e0503fa33ea066c8ef0f9e0c0204fc88f09fe2232038c54d0a6501b63f28964808f16142d2850e805301c40148f8f19c6033c038809f008e385c69c82171cfe39a42b18d411cf62bd4350876d18ee39c2023c09f008e37fc15a80cd008e37fc15a8029028e01c40368d40819b265c0fe8ce280db03340fa8ecb00f600c4075869b0d961b6c0d581dc805301c46a080471bfe01b406c809f0052385c15a88dd02923b2a014c0d9013e01c46a080cf1cf6085c73f874f0051027e0388d4104c21bac10b8e1680db338c04f806c81b301c402380d91cfe2ee48008fff1e82004407982af0e3e165a079cea5057d036615980711a82033c73d847f04f6036470b8029805203cc2e28e7081e705740b082af0f0d00a60388d41005200c4765819e81b30f7436d8769205a39c2038c0cf1e5a2ee40388e7b1ce2171423240719e5a2ee42318047019e39ec1318e1706520a2c2cf8de500e23f8408e82af18e2070c2c4407181b200f407d40479ce2033c73d820b036e3ba47cc81a1033e289c6f28c711a82027c5dc80290dd6011c0e18321074201c2067cf3b07b63b7479780cf02b604c410580f2826339dc73f862b0dd6183c47340f39e7637fc76e8f2f019e056c6718fa318e20ffc1ed8f2b0052003424785e102de0a3c6f28e17008e033413087af17e20e2a067c1951dba082c79d8f2f0dd639fc67183ff07b63cac0148011001a3e8c6ff88a3019e385c1ec80f2819f37fc0c186eb18e218f46f2804714ae39a409882eb019e2cb2147cf2b0022123c147903921a20cc21ffcf2f1e7635020cac48f030e17841ff8f950c963d240ca43ff8bc2152c14cc55b0fb50a3e147857306623a9481c861d0c2e07a414c879e87b73cec797809e87b30e8473841ff83fe082466442bf9e860afa1d5c3cb1b250e2e34d80ea869f0ffc4b340ff81fe1e0a0c2c02720de0e8c1cc40f3829200c40668565056a3204079417982f2332c70b83491c1905e60bc80c7030a397a19fc4e90c150a460628eef0ffd015602a8ef084fb0a4402d419b97ca1b5208acf250dc61e12065c5a5135d03266008209186d021647e895e80db07f418040198032004477840358fe63b140078011101900b624287210e2e1aec3b484250335001e04280a9067d00061e08205022a0d2467083c1090a137c0009067192d00066788001216633e2000cb07161209f439983a1006a1acc35c8ced0de21a8439680c9149e30440168001000e032c0668ccd071603941d583db06660d3c21d83d900da05ec33e443b863a155467344258a0a3eea1f0c0cd0aca3b7a1e0c11506920f04670418584f603342b28184878304541a48f3b1951045667488eb20ce33a44758d4f1e7636c41038e8921663a341d0873304fa1ae43508149000500d635c803504fa04521dec6470f150d060139080867b19841a0428f8c8e0a3a044c08906790eb624b879c874b15442bd439b8cbe142a1c3c17111c90dde0138842868317dc311432782f6) (q (ReplayFast.packedGroup 6 0x27044dc836506c606d2022c34b175900c600180311d862e52018c003009a012424580310df61aec0298bad00fa153c5cc84e9203602d430a861b00260be40c090a502820d5c34c4031887210dc018830515a601145b940538006122c026806915a604745c58f97168a121410383f7037215740294069809a000c2ae8f97168a081c24283f7038a06ec5c58b65095a3c6a024c04d00062ea481286fb0d7602045d6804900d22b4a040c04d1752409403e8089173101f600186f50e121bec35d8439086a01f40408333068e2dd422a84dd174a083c7df86b5168a2e040fa81608113155c2748003092210dc80d80b50c2a186c5d28013029a009c03dc37106d6341c1ab874711e901265d490250df61aec23e8049168a081c1fb81c7023a2e2a034c0ab1f2e2d12026cec3000501267cb8002806b13a414f90de8067000c8598afa805b153c145873109ce0962002d0b300070134001800500662bb479d901d149e2bc45848ac7213e1ae43968b03074200b2019d067000900b621b8433005900c621c84370259001657d8003800a000c06e80c501a60134018906700660d2c5994033809a034c06280dd00063cec002803100660dcc01a80c115ee1acc3398be901da2ef421c8437032e2fb48038ae300920c7418240358696034a019c34b179d00c679d8373086e10cc1fc9067006a0304593901d149e2bdc5e98ad90d721cb40eb802d8b8a0c841eb40058006037406280d3009a00145e3837f0e421aec8338f3b164e2bdc5a540058006037406280d3009a03b40028437203a293c0478be303062b72002cf3b0df61bdc35d867906fe0d2c0608af720ce2caa001c0dd018a01340698483086a10dc2198b99000a2e74175856306fe1c8438c86790da21bcc001831306aa2e540e48b65005a0cb44198abb16ea3fa42708a5908ba0854824402d800601340698005018a10cc016843d120e024c013888a805b10cc06d400381a60314002834b174a03745cc802d000600cc19e80308067031406e8b99087210d421b8aa305822a72018c439086e108c019836306ca00c404f8093120500ce550890109fe024c54f8243111100c621183e9089e061c1ab835506ca14b419b8747019a06740ea400581a600141a58ba4800b03745cc80c5086a10cc1f18aab01ba2e642f78b7500f6034c27083e31cb602dc01680c5009a120c2278431174206347b48b21006200cc1aa8363172a065c5d4800500d22e041738b648067022419d83b502e900b606e8b99018a034c0268b4506962e940168b9d07c600cc0728b80806701345a280d3018a03745cc802d173a0d2c5d285ef018e2dd2016c03306fe09e401640dd8692034a06dc60d1569031602680dd018a429c8338ba4818b034c02680eb03c2419c06d83491732416c06288070aea29520f0c1d707422c8401a8349164d075e5d0803506922f2a075c1d720ce023c07583a117bd075e5d083931739072621c84371789066e1a48b988307404c5db40eb811e2caa06ec04d073a2cbc8338ba081a7000c5f58003175a01340c180dd177e034c572819717ea12340754197886e10cc18d85c50c924092069c003175a060c06e8bbf087210dc219831d0092034c1824183800601341d09067166d03760018bad01da2f5c06e805515c903ae00182fb175903760018bad01ba0c8480e8bf481bb01f4001804d087210d421b843305ea11ec246849b17ea2d5c2e281c907ae1ca439586f10eaa0ccc22b84cc818b0d54857880f20b503065a58b55006a2d3a055c2070d45014e23b8b64800703047d7800315f60d1c5d2400380a601347d780c101ba000c07581d70336060c36c8b9515f62c845d08197018a0e4c5ce84311ec20e1c2dc83a50dd22ea40558b74832f2e8418d831d17522b4c2a78acb061e065c5a240c5887210dc21980c516ea020438587070e561bcc1eb9025060617045d4849f1f09031601384eb0016031428c419b80a6075c06e81830182000c7d7804d16420bf45d08b9d07260dfc38d87090102066c5ba41d78aa6187c28b41838a8a15a2060cfaf01d62e62001cfaf01d62e640268faf00a6060c57d80030d6e1c2c04080c116e9000e57d869f029209ec00140c181822d1424a819b8aae1dfa0c1c3a1174103ae075805384223ebc57d804d03063ebc5a28ba1006608340cd839300a5066e06086b30e2e00cc106837f00a7014c1918b9c832f00cc0294183809a3ebc5d28183073a2e820c1c183029a2bea0c1c4350866183c20f87350d762d140608afa80a72dd45cc80530ddd031621a84331a0e0fd4555404d809a2fec7d78bb081574094767808080a71c14040404d809a2d6c79d8bb0809b2ec4587804d203a2fe2026c207009a10e435186b30ce6403c1a48bc301da2f6a026cae9018a2ba45d88b0f0066081c242900717f2060c5ed80ed178601340298b70809b128421c8437037a01340cb80ab0615060e1a48b0e82f3066c3a941318b26268c2828a5a82470f0473d411788e6263c1af836b0a563ca45c883888213004c01081e103ad019608c811703f501660bc806500b2042408e845308460afc6838027024619ac774854d00ee040421f818321c204c20c1c7830992267451582d11495048e02c810900ca3ba40bc8123023a114c21182bf1a0e009c03b82450cde0ac45c687770556093c86084e30992) (ReplayFast.packedGroup 6 0x3e6407b805903da0a74424813914ba012441880d30c0a08ac1f8818d02021fac74b83b9016501260328849053a0ac42cc811d008a3e6402c80490c0a0fc40c680f10ca1012608e806501f2009c009867700c20aac14e81ed027204d417182b101ee016401a84a9044e11c42798239020220bc056836e808b011403280f701f213ac01a404580ca03dc07c8013104a0b8c042804b0aae150c010804503da212402482e906fa15ac02f81c5052d0216412808521c60aac0cc82e301ee039408e8f9901ce14440a0818d0ca220fc09480e30472034c1c282df02f9038e288806501ee03e42a18513004207b442480e320d2057a042c0f91da205cc2d8811d21c601947cc80f701f2016411c802109b207b442482c502721f240c585cf010a0fec3fa41d780b2128a05fc17b017d05ae2868756810705ac13e4053895e014a03dc08300f5065e121819683a707d42c541c99d621ab20c3c1870911071e0fa8600835b06b40ba41c582da0bb20e0c1c106a106ee4cf8da08373097413a8cfe836b05dc7ef419d805e002412d826681db06740764097825a216404b8840833b04b404b88508253002452e802e81930324497819d025103260da898b0192260c02c88af05b205720dac1b50192260c68388af047a213c0bb823f0a1208c449d809b017a1a3c35386ab12e21d5c20d832b029e04ac4bf41b582ba03244c18d07115e03a44b8419d819201644c140c9804e213c0da892f033a261c06488af04620bbc49d41b5819204a609488ae833b08fc06488af125e04a616a815c8193009c094892f0192261c281884f02f602540ce8f330e761c341a641298252262c11f8987047a08c4427893b02f6148423c412988861344013884f036a04a486a897e836b420c11f89868253009c4278231127607d43ea87d1047e261c094867f12b1067620689708193090c427817b047e08e4497893b012a026c7e3868d1d723c9439f80c9131643544bf83fd061218c410f81d103a63f844ac40c98caa3a2a044c08904060322002c3550009066e1448eb31ebd00ae2a5802a832f14ac2948b908247212c0918193864200920c6c2cf16c5062e12581f7040633120c1c027080d060676c84f50c210236323808d06c105ce01386ab05e60dc20b0c1570c7e37020abc205122d05360a68027024e12f41cc414d807200f4093414b88de05720a0c551068904ce08c8324825b024c04a8300821f14ec3b3895c81db09b418040eb8b32313401740e381c63262072c24f1592094a06ec65705b900b6016826a81b70e044c2841912d9035e13b8279005d034e02d8139081103360c98798818f06a43a98635050901267ed804901ad031630b861d03d1030638a8782816b0da401240ab933228f42808a38813f19640ec408f9cf60c8463840899826081460040818852269a01bc851134226340bd83d5105a00da03fc027108d01f614d8f1c80f708940f540698ae601a4128825502663bac0ab861d20bd01a67c785951d65014e1ad831080971854024810f0a0d01262b684910df2166a022c1190631000e001874a806b14dc0c540338c2e07a2018c0f90ced00b606884c88057122c34b401580b21e4a002c31307d601fc227804b0e25000e002803300562e9400a8ba900622e942ae80030026011424584e9006a406c2ee82490c2a0be200ac02b174a00540198ba106420c6c5698b95005a0d2c5d6803109d20d543e6844b0cf500b600a8ba106422b4c18d8b950bbe12e40018053005a0e6c2a9804880a700ac5d28045006500b600a8ba106422b4c18d8b95097200ac016803280931e541c185e8805b2e94001802d0c3641441aa8030805b000c2a090472046134c251402b802a000c0248bad092218840298ee10a820ab45d0802d17520c8418d8ad3172a408c01584d3149100b6310802c80a701242ab8bac8093005401980490486066c0298ad31dde01a41ab8d8280d3090c777845905222e54001806917520c6c5d040698916156412c82f909ad014e034855d1751012600a80330092014c7798ad280a7014c5d4806986422e82029c34917320fac03f83131742113c18e82f902e62e52024c02706e2012400a803300a6066c2108ba1089e000c1aa835707d22e5429e831b1751014e01980530582066a029c435086e24340498890809301641b84015802a00cc21c8435086e10cc0248a85150e29d41b28883012642fc47a4049802a00145908033000610e421a84370866014c0248ba5029623c447c88f70f6a0d941b1834706962e645d683350922406c30d85f700f501260298015000a2c840198069089e2e840138439086a004c03e809311e223dc02488f280fb004c21c8435110a220443f8049872a01241f38b9c80d3014c2198005002a2c84019814911f1014e00a843508660164545804d8272054a024c003072a2e742b883e303362eb42489043057219a47a94031868e2e6200ac033009a012400a8439086a10cc53b8a79084623c4049823d10fd005600180311d8610d421b843306aa0d740cd8bad092218840298a8b104e2a1c21784fb061a21241d9801480a7000c3108363100901260018ec3087210d42198f7500922d145d68207137e27044dc842106c60932026c03300063b0c5d280450aae000c0188ec3174a0d1c5cc8355052d01260018ec3087210cc7ba8b450406)))) (q (q (ReplayFast.packedGroup 6 0xde01383630fa61a2c01b403f9dd208e433681c7007e155c51d860480171814045800b00f213e437081bd02c100fe77485570053181406c822703de012c847802d02ba17140b0400984720aac008823f0cda0ac429a8027007e3b740d08a271a923e644fa846304a6002403280cf0022068423189f51f3235245138f35001a06c402687b30051034e6fa81fd199d01364f184d5071a0132032cf99144e3cd40ee40098022068423182531dba3cd400681b1008600240c681ab09aa0e3403280c90e92274a032c585137624946ba84c71ba500260d580088087034c0ae403f84720aac00681b1047e19b41588027008600fc2ab80db00ca05744ce89990bb611b41e98c4081b718140998469211e28bc10e87ad13c60362032c2b104720aac00681b10086001c2ab8119002208fc336802700e6153432280651a0a1f4c1b18367016207e40f682fd07450196293855f00ca1dda021c2b1055619b40088043004e08fc06d854d0c8a0eb426440db808608e400681b1001e05742ab901d01a61e9c30240d3923626642ed846d098e310a065c5470562004c3bb80ef04fd02b633684c90512011a043c94b108e021c499403782ba11b401b8998815312a411a8324814703b465a891a813f08e433682ab065e020c04285fe80f70b6c3f783ec809b01144a286871391011e04f84ca808b25bc02288ad00b22604026897d07f6009c426817b21c6032435f83d10e7a1dd403d89891eba0a84155894d008e254a03dc96f008a22b402c8981009a25f41fd8027109a05ec87180c90d7e1cec3b58017059a181c2c082370809013602288ad000e0132022c04512ae0b2c4a6404580f6438c064896f129a161407480a912ee0f1c013884d02ee051c4c082cd08221afc022873d054a1c944a983a70b2a0dcc1ba80a312f902a603d8027109a05dc4b78981082202a44c4894d015a0d0406482cd0d7e161439e87750cc61654172895305422da2056c98112de0f3c4b140a985b2253203dc07b005e0b544a6407ba1c62534064896f0b0a03a403d82d9131101ee4b786ab004e21340b5832b00f625f4095814f0d52258c39283d30751027e127819707bd021e04d809e810b001c090405d949e39fa01ac16f001a190a017c02f060201644f0800713a202a401a815a805f274401789d9010a278402e89e9006a105c16989df0a5e26da042c085010e27a2042c02f028e009c42b812d0cc215f44e889d913be0dd44e183c5022e33aa02ec02710ae05dc4e8802f13b2278420883c3088e1cf43ba89a30b2a3d7487183e5054202b44f3402f93a20d0404289e100b20c044d180e9004e215c4f385850d560aac49680cb005e1e3402e8a27025a0a3a065c08513c2268c4f386ab125a1614013805910ae1e4c08e8f990196270c2ea83d321a5032e155805900ba421c0968194815b1614287408593a20214054c6f91eba268c4f382a10556032c222408593d20214180808785b2268a042c02710ae05ec04282a105620aac4f389af081e2742042c0070aed00d6221842f09f600d2040c267033a09cc0dc407b80f6020468383f9010a25b41fe864f12d5021603d80811a0e0fe420684030c9e25ea040c07b00b2036a03dc07b0722229c20e897280f71ef4040841b00f625b2040c7bd115601ee1fc8f6c80cb0b2487185f90512165451784db101604fa030c09b0472246202fc0070a35016e0aa8a9a809328dc636404587963f9c7bf83aa806b001c0a94033877a00ca018c29d07bd0086003859c803b007401782631a550076130827b0011005e11f81d6800f03e4003823f002e3b4400e8172802f009c00980f701f2005c0548007047e01641b64017800e08c400380170426009c00980f9006a119c09c813502a20084018892314ba001c11f90e3002e016475180871f8a11c47a48a2f0d26011408e82e3039229c441740459c120e5c2e589e3127a391400482811bd900d60f681728063001c00b802101ee03e41098231006a197401881f2806b11a40d982ab120a0442018c1090a6e042c02d4017802e00ae08e8172802f05cc00382311e22068c11f80f9004e03dc02c80130232005c1378030802f03dc07c8059004e004c1378017023203e476484611ab23cec0f6884900c204e4301402181ee03e409b802b0042001c0f38059055608fc0cc81e5006a0aec08982b6806b0aac00981ed015204741618a6308c6149417182ae8057001c09b80f701f20b9475482288043001c09b80f701f200840ef8f910bae17f443e400781ee03e4032800700560a7401081828057019407b80f9005605d40108007030500ae00380f90026119c0c182e50c7600ac0d78f54805700ac8718599000e0bcc09c8151008a01947cc80f701f2016452e8e0902ba0e5c02486050f72036401a85c71e92055c74f404984020202015cf5d000f01141558049000e04dc0cd400785c60124158804500ca001c42485f50205001e1558a5d05c6012486a82b1023a011407b80f900b2004c0b6802100b6150c03d80a9004205b47cc81590c0a0fe4388861300be28bc0778ec3000e00ac0bf405f8fa6157a024c2e305560ac408e804500ca3e6407b80f901ce1664024816d0042016c2a1804b01ca18140cc818d0ca204a402f855d0709017e4cb85db05fd012e0b6822d0c8a06b2024c2b10b320b8c155804500ca) (q (ReplayFast.packedGroup 6 0x438c2938a970086116a04ac027003e18da045c007147d0226517818680872a5c11e8887151a258c0458a991a0e23ec35582310112102c1508a0301360d4c01b8a3914c203a416581a9029e29bc35486a50dca3c9478080430435022e043805911f502260958a8d0d56007c1958a99010f0b6451c408585621aaa041c3d1013901ee10480d2800b0014159407989821314064406f8a920d5c14b4065803203ea030c4ff08263bf2026c6590b9a3dfc184403f8a42195c29f4037a1c600dc484803f00c22adc02680371212009c44685f71eba08c400f8093013a0cac349809b15620fe4193404d948e0114013888d006e24240bb8aad025601840328ab7055201347ae8093081608c4155809d14ce026c0d485a5017a1a4434786e50d4e0a0c130814e80cb1be4030c03712122ae416c8a46809b00dc01f8908809710542244043848e07447c0403f805e0b545234037806e005c4e8403783ea009c1228215006e3d7400f8d071562198c78c8aad07fa009c4468d07156205ec7ae82a1012a1be400382ab156e299c32c83091d7a1cf439f806307e61c9c3728eb9154e058c1e58b491fde01bc1d74037948e0b5c55c4031800e3e3a014c2130489007e87182ab004e007c146816b0aae1edc1b587f9048a0e7c0e5830f1215007e86b85570ead006e30380ea8013155c0058007047e009c08e8009033e19b415582b10036007c014804b1d663b0c30283010472010c2cc8f8100620b2c4d9403183760b2412f8682805308e415582b10366027c252401f807608fc004819f0016001c013801b0c0a047411c866d05560ac40148043003e0a2452e9067102d00a615582390016001c3c981b0803f010c03d83850a9a0eda00dc00b000e08fc08c800904720aac09984a908e213cc2cf82c302da0d0a005c01b047e00240cf85570c0a155c1558011003e12e400d823f0012067c11c82b1004e20c4014811b21b2182404483212166002a014ca2f0649007e00882ab004e007c752810700ee048200fc01f047e00240cf82b100e6069200fc01b002215fc11c82ab05620a84013815d003e2504423893d1266169404d8b85129600a43bd869d0ba100a6013884700b2227c0bb80910d2a02f200fc2b102ba006c008857f04720aac1508027003e21ac50f89ef0b4a026c0d480290b9a1dcc3be8f250d92086c0fb81cc80530aac00f8a1f047227bc0d482b102ba1694013886b0036004411f8009033e19b415086310ea605e436a80fd020a1b145198a2f07de032c0e683250199007e158815d003600442bf8009047208fc15582a1004e007c01485d107a621ba014c2ab004e21a411c885d03520ac40ae85a50036004411f8009033e19b415087730efa3c9437186c90b5e3fbc14281cf10da21c40b380630a52086c14c81d107de032c80a401f82ba15fc0cf806b003e00c40e786c70ef217342d280288063067c00f815d0afe069c01b89ed027a00c201bc06b013606a4014877b0d2a02e446d8059017e2892014c0271fee173451185a107e641bc52a401f82ba15fc32c801f034e00c40d48a2500b203bc859802911b500c64f9805901de42cc46480299f4e344a00fc63100d6073c36186c71e4a1de43a985d107a6027200dc0110afe08e411f82ab05620a84013801b02ba246c4cc8851131a176c4ca846d098e073c2d286c30d8e3c943bc87530c62173200dc0110036007c11f8009033e19b415880270d1615341e487771a0a15f408683f3025e41bc1dd401f84720aac0138ea510160d8c5c8401b80220ac42cc802705620aac11f804d002200240cf801b0bce007c0b880de803f0ac411f801b0bce009c155804d002200240cf82390cda02a4070868a8037009c15882ab047e01340088009033e0fcc03b8ea50fa61a2a008c011047e00240cf82ab0562009c0328011047e00240cf82390cda0aac15880270036182400f811b1dde01dc014401f8c123ed41f980b312ea00b42a587ac8037006c008823f0012067c11c866d0562009c2a38551003e04847da83f3010600b4059815d01da149c043401f847e0aac1588027003d006e008823f0012067c15582b1004e054c86c84871fca021409a8031099200fc0264011847e0aac15880270022006c00fc11b1dde01dc01f401b802200ec02c823f0012067c11c82ab0562009c00d85570c0a1eb41b181d1108e24cc44f85911285006e11f819f047219b426480470036154484790530c0a0aec409401b847219b411f819f099217ec00d81d30f5a007c2a38644803708fc0cf805900f6155c056401180b208fc004819f047219b415582b10542009c1808011006e132412380470bf6050c01d807906ee2474030892902ee04ac00d83f3124d01e611d84b5084e052440f81c3182d00ee1588072806f057448d89990bb611b42638c191daa3dea008c059047e00240cf82390cda0aac1588027065e0e640b680730a9a00b40ae891b1332176c07684c7196d002611c823f0cda0aac1588027001a003c00881b100123ba408e811b007600fc01b806500b20d8c039854d016200b40514065809a1f4c132404d82ba178c48d40378cda0ac401b804b8a961f6a01bc01105563a9401382b1047e003c11c800d0362002408e811b007e3ba4077803701620c5433d804b0d1634143a287d2809705744ce891b1332176c1e984c71bd1) (ReplayFast.packedGroup 6 0x43a005c03b0d56008c01d8085001631340018095004a16640ae8013055601cc07e8ad11d4227bc11880aa8047002c01d808502ba0f4c01284c100e61f2a005c00b007602140ae80250cae004c001811311ce05dc0118aef13ee08c406d81091fbd009601d8059007619bc228803b0d5600ec06c8003016a19bc15582d301aa10b467790b7014a0604720879a804700ec0018950802700ec042801300760fe4229401380fe057404f84c302ba027c01d8003017e13fc35582a10a761d7c3ae87750ed615bc25885810195003e049804a800b148c08f4003801202540018005149e3ed41f98f430cc2014c8598531001e1892002c0030df23db4210866100a614c405784e30026049c1f98121021600cc37c80730cc23db40688783000a040400e4005806e02540ae8a41146213041e680050051004e0018f6d0842198402984e3015e14c437c809500221f6400985bb005a1e0c7a3815d148200dc51884c1079a39ba009c7d900221be4013804680073db404a8661002618942f983791a0e000c79d818f0df200447da83f302420304085802300e600140914023806e1be401240139a0e3db40018f3b0df2108433080270c2e28bc077802b0932147403887f1002615cc00881211e8603e40858f5f0086008c012c0d3010d008e04a8023018a2b3c01240c581d213b2011c04302ba237c5198a3501ba28a2001c0032166000c52783f31f6a3d0c04a86610c4a1d34007cf6d00a60bd417b845f001e1e3c3fd40038fb21be47b6809508421984001821d004e008c83c8047812a039402340239eda1be433080950006087451786170026118c2108023025e4182011cf6d012a1be43308003043a009c0238023018a0ec4072cb4d09da206c0124047806e13b427c893104ee085a001c6f9012a03bc2dd800314aa0c3402940039eda025433086f901de18942f583790842341c0728353006e027429082e1008e13240ae8a210b5a23840658a411486195c0bb809b020a04ac0014079898e01e2048c0570122014202dc113020e131c02d41138086259c08b82a105560ac45328a9b063e16942618a830b9a044c3b98115140d044e51e8113152a016447f823105aa271a08bc1130d562a52089c443007501e603c8044822307d400a408792aa229416589408087021c0214037810e00da022c087008904360438fdc80b7021c02d402f810e00ba055c087015504260438130820f021c1a74075810e01d2081c0871051040604385ce81ff021c2ea40fd810e202207dc0870d9d03ce043900c81c7021c10c40d9810e238a06ac0871459027e043809e816f021c50d4051810e0142027c087009d02d60438a5a8113021c55f406f810e2352036c08714d5015e043891480a7021c14b4027810e188407980530076108419680b7045e009c079861d0055014e8718a2f01e6031430e8617053603ec14a8b8e809327ac3a8808a80830a2433182ab099500ee04384a280570f2404486f90bd900560438542801300ac35580090076419c00f80e3016a1dc400a802300a50056227811905fa00540208072802b12ac00a831680771aac08c80090056419c01d801f00da015c06c85bf00920d5418e8b971c9e0d2c66b406d9fe60014037827080af001484780fa807718e427880fb08a1002683386ab0056002415584530cde0a5c01d811900b2060407d835906ae13c419c833501aa07b409d814480770ac415580090076007c02c8025109624c402b880910520b542ea823101fa3cb47cb84630d12167c13185c500da200207ec0090562007c4988809060e13e44cd849304be01f440040fb8802184485d817481f301cc15940e381c624c2063c6910d1a1b9479280c680433a545f386350ba5002e005802081ef15e405e40f18afe06aa02ec05d191503b60fa87ac81d709a41f04047808e2aba072c0ff0481002e0eb80070015038e0c9884a81c3007c35540df8f120594224402980023a62013c0270051025e013809681b7009c07640d9804e0d9a069c0270f45004e0098440819b009c77740cb804e21ba05fc02710ed02f601388448173009c41b40b3804e216a058c02710b102b601388668153009c42f40a3804e224a04fc02710e502660138864811b009c43d408b804e226203bc02710790196013887880a3009c44b404f804e218a01cc0271129004600880391de2013c0458ec908c63ba41058f3b20023e8c57f8065047e0a4c1588453030a1e0c2e78854802300e4778804f011619ec76484631dd2082c79d90011f46014401380771dde0dec57f80650026004414982ab0562005c1b7808d0ffa02642e78232811b0efc0ea82b501190046045900100ca0042045c14d00cb001c01c8064810f00241794043a1c6010c0438f5d1531021e045808711f5022e54b8043006e009c02c8887152205ec04f8f5d01162a642078a60813f2a5c0458a61054e0112045c08b0087010c47d8a39054200dc0138059110e2a440bd90e305562a5c530858507a2103c2d28a990a1e1dec86a87410b922a32021ca39059629bc16c8a99003e0a24021807d8ae6009c1558ea500ee298a021ca3905aa00bc16c8a99003e0b2c537828905e200dc85b8f81041601f434581a521c62a5c02183d10fe901f60228a3905b22a6400f82cb14de0a2417885f905aa00bc1188663028e00dc08e879300fa))) (q (ReplayFast.packedGroup 5 0xc0118097046200d401280510126015a012c02f005a009201ac1db0145008e00280c900760164001800d004600bc01a802d004a08c40588301021a06d2012c09911ae009450e403581462b04487817709fe3f7a017c06511da29b4012c06b004900b629082a3020a18b40d485ab0dce05e43b08ec70115008e00280c9001a0144017808900da00b411882a3020a031c05b40058076000c0398023000a004400580e301e603d2002c03b00460164039800d006e00e418082310022016400582a90006001401e88d1079a00d201ec00b0b06016400582a91eee0492002c8d9122214840024039806e195c011803b000601cc01c806b02ee2bbc01f82310016004c1548011007a285201fc039006e01ac011803b00e6003400582a9002600fc008c6ab001200441f9403f8006277401ec11f0ef61a544ae40398076003401c8003002602ca01cc0370cae008c01d80030462004c056803d00723c5c3ad81150dae023201ec52100160aa400240378076008c0018073006e25cc4f1859907a63a6a01bc00b05b2008c02c8003001a0c0405c88b10462002c44e803f0b06026c3af847504421dd445481a7071e22842d282a50fcd00d62d180c28023004408e800b034a01f406b8a528067005c00a402d80d602ea015c4c31dc618d4026402987a22f542d9402589fe043a00cc2a900150036006802b004600942e08073012a07d400c8f3502c1009600685c100e6025400881608047170403c4019812a1b7c104808f1ce1003687180950fb2006400680110016058416a8102801b009417187d9005602540fa80231e6a3e6451381a1033e00543d8800b08be00340ee83150ec602bc06840238fb2008c06487ab00590066064802503ea0aac003800b1f1e006479a8a270312077200cc025055600643ec809501d90066012802303ea004400c801501920164155800700163e3c0c8824f062620d402a87c6804b008c0fa8111004a3d7435580071f1e017c00880cd00320c4c3eb883503e211342388257208200a2012c0c900e6008c0fa8f5d006a009401981be806b03240398095004607d400881c102d200ce0488501009100ae01d80030056044a016c09500461f643c0402b85ae002a012c095004631144d44023804a00ac0114025804a038401281f51f3206dc3558a27006a033c00580f100f603c413d8c90805707d41118014804b0a340158605004a1a040088f10805742a4012c02503ea0c4c2b08014805302040054025804a07d40cf8025007a07d400880a70d8100960fa856700470254302401385b2002e0058037007602140ae800b146213040098003128a01ac02c88e100ea) (q (ReplayFast.packedGroup 4 0x1615880108003008c000800521c6005400b801311ad00160008009000a438c50e8003142d002600080990df202b2002c001000a3d7400582b1001200cc46b4009800202dc32d84150126037c074809c800b00048718a1c8003002400084c3003201840bd800500ce195c0318015002e006c46c8093082a003c2728efd1f36037c0b3863509fa1cf407386e5014e27ec1538287005600a4075401b80020024261801902f6006a00cc5c1003100062e0800100330044054400180020064016801480330024261800500c6000c02c88d909fe14ec788875f11961dd42d282a70fce002a000c0010016000c002806b05b2281a000c00500c6002400c8f1109860a344fc85a50016008416589fd21a20a242bf87d9004e00041634021828e00ba004c005009e01ac02140058012001200dcf5d0542020c01040058b8200540028017008602a4500842b1199002600580250b82016401a806f013a03a4004801a806b000c04a800b004a160c2e084ff0b320172012c003004a044a017ca1905b2234a016c01711a5009604280108047008c49c8085002224d2011c09d017a011432d8033113a104400580e901ee037a008c00b004600ec02c800300e6004402d82d901f5008e01d8059004603ec001801300b5008e01d835300160014064803b00b2) (ReplayFast.packedGroup 2 0x5cc00f87d9000a002c001800100121be400680070556005c7c78189144e03fc00e400380160004004800d0df2001c00b800301fe01a40d240098002002c08982d7002e00c405040038e9a010426440018076002c0018113010a010c155800d02960b641808077114a23a411886d30001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21389 : (runProg 6 (evenMask 217) (s21389,get4 s21389 0) p21389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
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
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h34 h38 h70 h76 h84 h88 h90 h94 h96 h100 h102 h104 h106 h108
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s21389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4384 u90 90) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1086,(R Z5469 u100 100),Z1086,Z1086⟩,⟨Z2352,(R Z6714 u70 70),Z2352,Z2352⟩,⟨(R u127 Z3165 127),(R Z7480 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4861 u100 100) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,(R (R Z5772 u100 100) u106 106),Z1343,Z1343⟩,⟨(R u49 Z2545 49),(R Z6876 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3341,Z7784,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z525 15),(R Z5165 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1770,(R Z6072 u70 70),Z1770,Z1770⟩,⟨Z2768,Z7041,Z2768,Z2768⟩,Z3654⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2107,(R Z6411 u34 34),Z2107,Z2107⟩,⟨Z2977,(R Z7217 u34 34),Z2977,Z2977⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4561 u100 100) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),(R (R Z5514 u90 90) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2377,Z6745,Z2377,Z2377⟩,⟨Z3220,(R Z7607 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z328 79),(R Z5060 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,(R Z5822 u106 106),Z1394,Z1394⟩,⟨(R u49 Z2597 49),(R Z6905 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,Z7852,Z3418,Z3418⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R (R Z5198 u84 84) u100 100),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1838,(R Z6131 u34 34),Z1838,Z1838⟩,⟨(R u63 Z2815 63),Z7098,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3706⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5336 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2152,(R (R Z6551 u34 34) u108 108),Z2152,Z2152⟩,⟨Z3018,(R (R Z7252 u34 34) u108 108),Z3018,Z3018⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4766,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1224 88),(R (R Z5566 u90 90) u106 106),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6774 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z7682,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5084,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5862,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2664,(R (R Z6941 u70 70) u108 108),Z2664,Z2664⟩,Z3505⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5225 u84 84) u90 90) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1922 u102 102),Z6184,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7135 u34 34),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3762⟩,⟨⟨Z979,(R Z5378 u100 100),Z979,Z979⟩,⟨Z2241,Z6596,Z2241,Z2241⟩,⟨Z3071,Z7290,Z3071,Z3071⟩,(R (R Z4198 u84 84) u90 90)⟩⟩,⟨⟨⟨Z139,(R Z4806 u106 106),Z139,Z139⟩,⟨(R u30 Z1294 30),(R Z5614 u100 100),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u113 Z2526 113),Z6826,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z7747 u34 34),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5108 u90 90) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6012 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z6998 u34 34) u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3560⟩,⟨⟨(R u15 Z728 15),(R (R Z5273 u84 84) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2029,Z6244,Z2029,Z2029⟩,⟨Z2912,Z7172,Z2912,Z2912⟩,Z3829⟩,⟨⟨Z1052,Z5412,Z1052,Z1052⟩,⟨Z2319,Z6660,Z2319,Z2319⟩,⟨Z3112,(R Z7356 u34 34),Z3112,Z3112⟩,(R Z4274 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4422,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1096 30),(R Z5481 u106 106),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R u38 Z2356 38),(R (R Z6721 u34 34) u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u30 Z3184 30),Z7577,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4876 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,(R Z5777 u100 100),Z1366,Z1366⟩,⟨(R u113 Z2568 113),Z6882,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,(R Z7809 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5175 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1789,(R Z6091 u70 70),Z1789,Z1789⟩,⟨Z2788,(R Z7048 u108 108),Z2788,Z2788⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2131 u106 106),Z6444,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2984,(R Z7222 u108 108),Z2984,Z2984⟩,Z3881⟩⟩,⟨⟨⟨Z35,(R Z4584 u100 100),Z35,Z35⟩,⟨(R u88 Z1161 88),(R (R Z5522 u90 90) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6749,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3227 u94 94),Z7620,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5067 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1409,(R Z5841 u106 106),Z1409,Z1409⟩,⟨(R u113 Z2622 113),(R Z6914 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3454⟩,⟨⟨Z618,(R Z5203 u84 84),Z618,Z618⟩,⟨Z1871,Z6140,Z1871,Z1871⟩,⟨(R u127 Z2840 127),Z7103,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3725⟩,⟨⟨Z922,Z5340,Z922,Z922⟩,⟨(R Z2162 u34 34),(R Z6559 u34 34),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u63 Z3036 63),(R Z7260 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4774 u84 84) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1236,(R (R Z5570 u90 90) u106 106),Z1236,Z1236⟩,⟨Z2477,(R Z6783 u34 34),Z2477,Z2477⟩,⟨(R u127 Z3258 127),Z7687,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5088 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1505 30),(R Z5956 u70 70),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2668,(R Z6945 u70 70),Z2668,Z2668⟩,Z3515⟩,⟨⟨(R u30 Z688 30),(R (R Z5230 u84 84) u90 90),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u38 Z1934 38),Z6200,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u104 Z2891 104),Z7143,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3769⟩,⟨⟨Z986,Z5391,Z986,Z986⟩,⟨Z2247,Z6608,Z2247,Z2247⟩,⟨Z3091,Z7304,Z3091,Z3091⟩,(R (R Z4216 u84 84) u100 100)⟩⟩,⟨⟨⟨Z154,(R Z4813 u90 90),Z154,Z154⟩,⟨Z1298,Z5640,Z1298,Z1298⟩,⟨(R u113 Z2530 113),(R Z6842 u34 34),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7757 u34 34),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z478,(R Z5117 u100 100),Z478,Z478⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6027,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),(R Z7013 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3578⟩,⟨⟨(R u15 Z741 15),(R (R Z5292 u84 84) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6260,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u49 Z2929 49),(R Z7183 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3842⟩,⟨⟨Z1064,Z5416,Z1064,Z1064⟩,⟨Z2329,(R Z6675 u108 108),Z2329,Z2329⟩,⟨(R Z3122 u108 108),(R Z7389 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1115 88),(R Z5492 u106 106),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2361,(R Z6728 u70 70),Z2361,Z2361⟩,⟨(R u30 Z3197 30),(R (R Z7592 u34 34) u108 108),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z261,Z4889,Z261,Z261⟩,⟨Z1375,(R Z5783 u100 100),Z1375,Z1375⟩,⟨(R u113 Z2572 113),(R Z6888 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3394,(R Z7836 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z555 79),Z5182,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1812 u100 100),(R Z6100 u70 70),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2800 u102 102),Z7055,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3682⟩,⟨⟨Z875,(R Z5317 u100 100),Z875,Z875⟩,⟨Z2137,Z6488,Z2137,Z2137⟩,⟨Z2992,(R Z7233 u108 108),Z2992,Z2992⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4688,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R (R Z5544 u90 90) u100 100) u106 106),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2401,Z6755,Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z7626 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z349,(R Z5072 u84 84),Z349,Z349⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5847 u106 106),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u113 Z2633 113),(R Z6919 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3465⟩,⟨⟨(R u15 Z634 15),(R Z5207 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1887,(R Z6152 u108 108),Z1887,Z1887⟩,⟨(R u127 Z2852 127),Z7116,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3735⟩,⟨⟨(R Z964 u84 84),Z5350,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2229,(R Z6567 u34 34),Z2229,Z2229⟩,⟨(R u127 Z3050 127),Z7269,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4785 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1283 u90 90),(R Z5577 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6809,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u63 Z3265 63),(R Z7738 u34 34),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z426 1),Z5096,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 Z1509 30),Z5980,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2694 u100 100),(R Z6970 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3525⟩,⟨⟨Z704,(R (R Z5234 u84 84) u90 90),Z704,Z704⟩,⟨(R Z2001 u40 40),Z6212,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2898 88),Z7150,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3793⟩,⟨⟨Z1023,(R Z5400 u106 106),Z1023,Z1023⟩,⟨Z2254,Z6616,Z2254,Z2254⟩,⟨Z3095,Z7324,Z3095,Z3095⟩,(R Z4245 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4820 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1302,Z5701,Z1302,Z1302⟩,⟨(R u113 Z2534 113),(R Z6846 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R (R Z7761 u34 34) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z483 u12 12),(R Z5149 u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6035 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z7028 u70 70) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3642⟩,⟨⟨(R u79 Z751 79),(R (R Z5296 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6291,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u113 Z2946 113),Z7187,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩,⟨⟨Z1074,(R (R Z5424 u90 90) u106 106),Z1074,Z1074⟩,⟨Z2341,Z6696,Z2341,Z2341⟩,⟨(R u63 Z3140 63),Z7396,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,Z5505,Z1142,Z1142⟩,⟨(R u38 Z2365 38),Z6732,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3211,(R Z7596 u34 34),Z3211,Z3211⟩⟩,⟨⟨Z268,Z4903,Z268,Z268⟩,⟨(R Z1389 u95 95),(R Z5787 u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2576 113),(R Z6899 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3403,(R Z7846 u108 108),Z3403,Z3403⟩⟩,⟨⟨(R u76 Z594 76),(R Z5193 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1817,Z6117,Z1817,Z1817⟩,⟨(R Z2804 u102 102),Z7069,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3699⟩,⟨⟨Z888,(R (R Z5330 u90 90) u100 100),Z888,Z888⟩,⟨Z2143,(R Z6539 u34 34),Z2143,Z2143⟩,⟨(R (R Z3014 u90 90) u106 106),Z7237,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4752,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5548 u90 90) u100 100),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6763,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z7631,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z5078 u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u30 Z1456 30),(R Z5851 u106 106),(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨Z2647,(R Z6930 u70 70),Z2647,Z2647⟩,Z3495⟩,⟨⟨(R u79 Z648 79),(R Z5218 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1913,Z6164,Z1913,Z1913⟩,⟨Z2870,(R Z7131 u34 34),Z2870,Z2870⟩,Z3758⟩,⟨⟨Z972,(R Z5374 u100 100),Z972,Z972⟩,⟨(R Z2236 u108 108),Z6580,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),(R Z7285 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4797,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1289 30),(R Z5584 u90 90),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u49 Z2515 49),Z6814,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),(R (R Z7743 u34 34) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z440 65),Z5101,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1519 30),Z5999,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6993 u34 34) u70 70),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3542⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),(R Z5256 u84 84),(R (R (R Z721 u70 70) u80 80) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,⟨(R u104 Z2007 104),Z6228,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2902 104),(R Z7165 u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3823⟩,⟨⟨Z1044,Z5405,Z1044,Z1044⟩,⟨(R Z2264 u12 12),Z6624,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3101,Z7339,Z3101,Z3101⟩,Z4254⟩⟩,⟨⟨⟨Z194,Z4836,Z194,Z194⟩,⟨(R u30 Z1306 30),(R Z5764 u100 100),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u113 Z2540 113),Z6855,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z7765 u34 34),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z496 76),(R Z5153 u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6052 u70 70),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2755,(R Z7035 u70 70),Z2755,Z2755⟩,Z3649⟩,⟨⟨(R u15 Z762 15),(R Z5301 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2095,Z6316,Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z7198,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3862⟩,⟨⟨Z1082,Z5439,Z1082,Z1082⟩,⟨Z2348,Z6707,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z7444 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4406 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 Z1093 30),(R Z5470 u100 100),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u38 Z2353 38),(R Z6715 u70 70),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3166 127),Z7486,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4862 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1362,(R (R Z5773 u100 100) u106 106),Z1362,Z1362⟩,⟨(R u49 Z2546 49),(R Z6877 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R Z7790 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z529 15),(R Z5172 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1786,(R (R Z6083 u70 70) u108 108),Z1786,Z1786⟩,⟨(R u38 Z2769 38),(R Z7043 u34 34),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5308 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2108,(R Z6412 u34 34),Z2108,Z2108⟩,⟨Z2978,Z7218,Z2978,Z2978⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4564 u100 100) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1156 88),(R Z5515 u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2378,Z6746,Z2378,Z2378⟩,⟨Z3224,Z7609,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z331 79),(R Z5061 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1396,(R Z5838 u106 106),Z1396,Z1396⟩,⟨(R u49 Z2598 49),(R (R Z6907 u34 34) u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3420⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z5200 u84 84),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R (R Z1839 u34 34) u40 40),(R Z6132 u34 34),(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,⟨(R u63 Z2826 63),Z7099,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3708⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5337 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2155,(R (R Z6552 u34 34) u108 108),Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R Z7254 u34 34),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4042⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4768 u84 84),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5567 u90 90) u106 106),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2454,Z6776,Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z7683,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5085,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5872,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2665,(R Z6942 u70 70),Z2665,Z2665⟩,Z3508⟩,⟨⟨(R u79 Z660 79),(R (R Z5227 u84 84) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1923,Z6188,Z1923,Z1923⟩,⟨Z2886,(R Z7136 u34 34),Z2886,Z2886⟩,Z3763⟩,⟨⟨Z980,(R Z5379 u100 100),Z980,Z980⟩,⟨Z2243,Z6599,Z2243,Z2243⟩,⟨Z3079,Z7291,Z3079,Z3079⟩,(R (R Z4199 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,Z4810,Z141,Z141⟩,⟨(R u30 Z1295 30),(R Z5615 u100 100),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u113 Z2527 113),Z6827,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7754 u34 34) u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5112 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6015,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2719 49),(R (R Z6999 u34 34) u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3572⟩,⟨⟨(R u15 Z729 15),(R (R Z5274 u84 84) u100 100),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u104 Z2064 104),Z6248,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2920 49),Z7173,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩,⟨⟨Z1053,Z5413,Z1053,Z1053⟩,⟨Z2326,Z6663,Z2326,Z2326⟩,⟨Z3115,(R Z7359 u34 34),Z3115,Z3115⟩,(R Z4276 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4432 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1103 88),(R Z5488 u106 106),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u38 Z2357 38),(R Z6722 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3194,(R Z7588 u34 34),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z239 65),(R Z4885 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,(R Z5779 u100 100),Z1369,Z1369⟩,⟨(R u113 Z2569 113),Z6883,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,(R Z7811 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5176 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1791,(R Z6092 u70 70),Z1791,Z1791⟩,⟨Z2790,Z7050,Z2790,Z2790⟩,Z3666⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5312 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2133 u106 106),(R Z6455 u34 34),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2986,Z7223,Z2986,Z2986⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4586 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R (R Z5525 u90 90) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6751,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R Z3228 u94 94),Z7622,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5069 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5843 u106 106),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u113 Z2623 113),(R Z6915 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3460⟩,⟨⟨(R u15 Z622 15),(R Z5204 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1873 38),Z6147,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2841 127),Z7104,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3729⟩,⟨⟨Z940,(R Z5342 u100 100),Z940,Z940⟩,⟨Z2189,(R Z6560 u34 34),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z7262,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4777 u84 84) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1259,(R (R Z5571 u90 90) u106 106),Z1259,Z1259⟩,⟨(R Z2478 u40 40),Z6790,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3260 127),(R Z7733 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z411 1),Z5089,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1506 30),Z5960,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2670,(R (R Z6961 u34 34) u70 70),Z2670,Z2670⟩,Z3517⟩,⟨⟨Z689,(R (R Z5231 u84 84) u90 90),Z689,Z689⟩,⟨(R u38 Z1944 38),Z6203,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u88 Z2892 88),Z7144,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3771⟩,⟨⟨Z990,Z5392,Z990,Z990⟩,⟨Z2248,(R Z6611 u108 108),Z2248,Z2248⟩,⟨Z3092,Z7305,Z3092,Z3092⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z4816 u90 90) u100 100),Z160,Z160⟩,⟨(R u30 Z1299 30),Z5650,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u113 Z2531 113),(R (R Z6843 u34 34) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R Z7758 u34 34),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z5120 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6028,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z7022 u70 70) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3579⟩,⟨⟨(R u79 Z747 79),(R (R Z5293 u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6272,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u49 Z2932 49),Z7184,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩,⟨⟨Z1070,Z5417,Z1070,Z1070⟩,⟨Z2330,(R Z6683 u108 108),Z2330,Z2330⟩,⟨Z3124,Z7392,Z3124,Z3124⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4466,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1127 u70 70) u94 94),(R Z5493 u106 106),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨(R u38 Z2362 38),(R Z6729 u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3198,(R Z7593 u34 34),Z3198,Z3198⟩⟩,⟨⟨(R u38 Z262 38),Z4892,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1376,(R Z5784 u100 100),Z1376,Z1376⟩,⟨(R u113 Z2573 113),(R (R Z6891 u34 34) u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,Z7837,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z556 79),Z5188,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1813 u100 100),Z6104,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2801,(R Z7058 u34 34),Z2801,Z2801⟩,Z3684⟩,⟨⟨Z878,(R Z5320 u106 106),Z878,Z878⟩,⟨Z2139,Z6492,Z2139,Z2139⟩,⟨Z3002,Z7234,Z3002,Z3002⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4693,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1211 88),(R (R Z5545 u90 90) u100 100),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6759 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),Z7627,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z353,Z5073,Z353,Z353⟩,⟨Z1447,(R Z5848 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2634 113),(R Z6920 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3488⟩,⟨⟨(R u79 Z645 79),(R (R Z5208 u84 84) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1897,Z6155,Z1897,Z1897⟩,⟨Z2855,Z7117,Z2855,Z2855⟩,Z3739⟩,⟨⟨(R Z965 u84 84),(R Z5353 u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2230,(R Z6568 u34 34),Z2230,Z2230⟩,⟨(R u127 Z3051 127),Z7271,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4789 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1285 u90 90),(R Z5579 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2509 49),Z6810,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7739 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z429,Z5098,Z429,Z429⟩,⟨(R u30 Z1510 30),(R Z5991 u34 34),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2695 u84 84),(R Z6979 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3536⟩,⟨⟨(R (R (R Z718 u70 70) u80 80) u94 94),(R Z5244 u84 84),(R (R (R Z718 u70 70) u80 80) u94 94),(R (R (R Z718 u70 70) u80 80) u94 94)⟩,⟨(R Z2002 u40 40),(R Z6216 u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2899 104),Z7151,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3794⟩,⟨⟨Z1025,(R Z5401 u106 106),Z1025,Z1025⟩,⟨Z2256,Z6619,Z2256,Z2256⟩,⟨Z3096,Z7329,Z3096,Z3096⟩,(R Z4246 u84 84)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4823 u90 90),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1303,Z5704,Z1303,Z1303⟩,⟨(R u113 Z2536 113),(R Z6847 u34 34),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R (R Z7762 u34 34) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z484,(R (R Z5150 u100 100) u106 106),Z484,Z484⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6036 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z7029 u70 70) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3644⟩,⟨⟨(R u79 Z753 79),(R (R Z5297 u84 84) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z7190,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩,⟨⟨Z1075,(R Z5427 u90 90),Z1075,Z1075⟩,⟨Z2344,Z6700,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z7413 u34 34),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4502,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1150 u24 24),Z5506,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u38 Z2366 38),Z6735,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3214,(R Z7600 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z308 15),(R Z5057 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1390 u95 95),(R Z5788 u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2577 113),(R Z6900 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3412,(R Z7847 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5194 u84 84) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1826,Z6119,Z1826,Z1826⟩,⟨(R Z2805 u102 102),Z7081,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3701⟩,⟨⟨Z889,(R Z5332 u90 90),Z889,Z889⟩,⟨Z2146,(R Z6540 u34 34),Z2146,Z2146⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7248 u34 34),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4754 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1218 88),(R (R Z5549 u90 90) u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6764,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),Z7632,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5080,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1491,Z5853,Z1491,Z1491⟩,⟨Z2655,(R Z6931 u70 70),Z2655,Z2655⟩,Z3496⟩,⟨⟨(R u79 Z656 79),(R Z5220 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1918 u102 102),Z6168,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7132 u34 34) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3759⟩,⟨⟨Z973,(R (R Z5375 u100 100) u106 106),Z973,Z973⟩,⟨(R Z2237 u108 108),(R Z6584 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),(R Z7286 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4798,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1291,(R Z5585 u90 90),Z1291,Z1291⟩,⟨(R u49 Z2518 49),Z6815,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z7744 u34 34),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5102 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1520 30),Z6000,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6995 u34 34) u70 70),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3553⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u94 94),(R (R Z5269 u84 84) u100 100),(R (R (R Z723 u70 70) u80 80) u94 94),(R (R (R Z723 u70 70) u80 80) u94 94)⟩,⟨(R u104 Z2009 104),Z6231,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2903 88),(R Z7166 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3826⟩,⟨⟨Z1046,Z5406,Z1046,Z1046⟩,⟨Z2295,Z6627,Z2295,Z2295⟩,⟨Z3106,Z7340,Z3106,Z3106⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4837,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1307 30),(R (R Z5768 u100 100) u106 106),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2541,Z6860,Z2541,Z2541⟩,⟨Z3325,(R Z7766 u34 34),Z3325,Z3325⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5154 u100 100),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6063 u34 34) u70 70),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2762,(R Z7036 u70 70),Z2762,Z2762⟩,Z3651⟩,⟨⟨(R u15 Z767 15),(R Z5303 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2099,Z6344,Z2099,Z2099⟩,⟨(R u113 Z2956 113),Z7199,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3863⟩,⟨⟨Z1083,Z5442,Z1083,Z1083⟩,⟨Z2349,Z6711,Z2349,Z2349⟩,⟨(R u127 Z3162 127),(R Z7445 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4410 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1094 30),(R Z5471 u100 100),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2354,(R Z6716 u70 70),Z2354,Z2354⟩,⟨Z3175,Z7488,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z233 65),(R Z4863 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1363,(R Z5774 u100 100),Z1363,Z1363⟩,⟨(R u49 Z2548 49),Z6880,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,Z7794,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z531 15),(R Z5173 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1787,(R Z6088 u70 70),Z1787,Z1787⟩,⟨(R u38 Z2773 38),Z7044,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5309 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2128,Z6416,Z2128,Z2128⟩,⟨Z2981,Z7219,Z2981,Z2981⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4568 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),(R Z5517 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2384,Z6747,Z2384,Z2384⟩,⟨(R Z3225 u94 94),Z7611,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5063 u84 84) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1398,(R Z5839 u106 106),Z1398,Z1398⟩,⟨(R u49 Z2610 49),(R (R Z6912 u70 70) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3451⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R (R Z5201 u84 84) u106 106),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R (R Z1840 u34 34) u40 40),Z6136,(R (R Z1840 u34 34) u40 40),(R (R Z1840 u34 34) u40 40)⟩,⟨(R u127 Z2834 127),Z7101,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3710⟩,⟨⟨(R Z915 u90 90),(R Z5338 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2157 u34 34),(R Z6555 u34 34),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u63 Z3025 63),(R Z7255 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4046⟩⟩,⟨⟨⟨Z88,(R Z4769 u84 84),Z88,Z88⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5568 u90 90) u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2475 u40 40),Z6777,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3255 127),Z7684,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5086,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5882,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2666,(R Z6943 u70 70),Z2666,Z2666⟩,Z3510⟩,⟨⟨Z669,(R (R (R Z5228 u84 84) u90 90) u106 106),Z669,Z669⟩,⟨(R u38 Z1932 38),(R Z6195 u34 34),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u104 Z2888 104),(R Z7140 u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3765⟩,⟨⟨Z984,(R Z5380 u100 100),Z984,Z984⟩,⟨Z2244,Z6600,Z2244,Z2244⟩,⟨Z3085,Z7292,Z3085,Z3085⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨Z148,Z4811,Z148,Z148⟩,⟨Z1296,(R Z5616 u100 100),Z1296,Z1296⟩,⟨(R u113 Z2528 113),(R Z6839 u34 34),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R Z7755 u34 34),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5113 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),Z6023,(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨(R u113 Z2727 113),(R (R Z7000 u34 34) u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3575⟩,⟨⟨(R u15 Z732 15),(R (R Z5275 u84 84) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2065 104),(R Z6255 u34 34),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2921 49),Z7175,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3831⟩,⟨⟨Z1057,Z5414,Z1057,Z1057⟩,⟨Z2327,Z6668,Z2327,Z2327⟩,⟨(R Z3118 u108 108),(R Z7360 u34 34),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4450,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1106 88),(R Z5490 u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u38 Z2359 38),(R Z6723 u70 70),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u30 Z3195 30),(R Z7589 u34 34),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4886 u106 106),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1370,(R Z5780 u100 100),Z1370,Z1370⟩,⟨(R u113 Z2570 113),(R Z6884 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,Z7816,Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5178,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1808,(R Z6096 u70 70),Z1808,Z1808⟩,⟨Z2794,Z7051,Z2794,Z2794⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5313 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2134 u106 106),(R Z6456 u34 34),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2989,Z7224,Z2989,Z2989⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4652 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1171,(R Z5529 u90 90),Z1171,Z1171⟩,⟨(R (R Z2399 u102 102) u106 106),Z6752,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3229 u94 94),(R Z7623 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5070 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 Z1427 96),(R Z5844 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2624 113),(R Z6916 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3462⟩,⟨⟨(R u15 Z630 15),(R Z5205 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u38 Z1874 38),Z6148,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2846 127),Z7105,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3730⟩,⟨⟨Z941,(R Z5345 u106 106),Z941,Z941⟩,⟨Z2191,(R Z6563 u34 34),Z2191,Z2191⟩,⟨(R u127 Z3045 127),Z7264,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4781 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1260,(R Z5573 u90 90),Z1260,Z1260⟩,⟨(R Z2479 u40 40),Z6791,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7736 u34 34) u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5092 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1507 30),Z5964,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2671,(R Z6968 u70 70),Z2671,Z2671⟩,Z3521⟩,⟨⟨(R u30 Z691 30),(R (R Z5232 u84 84) u90 90),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),Z6204,(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7147 u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3773⟩,⟨⟨(R Z992 u24 24),(R Z5397 u106 106),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2250,(R Z6612 u108 108),Z2250,Z2250⟩,⟨Z3093,Z7306,Z3093,Z3093⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4818 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u30 Z1300 30),Z5652,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u113 Z2532 113),(R Z6844 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7759 u34 34) u108 108),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R Z481 u12 12),Z5125,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6031 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7024 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3613⟩,⟨⟨(R u79 Z748 79),(R (R Z5294 u84 84) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6276 u108 108),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2940 113),Z7185,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3848⟩,⟨⟨Z1071,(R Z5418 u90 90),Z1071,Z1071⟩,⟨Z2339,Z6691,Z2339,Z2339⟩,⟨(R u63 Z3127 63),Z7394,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4476 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z5498,Z1129,Z1129⟩,⟨(R u38 Z2363 38),(R Z6730 u70 70),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3208,(R Z7594 u34 34),Z3208,Z3208⟩⟩,⟨⟨(R u38 Z263 38),Z4893,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1387,(R Z5785 u100 100),Z1387,Z1387⟩,⟨(R u113 Z2574 113),(R (R Z6896 u70 70) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3397,(R Z7843 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z557 79),Z5190,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1814 u100 100),Z6108,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2802 u102 102),Z7066,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3686⟩,⟨⟨Z879,(R Z5327 u90 90),Z879,Z879⟩,⟨Z2140,(R Z6535 u34 34),Z2140,Z2140⟩,⟨(R Z3012 u106 106),Z7235,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4726,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1212 88),(R (R Z5546 u90 90) u100 100),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6761,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z7629,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z354,(R Z5074 u90 90),Z354,Z354⟩,⟨(R u30 Z1452 30),(R Z5849 u106 106),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2635 113),(R (R Z6922 u34 34) u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3489⟩,⟨⟨(R u79 Z646 79),(R (R Z5212 u84 84) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1911,Z6156,Z1911,Z1911⟩,⟨Z2859,(R Z7128 u34 34),Z2859,Z2859⟩,Z3749⟩,⟨⟨(R Z966 u84 84),(R Z5356 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2231,Z6572,Z2231,Z2231⟩,⟨(R u127 Z3056 127),(R Z7278 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4792 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1286 u90 90),(R Z5582 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2510 49),Z6812,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z7740 u34 34),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z434 65),Z5099,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1517 30),(R Z5992 u34 34),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6980 u70 70),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3539⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z5248 u84 84) u100 100),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u104 Z2004 104),Z6219,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2900 88),(R Z7158 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3797⟩,⟨⟨Z1037,(R Z5402 u106 106),Z1037,Z1037⟩,⟨Z2259,Z6620,Z2259,Z2259⟩,⟨Z3097,Z7330,Z3097,Z3097⟩,(R Z4247 u84 84)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4824 u90 90),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1304,(R Z5762 u100 100),Z1304,Z1304⟩,⟨(R u113 Z2537 113),Z6850,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R Z7763 u34 34),Z3319,Z3319⟩⟩,⟨⟨(R Z485 u12 12),(R Z5151 u100 100),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6040 u70 70),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2745 113),(R (R Z7030 u70 70) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3645⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5299 u84 84),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2084,(R Z6311 u34 34),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z7192 u34 34),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3860⟩,⟨⟨Z1076,(R Z5429 u90 90),Z1076,Z1076⟩,⟨Z2345,Z6703,Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z7421,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4342 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1151 u24 24),Z5508,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u38 Z2368 38),(R Z6738 u34 34),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3215,Z7602,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z309 15),(R Z5058 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1392 u95 95),(R Z5818 u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2593,(R Z6901 u70 70),Z2593,Z2593⟩,⟨Z3413,(R Z7848 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z605 76),(R Z5195 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1827,Z6120,Z1827,Z1827⟩,⟨Z2806,Z7095,Z2806,Z2806⟩,Z3703⟩,⟨⟨Z909,(R (R Z5333 u90 90) u106 106),Z909,Z909⟩,⟨Z2148,(R Z6547 u34 34),Z2148,Z2148⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7249 u34 34),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4758 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z5550 u90 90) u100 100),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6766,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7679 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5081 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1492,Z5858,Z1492,Z1492⟩,⟨Z2656,(R Z6934 u70 70),Z2656,Z2656⟩,Z3498⟩,⟨⟨(R u79 Z657 79),(R (R Z5222 u84 84) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1919 u102 102),Z6172,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7133 u34 34),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3760⟩,⟨⟨Z974,(R Z5376 u100 100),Z974,Z974⟩,⟨(R Z2238 u108 108),Z6587,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),Z7287,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4799 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1292,(R Z5586 u90 90),Z1292,Z1292⟩,⟨(R u49 Z2524 49),Z6817,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R Z7745 u34 34),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5103 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6007,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,(R (R (R Z6996 u34 34) u70 70) u108 108),Z2700,Z2700⟩,Z3557⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5270 u84 84) u100 100) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2010 104),Z6232,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7170,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3827⟩,⟨⟨Z1048,Z5407,Z1048,Z1048⟩,⟨Z2300,Z6628,Z2300,Z2300⟩,⟨Z3108,Z7341,Z3108,Z3108⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4842 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1308,(R (R Z5770 u100 100) u106 106),Z1308,Z1308⟩,⟨(R u49 Z2542 49),Z6871,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7767 u34 34),Z3327,Z3327⟩⟩,⟨⟨Z512,(R Z5155 u100 100),Z512,Z512⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6064 u34 34) u70 70),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u38 Z2765 38),Z7037,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3652⟩,⟨⟨Z811,(R Z5304 u84 84),Z811,Z811⟩,⟨Z2102,Z6404,Z2102,Z2102⟩,⟨(R u113 Z2958 113),Z7200,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3864⟩,⟨⟨(R u30 Z1084 30),Z5450,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u38 Z2350 38),Z6712,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3163 127),(R Z7450 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4370 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4418 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1095,(R Z5472 u100 100),Z1095,Z1095⟩,⟨Z2355,(R Z6719 u70 70),Z2355,Z2355⟩,⟨Z3177,(R Z7568 u34 34),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z237 65),(R Z4865 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,(R Z5775 u100 100),Z1364,Z1364⟩,⟨(R u49 Z2550 49),Z6881,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,Z7795,Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5174 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1788,(R Z6089 u70 70),Z1788,Z1788⟩,⟨Z2781,Z7045,Z2781,Z2781⟩,Z3663⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5310 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2130 u106 106),(R Z6432 u108 108),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2982,Z7221,Z2982,Z2982⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4574 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),(R Z5519 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2390,Z6748,Z2390,Z2390⟩,⟨(R Z3226 u94 94),(R Z7618 u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5066 u84 84) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1403,(R Z5840 u106 106),Z1403,Z1403⟩,⟨(R u113 Z2621 113),(R Z6913 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3452⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R Z5202 u84 84),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R (R Z1844 u34 34) u40 40),Z6139,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u127 Z2837 127),(R Z7102 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3719⟩,⟨⟨Z917,(R Z5339 u90 90),Z917,Z917⟩,⟨Z2159,(R Z6556 u34 34),Z2159,Z2159⟩,⟨(R u63 Z3031 63),(R Z7256 u34 34),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4770 u84 84) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,(R (R Z5569 u90 90) u106 106),Z1235,Z1235⟩,⟨(R Z2476 u40 40),Z6778,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3257 127),Z7685,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z406,Z5087,Z406,Z406⟩,⟨(R Z1499 u95 95),(R Z5955 u70 70),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2667,(R Z6944 u70 70),Z2667,Z2667⟩,Z3512⟩,⟨⟨Z671,(R (R Z5229 u84 84) u90 90),Z671,Z671⟩,⟨(R u38 Z1933 38),(R Z6196 u34 34),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u88 Z2889 88),Z7142,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3767⟩,⟨⟨Z985,(R Z5381 u100 100),Z985,Z985⟩,⟨Z2245,Z6607,Z2245,Z2245⟩,⟨Z3086,Z7294,Z3086,Z3086⟩,(R (R Z4215 u84 84) u100 100)⟩⟩,⟨⟨⟨Z153,Z4812,Z153,Z153⟩,⟨Z1297,(R Z5635 u106 106),Z1297,Z1297⟩,⟨(R u113 Z2529 113),(R Z6840 u34 34),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R Z7756 u34 34),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z459,(R Z5114 u90 90),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),(R Z7006 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3577⟩,⟨⟨(R u15 Z735 15),(R (R Z5276 u84 84) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6256 u34 34),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u49 Z2926 49),Z7176,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3832⟩,⟨⟨Z1058,Z5415,Z1058,Z1058⟩,⟨Z2328,Z6672,Z2328,Z2328⟩,⟨Z3119,(R Z7361 u34 34),Z3119,Z3119⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1109,(R Z5491 u106 106),Z1109,Z1109⟩,⟨Z2360,(R Z6727 u70 70),Z2360,Z2360⟩,⟨(R u30 Z3196 30),(R Z7591 u34 34),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4888 u106 106),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1371,(R Z5781 u100 100),Z1371,Z1371⟩,⟨(R u113 Z2571 113),(R Z6885 u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3393,(R Z7834 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z551 79),Z5181,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1809,(R Z6099 u70 70),Z1809,Z1809⟩,⟨Z2797,Z7052,Z2797,Z2797⟩,Z3680⟩,⟨⟨Z864,Z5315,Z864,Z864⟩,⟨Z2135,Z6460,Z2135,Z2135⟩,⟨Z2990,Z7226,Z2990,Z2990⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4668 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1181 u95 95),(R Z5530 u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6754 u34 34),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3233 63),(R Z7624 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z5071 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1430 76),(R Z5845 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2632 113),(R Z6917 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3464⟩,⟨⟨(R u15 Z633 15),(R Z5206 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u38 Z1879 38),(R Z6151 u108 108),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2849 127),Z7106,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3733⟩,⟨⟨Z960,Z5349,Z960,Z960⟩,⟨Z2214,(R Z6564 u34 34),Z2214,Z2214⟩,⟨(R u127 Z3049 127),(R Z7267 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4135 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4782 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1282 u90 90),(R Z5575 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u104 Z2494 104),(R Z6808 u34 34),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3264,(R Z7737 u34 34),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z415 1),(R Z5095 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1508 30),Z5968,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2678,(R Z6969 u70 70),Z2678,Z2678⟩,Z3524⟩,⟨⟨Z693,(R (R Z5233 u84 84) u90 90),Z693,Z693⟩,⟨Z1977,Z6211,Z1977,Z1977⟩,⟨(R u104 Z2897 104),Z7149,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3774⟩,⟨⟨(R Z995 u24 24),(R Z5399 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2253,Z6615,Z2253,Z2253⟩,⟨Z3094,(R Z7322 u34 34),Z3094,Z3094⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4819 u90 90) u106 106),Z164,Z164⟩,⟨(R u30 Z1301 30),(R Z5669 u100 100),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u113 Z2533 113),(R Z6845 u34 34),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7760 u34 34) u108 108),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R Z482 u12 12),Z5137,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6032 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R Z7026 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩,⟨⟨(R u79 Z750 79),(R (R Z5295 u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6288,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2943 113),Z7186,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3849⟩,⟨⟨Z1072,(R (R Z5421 u90 90) u100 100),Z1072,Z1072⟩,⟨Z2340,Z6692,Z2340,Z2340⟩,⟨(R u63 Z3137 63),Z7395,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4314 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4486 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,Z5504,Z1141,Z1141⟩,⟨Z2364,Z6731,Z2364,Z2364⟩,⟨Z3209,(R Z7595 u34 34),Z3209,Z3209⟩⟩,⟨⟨(R u38 Z267 38),Z4901,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1388 u95 95),(R Z5786 u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2575 113),(R Z6898 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,(R Z7845 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u76 Z593 76),Z5192,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1815 u100 100),Z6112,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2803 u102 102),Z7067,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3697⟩,⟨⟨Z887,(R Z5328 u90 90),Z887,Z887⟩,⟨Z2142,(R Z6536 u34 34),Z2142,Z2142⟩,⟨(R Z3013 u90 90),Z7236,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4751 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5547 u90 90) u100 100),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6762,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z7630,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z364,Z5075,Z364,Z364⟩,⟨(R u30 Z1455 30),(R Z5850 u106 106),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 Z2636 113),(R Z6929 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3493⟩,⟨⟨(R u79 Z647 79),(R (R Z5215 u84 84) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1912,Z6163,Z1912,Z1912⟩,⟨Z2860,(R Z7129 u34 34),Z2860,Z2860⟩,Z3756⟩,⟨⟨(R Z967 u84 84),Z5360,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2235,Z6579,Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R Z7284 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4796,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1287,(R Z5583 u90 90),Z1287,Z1287⟩,⟨(R u49 Z2514 49),(R Z6813 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z7742 u34 34),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z437 65),Z5100,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1518 30),Z5996,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6992 u34 34) u70 70),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3540⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z5255 u84 84),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u104 Z2006 104),Z6227,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7164 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3799⟩,⟨⟨Z1038,Z5404,Z1038,Z1038⟩,⟨Z2263,Z6623,Z2263,Z2263⟩,⟨Z3099,Z7331,Z3099,Z3099⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4825 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u30 Z1305 30),(R Z5763 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u113 Z2538 113),Z6854,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R Z7764 u34 34),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z486 76),(R Z5152 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6044 u70 70),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2753,(R Z7034 u70 70),Z2753,Z2753⟩,Z3647⟩,⟨⟨(R u15 Z760 15),(R Z5300 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2089,(R Z6312 u34 34),Z2089,Z2089⟩,⟨(R u113 Z2953 113),(R Z7197 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3861⟩,⟨⟨(R u30 Z1081 30),(R Z5430 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2347,Z6704,Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z7432,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4510,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),(R (R Z5511 u90 90) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2371,(R Z6743 u108 108),Z2371,Z2371⟩,⟨Z3217,Z7604,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5059 u84 84) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1393 u95 95),(R Z5820 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2594,(R Z6902 u70 70),Z2594,Z2594⟩,⟨Z3417,Z7849,Z3417,Z3417⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5196 u84 84),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1828,Z6124,Z1828,Z1828⟩,⟨(R u63 Z2814 63),(R Z7097 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3704⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5335 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2149,(R Z6548 u34 34),Z2149,Z2149⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7251 u34 34),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4761 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z5564 u90 90),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6767,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7681 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5082,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5860,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2661,(R (R Z6936 u34 34) u70 70),Z2661,Z2661⟩,Z3501⟩,⟨⟨(R u79 Z658 79),(R (R Z5223 u84 84) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1920 u102 102),Z6176,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7134 u34 34),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3761⟩,⟨⟨Z978,(R Z5377 u100 100),Z978,Z978⟩,⟨(R Z2240 u108 108),Z6595,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,Z7289,Z3068,Z3068⟩,(R (R Z4197 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4803 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1293 30),(R (R Z5610 u100 100) u106 106),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u113 Z2525 113),(R Z6824 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z7746 u34 34),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5105 u90 90) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6008,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),(R (R Z6997 u34 34) u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3559⟩,⟨⟨(R u15 Z727 15),(R (R Z5272 u84 84) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2013 104),Z6243,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7171,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3828⟩,⟨⟨Z1051,Z5409,Z1051,Z1051⟩,⟨Z2318,(R Z6655 u108 108),Z2318,Z2318⟩,⟨Z3110,(R Z7353 u34 34),Z3110,Z3110⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4860 u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1341,(R (R Z5771 u100 100) u106 106),Z1341,Z1341⟩,⟨(R u49 Z2543 49),(R Z6875 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3335,(R Z7768 u34 34),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z524 15),(R Z5156 u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1765,(R Z6068 u70 70),Z1765,Z1765⟩,⟨(R u38 Z2767 38),Z7040,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3653⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5305 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2104,(R Z6409 u34 34),Z2104,Z2104⟩,⟨Z2965,Z7215,Z2965,Z2965⟩,Z3866⟩,⟨⟨(R u30 Z1085 30),(R (R Z5466 u100 100) u106 106),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2351,(R Z6713 u70 70),Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R Z7451 u34 34),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4374 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21389 ok21389)
