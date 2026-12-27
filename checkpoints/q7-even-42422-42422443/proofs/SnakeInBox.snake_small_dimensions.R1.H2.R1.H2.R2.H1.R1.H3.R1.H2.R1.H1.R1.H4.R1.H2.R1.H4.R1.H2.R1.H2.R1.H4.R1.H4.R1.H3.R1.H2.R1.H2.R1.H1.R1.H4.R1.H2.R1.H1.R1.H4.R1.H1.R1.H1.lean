import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s33644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752848519196) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 138552290541646) (lf 1351717) (lf 1351717)) (node (lf 61028197556295) (lf 7674584201973245181964) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 7969885260326791331908) (lf 16846315699) (lf 16846315699))) (node (node (lf 1188989884648439812) (lf 16643981347) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 33538124849165) (lf 1004421473286946824) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544200349672429731908) (lf 7969822183543728963604) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1056879)) (node (node (lf 14161240211) (lf 113255335444496) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 122608163848252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 7969876235535350530084) (lf 68725718556701) (lf 68725718556701)) (lf 3309861)) (node (node (lf 51131384569869) (lf 1135001672419541036) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 747672312182259720) (lf 1728707) (lf 1728707)) (node (lf 1876133) (lf 101167015591986) (lf 1876133) (lf 1876133)) (lf 3408215))) (node (node (node (lf 1335435) (lf 1135014318951071772) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 136354475212896) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125265038) (lf 7969822179145682452492) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577650871) (lf 120959433146436) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624369291) (lf 981902377450422358) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 860290892853379092) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571222) (lf 909808495837659156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023615)) (node (node (lf 1499287) (lf 1135030259721961488) (lf 1499287) (lf 1499287)) (node (lf 103916399648939) (lf 13557555274) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 114360215797796) (lf 778319) (lf 778319)) (lf 3424565)) (node (node (lf 121508719763613) (lf 113261375242286) (lf 121508719763613) (lf 121508719763613)) (node (lf 127007486173319) (lf 7969822176946659196936) (lf 127007486173319) (lf 127007486173319)) (node (lf 16712081637) (lf 7231970454783723536440) (lf 16712081637) (lf 16712081637)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 12215148598) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 1008926169741606984) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396716473473078771728) (lf 7969885229540465754124) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389615731) (lf 120959835799626) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537246853) (lf 963864884028997648) (lf 10537246853) (lf 10537246853)) (node (lf 3959873587) (lf 11140849702) (lf 3959873587) (lf 3959873587)) (node (lf 15101272279) (lf 6789167521225479897124) (lf 15101272279) (lf 15101272279)) (lf 17248952545)) (node (node (lf 12416360585) (lf 131951865233436) (lf 12416360585) (lf 12416360585)) (node (lf 8389107771) (lf 1564780) (lf 8389107771) (lf 8389107771)) (node (lf 123709622460577) (lf 103365233573926) (lf 123709622460577) (lf 123709622460577)) (lf 3260741)) (node (node (lf 778267) (lf 117659958689846) (lf 778267) (lf 778267)) (node (lf 12101460473106039095364) (lf 882780301003620360) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 68727060930667) (lf 891813888537444408) (lf 68727060930667) (lf 68727060930667)) (lf 3375481))) (node (node (node (lf 9597689991) (lf 1080966176089964602) (lf 9597689991) (lf 9597689991)) (node (lf 3020251173) (lf 1008926169741606996) (lf 3020251173) (lf 3020251173)) (node (lf 133605361344659) (lf 7674584206371291693076) (lf 133605361344659) (lf 133605361344659)) (lf 2072701)) (node (node (lf 2214731789) (lf 1080966172666970128) (lf 2214731789) (lf 2214731789)) (node (lf 3422855189) (lf 14966734898) (lf 3422855189) (lf 3422855189)) (node (lf 138003407790235) (lf 8117396144929766834212) (lf 138003407790235) (lf 138003407790235)) (lf 3244301)) (node (node (lf 6107144219) (lf 117659287601196) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429847708) (lf 7231790284410349322248) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876131) (lf 846770195682263082) (lf 1876131) (lf 1876131)) (lf 3359055)) (node (node (lf 1826959) (lf 8855419042361449857082) (lf 1826959) (lf 1826959)) (node (lf 14832771275) (lf 118756383326216) (lf 14832771275) (lf 14832771275)) (node (lf 16040911055) (lf 7674728343549600366652) (lf 16040911055) (lf 16040911055)) (lf 3506559)))) (node (node (node (node (lf 90119) (lf 13087506460) (lf 90119) (lf 90119)) (node (lf 1026915284114751620) (lf 16107044948) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912858300615) (lf 90169349013516) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147507) (lf 7969903274725300846660) (lf 8121147507) (lf 8121147507))) (node (node (lf 1122437) (lf 16912769148) (lf 1122437) (lf 1122437)) (node (lf 103915460059301) (lf 14966390792) (lf 103915460059301) (lf 103915460059301)) (node (lf 65426780905495) (lf 846758101054357524) (lf 65426780905495) (lf 65426780905495)) (lf 115457138689183988937637950)) (node (node (lf 1946329107) (lf 1080977167783411728) (lf 1946329107) (lf 1946329107)) (node (lf 9076653868811560468630) (lf 1004418178778546244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 7674737337554715590692) (lf 123709890977949) (lf 123709890977949)) (lf 3162411)) (node (node (lf 85837127663781805736280076) (lf 9150548925446248644652) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953868501719538221060) (lf 7674611221371986198536) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1958119) (lf 103366038880306) (lf 1958119) (lf 1958119)) (lf 3539287))) (node (node (node (lf 7158066364012550996100) (lf 13087637548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368229) (lf 138555109113976) (lf 1368229) (lf 1368229)) (node (lf 62127843434569) (lf 7231970430594467725324) (lf 62127843434569) (lf 62127843434569)) (node (lf 13872528070710259286072) (lf 8117504250012521594950) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 15944059559947) (lf 1080983768276009050) (lf 15944059559947) (lf 15944059559947)) (node (lf 855780147877691534) (lf 14966489108) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348821) (lf 114359142055956) (lf 53332287348821) (lf 53332287348821)) (lf 2105473)) (node (node (lf 12282159239) (lf 8264916049926136627228) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 13959422032) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 118758262374436) (lf 1827023) (lf 1827023)) (lf 3506487)) (node (node (lf 121508719730829) (lf 123156980039726) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575395639430) (lf 7305757404690416893960) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549855972) (lf 8117414170323392626744) (lf 136355549855972) (lf 136355549855972)) (lf 3342691))) (node (node (node (lf 10000375941) (lf 100066497560630) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431499) (lf 981897974504915022) (lf 102815948431499) (lf 102815948431499)) (node (lf 132506252353743) (lf 7969930265536739541004) (lf 132506252353743) (lf 132506252353743)) (node (lf 8255266875) (lf 8117540284307098763344) (lf 8255266875) (lf 8255266875))) (node (node (lf 1171471) (lf 1116987273641295888) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 860290894329774122) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 7674611236765148987428) (lf 1794139) (lf 1794139)) (lf 3227907)) (node (node (lf 14563942537) (lf 1008892084881096732) (lf 14563942537) (lf 14563942537)) (node (lf 4094009373) (lf 6051162634893771505672) (lf 4094009373) (lf 4094009373)) (node (lf 9445746397716005191840) (lf 114360350015526) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227975)) (node (node (lf 1319067) (lf 136351656640566) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 891787500258377736) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590572) (lf 7969930289725995352120) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506553))) (node (node (node (lf 11208351879) (lf 13825761358) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 1135030259721961556) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970752647314) (lf 738671709997269012) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 14020102025499227422780)) (node (node (lf 5436088337) (lf 14362001424) (lf 5436088337) (lf 5436088337)) (node (lf 4093943829) (lf 105015709368376) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956933029609626) (lf 7305757420083579682852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375389)) (node (node (lf 12550643867) (lf 136350985551916) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 6272631650169745866760) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 7969876238833885413418) (lf 1892515) (lf 1892515)) (lf 3490127)) (node (node (lf 6509830173) (lf 14362001480) (lf 6509830173) (lf 6509830173)) (node (lf 14832722061) (lf 6051198665889813790732) (lf 14832722061) (lf 14832722061)) (node (lf 1974385) (lf 7674737350748855124028) (lf 1974385) (lf 1974385)) (lf 94568939094032)))) (node (node (node (node (lf 1138821) (lf 89620667334684) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 123159664394326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912858267791) (lf 6789167508031340363788) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130803) (lf 936856481880997956) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033517067) (lf 113260637093966) (lf 5033517067) (lf 5033517067)) (node (lf 846771849111306380) (lf 1004410478438940684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311441748167) (lf 8117450179329202356244) (lf 119311441748167) (lf 119311441748167)) (lf 2105567)) (node (node (lf 10537312403) (lf 131948912214032) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 13154902084) (lf 16711622839) (lf 16711622839)) (node (lf 16980386013) (lf 108862657576996) (lf 16980386013) (lf 16980386013)) (lf 3408175)) (node (node (lf 103914386186389) (lf 8855446056262632734764) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 7231925392399170682888) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7969885250431186681906) (lf 16040911047) (lf 16040911047)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 94568939421740) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 1080977167783411784) (lf 12416491657) (lf 12416491657)) (node (lf 62127843434513) (lf 8117414146134136815628) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130777) (lf 945864780647383110) (lf 16712130777) (lf 16712130777))) (node (node (lf 9887652990688889487364) (lf 837755296490422288) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 105014367191076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769431) (lf 990873289130475540) (lf 66526963769431) (lf 66526963769431)) (lf 8658034801)) (node (node (lf 12416376981) (lf 100066027552796) (lf 12416376981) (lf 12416376981)) (node (lf 7010609527555859234970) (lf 14093639762) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106389051217826615441096736) (lf 6936741474914936373286) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3440955)) (node (node (lf 8117414157133615939724) (lf 8265069182209072152622) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 40136939708425) (lf 846751503984590856) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 7453367412465659838520) (lf 7315742763) (lf 7315742763)) (lf 3244397))) (node (node (node (lf 13221666949) (lf 12483584058) (lf 13221666949) (lf 13221666949)) (node (lf 129204361715851) (lf 8265105228598277226574) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 115458116829196) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599003) (lf 13959528528) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 981880382318559248) (lf 11745222795) (lf 11745222795)) (node (lf 1089971177395601554) (lf 12819185706) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961242) (lf 7969795170742057713700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326211)) (node (node (lf 972865490509791368) (lf 9298167905236374257692) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 103916399599773) (lf 7305541231908302716936) (lf 103916399599773) (lf 103916399599773)) (node (lf 827427) (lf 97867943788586) (lf 827427) (lf 827427)) (lf 3424585)) (node (node (lf 1826977) (lf 113262180548666) (lf 1826977) (lf 1826977)) (node (lf 14698537163) (lf 111059801817096) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 115461069619256) (lf 7584210991) (lf 7584210991)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723179) (lf 9298276025712291807322) (lf 59927477723179) (lf 59927477723179)) (node (lf 48933972369429) (lf 91269397528596) (lf 48933972369429) (lf 48933972369429)) (lf 140754468946140)) (node (node (lf 5570453523) (lf 16643981328) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 1004410481660166204) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 7969840206738331500580) (lf 68725987057755) (lf 68725987057755)) (lf 3522845)) (node (node (lf 12550627467) (lf 1080958476085690412) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 7305649318299359805448) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 891806191956049962) (lf 1990819) (lf 1990819)) (lf 3342673)) (node (node (lf 1843361) (lf 16643981384) (lf 1843361) (lf 1843361)) (node (lf 14832672909) (lf 8117234002149041668108) (lf 14832672909) (lf 14832672909)) (node (lf 16175194321) (lf 936852083834486844) (lf 16175194321) (lf 16175194321)) (lf 1597456)))) (node (node (node (node (lf 1138823) (lf 981891931620196380) (lf 1138823) (lf 1138823)) (node (lf 11745419399) (lf 123159932829786) (lf 11745419399) (lf 11745419399)) (node (lf 131405532684431) (lf 6936804511016068513804) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 8117540277710028996676) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624254603) (lf 117658683621460) (lf 13624254603) (lf 13624254603)) (node (lf 103365704188044) (lf 14966423564) (lf 103365704188044) (lf 103365704188044)) (node (lf 119311441649815) (lf 891794097328144404) (lf 119311441649815) (lf 119311441649815)) (lf 2056415)) (node (node (lf 3691175955) (lf 1080983764853276688) (lf 3691175955) (lf 3691175955)) (node (lf 94902964506261946789871642) (lf 13289119814) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135030266232520860) (lf 111061680865316) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3309873)) (node (node (lf 88521223348365) (lf 8264961095818015064110) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834057990151) (lf 6936804508817045258248) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 115460666966066) (lf 15503777959) (lf 15503777959)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 1135014320024813612) (lf 4630618117) (lf 4630618117)) (node (lf 101166211170440) (lf 136347495596104) (lf 101166211170440) (lf 101166211170440)) (node (lf 62128917192721) (lf 7969876222341210996748) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303956054201) (lf 120959567364166) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 95118293049483) (lf 837764092583575568) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583670289) (lf 1004406082137194534) (lf 7583670289) (lf 7583670289)) (node (lf 66526426865737) (lf 7674593222366639472676) (lf 66526426865737) (lf 66526426865737)) (lf 17249050865)) (node (node (lf 14564139159) (lf 10469670940) (lf 14564139159) (lf 14564139159)) (node (lf 9224227823600260169882) (lf 14967046232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961617) (lf 7969822193439333613606) (lf 123709890961617) (lf 123709890961617)) (lf 3547567)) (node (node (lf 270359) (lf 102266795671606) (lf 270359) (lf 270359)) (node (lf 48933703852101) (lf 7674728314962298044424) (lf 48933703852101) (lf 48933703852101)) (node (lf 16846250187) (lf 8117450199120411656248) (lf 16846250187) (lf 16846250187)) (lf 3441009))) (node (node (node (lf 2617319431) (lf 927843788759089210) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 8855446074954330406990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020455122562727954) (lf 120955675049996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846250203) (lf 14093746258) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892968591) (lf 963870381587218448) (lf 13892968591) (lf 13892968591)) (node (lf 3825623077) (lf 860290894866645042) (lf 3825623077) (lf 3825623077)) (node (lf 138003542139083) (lf 7305739405685070168100) (lf 138003542139083) (lf 138003542139083)) (lf 3293449)) (node (node (lf 972878685320413320) (lf 102266124582956) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 103916332482716) (lf 8117197971152999383048) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892581) (lf 828755797172748330) (lf 1892581) (lf 1892581)) (lf 3244363)) (node (node (lf 1826971) (lf 123157785346106) (lf 1826971) (lf 1826971)) (node (lf 14698504331) (lf 936823496532164616) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 120958627840056) (lf 16175194319) (lf 16175194319)) (lf 3359103))) (node (node (node (lf 40133315338245) (lf 15033720928) (lf 40133315338245) (lf 40133315338245)) (node (lf 7315234853) (lf 860288693024784392) (lf 7315234853) (lf 7315234853)) (node (lf 51133264076869) (lf 6936804515414115024916) (lf 51133264076869) (lf 51133264076869)) (lf 139104999932092)) (node (node (lf 14161191059) (lf 119852807815184) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 1004418178241675324) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605853) (lf 7305793448880598712356) (lf 68725718605853) (lf 68725718605853)) (lf 3522847)) (node (node (lf 1286173) (lf 963864884029325356) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 8117306057544056471560) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 118758665027626) (lf 7315693605) (lf 7315693605)) (lf 3391829)) (node (node (lf 1351843) (lf 119860592590926) (lf 1351843) (lf 1351843)) (node (lf 120959836651660) (lf 6789140486433576091660) (lf 120959836651660) (lf 120959836651660)) (node (lf 7718199347) (lf 118759872987196) (lf 7718199347) (lf 7718199347)) (lf 117658683621392))))) (node (node (node (node (node (lf 90117) (lf 878301993364799516) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 14362001492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100949364644900102929465414) (lf 7969732107153134878732) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16309182643) (lf 8117459212916736180292) (lf 16309182643) (lf 16309182643))) (node (node (lf 1188989885118226438) (lf 16644333688) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 59927477723173) (lf 122604674187272) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544200349672429731860) (lf 8117396136133673811988) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1056863)) (node (node (lf 14161436819) (lf 963883575726948368) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 12819333180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839366271999406669852) (lf 8117450188125295378468) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3326245)) (node (node (lf 85835946946058649289785356) (lf 8043744281021662281772) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 91268592222216) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7231970451485188653106) (lf 15369543845) (lf 15369543845)) (lf 3424599))) (node (node (node (lf 1597579) (lf 819749701120606252) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 138553498501216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 8117396131735627300876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9150697582724241866934) (lf 13154222148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624500363) (lf 1008923977362178134) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 1004406080929234964) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061472918) (lf 111060607123476) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1958111)) (node (node (lf 1761431) (lf 1135039055815114768) (lf 1761431) (lf 1761431)) (node (lf 103916399648923) (lf 13556768842) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 8117513238520078680100) (lf 1843423) (lf 1843423)) (lf 3359031)) (node (node (lf 103914386137229) (lf 11677630510) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575865442498) (lf 828737105475076104) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974501) (lf 7305757431078695960632) (lf 1974501) (lf 1974501)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 1080987063388209224) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396716473473078722576) (lf 891789699281633292) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389615707) (lf 13556875338) (lf 8389615707) (lf 8389615707))) (node (node (lf 11610988677) (lf 981879282806915088) (lf 11610988677) (lf 11610988677)) (node (lf 3691405331) (lf 14966636582) (lf 3691405331) (lf 3691405331)) (node (lf 16711885015) (lf 6936741473815424745508) (lf 16711885015) (lf 16711885015)) (lf 1157563659344281824)) (node (node (lf 14563844233) (lf 136349911810076) (lf 14563844233) (lf 14563844233)) (node (lf 33539064438813) (lf 884831) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345441441) (lf 7969876236634862157862) (lf 141302345441441) (lf 141302345441441)) (lf 3293509)) (node (node (lf 188431) (lf 119858981978166) (lf 188431) (lf 188431)) (node (lf 12101460473106039095304) (lf 107761266884616) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68727060930605) (lf 108863999754296) (lf 68727060930605) (lf 68727060930605)) (lf 3408249))) (node (node (node (lf 10134560903) (lf 1135009371618508858) (lf 10134560903) (lf 10134560903)) (node (lf 4094009387) (lf 1135026961187029076) (lf 4094009387) (lf 4094009387)) (node (lf 1089990970954113218) (lf 7748371182666264117268) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 68727732019261)) (node (node (lf 5435957261) (lf 589840) (lf 5435957261) (lf 5435957261)) (node (lf 4094107685) (lf 860290895269298232) (lf 4094107685) (lf 4094107685)) (node (lf 9224371956933029675210) (lf 828752498637864996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293453)) (node (node (lf 6107389979) (lf 119858310889516) (lf 6107389979) (lf 6107389979)) (node (lf 138551150084252) (lf 8117233999950018412552) (lf 138551150084252) (lf 138551150084252)) (node (lf 1925351) (lf 103365502009386) (lf 1925351) (lf 1925351)) (lf 3408207)) (node (node (lf 8191210140627507527822) (lf 9150566947541339553850) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027415693) (lf 990866692060708872) (lf 14027415693) (lf 14027415693)) (node (lf 16040911023) (lf 7969876248729490063420) (lf 16040911023) (lf 16040911023)) (lf 3539327)))) (node (node (node (node (lf 155659) (lf 89620667236380) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 16643981396) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 6936723446222775697420) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147479) (lf 8117477227315245695044) (lf 8121147479) (lf 8121147479))) (node (node (lf 1138699) (lf 16913031292) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 860285394758287372) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 103364025614356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105595)) (node (node (lf 1946329093) (lf 1117005965339246608) (lf 1946329093) (lf 1946329093)) (node (lf 1515577) (lf 1004421477313478724) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 7969885242734605287460) (lf 16980353243) (lf 16980353243)) (lf 3195179)) (node (node (lf 85837127663780156267462668) (lf 8265123224305089069100) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940559313576148996) (lf 765686710691774472) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2023655) (lf 7305793456577180106802) (lf 2023655) (lf 2023655)) (lf 3211609))) (node (node (node (lf 1089541) (lf 94568939323436) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 113255335444552) (lf 12416508041) (lf 12416508041)) (node (lf 44535523123217) (lf 7305757406889440149516) (lf 44535523123217) (lf 44535523123217)) (node (lf 1693419988264353848) (lf 936857581392625734) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 15944059559941) (lf 1135026963804553306) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 860280998322323492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106603593) (lf 115458653700116) (lf 48934106603593) (lf 48934106603593)) (lf 8658067577)) (node (node (lf 14429642887) (lf 9297933718055750565916) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393243) (lf 14966980688) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 990882085223497764) (lf 1843297) (lf 1843297)) (lf 3522871)) (node (node (lf 6936696433977169445004) (lf 131953073193006) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 7674692286165279014920) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 846777892263657528) (lf 1925227) (lf 1925227)) (lf 3424613))) (node (node (node (lf 11074117765) (lf 981884785264377910) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 1008919572671791182) (lf 129205167038635) (lf 129205167038635)) (node (lf 16175079633) (lf 8117504218126684389388) (lf 16175079633) (lf 16175079633)) (node (lf 8255135803) (lf 972891875969794128) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 11677319184) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 909832139498405930) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 7969759141945038684196) (lf 51133398278219) (lf 51133398278219)) (lf 3285391)) (node (node (lf 14564139169) (lf 1134992876326518812) (lf 14564139169) (lf 14564139169)) (node (lf 8389107757) (lf 6789032397843495747592) (lf 8389107757) (lf 8389107757)) (node (lf 9445746397716005126304) (lf 972868786225610790) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293511)) (node (node (lf 1319063) (lf 138550679928886) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 108860778528776) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 936849884811231288) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 9150593984532266614870) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 90169885884436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 114852675792889672121417788)) (node (node (lf 82209907356971112272592904) (lf 14630469648) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1387141674337452052) (lf 12819300408) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 9224371956382669815962) (lf 7453331372673524531236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391773)) (node (node (lf 14698127515) (lf 138550008840236) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 6789140484234552836104) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 882798992701292586) (lf 1990891) (lf 1990891)) (lf 3211601)) (node (node (lf 6509830161) (lf 14630469704) (lf 6509830161) (lf 6509830161)) (node (lf 14832771269) (lf 6789068428839538032652) (lf 14832771269) (lf 14832771269)) (node (lf 8657969261) (lf 7969885255928744820796) (lf 8657969261) (lf 8657969261)) (lf 100066497314832)))) (node (node (node (node (lf 1204357) (lf 963859940924637212) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 131955757547606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405666967695) (lf 6936741460621285212172) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712130791) (lf 114362363281476) (lf 16712130791) (lf 16712130791))) (node (node (lf 9597722763) (lf 963883580894396494) (lf 9597722763) (lf 9597722763)) (node (lf 103365704237220) (lf 1004418175020449804) (lf 103365704237220) (lf 103365704237220)) (node (lf 135804250415315) (lf 107762072190996) (lf 135804250415315) (lf 135804250415315)) (lf 2105535)) (node (node (lf 10537312389) (lf 138546787287056) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 13154115652) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 7674755351953225105444) (lf 15101304989) (lf 15101304989)) (lf 3178801)) (node (node (lf 121506572230805) (lf 9298167914032467279916) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834058006599) (lf 7305712368694143107080) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 108863597101106) (lf 16040911015) (lf 16040911015)) (lf 3539291))) (node (node (node (lf 4630585349) (lf 963864889196724268) (lf 4630585349) (lf 4630585349)) (node (lf 1515685) (lf 1117005965339246664) (lf 1515685) (lf 1515685)) (node (lf 62128917192777) (lf 846753703007846412) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130745) (lf 972886378411655238) (lf 16712130745) (lf 16712130745))) (node (node (lf 9887652997286160605194) (lf 10469212176) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3154485265) (lf 12819136548) (lf 3154485265) (lf 3154485265)) (node (lf 66526426882121) (lf 120956211920916) (lf 66526426882121) (lf 66526426882121)) (lf 8658034785)) (node (node (lf 14563860629) (lf 102265050841116) (lf 14563860629) (lf 14563860629)) (node (lf 9224227824150620029098) (lf 14966997074) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 97867675353126) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3506491)) (node (node (lf 8117414155484147122316) (lf 9150512897748741242926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933703852103) (lf 103363220307976) (lf 48933703852103) (lf 48933703852103)) (node (lf 7181262891) (lf 7674728341350577111096) (lf 7181262891) (lf 7181262891)) (lf 3309933))) (node (node (node (lf 13221798021) (lf 12482797626) (lf 13221798021) (lf 13221798021)) (node (lf 129205167022219) (lf 8855401038958056620110) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033618214931) (lf 972854492574449676) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980598971) (lf 118761349382226) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706443) (lf 1008901980485435408) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376418857106) (lf 11409285162) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439179) (lf 97867541135396) (lf 121510733439179) (lf 121510733439179)) (lf 3178761)) (node (node (lf 972878685320429716) (lf 6862972516317008347180) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 139100906021037) (lf 7453115184498247565320) (lf 139100906021037) (lf 139100906021037)) (node (lf 876647) (lf 7231952432688632627242) (lf 876647) (lf 876647)) (lf 3457353)) (node (node (lf 1269911) (lf 12482936890) (lf 1269911) (lf 1269911)) (node (lf 15772278987) (lf 7748569334452799012872) (lf 15772278987) (lf 15772278987)) (node (lf 7449731119) (lf 8117540271112959230008) (lf 7449731119) (lf 7449731119)) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 14362894422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 1004379691844468744) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 93468420816916) (lf 51132995625029) (lf 51132995625029)) (lf 140754468946108)) (node (node (lf 10134659219) (lf 16912449552) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 1004411581171810364) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 8117414159328276348964) (lf 53332555816989) (lf 53332555816989)) (lf 3359007)) (node (node (lf 14698111115) (lf 8043708252224643252268) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 7453223270889304653832) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 936842188229836842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162451)) (node (node (lf 303139) (lf 16912449608) (lf 303139) (lf 303139)) (node (lf 120960239354052) (lf 666609717912698892) (lf 120960239354052) (lf 120960239354052)) (node (lf 17248952529) (lf 114361826410556) (lf 17248952529) (lf 17248952529)) (lf 10939334672)))) (node (node (node (node (lf 1204359) (lf 1008913529384468508) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 136354072559706) (lf 15503581351) (lf 15503581351)) (node (lf 8781650092566125297862) (lf 7231952416195958210572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880247) (lf 972885278900027460) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476787339) (lf 119857706909780) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 860285395295158292) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 108861583835156) (lf 135804116164807) (lf 135804116164807)) (lf 2056383)) (node (node (lf 5838921751) (lf 1135026961187029008) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 13288333382) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 7969930278730879074340) (lf 794719) (lf 794719)) (lf 3326257)) (node (node (lf 103914654638229) (lf 102266258800686) (lf 103914654638229) (lf 103914654638229)) (node (lf 98530627489893313900199942) (lf 7231952413996934955016) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081639) (lf 118759201898546) (lf 16712081639) (lf 16712081639)) (lf 3408225))) (node (node (node (lf 2483200005) (lf 11678277678) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 981902372551442504) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771784) (lf 882782500026875916) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16711884985) (lf 13288439878) (lf 16711884985) (lf 16711884985))) (node (node (lf 10537246859) (lf 11543085072) (lf 10537246859) (lf 10537246859)) (node (lf 167133283991596) (lf 122606687453222) (lf 167133283991596) (lf 167133283991596)) (node (lf 66526963769417) (lf 7969741127546529169444) (lf 66526963769417) (lf 66526963769417)) (lf 17249050849)) (node (node (lf 10805747849) (lf 117658213859356) (lf 10805747849) (lf 10805747849)) (node (lf 1548349) (lf 14765514844) (lf 1548349) (lf 1548349)) (node (lf 141302345474265) (lf 101166210285606) (lf 141302345474265) (lf 141302345474265)) (lf 3178821)) (node (node (lf 778273) (lf 12214403126) (lf 778273) (lf 778273)) (node (lf 44535120437257) (lf 7748515291257270468616) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250155) (lf 882806689282687032) (lf 16846250155) (lf 16846250155)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 102265520816186) (lf 4764803079) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 9298167932724164952142) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 9396125708) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250171) (lf 120960775323736) (lf 16846250171) (lf 16846250171))) (node (node (lf 927837190347636870) (lf 1008906378532012048) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3825623061) (lf 105015306715186) (lf 3825623061) (lf 3825623061)) (node (lf 138003407855819) (lf 7453313358275015016484) (lf 138003407855819) (lf 138003407855819)) (lf 3326217)) (node (node (lf 1269787) (lf 11543314476) (lf 1269787) (lf 1269787)) (node (lf 138551150198956) (lf 630578721870413832) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925349) (lf 101166478721066) (lf 1925349) (lf 1925349)) (lf 3260747)) (node (node (lf 1237135) (lf 131953878499386) (lf 1237135) (lf 1237135)) (node (lf 15772246155) (lf 114358336749576) (lf 15772246155) (lf 15772246155)) (node (lf 16175194287) (lf 12348915768) (lf 16175194287) (lf 16175194287)) (lf 3383707))) (node (node (node (lf 1188959098322862084) (lf 15033983072) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4094009357) (lf 860290892048072712) (lf 4094009357) (lf 4094009357)) (node (lf 51133264076821) (lf 7231952420594004721684) (lf 51133264076821) (lf 51133264076821)) (lf 140754468700348)) (node (node (lf 12013723795) (lf 123151745351696) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 1004421476776607804) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 7453367401470543560740) (lf 68725987057749) (lf 68725987057749)) (lf 3178789)) (node (node (lf 33537050976269) (lf 981879282807242796) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 738665112927502344) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 11409391658) (lf 6778560549) (lf 6778560549)) (lf 3424597)) (node (node (lf 1368227) (lf 123159127523406) (lf 1368227) (lf 1368227)) (node (lf 120960239304844) (lf 6936714439023520940044) (lf 120960239304844) (lf 120960239304844)) (node (lf 16577880275) (lf 120958896275516) (lf 16577880275) (lf 16577880275)) (lf 119857706909712))))) (node (node (node (node (node (lf 286725) (lf 837759151358033948) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 14630469716) (lf 11611185285) (lf 11611185285)) (node (lf 100949364644900102929465358) (lf 8117306059743079727116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126035163082014898) (lf 891820485607211076) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1188989885118226436) (lf 16643981379) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 59926403915789) (lf 12818907144) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 828743702544842772) (lf 1761367) (lf 1761367)) (lf 1007735)) (node (node (lf 7748434236364146507923) (lf 981897974504865808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 12617244732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 882795694166409252) (lf 15101305051) (lf 15101305051)) (lf 3162407)) (node (node (lf 85837127537679366701088780) (lf 8265105209906579554348) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 55531042054213) (lf 6789167505832317108232) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 7674692309255023198258) (lf 1892455) (lf 1892455)) (lf 3473751))) (node (node (node (lf 1335443) (lf 837764099630121004) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 136355548954736) (lf 12416508069) (lf 12416508069)) (node (lf 1712209) (lf 828739304498331660) (lf 1712209) (lf 1712209)) (node (lf 1693423836756623448) (lf 111063962566726) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 7453250302387237781643) (lf 1080981569252753494) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 12819005460) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 8117504222524730900500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958079)) (node (node (lf 12282159251) (lf 94568469331996) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 14966931530) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 115459727441956) (lf 1827035) (lf 1827035)) (lf 3408183)) (node (node (lf 121506572181645) (lf 117659421818926) (lf 121506572181645) (lf 121506572181645)) (node (lf 963883583311200390) (lf 101164197019656) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2040037) (lf 7674692312553558081592) (lf 2040037) (lf 2040037)) (lf 3539297))) (node (node (node (lf 11074084997) (lf 100066497462326) (lf 11074084997) (lf 11074084997)) (node (lf 96218878664843) (lf 1117015860944044104) (lf 96218878664843) (lf 96218878664843)) (node (lf 15101206735) (lf 108861046964236) (lf 15101206735) (lf 15101206735)) (node (lf 8389615675) (lf 8117513262709334491216) (lf 8389615675) (lf 8389615675))) (node (node (lf 11611119757) (lf 1008900880973791248) (lf 11611119757) (lf 11611119757)) (node (lf 102816619585683) (lf 860285396771553322) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950553) (lf 7231889378995314442276) (lf 16711950553) (lf 16711950553)) (lf 3162371)) (node (node (lf 14564139157) (lf 138548935098396) (lf 14564139157) (lf 14564139157)) (node (lf 68723570860077) (lf 1826924) (lf 68723570860077) (lf 68723570860077)) (node (lf 9445746397716005191888) (lf 107763280150566) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3342661)) (node (node (lf 778263) (lf 123157516910646) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 7674737322161552801800) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 7969903268128231079992) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424633))) (node (node (node (lf 11208302727) (lf 1335368) (lf 11208302727) (lf 11208302727)) (node (lf 3020251149) (lf 1080987063388209236) (lf 3020251149) (lf 3020251149)) (node (lf 981902380672499858) (lf 7969732111551181389844) (lf 981902380672499858) (lf 981902380672499858)) (lf 68726792364093)) (node (node (lf 2214731785) (lf 13825064976) (lf 2214731785) (lf 2214731785)) (node (lf 4094107669) (lf 1004406083345154104) (lf 4094107669) (lf 4094107669)) (node (lf 8191345281055680184474) (lf 101166076067876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326221)) (node (node (lf 10537361555) (lf 123156845821996) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 666607518889443336) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 7453367404769078444074) (lf 1990887) (lf 1990887)) (lf 3440975)) (node (node (lf 1318945) (lf 13825065032) (lf 1318945) (lf 1318945)) (node (lf 14832722117) (lf 120955406614536) (lf 14832722117) (lf 14832722117)) (node (lf 16040714415) (lf 882808888305942588) (lf 16040714415) (lf 16040714415)) (lf 1597475)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927831143905607708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 16912449620) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300559) (lf 7453232280287582666764) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 111063828348996) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885787659) (lf 10939433032) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059277) (lf 860288693293219852) (lf 103915460059277) (lf 103915460059277)) (node (lf 103367511432038939215151126) (lf 7674728321559367811092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105591)) (node (node (lf 46731190509573) (lf 119852807913488) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120639543) (lf 990899676335603775) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 8117459195324550135844) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 85837127663781805736230924) (lf 9150566939844758159404) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565910645915652) (lf 93467615510536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892551) (lf 7969876243231931924530) (lf 1892551) (lf 1892551)) (lf 3359067))) (node (node (node (lf 872488965) (lf 107213927022636) (lf 872488965) (lf 872488965)) (node (lf 1515687) (lf 981897974504865864) (lf 1515687) (lf 1515687)) (node (lf 62128917192783) (lf 7674692288364302270476) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872528070710259286072) (lf 114362497499206) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 24740957921293) (lf 1117015865977405536) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 1004406082002976804) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526426882133) (lf 8117540251321749930004) (lf 66526426882133) (lf 66526426882133)) (lf 8658067569)) (node (node (lf 14429905047) (lf 95667980976156) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 122609640243282) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800657) (lf 120957285662756) (lf 53332555800657) (lf 53332555800657)) (lf 3359035)) (node (node (lf 8117288054694580748428) (lf 136351119769646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535120453701) (lf 7969840191345168711688) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255283307) (lf 103366441533496) (lf 8255283307) (lf 8255283307)) (lf 3178861))) (node (node (node (lf 13221601413) (lf 1135007172595253302) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 1080977167783460942) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429430990) (lf 936825695555420172) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980599027) (lf 118761215164496) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 95662343831568) (lf 5301739535) (lf 5301739535)) (node (lf 837769598262853778) (lf 990896932791222314) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398212635) (lf 765702103854563364) (lf 51133398212635) (lf 51133398212635)) (lf 3293443)) (node (node (lf 14564139145) (lf 8265123215508996046876) (lf 14564139145) (lf 14564139145)) (node (lf 8389107741) (lf 6936606350433440595976) (lf 8389107741) (lf 8389107741)) (node (lf 9445746397715736690848) (lf 118758396592166) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342663)) (node (node (lf 1319055) (lf 8855401025763917086774) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 7674755336560062316552) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 114361557975096) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 1335380) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964965) (lf 9298167937122211463254) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133264076883) (lf 7453232284685629177876) (lf 51133264076883) (lf 51133264076883)) (lf 139105067049149)) (node (node (lf 1543675923) (lf 15033171984) (lf 1543675923) (lf 1543675923)) (node (lf 1387141673934684180) (lf 12348809272) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1810525) (lf 7674692301558441803812) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 12550627475) (lf 927836086473392172) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 6936714436824497684488) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 107763548586026) (lf 1925283) (lf 1925283)) (lf 3244369)) (node (node (lf 1319069) (lf 15033172040) (lf 1319069) (lf 1319069)) (node (lf 14027366541) (lf 6936642381429482881036) (lf 14027366541) (lf 14027366541)) (node (lf 7584194641) (lf 891816087560699964) (lf 7584194641) (lf 7584194641)) (lf 102265520603152)))) (node (node (node (node (lf 1335429) (lf 963877533110681628) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 136353804124246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532717255) (lf 765688909715030028) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 8117513256112264724548) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403029131) (lf 981897979403911246) (lf 10403029131) (lf 10403029131)) (node (lf 95119165653132) (lf 12818939916) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441748119) (lf 7674737328758622568468) (lf 119311441748119) (lf 119311441748119)) (lf 2056439)) (node (node (lf 85771907383428) (lf 1080981565829988368) (lf 85771907383428) (lf 85771907383428)) (node (lf 2039993) (lf 14966882372) (lf 2039993) (lf 2039993)) (node (lf 139103322218653) (lf 7969903257133114802212) (lf 139103322218653) (lf 139103322218653)) (lf 3211569)) (node (node (lf 103914386186381) (lf 9298239971626505338924) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630151028807) (lf 7969795155348894924808) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781959) (lf 111062620389426) (lf 16577781959) (lf 16577781959)) (lf 3277149))) (node (node (node (lf 1409392645) (lf 981879287706239020) (lf 1409392645) (lf 1409392645)) (node (lf 1351817) (lf 117653516222536) (lf 1351817) (lf 1351817)) (node (lf 53331750363153) (lf 103363488743436) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018073) (lf 118760544075846) (lf 17249018073) (lf 17249018073))) (node (node (lf 9887652997285959254020) (lf 927827290380009488) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583686701) (lf 11006631972) (lf 7583686701) (lf 7583686701)) (node (lf 53332287332425) (lf 9932996628) (lf 53332287332425) (lf 53332287332425)) (lf 8657969249)) (node (node (lf 12416376969) (lf 10469572636) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150620029082) (lf 14497079384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095471648) (lf 6936804525309719674918) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3522875)) (node (node (lf 8117414157133615890572) (lf 9150593962542034059310) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453641) (lf 7305793433487435923464) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 7748515317645549535288) (lf 16040943819) (lf 16040943819)) (lf 3342701))) (node (node (node (lf 7231862348606289805445) (lf 13087752250) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6862972516324592599178) (lf 8265123242996786741326) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102157552558725185994768402) (lf 118756651761676) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315739) (lf 990907373990936658) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222791) (lf 1080959575597105168) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 14966669354) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 6936804524210208047140) (lf 138003542139091) (lf 138003542139091)) (lf 3211529)) (node (node (lf 972878684649324680) (lf 95669054717996) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 139100906021021) (lf 7674476113383164837896) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 7674674290458467172394) (lf 942187) (lf 942187)) (lf 3490121)) (node (node (lf 1269903) (lf 117660227125306) (lf 1269903) (lf 1269903)) (node (lf 13893197963) (lf 7969930263337716285448) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 972878681830260792) (lf 16175194347) (lf 16175194347)) (lf 3506557))) (node (node (node (lf 1122313) (lf 14631067738) (lf 1122313) (lf 1122313)) (node (lf 4094009381) (lf 860277697908342792) (lf 4094009381) (lf 4094009381)) (node (lf 51132995624981) (lf 7674647256766074994708) (lf 51132995624981) (lf 51132995624981)) (lf 1153060609606779068)) (node (node (lf 10403094675) (lf 113254932742160) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 1004413780195098684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 846766897147379748) (lf 68725718605909) (lf 68725718605909)) (lf 3440927)) (node (node (lf 14698373275) (lf 8265069181109560524844) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 7674584199774221926408) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 945849387484594218) (lf 1876069) (lf 1876069)) (lf 3277139)) (node (node (lf 319523) (lf 13825114190) (lf 319523) (lf 319523)) (node (lf 114362766885004) (lf 81373255860236) (lf 114362766885004) (lf 114362766885004)) (node (lf 140753663541456) (lf 115461338054716) (lf 140753663541456) (lf 140753663541456)) (lf 113260637044752)))) (node (node (node (node (lf 1335431) (lf 1116999920441557020) (lf 1335431) (lf 1335431)) (node (lf 12282290311) (lf 138553095848026) (lf 12282290311) (lf 12282290311)) (node (lf 8191291231262545068174) (lf 7305739392490930634764) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577781975) (lf 118760409858116) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624270987) (lf 131952334995540) (lf 13624270987) (lf 13624270987)) (node (lf 3154468903) (lf 860288693830090772) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571270) (lf 7674755343157132083220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023663)) (node (node (lf 1237139) (lf 1080987063388209168) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 14966898758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 8117504231320823922724) (lf 778331) (lf 778331)) (lf 3375413)) (node (node (lf 121506840682645) (lf 8264979110216524578862) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 7305739390291907379208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974503) (lf 120958225186866) (lf 1974503) (lf 1974503)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 13087653934) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 1008923970718318664) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396644407632502259728) (lf 107761535320076) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153058410315055288) (lf 8117504252211544850506) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11610988683) (lf 94562832187408) (lf 11610988683) (lf 11610988683)) (node (lf 1369155862459154448) (lf 11140587558) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 12691792317210438565960) (lf 747687705345048612) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 17249018097)) (node (node (lf 12416458901) (lf 119857237147676) (lf 12416458901) (lf 12416458901)) (node (lf 4094124077) (lf 14764728412) (lf 4094124077) (lf 4094124077)) (node (lf 123709890961569) (lf 7674692302657953431590) (lf 123709890961569) (lf 123709890961569)) (lf 3195205)) (node (node (lf 221207) (lf 113261912113206) (lf 221207) (lf 221207)) (node (lf 48933166948361) (lf 7969876220142187741192) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 107764488110136) (lf 15772246187) (lf 15772246187)) (lf 3506545))) (node (node (node (lf 4764917767) (lf 963872585778118714) (lf 4764917767) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 1008923970718318676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 6936714443421567451156) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846119099) (lf 14496399448) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140957193) (lf 12482723856) (lf 1140957193) (lf 1140957193)) (node (lf 4094058533) (lf 122607492759602) (lf 4094058533) (lf 4094058533)) (node (lf 120410684874907) (lf 7674674287159932289060) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 1946378259) (lf 113261241024556) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198940) (lf 76974940848136) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990885) (lf 7231970447087142141994) (lf 1990885) (lf 1990885)) (lf 3293515)) (node (node (lf 1564823) (lf 136351925076026) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 115457848393736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 7305793462074738245692) (lf 16040943823) (lf 16040943823)) (lf 3408255))) (node (node (node (lf 9740205138888510980100) (lf 16107462768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315365933) (lf 1004406080123928584) (lf 7315365933) (lf 7315365933)) (node (lf 48933972254741) (lf 7674674278363839266836) (lf 48933972254741) (lf 48933972254741)) (lf 1056891)) (node (node (lf 14161207443) (lf 131948912115728) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 990896933999181884) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767837) (lf 7674728330355460833316) (lf 53332555767837) (lf 53332555767837)) (lf 3195173)) (node (node (lf 51129237020685) (lf 1008900880974118956) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 90169080578056) (lf 1630403) (lf 1630403)) (node (lf 1603340847750348836) (lf 7231952437086679138354) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3490133)) (node (node (lf 1400995) (lf 131955220676686) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 7231862344203410636812) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 12617351228) (lf 16577880243) (lf 16577880243)) (lf 131952334995472))))) (node (node (node (node (node (lf 548869) (lf 10940022812) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 15033172052) (lf 15369347237) (lf 15369347237)) (node (lf 100949364644900102929432590) (lf 738667311950757900) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 108864805060676) (lf 2023543) (lf 2023543))) (node (node (lf 1122439) (lf 16644595832) (lf 1122439) (lf 1122439)) (node (lf 59927477723149) (lf 9127583752) (lf 59927477723149) (lf 59927477723149)) (node (lf 48934106587207) (lf 101165002326036) (lf 48934106587207) (lf 48934106587207)) (lf 1007711)) (node (node (lf 1220629) (lf 1008919572671741968) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 14966816828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 107763145932836) (lf 139103322218715) (lf 139103322218715)) (lf 3309863)) (node (node (lf 85837127663781805736280084) (lf 8855401020266358947884) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565910847266882) (lf 6936741458422261956616) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6912794663) (lf 7969840214434912895026) (lf 6912794663) (lf 6912794663)) (lf 3490135))) (node (node (node (lf 1597587) (lf 11544059948) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 138554572243056) (lf 11208532105) (lf 11208532105)) (node (lf 53331750412361) (lf 101164465455116) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693423836756623416) (lf 7969930297422576746566) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1155085) (lf 1135024764781297750) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 9932890132) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777753) (lf 936830093601931284) (lf 1777753) (lf 1777753)) (lf 9445859000902036996286)) (node (node (lf 14429642899) (lf 8043555121041219354652) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 990906273405468735) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 972867686713983012) (lf 1827031) (lf 1827031)) (lf 3424567)) (node (node (lf 121508719730837) (lf 119858445107246) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035941177349128326) (lf 7231970428395444469768) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040049) (lf 7969840217733447778360) (lf 2040049) (lf 2040049)) (lf 3162467))) (node (node (node (lf 13221568645) (lf 927841589735833654) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 1135030259721961544) (lf 129204361732267) (lf 129204361732267)) (node (lf 16174948559) (lf 7674755338759085572108) (lf 16174948559) (lf 16174948559)) (node (lf 8255332443) (lf 115462680232016) (lf 8255332443) (lf 8255332443))) (node (node (lf 774704907278172292) (lf 1080958476085461008) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133603213631667) (lf 860288695306485802) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354476007638) (lf 7305676355290286866468) (lf 136354476007638) (lf 136354476007638)) (lf 3187075)) (node (node (lf 12416458889) (lf 981870486714220572) (lf 12416458889) (lf 12416458889)) (node (lf 68723570860061) (lf 5460866824533992112136) (lf 68723570860061) (lf 68723570860061)) (node (lf 8302034753247350751392) (lf 8117477210822571278374) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162439)) (node (node (lf 86441664369572614215221262) (lf 131953610063926) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 7969885227341442498568) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314407980) (lf 111063023042616) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 1597512) (lf 13355786375) (lf 13355786375)) (node (lf 7315234859) (lf 1117015860944044116) (lf 7315234859) (lf 7315234859)) (node (lf 1089988771729391762) (lf 8117306064141126238228) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 14020102025499227553884)) (node (node (lf 5435957257) (lf 688144) (lf 5435957257) (lf 5435957257)) (node (lf 3825508373) (lf 1004418177973239864) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029675162) (lf 7231970443788607258660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457297)) (node (node (lf 10537361547) (lf 131952938975276) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 81372987424776) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 7674728333653995716650) (lf 1892547) (lf 1892547)) (lf 3457359)) (node (node (lf 2214830097) (lf 688200) (lf 2214830097) (lf 2214830097)) (node (lf 13624713357) (lf 9127690248) (lf 13624713357) (lf 13624713357)) (node (lf 8855513644349823500462) (lf 107764756545596) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107212852920336)))) (node (node (node (node (lf 1106053) (lf 927848736091652124) (lf 1106053) (lf 1106053)) (node (lf 56628003266567) (lf 119861129461846) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405666967751) (lf 91268860657676) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986667575) (lf 7969930296323065118788) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 119857706909768) (lf 5033271307) (lf 5033271307)) (node (lf 103915460010125) (lf 860290892316508172) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215052822) (lf 7969876226739257507860) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105583)) (node (node (lf 5704491029) (lf 123151745450000) (lf 5704491029) (lf 5704491029)) (node (lf 1515703) (lf 122608700719172) (lf 1515703) (lf 1515703)) (node (lf 139103053766813) (lf 891802893421166628) (lf 139103053766813) (lf 139103053766813)) (lf 3359023)) (node (node (lf 86322065875085) (lf 9298140892434703007788) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357547602052) (lf 6936777487219280986120) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892519) (lf 107764085456946) (lf 1892519) (lf 1892519)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 927836092177694764) (lf 1409359877) (lf 1409359877)) (node (lf 1368201) (lf 1008919572671742024) (lf 1368201) (lf 1368201)) (node (lf 53331750412305) (lf 7969840193544191967244) (lf 53331750412305) (lf 53331750412305)) (node (lf 1693423836756377656) (lf 8117513257211776352326) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 9887580933094851559428) (lf 1135039058432458864) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 990896932388569124) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348809) (lf 118757188632596) (lf 53332287348809) (lf 53332287348809)) (lf 8658067553)) (node (node (lf 10134659209) (lf 8855220867485170778140) (lf 10134659209) (lf 10134659209)) (node (lf 138001260109995) (lf 14094426194) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537232) (lf 11006738468) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3391803)) (node (node (lf 8117414157133615939732) (lf 138550143057966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933166964805) (lf 8117414143935113560072) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742795) (lf 7305793459875714990136) (lf 7315742795) (lf 7315742795)) (lf 3195245))) (node (node (node (lf 11074183301) (lf 12482723875) (lf 11074183301) (lf 11074183301)) (node (lf 129205167055019) (lf 1135020364117213262) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 114358605185036) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 120960238452816) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301985295) (lf 963865983540641808) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322978) (lf 105014769844266) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626072694859) (lf 93469494558756) (lf 67626072694859) (lf 67626072694859)) (lf 3318163)) (node (node (lf 828750302433935496) (lf 9298140883638609985564) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723570745373) (lf 7231754255613330292744) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 11140956198) (lf 876645) (lf 876645)) (lf 3375433)) (node (node (lf 1564833) (lf 12482838586) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 8117477194329896861704) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 7969939296925250109496) (lf 7584211023) (lf 7584211023)) (lf 3375485))) (node (node (node (lf 13355901063) (lf 1597524) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898317) (lf 9298167939321234718810) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972369477) (lf 7674593213570546450452) (lf 48933972369477) (lf 48933972369477)) (lf 141304224522429)) (node (node (lf 5570207763) (lf 16107044880) (lf 5570207763) (lf 5570207763)) (node (lf 1387141674337337364) (lf 14966784056) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 53332555817045) (lf 7748479277853414228004) (lf 53332555817045) (lf 53332555817045)) (lf 3490077)) (node (node (lf 14698111123) (lf 1008900880974020652) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 7231862342004387381256) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 7674737340853250474026) (lf 1990851) (lf 1990851)) (lf 3293521)) (node (node (lf 15100813469) (lf 16107044936) (lf 15100813469) (lf 15100813469)) (node (lf 14832771213) (lf 7674512144379207122956) (lf 14832771213) (lf 14832771213)) (node (lf 13577380161132323242064) (lf 108864268189756) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 1335312)))) (node (node (node (node (lf 1597573) (lf 981874339434151964) (lf 1597573) (lf 1597573)) (node (lf 12282355879) (lf 138552827412566) (lf 12282355879) (lf 12282355879)) (node (lf 113813078204559) (lf 97865930522636) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130743) (lf 115461874925636) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476770955) (lf 1135020366734786638) (lf 11476770955) (lf 11476770955)) (node (lf 103365704237196) (lf 9396019212) (lf 103365704237196) (lf 103365704237196)) (node (lf 135804250415303) (lf 8117459186528457113620) (lf 135804250415303) (lf 135804250415303)) (lf 2056431)) (node (node (lf 1237015) (lf 1008926169741606928) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 972886377069330495) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 8117477209723059650596) (lf 16980353181) (lf 16980353181)) (lf 3244337)) (node (node (lf 121508719730843) (lf 100067235512366) (lf 121508719730843) (lf 121508719730843)) (node (lf 43435608825863) (lf 97865662087176) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577781927) (lf 114361155321906) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 1135001675037114412) (lf 2483134469) (lf 2483134469)) (node (lf 1515657) (lf 123151745450056) (lf 1515657) (lf 1515657)) (node (lf 62127843385361) (lf 7748515293456293724172) (lf 62127843385361) (lf 62127843385361)) (node (lf 17249018041) (lf 990900776921169990) (lf 17249018041) (lf 17249018041))) (node (node (lf 9887652997286160605188) (lf 1080949679992307728) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583686673) (lf 14966620196) (lf 7583686673) (lf 7583686673)) (node (lf 66526963769429) (lf 6936723459416915230756) (lf 66526963769429) (lf 66526963769429)) (lf 17249050873)) (node (node (lf 14563860617) (lf 113260167282716) (lf 14563860617) (lf 14563860617)) (node (lf 9224227824150619963546) (lf 14496292952) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471083827036192) (lf 7231952430489609371686) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3350935)) (node (node (lf 270363) (lf 9298167915131978907694) (lf 270363) (lf 270363)) (node (lf 48933166964745) (lf 7453367386077380771848) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 7969876246530466807864) (lf 16040943787) (lf 16040943787)) (lf 3285391))) (node (node (node (lf 1105927) (lf 102265520717882) (lf 1105927) (lf 1105927)) (node (lf 8633913991695816810658) (lf 9298140911126400680014) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438002440724053245970) (lf 990868891083964428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315707) (lf 120960372670546) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 12214255632) (lf 13892706439) (lf 13892706439)) (node (lf 4094107699) (lf 860288695843356722) (lf 4094107699) (lf 4094107699)) (node (lf 121510733439131) (lf 7231952429390097743908) (lf 121510733439131) (lf 121510733439131)) (lf 3227913)) (node (node (lf 972878685320429704) (lf 100067101294636) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 139100905906333) (lf 7969624018563054534664) (lf 139100905906333) (lf 139100905906333)) (node (lf 106994141370981130044981282) (lf 7969822195638356869162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162443)) (node (node (lf 1564827) (lf 119859250413626) (lf 1564827) (lf 1564827)) (node (lf 15772377291) (lf 8117504215927661133832) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 118759604551736) (lf 16175194343) (lf 16175194343)) (lf 3539325))) (node (node (node (lf 40133315338247) (lf 14631329882) (lf 40133315338247) (lf 40133315338247)) (node (lf 3020201997) (lf 860285394489851912) (lf 3020201997) (lf 3020201997)) (node (lf 46734814781461) (lf 97866467393556) (lf 46734814781461) (lf 46734814781461)) (lf 1153060609606779068)) (node (node (lf 12013707411) (lf 5637734416) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1004417078730031164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 103365099356196) (lf 51133398294557) (lf 51133398294557)) (lf 3490079)) (node (node (lf 8043618171440365453450) (lf 8855364991469339918380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 7969732104954111623176) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 972870985248866346) (lf 7315693637) (lf 7315693637)) (lf 3342675)) (node (node (lf 352291) (lf 117661569302606) (lf 352291) (lf 352291)) (node (lf 120960239353996) (lf 6272631652368769122316) (lf 120960239353996) (lf 120960239353996)) (node (lf 1990771) (lf 972880880853516348) (lf 1990771) (lf 1990771)) (lf 10939432976)))) (node (node (node (node (lf 1204363) (lf 1134996726765027356) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 131956428636256) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092566125297806) (lf 7674674273965792755724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781943) (lf 990899677409542212) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476885643) (lf 138549404860500) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 1004403881905946644) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191327264458147414166) (lf 8117477200926966628372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023647)) (node (node (lf 1237127) (lf 1117015860944044048) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 990902981514461258) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 936838889694953508) (lf 778327) (lf 778327)) (lf 3391797)) (node (node (lf 103914654638221) (lf 11677532206) (lf 103914654638221) (lf 103914654638221)) (node (lf 118211393151111) (lf 7674674271766769500168) (lf 118211393151111) (lf 118211393151111)) (node (lf 2040039) (lf 11946262578) (lf 2040039) (lf 2040039)) (lf 3473761))) (node (node (node (lf 4630814725) (lf 837769597188259894) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1117010363385823304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716465226540187664) (lf 7453376395475658784780) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056315) (lf 118760812511306) (lf 2056315) (lf 2056315))) (node (node (lf 95118293049477) (lf 927836086473162768) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 12819152934) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 91270471270436) (lf 136904298930391) (lf 136904298930391)) (lf 17249018081)) (node (node (lf 14563942549) (lf 123155772080156) (lf 14563942549) (lf 14563942549)) (node (lf 4094124061) (lf 14967079004) (lf 4094124061) (lf 4094124061)) (node (lf 141302345441489) (lf 846767996659007526) (lf 141302345441489) (lf 141302345441489)) (lf 3227973)) (node (node (lf 516123) (lf 12214501430) (lf 516123) (lf 516123)) (node (lf 48933703852041) (lf 8117450172732132589576) (lf 48933703852041) (lf 48933703852041)) (node (lf 1126030764498567338) (lf 7969885253729721565240) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 981886984287633466) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 1117010363385823316) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 7231862348601457147924) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298289549712696230074) (lf 14764834908) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 44531361882121) (lf 1008908577555300368) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058517) (lf 12819251250) (lf 4094058517) (lf 4094058517)) (node (lf 138003407855771) (lf 7969822192339821985828) (lf 138003407855771) (lf 138003407855771)) (lf 3195149)) (node (node (lf 3959660571) (lf 11543412780) (lf 3959660571) (lf 3959660571)) (node (lf 1135011022429847708) (lf 6051198663690790535176) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876163) (lf 7674692304856976687146) (lf 1876163) (lf 1876163)) (lf 3342667)) (node (node (lf 1826967) (lf 138550948364346) (lf 1826967) (lf 1826967)) (node (lf 14027415749) (lf 972852293551194120) (lf 14027415749) (lf 14027415749)) (node (lf 16040943791) (lf 7453367414664683094076) (lf 16040943791) (lf 16040943791)) (lf 3441023))) (node (node (node (lf 9740205138888510980100) (lf 16107724912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234829) (lf 1004410478170505224) (lf 7315234829) (lf 7315234829)) (node (lf 51132995510293) (lf 7748461254658811691028) (lf 51132995510293) (lf 51132995510293)) (lf 1056887)) (node (node (lf 12013756563) (lf 136347495497744) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 105015977803836) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 7748515306650433257508) (lf 68725987057693) (lf 68725987057693)) (lf 3227941)) (node (node (lf 51131384569877) (lf 1116987273641623596) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 6936723444023752441864) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 828760195219259442) (lf 1876165) (lf 1876165)) (lf 3359063)) (node (node (lf 1466531) (lf 136353267253326) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 7305649320498383061004) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 7674737355146901635140) (lf 16846315731) (lf 16846315731)) (lf 138549404860432))))))
set_option maxRecDepth 524288 in
private def p33644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc261b6830888c70e04231433986d60ce2199c36b06650cc61b58330844707ec111425b83fa096a166c1ff05990b460ff82d088cb0e0423243a986fa0ea2252c5270949128e29384a28943149c250430186da0c02182c36d06090b560ff82d4859f07fc16742d383fe0b4a12ec1fd04b90eae1be83aa874f0df41d343a386fa0e8a1d2c37d074911a61c08468893b149c24e449f8a4e127a2a4c5230a913a3e2ec8e8e89d7149427544e78a4a139a272c52509c913a629284e88a8f148c2a345458a4615122a5c5230a953e561be8f949f230c4c7c84f4b83fa3d2a765c5271d9506d60ff81b49da70db47694f998e521e1e3d187868e4f1f1c3934f9782d206aa153c6a7054e078a7cac0710b320eaa7c9c0d501a200a27c8c36d0c2e04841824e7782e239da233c38108cd3e3e35984b709fa3ddc7c6c1e90f4b1e940c386f18e721bc27c5c1630c9611442684f898ca60cca7c3cc6319fe317c23a8d028a6f146c29b438f808e0e3a7c2c5d70baa15ca7c1c36d02420c027c0c16500513dfe0f484fd1efb146c3598f291ef718947bcc79d0f8b1f1c3e24f778a3607a427e85329eeb324c70e84711c2d3dce6598e2108ee395a7b8c68d0d2a19c2233c60308cd3dbe0b380b903553db635c86729ed7322c6fa84771bcd119e08184669ed31ae477f85970ae53d9e1bf85bd0ae50cd61b583349ecb07240e9814e9ec73d6c7b0c1ed03a606ba7afc0f908d13d7634786768b2f165c2c986a69eb707b40a74f59856e26b27abc38101f2119a631cf5718c611cc6334f5788fe11dc6914eff8d723bfa7aac38108cd1b663cb86d89ea704841834f5186fa16341d3433786d60cda7a7c36b0ca60cda7a6c16903613d2e2de80a304b53d263558668855f0dbc1574f479e8e304c1338c329e8f09f41318c149d0b09ec7424f4585563bae2f185df0ae50e261b98388848307dc04682408e133bac6d982730e111b3e139808d0d9d102e1ee840b07f53bae2d881f7011a3bac1208eab0db93d0e07180e716953d0635686689e7f048c25046cf86ee16cc3678f389e7b00e479a4f3b8392074c0a84f3983ee02441204f3783f20a3c1044f358aee0e32384c5770b620dcc0fb808d00720904384838c8e871e5c3a14f338392074c0ab420980960822798c1ef0d321a2c22285130a953cbe5f2847517b93cb62b185650cbd3cae08781869e5312dc2994f278a361ad421c85349e4b0dcc2bb838a9dd702347754f239d561bea790c5811a093c7e2f68cfc8c6f3c2c35b86a68c6718cc31b86a69e3b024411f41599a0e15e4711415582aa072c0ac446b820611aa17bc36705ed01f6019838b00fa3c6e36a873c9e3300cc1c54f1786fa01ac06c83aa859300a474a82c906093c562938e971e2700a40b281e28e1f1f6c3874f118a3614d40c28f0f8f361bae3e986ea9e1b048c0ab4f0b8c9e19342b94f098b6a179a783c6510a1e19da20fc52901b2107a3d0c7a30f413c1602480f300513c0e325816306393c061b5865b1dff17543534efd8a4a0dac32e86a6836b180c08182d0836706cc0e481b49dcb155c77285c8873b161c02f839c9df7080c03f8ef98dfa1b563e686d49def176c2fa4ef58b5e3712779c04903460452778c05b01013bbe35c86709ddb1ec437f4eeb805a037c0584ee98d8e1cea773c55f0ab20e9a772c7ad0f961e9a771c5af0b893b862d882730b893b7e0f681529dbb031c0c7819903c53b6e19381e29db30e2c2e48ed78e7e1ec63df87b09dab067c0634ed1853a355a384ced10e113b4e310812d06093b3e04a8ece9da31f2c39d47578eae1f2c37d4ecf81263b3609d812f03c53b2e310812d09413b260f481c70a661bcc3ed87989d8f1d5c3e586dc9d8b05f405b4ec3888e3b062ec85f49d7f07340e582af0d3a0c1a75ec5db055d3aee39187db0f813ae632884e69d6f3adc13c827716b53ade5a4827f16f53ad604b80c68a9b148c2a645cb8b52171e31886350d4d153e2e5854f0b8d3ace09e8eb18262078a753c5af0b9103ce07a80f303c5107e2f2841e855b0dbc156467b8a52179421146798cf21a2c33d4007800e000c7534eaf8a52107a756ce9303c51d2e3cb874a9d473a8c38447478f961d5a363c6c70e8d3aae3e58708800b001400185b1047d359609181e28eeb16c42d78d648d971b2c3ba4ea98b063a72753c5af07991b3e1e686cf0e193a962e487571d471f2c3d6475d8afe341a154c36f05511b3e367875c9d4316042bf8bfc8e0b1f2c3824e9f86f60e3a74ec1f904113a6e07c81149d331e7c373c7bb0dcd3a5e093812b00513a56094812500513a4e08f811d00513a46328816b09cd3a3e292844707a2107a746c0f705a13a2e13c827704c23052744cd2704fe300a743cd2f04fe3022742c27f04ca3582741c1cb03a606c2740c1ed0242055a73fc6910d1e0df41bf84229cfb37cc6e682d71b2d39ee0e681d5036139e62398dd0840707cc1014e6f83f6159416382229cd739ac7378cf705b2362273bc6930d16092419b4e6b9cd60b5c1718cd29ceb1a4c3458169066939ce43f87f11ce30adc41e4e6f9cd636b2736c0f7005215bc1694e6b99ca0b746c04e698d261a44733c06900da078a732c30f02420552731c049022939861b9847d07112d1e7308b47005a00c45f44b479cc22d7c01b8b469cc300bc01a803b1691) (ReplayFast.packedGroup 6 0xcda841c16b07ae13a2840c68b0be941fe3c6907d8f9e19a283dc5e501b210827d4c16701a63ea2823c11b208d403682d8e6a94670d54806490b944223fe519890b084e23fa519c435085e28ca83cc5170ced41de28a81ef1e9941d60b084f71e5541ce1ee83f8a0e3046c30781c70e520bda837c0d504420aba836c041018d41262f290489e473c8c101506b8552076c18450698b76096a833c733030d419620290638ece1e7a830c0c506a23d3282fc0c5035541761608f02a0a3046c828505b81ee0b3282cc12d0945415e09184a2a0ab14cc829cf1d0cd1414628f83650c1e0b0417b872b0d1126ce06680cb1365413e78e8534a09b3e4c157504b87020dfc272504981b20aba823c60f05ed411620f8f4b1e890f661ec817309d140ee1e8903aa087043c65950419fce1d9281fc11b0c1e3bea81ec16f03c540ee345868f09d207547575039821e32a281bc7d703111cce3778732a06b01240634f9f89fe3e7a819c245055940c61b2872d0da20c7408b82bf060940be187902d842e0aac154869d03b60c1a815c59900e20ea2814c2431e8b03647a24fcf8d9a1c32084c1091f9d409e1e787590d91409636085f49fdf07bc7f750238cb6092c19b500386d6400a810c04300c600a280fc12102a540760b58509036140461249010a03716041045019985a09fc6f850178f061e7280ac78f0f353ece35d8fb2a0271ae477b5011858a00a218fc15f063d403e0b2816700510c7e1a3831ea01b05a47a7500b8d1a1a5433b50098dca1ed2803c6190d4d40162e98404a007195c19a90018bfa1a9a7ffc04f1d393fce0b48ff29ffb16ec12e4ffb8cb60cda7fcc2431f8a07547a74ff789fe3fd635785349fe7090c7e28ff18d2e0cda18fc645063d3fbe360854a9acb149c6b24fed8d823c623a9c7530f3d3fae089811100513fa63b487a89fcf1e0c2474fe589823c327f1cf9305593f8615482af0bbe096a7efc7030e893f760ed814e9fb7112c77b4fd983e215227ebc44b1f693f5674a83069fa7033c2034fd18cba13aa7e7c15d030d3f3625783931f97183c08d848e9f9304841824fc78cae05b416583389f8b090c1564fc38f1a1ba27e0c17509d13efe1ee83f48faf1bc43eb4fbd82c6192c18f4fbb858a0c027dcc25d05293ede0e681db02a13ed60f8854a9f6707bc28a854a9f6314442a54f1983de3c627d7c58d08353eb60b584e89f573bb42e44fa39f4610127d4c3d501493e9e1e8841e9f4b05d432e84e89f470f141fc4fa19e1e06227c5c15f03113dfe2e78393080d3df61c983c29ed30584321845109a13d4e2ed82ac9e8b17941564f358d961d02794c1db02ad3c763db879a9e33144c2a54f118df21e6277fc6d10f31018e030806303c53bee0e387a89dbb1abc27f85329db3176c1554ed58e5a0c72764c1030c060b4a762c00f00360452384c2730e113afe0fd8f68854f0dbc1534e6d80923b72205c37f08150b261b682c89cc3146c76447e386e63b623f0c4b71ef91f7e1b68f528fbb0dbc7a247db83d23c4203ec37300f91f660188efa8fa712dc7bf47d18d663ca201ac0351d891f360ff8e6c8f9714747c547c78c9e3bfa3dfc3731e691eee1b98f188f4716cc78e4797839e3afa3c8c0411da908fe0fb823e8a6b146c29a421583ea0852109c1f5042508460fa8210879b0ddc1e642f986ce0be217ac36705e90c6e1b2831a853f0da414f438b86e60e2a39cc03d1cc10e1e1b98386871b0dcc1c6445786f2115a1cdc375073511561bc8454880b148420246f58e721bd239ac7390e691cae39c872a838f1e8c0e3477d8f461df2377c7a30ddd1da63d187688eab1e8c3c847378f461d52006c73700191c6e39b871a8e071cdc38146e58e6e1b9236dc7370db51b363cb86cc8edf1e5c3b746e38f2e1b8a3b3c7bb0ecd1d4e3dd87528afb1f1c2be477b8f8e1dea390c7c70e411e0e3e387828ea31f1c3a847b78fa61f423c7c7d30f1d1de63e987788e5f1f4c397471f8fa61c7a37cc7db0df11b463ed86d08f1b1f6c3c6477f8fb61dfa3b0c7db0ec11cb63ed872c8e471f6c39147958f6e1e523b6c7bf0ed91d663df87588e2f1efc38b46e18f7e1b823c5c7cd0f151dae3e6876a8e2b1f3438a45578f96155a362c7cb0d891dce3e587728d131f8c34447ab8fba1a223d4c7e10d111e9e3ef86888df31f64344457d8f5615f22abc7a70aad1bde3d48556838f1bdc0e346f58df2071a379c6f5038d1b4637981c6801b1b4400646cd8d9a0032364c6c900191b16362800c9f3f07a428d85350f361f4c3e886450cd13e761ee840907f50c661b28318863b0d9418e431f86ca0c7a268c51d09a1122e28f848a891b147c246448f8a3e123a201c5210805101e2908406879f0ddc1e743cb86ee0f2a22cc37908b114ce28d85328a5f146c29745318a3614c27c4c36b1f110e3e1bd838e9d73149475c4f5d8d2e3d7279fc5271e7d3d9e0fe8f669ebf0e047af4f218afe3c82104c1f904113c9e0f58f269e7316cc79c446b8c0611aa773c0671dcd3c0e1b28f02873b0dd41ce4ebd86de3af27cdc57f1d3d3a462878e908ebb16043ae42ab86de0aaa158c36f0561108e294842284ab07f412a425983fa096212bc1fd04ad138e29284e287bb0dfc1ee4e8d83fe3a3220ec5290839106e294841a884314a4210430386da0c0a183c36d060d)) (q (ReplayFast.packedGroup 6 0x4528b5c1a320691b4e38286d294af025c12c474d8db61d32524ca4909f6295a8b4c03f071514b6292852901320f72221c52d0885459e00f8114a2cb1144525516380b21f628b0c9db056e266a8afc0131d3d3e56293852915863e5458e515d81ee0b4a8adc0a707f145663e287a6a2af06a433951558b5e132c1e5494b8a4614944a58a6309e629a28a9c5250a52454605185bd07b9453e00c80c6a29b1f14316514b86420d6a3c5c307059d12f625e878b0e7945261ab8676a28f18343e946c98dc21b2284cc64b213241728a1c1b90a6d450615c8960a1d343c404250e1853a084a7f6c5270a4a3c8e07c846488d70e042354b8d8d7614548504947929613c44a347d18cba05d419b46cf8b5e17e62bb90e08b67112c7f645578a3613ec3e885559ef218a222cc30f060d0bee2a0844c8483017c109420f8e5e0c7205ac04700a600ac227914116fa02d479783eb07ca2f6c5f38bd1050a15e4101808f0b5e43a205ac053008e2df48a08013041e17dc2fc8b9705d22ecc17d80b517a20f941ef8be717ca2f6c8a186dd1d560b4c18b8321048102d61e280472282014c5be820f05d22ecc2fc8b970bee004c00780b502fa2f941f5845917b62f9c5c682d3062e1b3c1fe83ff1ea22f2a05ac08f078a011c015914100a62df410782e9176617e45cb85f70aaa004c05a86dd1d561d1c1e784cb17ca0b4c22c831717ce09061208b8c841f014c0238b7d2282083c1748bb2841f011c0298b7d041e0bee1428be6841f011c1078b8d228e2f44047914101de00ac22c8be502fa132c17d80b488b3011c0298b7d0026004400783eb17b62f441708b9706420b4c2b2856b04ba107c1d380e317960ffc480420f808e451c5e8805316fa4504077802b00260de4170820f172d0bee22c87730db9083e1738ba504d62f9c2bc820f17060bec16683171e460902107c57904d6023c0f9820f0df6080a107c5b31d561b142ab820f0f45451e029804716fa450401583e507be2f9c5f28bdb050a15e48a191458dc61c04101514381c600d28a0c04700a22d9a89fc65109c544f604780b0a277052c09c81e2879b023c2d783cc848316c41398240a2730bec1685137875e0e2a847c621211d3a9604785af1d4a0f3283bc35520ed2d3e01b8031169d44d61248171066144ce2698f5e951b0bcc5465131807e15ec1c6512f82a208dc0a9512b95662b448958adea25b1f14398512b85c22a92574c2f315d144a62bd803f0405445e2bd803f222d449e3818202a24b16c42e451238c7616a2890c0f91cc5447602481a31d35439e2c690e695a32b4488e8ab2a23f0d1c4e9511d86d60db488982cf0aba2a9454a8f3716060b941198aeaa2370a2c86c51198e0a084a568cad10af62c42568d11316222a545688aa4a1bb16c42e24ad1a1ba2b4423b8b2ea1c30e3476b85c495a300fc870820304be098486c8ad0a22f4384101511580b201ea889c36b06da416a888ca75041608e2870d0e10e01443e1428202a21b3bb42e2510b898a1132884c2b3135543be15b899e963308bc0ab4abf83ba073c0ab4a7586da2afc1b7858f0446003c7cd8b11157e08bc5428abf21de29d41d88b1894eb44242bd836d157e0dbc114822f14ea163c111805721e5442655f8229156529d601f803314e9441e2b5825ca20b080c3808743071543b61b5836d06de095c8768254a2070adc4d1510180b643ce879838aa1ff0b3c16685650036088a87ec09704b943ee04680b0a1f31d0c3dd50f786d60dbc87ac5bd01460972879c7450db60202878cef9040543be1b6836f0b3316640388222a1db158c875c019044543a637d87010dfe1d1c37187b1079a02c421885c4a1bf023c86f50e78922439603383a8812302442d983cea1c7023c05a50e18e860e3286fc7010dc602d286ec36b06da436e081860305a943661b5836f2191435e02990d58b063a7a869c1dd039e053a868c0dd0161433e058800900f543360288f9aa197069473150c9812e095282fc57f03ba073c82f50c78922115e2c683a881e317e40788456a18b014474f505f9d3e3f7c028814e9fbf15fc1c74a4386ca191437c4a31839a075482f4a2f8682273a47dca31148628bc21888fa948710e421688f4946323f4518842f14850e1e01f83871fbe080a861c565074e42fa860c1fd03f60aaa85fc45f094940063009000a17b27144dd843511ad19ae322866aa06700a47c99032a177079c0c450b9855a0abc123821b0ae542de0f881230a921a3425150b58c1612cc3125005819e4012859c12302a142c627886430d5e07a47fb834d20a542be04e809307e91e160f580cd20ca14da3b3c0cd0f0a1dfc3b38799080e1a0484e4f1b80b200cc0408f1b071142b60ba865d09cd41563579054a1571afc85050a983e23ec635d8fb0a14f057c322831ca14b144435d83530ced428e35784f10a6942860f78548a13f1a3c73482aea13b07ac21a8536a1371c9c39850998e5e1eaa84bc0fd00513c1604b81fd1e09425627c84f714d1424e0f4816109e63e867d08532a12309fc13c8bf89d13309413b8ce29257182c84687c90f421e1c29b81b90919249e493898f09e624aa493c4f109fe249a629ce8904f209dc629508f825a1292846c60b0c51422e0b281aa81fb040407e81e293c3191432189e0a11313e41e7508786d605a40f1508582d2) (ReplayFast.packedGroup 6 0x14f411682b90bca11342a091ef11c623cc2e19234a49f33341328c06a3ef03448fb51b5a36a039c52b8b6996f6099c5b4475d8eba0eec5be524b84fe099c5fb52219a3e485413f82a314ae300290acd1f04ce332229ed2151db61a3c4f7857f045a488429e8f191f620d8a910c5e511f64884909827f2495484e5ba921319f9493621589fca42b15fc15a82b9119608b42f288e311ca10a468f827f242a492e600923124933d4400791f4a45718342ab453d83de14f4915520783aa481c154524780de12641d4522d86460b4a718c4511c61442639086ec9db7442447743aba45a3b6c1d5522f8582043c63b4f178c8a41421d5c5e50d4a1a8c1d58f17003248ba8f7c6970d1e47ba916c5e524593b6e2f286a50d4612648d0801901aa3b6a922c6ab0c51490e5be80e71a41490660080dd16e9453e007914ea447488c4b3523d8f8a189a911c5811dce488c91e855d0d3a16941178ce523a648fc816830706060c8409282d2a47b160491185a5047248f4672523fa40225a291ed1d312d2085c900520d99ae48345b5523b8642460a91cc7690f9148de0ca80c6a46b3c845bd83b12462343a919ced70f7d48c635286a30bca3d4400c80d5245f01bc76dcfe11db60aa2916d1a10746006406a919f1fc20c9c154474b8e0e1d2c1ce5141a2822302911cee70b02488a915d18106c534261d78d08a3873c848e18d26a42f485c9158b6f075e2dc2915c3b7077a33e2914cf2116f60ef4693522781e64082912c40f00e20e9a911c23723a617942ac868f0afe482c69785ed244607c491292270a92144c2888362a44f07c48e986970d4614e42608145027246044af8f8706b60d8c233908702d20a9419c522583e248542a684c10745488e2f691d30bca1134690522191f6113468f521f8c1612cc3bf521d8982415a90dc75d24332df41d88d10a42f2ddc68083b11a1548565ba8f1f24270ec4684477f87263df4247877f0e9d4846207920f80e23d42906c3b119b1482e8ca88bc8ea71d4c29b5209805e2dba8e1c3b9075e470c68f5207864e027c7f05205864e096a901c45924030c344ab51ff8d4a1a8c16882cf064647f607d81e2a3f707a48f351f983b63a4c8fbc097055147d60e6819f23e73ad415451f18726123a8f7c5110ce1476e02d807c854f0a8c34b86a30d1e1a741ad836302d2067c8ed82a6a3db192c78851eb989a03745ec51e9803e031a8edd1cb0671474e4aa82b711753b9e8e98ee704fa476a773d1d30b02259c347869719ee19cc773896aa3cf12ec2aac5550a6d3b9e2f686651a5a34843ae83ef181222ec4ad82b701ba25545be85e51dce11346888539075e34a28f2c21708b1478e371913ca3c31e8429751df8c1a18b28a6c79d016f18348a640b3816e000c05951dd8a7211328edc58119ed47660ba84eaa3af019c7a84977885e25da679c3ef19e547567bc8536a3a7160469751d1869626ba8e7c2a30bcd47364ac834112d5472e07d82d0a39300cc3a286db0109471e03383a6a38b103c8d051c39dce343a8e0c30f1d1946fe8df827d04f6301a8dfcbfb04fe33d2773c40f1dcd46f604f8258a377059408250f1806243c2819d0c1206542e677590b8a0e3147c838492b896224aa840c6972101102e2da840a859315bc16447e38aee1f8a8bec4ef22f944de01c91368aaf1aac2ab476788561d9a1c3c57b070d1e162178784a08714048214f9f86823e7a8c7c0ff231d462e0f4918aa2ff13cc8bf510f806e443a8cdc03907193a9e2bb8ea6a12b13cc84a509f81aa427a7f9c3511fe53dfe2148f7e9ed313dc7b451698af645a211fc273047d04a6094919a88b3048422c4b4f807e2d3a85fc619217d42de26090b6a14f0d1c85350a58ca64292841c50d210540760f7901c9fef07a47fb4fe583e23f9279ec3731e791e8e0fb87a2a077111481d4e918a4a3a428dcc85111120d1c40351b784ea09846af51b581c6039c5a451b383fe07f48d8c35b235f0d8c0b48338847f02342d8823ea35b3f8412a51ab809e069c08a51a981e6045282cc62120b1469e2c4858b0d4d155e25b855685ef183417b51a58b0208e2520c09701260ab2516c535120b418c20348f9920a290447c842f145923ee48388faa18705ac2734905920a10d42158a54920b245c213890494a70b9c5be49158d3a1a5c3028f848acf159c2af85a89207294c48a84291205294e215843714a52f1e03783a494b329641dd83b51c0129665e383ad177924760e981cb0359242600d81272185241e4848907085610dc52c49079212241c214891ca34716d41ee4909886a10cc2138908a34316441d3519f8d4a1a74293812b0946467603581e2a3370874183519993f610ac4f65197a32e039c0718b56a32f2f5406e8c48a32b0ae44ad519399520b846cb51919b260b8464d50f1a1e201ea8c7c1d903ae463680082d2a31713cc29951898a36147c535518785820baa2eec5dd0ae540ee28283d12076152c0e481cd09d21a5c7575185819a10c42e784069df33be403d5183812e096a8c0c68f0d2e19c281ec525207945fe0b09176a2fb12a43e590150a6145ee0f48186a2f307ac21790a2a2ef07a40c45175964a454c56a40f1890e03c24a4c1a3012e0a3481a4947928e25228b9c77f0f8145c63599092949b2934532842f12213bc60178ef0a2df0d5433a516d81ee))) (q (q (ReplayFast.packedGroup 6 0x474c10b822d12ae18347f2898312c21d94259811b07263f9a2f7c5ef0aea15fc5a782030e021b648e985e51206482c14d87b91232313c6a48bdb01ba44523dcc2030df63aac11f8c4e8bdf474c2f289030b9a16944b486b10bde1ef43b485750afe2d3c10187010db21bec3828eab241625742ac87b9089a2e2c5c089731a9e44545f34b81853617340669185080a0e441cb8395078a084c1fc8b810a7238125c5c6b10bde1ef43b4895d23a60a6c11d87a31716101406482a8971708b47f288bb130725744c189608f731ee48f583f5072222fc201c3c508052e2621a86b31add2e065c582a31701260e1c9918492331794151821923422e22481cd6712da10c445e47b997b23844715879187621dfe01f9104875716c42e280058f5a1ed47558703000a080a153c2fb0abe156c35286a30d1e0a9c13a827904c20ad42f283ab010e1dfc3c8844d03e2495c0a1813703c60a946bd8d608f23157c17d82a70f720eac15a827504f20984043877f0082179492c855d0d1e1e4492688fb03e2152c2a6850509823c6423189191222240c75a84511ae90eae15a85e524b2098413c8201075608e42bf82a304322e2c6b591a11ae10eae15a85e524b2098413c855b0d1e0eac22681f11306495a1d5c5e504c209e413a855b0d1e0eac47d81f10a9a260e0a28d7b19891ee615382b50bca496417d826104f209d4100855f0aba1a5c15c88e508521ee404391a10efe1e4422683ef07c642dc27488e908c623ac1c98e3111cd1e4602086a50d4637c46b98097054a1e4475647b98bca2394214855907560fb43dc823912e70a8c91247b98bca113447284290d1e17342d288f10d6217bc3dc87c512e6129c0f8925692e70c2c31743ab8ab22f646f88d73054615fc1d586639c220ec471542a792ce0a9c03a855f0aba1a5c347869d23a6482c2f28d67010e46848f289570cc611341f683ef07c607c485b8549094e050c262896912be1ac4306877f09d2118c8f7896b0c4a3dcc3e484f50e6e260c7be89728eff010404a8f8120d9198e8e985e51ace010403a80a70d1e255c11785a512d21ac4331860d117625740668d6f12ca153425384c112c2046c3bf4d6f83d612ec29b8e9901d509062c382408cc707340f691f2854f259c17d82010aba1a3c8e985e50cc611346b782390b4a082c10b91ef12d2255c358860d03e2495c25386250f821c8c153923f1cd60afc17a4d6fa3a617941f183ef089a482c34b868f06160c3c18a81f112ae25a492b86b10c1a129c260862d12be1f243c391410236123c2468393089e114427189728cc7482c8e985e51ace0bec10086630472169410b923f1b99198e90591d30bca359c17d855d0ab61564347869d06160c544b4822d1ade0c3c4ab83670c1a198c77383ab232647fc16881b503b6034400984a502a2031c78c84c68cc71ac434b868f0b9a19cc4b58df316523944313866322b135be358830b23a617946b386a50d4607940e581cd0552460c04b8e6d1ade255c30691e703e225926b7c69d06120c8465482e91be5359e21b8429117d2e266b38d6f07622e22916c0ff2459497601b914521f538ce01b914501652f267028bdf17920ebc5e04e059c6638141db8e1a9c670ec41de8e32a44b48945c58d6b1ae30ec46b8525396ce0b845cb47578eae0f3a927c10f0317062c0db818ca4771ab437686ef0f8a1f547a486850c4d489e01d8202a4473fdc7bc8626a3f3057c7c7c10f1f1d47d60d383f8a38709d47cfc27904ee30ca773c6a50d46068c81a813101a202540f14d7b996a0b846bd923b1b3d3a8627f8ff71e1e0632663c7c10c4d331613a82791bf9248e3578f9e916f248c4889043116d2da61d380d5055114f6275851885f7488c29e8ee716d21604925855f056a17941519207054a475c92c92532386331c1d6924905f647746624cc79d423c82662c6a50d4646041b1835b035a09349134c63861a235a29ecee7244614f45b485810082157c2ae86a50d2e1a8c15a85e50afe08bc8eb9259240e47d48fc81e3054a03447c98cc5198e41b408883ad0352054c90a844d07c61304274846318c648d650492218572239a78fc2b911e13b6e1338cc096d314f49118b69056a4694151858124952da629e92230ab615648d2857f0b023b6c9128b69246a295c9274b698ab248942c0857f05462da46628cc70762496276dc5810afe156c9108f1f056a15d42ac85e504320a8c1d38b69198a331c1dd91da856b3b6c15c82b51195493e5b48cc50762331a925d24b249d470e62991c3075e3a8613f8ea08a7b08dc29e525b849a0d6a662ccc51a09331e66382671a1d49664f782b911c548de04a9236a4af11341f78548a4ab341413f8bfca4a72ffc928c27f1a1d492668f827f180133161338cc4a46b27bc15a899ea4531acc8f3521b8a1619c28dad1b524360efc1dc8b6ea43733f41de8b74a36b2ddc68d83bb1a01170e0ba83388a7b1604911853d1dcd0eae2f29249075514f62e1853d045a15fc2ac8edb13de1794914921704fe3d441d5800f23ea3adc62983bd1d413c7e07391b505462da2665cd2704ce332a2e1c2b5057214f478f88cb11c61794914844d0b8647bc4794f1f857214f44718f1f0bda48a278fcd1b16ea347c1de857f1e3d14f691a8edb045a48d429e85e5089a1504918921b13dd48d615c82b51196) (ReplayFast.packedGroup 6 0x43c8c3910903053d1e13c827717e5099e1338cc29d0b3a147a34e89a1223a2294dc6970d1e19ca94cc87d05721fba835c87f05721fc25c5c1fd03f607fc83540b7816e169c5c5482d8d3a04a4769812d2342492c252482b905a20ac2b95063884e0e4c29b90631fa54a5e21a9104a52700741d35289819e109c3eb52859c0a35d41da8982a403182c93691730c55467e1878fc9029e03dc86540b7a50e467c05b51bd889615328cfc5d912b62e0c2eb83a312ba258445d83930856112c7164b8383e2175c2ec868f0d3a130490e85491706467a05bc96912be4a4c05b42eba50a055205bc0b712c906de22d8604816f02dc5c5895f0bae175403b869d05d60c2c900927b1f9220a415f8573058e4a2c4ac896b239a13ec3228f49036e4152175cb8b016e01dc35985d912ba0bac4ab860d0c521f243d088bb0bc707ac217853685d7209c2eb85d5105215cc34e8121061e0c14163928b251102de5c5895f0bc601dc2eb85d50d2e1a7405b830b24023f2493d81291052249422c8573237a39bc7c7815f12b102de17589250d6602dc7bb42eb8bae175434b869d02420c3c182927b057e2494359810f1eee1e7441487210ae646f417540b78f3a02dc4ab52958d6649dc7bb5293896e12e44b74b8b9716259a948c5650ad6179a947d1a109494a3622d8e90a517145c8c051bd86760cfc8de8958a5130d6c8e68daca37b0b1c19991bd0669061e2808186a4fb1aac93e528780ee4982941d2830a654a06940879ca50b048c26352838f3a4154940c7c524ff1a14312527d83d243a2795c15f067e3caa93dc1fb03fe0c0a93cc5b714ad49de7bc862ea1d30d3427f90e90a6541f65218645068e41f293ac51f1ed2190c3c787aaa4e31404937d0a7068e057c833526b9b9a375c29c8dd8a4c316242d44b8b8bd2178c5c545dd8bc217724a9c2b712a5482e258853724d61e728fec42b0fad178e2f185db12cd178e93891fd24c2178c2f2869d12be482c255831524de4502938d1fd24c2178c2f285cd0d3a25749058d6723ca0c544ab926f24e222ea939c34d12493c4e7498f12a4e303343eb8960a4df48748e38fe4a4db046c8f8526b8f8a42328fed1fd12c949a610c8072a4cf14641fc51fda41647f425a895ea4cb130c31e5263872638b28fec5e512ba1ad4905869d117642743cc8761230a47f4930c0770bc6176c2d4525f8942127409583a6a4af0e041be849ca49707fc1c086030ae51e5e10b87969313183c08d86970d3a1e0c393924a92ff192c0b184d092f325e425984ab12fd25e64bc84b91311494e21580cd0fad493674b84a2a4971234823844f057e1812317c62f0cfe18aa91ec391145948564cf82b311c5467e8e383a3074e42cc00d919f032604526a4cd49242948c625c8a06a44b23b415989a8a40712cc3eb51fd87220e4c4b081230986128a8fdc9a1084e267a8f9c16b035947ae0908fc9029e03dc8d5450f8f421da42978f77200a13bc45983c50a1e23aa8e1c0db03c5446635991189dab07a4459471f8a1613a203bc5a300ed189e38f87c30c4d06de3e781b71da9464e0878482a32318348ef82c123ce1f040dc872305ed45de30691598d6647ea88cd0e90a5d441645f8427117943a63ce879b0f8a1edc31486851e9135ee6bd8530a133043c3d2c15f084e12d40f484fd0f49410604d82589ae713ac0e984a49a9309e46b94ccba082332a3ebc11b1a91061e33487d7030d35ce6b982611a3d35261c9860f1a91410613082791aed3a2e745924a9fcf13ec473450f8a1e3eb27d1c32104ad394628e8e509f1b1acc29b47a58f4a14c218dc29d06353e2e09683089dcf0d347504ead8236123274cd1f71fc139461b390989c633e3429a4e2b887210b445f4e05a32634826bdcf0f22ed35d69298b7c9ae31d2c1204d6b8d5e13ec2994d49a082101a607c16d23fa0cd25c5c2b523a52e0e00783a6868707a41a18f8a97031ad429b4abd8c9641424c1d1911a2125ce0e1840692070ad48e9896680ef158403b48fda40e078a331c66317b11ef607f81e28c8319946ec42fb806243a2153c05921e101de17d82a703e601da304c0e711f917be096830680ef0bec153807712cd170621988c488070ec4621407780ee07ce13b827918b501de8e985e512ba148414d807703e615d42ac85cd2416471c3de85eb0afe08dc2d2822f12d225cc88786fb0e061c1420183950bde17044b591d30bca240c6a491ef089917061ba85c10dee19043048d45157a1e9c1d787c50c49100e8e985e51206482c4ae85cd1c5a257c03a84b9078638d43a791dd0ec2100c1fc4973a3a61794905895d05361a744b98397072a303c10987050df6080c901803f183525ce34e920318391ef62ac807723a617948e385750d3a08dc2d2822f12d238ec3de87050df6080c901803718491ef68e985e52416257414d85ef1a9d1ee688c86fa8bdf0e5c1ca821280ef080403b82791d1609dc15a91c31d6e0a8c2f2857f187649641dd83bd076231346298c43089a150491840778aea15fc5a782030df61c148e985e51206482c2f7844d117616944b486b10afe474c2f2895d0b9a03343dc91a506161ef403b895f097225cc5f087c90a721da47d14973897218ba03bc30b12d21ac48e985e512ba0a6c03b8211042618342c39185123348f43b247bd981e03745c147b992ba)) (q (ReplayFast.packedGroup 6 0x14da3c8c62d23be182c46c4763846608dc2c480a700ee097c34b869d0ec6168c2f885d50bb202f4061879124ae497c925830f20ae0e9c74f801d00363e1408a845b1e764b7c97a8e4d05260ce447c833b139a48bc21a88b4939b42646ba80e7123d1e4603b825f0b1208dc11987630b4617c42ec80c307463a7c3c848d3a33223b23c8ca590f22238a3b1c233045a08dc2c4807704be1a74961856725aa16a42ba8561017a030c3b18e97249a425c250840f073e10540e4813d00520fcc22e810325ea4b7c28c91b51c9a198464788d304061bfc6ba87b10776153c70d4763861e08dc11992c325aa16242d48077018615842ae85750ace08b412f86970d1e1d8c339867106a60fbc16792f514b246d41d48e4d00ae006c08a8d7501ce43c23b1c30b00ee097c7ac89cd081e4bd47268763181f10cc21b88ec939b0c2c3b180c3017a3a4c185825f0d4a1a8c6a583ef0826303c039835d005205b40f181e5027a4ae44e692c09a9729646a54c0f818602f4749830b07de104c0398029181e079409e92e3056e4a8495c52e387de238c4e692b89eb328947ac88f0939b1acc21291e725e6273284bc69d24ae162435286a3258616a42b08e97249a12841cf8419212d352e6bb85ed1a950b2634e82c9060a4b8c7c24c2f975a037461752db9742039c6e44791a5b6039c3c852f59aee4b6c96cc0e711c535de7078e4b25b2346a45ac42722e222d26a5cbdf01ce352a469c433086e17b46bb88d2a5e749dc5c04d738d2e1a746b952f18dc602c2977c15f1af549be160926ea5db1aac5115149867e273a3dec6a50d4603ec3de45158d2e1a3c28a9148a5d7092405252e98462089c1834309860a08ac18452e7813e2f523a9c7530785323e01f803b191d303e35286970d460a4c6078bd4a5cb24fc4ec834714454b8e01382d2a5a340449688bd4a5c3276c19f8940a5bf1a5c146833517a9352e6938e1b0af6352a96ec57723b54b6e5bb8bdf177a4b662bc877ea2c701b47484d4b97be349c8b18d4a939b182c30689cc9aef352c14e8d76a5af05f47194e27944e0d344a04bd58b6e097252cca5917aa383c1d88e26a5ab15fc93052d3802208147dc52d1803e0b4a967c59107454b3600e8019001e087474a8072a5970b7c6c052c980e246823c8cd1b1c96389c5ea8e0f0af21e42164c1290591493692b924ca58f0a5414c835104b941f60fe81f905291d8e3b18a1e9dcf3b9c83e84b3095a279a962c4bb096227a2944c8731086219c435883d09664a22750c1e91d414b0e35286970d461a3c8d392610ab6179a960c93513e649f44f649e382c2057c4f152bf93ce280c4df87d713e94af62bb807ca5771a5c7b652b3935228444fd80cf25654ae65038a23208624fa95bc9f1142a27fc3eb89c89d231a9434b86a30d1e3a4295ac33906b948be503893f138a48bc4ec509993ba27c44ff89432132282a959c9ed13f61f5c4e251438c160e4c20387650ec21e0c3cc914323e125ce4dd897313794abe35286a3255b025404981e291fb1a9435182a3054a23f294fc00f0022036a943c06b074d25ce305839312e6123a91ec5b704b1480e1609046a3f7027c0f1507d93e212ac5054ee7942a27a425c8a029d23165c111490583d23b9a3b1ca2724fa250203bc077250d1c462c485e680ef02dc34e85db120a4a945c1907d08b20c3c03b85d50bae1a74090830524960afc93d85db016e48542ec86970d1e1734388883d119626844d285730856033430584b307260b1c203899b0eca1d8c19e87830e5e47c478181bd134e0c7432289af0a0e3a441ac86748e231a74090830524f602dc03b8711253d41f65c185db242a17642e6907d1196265c4d089a508560334901507d8bb648540f885d90d1e17341b482b311ca235c47480cf0c1a12cc3eb842520fa152c47985b30a0a1aac47388b324ea23aa83ec42521513afe445886b10e6202442a86ab0a42182c83e49058bb602dc03b869d23f64a949568459061e1c4491285db119617644d0842f019a1acc2ea85d700ee1734416899f134a12ec84e839312091c462ea85d70d3a3f2492582bf0416176435286970d46173415988e50fe2033c75f82c711ba0cf411e829f0e221cbc781831911d6057c74888b28a1f18342ec88e5019e175c2ea87f10fde15cc359851b06d21a5c2e6869d11c612ec213928911d2048c473850f0f52192c475928d08b622cc25281e909fa48f2956c0b7255a176c912899f09761acc2ed88cb132e4274186914ca55b02dc15988ed11ae4aae306830d0d661764472869711c612ec21388e70a1e1f2431451fb8bb602dc95285f1255a17542eb85db0bb202dc03b869d25563f2493d929f107a15cc163835b23a247ec6f9529f8baa175c2ed80b700ee0acc47987f10ae60d2c163929f06b6237411e8d62a557176c05b92ab255e4ac61868996a557176405b82b311da23cc47288d706960c3495552ad861e0c2c05b92ad255f176c9509224a55b0c2c2ec80b7056623b447988e506964aae47184bb084e3f9c88c51fba3f626a2954c2791ac14a8646589af132e4a844d151b7a36e33b41318cc8a3b30e041bf887723b22152953d27b10814a964d682b311e147b61c884a4a137426c18c518b8a3647b48c552a39e2214da950c1eb24554a7e2db8256a53b006406a8fe0a2131414856509182be) (q (ReplayFast.packedGroup 6 0xd044cd50bd9daa1acc47990e911653aee34b868f051e19ca716c34113b532963598c6f21d222123dec7bd00511206359920a831b036c3de418b8902062c0c68e2d0be21a3c34e8459024207c4652822f029e152c01390ca9c5b12040c6818b1ce6329634e812924f611640908fc903e208bc957814f009203dc7f581149217040c234482d8a0e19c22c4cba5076236f2240c18b0d3a06340948589014e12042f885d9105a0e9c6528459213208a41178e2d12163aec4f689e513d21acc3058f7b0bc53aee2ec85f11d7627ec8cc926314213aee2ec85f10b9a1acc21a909d0f3a1e643e28761216a27dc4d280cd1fa635bc1d88e131a4243341738ca89217176450a89f113fe242c9314e2d898e4b6a652c18b031a12042ec882d116f173484c80cf91e2238c46588e511da23a406784270d66450a240c18b0d3a0634094927b0b1201dc7398f5925864b542d488d9191e1574103848121de10d422c8fc9045e22dc7268c8d082a0ea424883f3024207ac05386970d1e1a74276919f039207b42758c6f0a3219cc19d835322e24bbc4eb448180ee16242d482070aba323c46c92d51ce6062c34e818d025249ec471845902423f24117848111de10cc45b8e4d191a0ea424888e71c26348472382e708e632a4727813f233d32367098e2d07622f6a45bc6970d1e031405e80c307de00a49688671058a22d61ae82928903238c64788d91eb201dc47784331b9a1a5c34780c507de22cc338927c831b1a3c0c684a7213207c42a685f125e64b7a0c6c5cd116a12040c685f10bb22e0c8a388b7061a26ec8f390a9193922de240868f03e206342f8854b07e217641f48b830b120e8c0c588b7191a27946e383ff1b8532366de83ad1b8531f64cf8ebb132d22de2f88dcc831b120445a818b00ee3d6496188b7014e375c26092b90c16111406290a90319120645a818b014e173434e91e10b4617c42ec8c7d191a0c3495389bb137a42f442189c5132e3e1406686b303d6178c6b790630f3a1e644e0877b0ec2048c20389bf07220ec4252844f08b6120427789c2991b176403b85cd0d3a26cc44188871442451c7c288ff121227c44ff80c5141607ac0538e63128613f40878531194a1e643cf83f10ec21b9c6468407076203aa63ec5d918fa31846e64c7d8bb201dc2e6869d1106221c51091471f0a23fc48480c51416398c4a1810f18f947867ac92f9116f0c343b1c763138d22d663188b5116e17645c19200916f22d4631818b258611144778ddb0bda373245acc63031622dc45a4c6398c623c245bc5d911e2238c46b88cb11ca23b430692ab0d66109c31688f30f923f9c8f048b59eb2318c2c485a90ac23d649618077116a236447188ef0866373245ac8d91ce6029c34b868f0d3a109420783ef018a02f40618671116a3a5c252924f1d3622da630d199217a03a463052a1886a466291dd2870949479e3558997137a2704065842b20730e4c85a9239080d3aee4d09253134932764e589af140248ec50b4c9583e21a3c2e6903b088a23ac2a684c111d249d44734c6f9282262615b892c910b289c15b89ae910315ec3bf482d8b12168c2ea85d910591d8e15b89968ddb1abc516418b80ee03140c5462b83d62202106d2b303d61acc63089bb137a265c83189c0831718ac2ec85f10b461d8c2538233045a08dc18585890b9a05140a5830f2542083426083a3228e062c4968935126224dc91d893a831717640c589bb137a27044df842b0726043c64a418b8d1e152c27680a7215217642e6888510ce21944f989e913ce3e141a6810f13121bb40c54885a50a0afc44280cd085640e495f48858c1a27dc50090471d764912106c4a7041a221463789c513761acc97b4c6f83ce17642538c61233240e45034c618c1a1acc44091df13ca1f243d085e2910b24d449f893103d61834440c6b3086a479a106c5d9014e01dc12f8a2111fe220c4438943110226b44e488851f0a282c2fb810f09fa3184653890518de32942bc820d07d23b942d78c9ca5431764253830b25421304900c8f111c6235c474920111c94a862ec88f111c6235c47288ed1166109c8bb523b819e47f28a3c9b3256e27fc21589f09c4f1ac450447918d6223ba315c077018a18aa377c39f00e518ae3b191470f22129c18580a71eb21304950860b23de063691d8e270c561f243778a27128228240f3810f0a02063291dc2b7125a26bc91d89a28f23129c18580a70d2e1a3c18784c11eb223bc358924f0f2222cc47386730ce21f24087833b09da4b8a927c8b311e6239c91dc501069a48ec92751478ec6451c253830b25f33d6446c86b321de4bde93b909ca28f3d6446c830f1166235c8a388e6a4fb49f4479476380ee03143b152f3a5e6323a71ac3b11c694bd60f8854ca5e73d6496192f321df43bc4f752f38d1e1a7425992a103e24874207854ca5c71bbc0c552df9eb21a3c34e92c311c612cc0f8854d081e415c47447638ec61a3c0f892c18a920fbc2a652b9a54223a246cc8d911d94a864d282b714251d8e84c876291b3236450f5099a13248bc4f69231245f12ec878c4b713cd4266510909793e2352e25a8a0a991f3d646478d4b143e12ec4f74d4b856e26a425d899e991f23b44e6c4bb11c5236615b89a8916b1acc45a81eb0a6e1e743e2862d23be182c4e048b58d661e443e487a11daa) (ReplayFast.packedGroup 6 0x415c253919314151c7603b8a2903161a9434b86a305320cd410281c903aa05a40ba8943235214648218a0a8ddb173434e84a50722282c27d86ec8baf10640e285d91366288447f85cd212e4ada20cc69d0bae116403b818b019e1064114871185320a541ae81ed0e55189e34e92c90949175e20c85cd11e223cc47688dd11ae1aac28d82ef86820bba20cc1c50bae175403b818b20fa1a7420c830f08b23f24163862706423f9a313d2390fe215ca20cc8f1019e07142ec807718c6189c47688cb11ca106421388e28833235c30685d911ca23cc355924f036a10641a892231165106634b833502d2273485e441584660a6218dc5a31f09083697c92831f09033e0e285d90b9a045c0918121019e1c4418d820d061a450c4e289b9137a2704355851b03d60d94322842f0962182c951420d838a048c09080cf0e22173408b831b0bb2173484c8c6104190c7611987248637288451491e123121abc4ee89ad142a27241b286450582183c3d387ab0e4e1cbc18d82f885df191418e40cf8242458c09181db0396074c0e285d900ee062c83e86970b9a033c20a83510e221c741028289067247fc2b782ef078a10643e691430d560c344e289bd138212c43c247cd8b9a01dc0e285d903161c440909163019e1c74392c2350be2307a20cca2111fe106238ec121024641f414a8239049202247498887251221ea388c1230c4f07142ec88b6882b0a641028414883328844a18a2913fe26cc8328ff6882b048408e81d320fa0a5c19a824905a215bc74940cf826a04e409181c50bb2062c2e685f12132465c06741c5882a47bc0e24231876230e20e2c68f038a10540f88e731eb201dc0c5907d0b9a1a7444286ab08323c24313872b052e0a5419d82010462130439292b90ec6147c305830f1f924ba48b082bf1eb6290c083871d05d908c60f890a10e22069c11881528e4b0c3430686ab094e130492292b90f82147c64e471183e242840d381508c4f3d6434b85cd0246048439292b90ec6189c28483d88c4f147c3558abd1c5a278418e89da88333d640e2841503e2062c03b820f08320d7414c82970e5604843b1830d0e2110660e2820f1eb21054739818b00ee189c3b1830d08320a541198c2701ba08d45d24419838a3d643b1830d082a01dc0c5907d04921c9420c82890e2330d46d680dd04622eca20cc5b703e21a3c35286a305320c8419381e30e221064209854d21de1f346e680e3184d1f360a6814525091c96739818b00ee3a4c8b18205011208e40988515a5aa0152177c1d303b60294749420f910a0d3463741c5882a07c40c580770d4a1a8c2e6869d05de2374392851511e60d0432281c5061e04847e481290e560a5c14a820525d23d6c0c8915d0f9a078c0699290838b3d643c88c630ec60b0418e81c50382083c17b472585de10540f8818b23de23747ac879100ee1734479835d0c8a0a5c395812302424ae463190510ec50bbe20a8e7300ee062c83e8f090c4e4b8c177462783e21a7418781211f9204a416292f9052a08149748115029d0bbe7ac88f300ee062c83e8e731e1222cc93e8791082a318c3b1860d11ce043c39282010c4e0bba392c7630c1a0d9c3c882950b6e325438844159eb201dc20a8ca523d61c947ac8415194a2364637916102be0cfc7c79102a507081c14a51eb91b207ac44291610682191496191028e571a9435185b704ba4b9c04d81e2863b0d94306830d05821a243958735037b0bdc0de831c994b01dc0c5907d1ce63c249718ca49e131a5c351869d03da05a41a8908503560cd4124811302223fac74992f7210d329620a888511b239cc03b818b20fa1a7463784ff2506329422c81211f920b1c094821f058a4be414b82950646081410392e90052177478480a5039a47ac97dcbe501ba316297cc2c720fa0c849688205053132967ac88d903d61d8c1868ca4a5073d6446c841503d60c2c652cc8f1949105646c807725061054479872511ba3d64979c8b302be0cfc7c788e69fcf08a414a441591ba23647ac83410c8a3f9c46e92f30c8a0d04359851b0d2e173434e872d1486182c30688e90ec6048c7e48129057e3b24781831d094a23ac0ad91a1082a13aa979c64506821acc28d85cd061e1d8c3068a431fcf1f3c7f38f48a50739cc03b818b20fa1a9434b86a30d3a4bcc479928303da05a41a8908503560cd4124811302223a4c7f581e325ef01a406b845925220b42941cf5911b21acc76a88b309fe0d346479282a5e701dc971c6970d1e4b7e1a98672a5b707ac299853509764aba961c4b709f6415295fc42f086a279278ecf1d1e914ace2528872a55f10bc4f252ab9d3e144422583faa473081c14c4f43872612cc91c908c831b0b3400f818c983f3d0c60f80dd173d4a9e0fe81f9052149f61a688f2a4c71cbc853524f8b9a1a7425084a5094e0e443149239a4723f4a523c42b148d488e27f834d1fee1e6c3db8f490d0a1abc91145e38d6645342f1520b9d92423a6b9c5cd080e10141c883c51ae5085602f8214a0f343d414a472586ae1a5c3479078841f083c3924c9d948645823b1c76311ad285e4f98a17096632720c6c2cd00360632900c33f068225128f3c5091f5947861a089dc9363033406589b0957b0c3435882b7134e2af44cd519f8982054a8b8c2e91951440e8818a08a2870c344e550e9935e))))) (q (q (q (ReplayFast.packedGroup 6 0x33c045845902421cac7f3408b80ee07142ea818b019e4b4c02e8b8303e2176483e85cd031a168c045810902160c344dd8843132e26f44e0842b072612cc065860b080e1d943c1848b089e2452085c5d90b9a042c9558a1682171aac08585210bae083425989cf1e2e26ea106c60b0a421aac84687c90f821e1c52189cf24da26e2085c9d1137a3c5c4fb41098bb2318c46e88e511ae23a447182c10c1a046c25990471f3247c2067c05d03e207142ec818b00ee1a94351869d019e0c3c0908fc90252083401180db03c60cb41918296819f0c6c0e2805d170607c42ec868f0b9a022c0678a170d56042408584250856152c4cf89e906d2182c2d9850513ce24d493a89ea8217033c0e285d900ba2e0c18d808b0b9a285c08480cd0d56042c18689bb20722702085c1c500ba2e0c77381c50bb201745c1831b0116033c2e68a17021231f42d983690a421aac34b85cd0216270430686290f921f043b486f9200a190c1e28a0f0a0a3f02085c369019a148435586970b9a182c7a1908d137624d43e487c10236079c3c387690df21b4424690050c86056c22783c509d627aa084c6ab0b9a26844de89f713ca0da4306830d0236147c25986290f921f043c386f9091a190c227910913f1033e045831b00ba07146318b830bb223cc47288d711d2238c306811b096647c48b992448117071402e8b830bb217344788ee7228d01760e285d90baa01dc0c5907d0d1e1a5c34e80cf0a1e0c3c0908fc902520afc17792d30e223b2438e87250dda0b247b68671067601744d889d913f624fc08486e92332022a084c1e709da3cac503408b8d2e173439687611e0610142f18a1880bb1a3c34b830f0d3a3f2483e81210baa4b4c09486ed059219c42768f6d0676176422c8ec90c4e1c4415f820b0d664b6c3ce87990f361c8437592bf0ec21c3c35981eb01161734085829f258a07ac06685cd145a1cb4781808b0d2e1a743c283c500ba106449e405d86ea1cb4781836503d6146c08492ef02be02ac81886d10632192402e81f7204d0a7e49b8f2b13e9042e12f893313aa213c4cd885313a20424065829f200a3f4c11d8f3907320a5438682010d9a042c17646ed8abe1bb2392c71d0d3a143c0e285d9061e3f2417780cf057e1a3c34b8a2111fe3db4338833b13ba425c27681eb0a621e643968f030a16286a38ec8ed11e2143c09082ef00ee062c067871125e62372376d07d0aba081c96882948a1f07142ec850f0e3a4664287871d138a0bbc0e285d9019e1bb403b818b0b4641f443d8f8513b20b044fd830d13621c945088123140e1ca450c8711127e079c399471183da0d5c3884733867e3c0c39990748e534a3422d893f1ae60cfc08787650e42461a392c71d138a0bbc0e285d90dda276416089a913f60c342e690470e521da47e9839313d91c7628781c50bb24afc03b818b20fa0714177850f0dda168c35981eb0bb2173434e871d061a210c4cb89bd13723e1439289c1024626fc25b85370f321d843c68fd307221294227845b138613bc4bf4725838a265c2ec89bd0d6607ac2e684b120c626ea38ec077038a0bbc28786ed019e48bc95d833b06ae1c744dc89bf23f224c238ec6b303d6453429b47118e560a5a376c50f05de033c0e285d90d1e01dc51088ff13fe26cc28d81eb13ba27241b286ed0e22285408d86f50f123f344f84711939226b44ee81c50bb227fc4438077031641f434b81230b463e1450587110dd21c74795894306ae3db238ec6970d1e13b427e867706ae250a388c6970b9a1a7439687611fa60e44252845b14363db419d905c8ddb057c0b1894314360d5c783450f91da23c417780cf038a235c46e88cb0b46143a18dc69700ee0d4c7b681c485df01dc97180cf80ee062c34e80cf06361c44177822908b1178e1e2841982e613aa18ecba501ba309a177c0770316033c18d8711083207141778a21138a0c3418e42ef863610640e285cd03d61bb42f182ef061a1c72177c2ef0e3b26e44df83410c8a4b0a177c6b30a3648ac17789d28ddb07ac0e285d911fe28a48f086af13ba282c32284fb209e19a22ebc9d505de270218dc419019e07142ec818b00ee1a7418b831b061e11647e48129041a0e04443862710f61a5c2e6851b0d6621cc43591d9111620f4305864322f20da4788420d858e41f4106431b8832033c0e285d900ee062c83e85d70dda21ec51189c506ce1834186871d135246642ec89fb25da173434e924f0636129c251839112323f4a18dc5d913f6148497685cd248a1f0437c86431432116c18d471d8dda10640e285d923321bb44d481c50bb227ec50885d7138a0c3497685cd1e8627b2376c5d70832033c0e285d9031601dc37692bf03d61acc2ec85cd0d3a178c392830d132e26f4065871d12620d3427f8ff7145a1e743cd83910f8a1edc82b8f49094e49fa392c1eb0d661c94066871d244624c491589388e4b17644de860d0aaa12ec4f245e38bb2272c8a18a010bc612ec4f9471d8d2e173434e81ed06a23d340b4833509da06d48f68a2c8ddb175c20c81c50bb24afc0f586ed1382183418692c50aab1acc2aa46ed83d61acc2ec85cd0962120429b830d0f3a1e643c1876112e5175e20c80cf038a176403b85cd0d3a288447f8a2913fe26cc0f586af0bae1bb422781b50e3a0d444a184ff1fee28b43ce83910ef6) (ReplayFast.packedGroup 6 0x159c2d482290aca1f72513c11302220dbc7c98b16932b26542628a26970716047ff4b1783c6059c7f54a2791fa044c08885b300ee430415685671f25265647e81130222042c28981ef0a921a3c3c390c11fc523f651381ef0a26042c0d689f71e7624740a784c511fa01dc0ea82a9044a0a5247eca270bca07bc289810b035a059c0b589f71e76247426281b30b6623f496a8994957b156c522ce9f07f128fe222907a9473144c35d835704b628b63278670944f07bc289810b035a27dc0ea82af123a08b40a749f786de07bc29189f7025e289c0b380d103c5289e0f7851313ee050c2a4868f022604440858787142743040148f9300ca0aba4fbc10b0a2607bc0d681d502d6059c5098f190a92111426289f7144e0ab412383dd142d289e8d18a179fbe0fe24fbc16702d207544fb80770559284e08581ef0a2606b40ea816702d605a448e868f055e0ab4509822b02a5284e34784c10a7e27dc815824708420f741fb49fd83f60ac24fbcf4b04b6156c1c783f893ab021c93449cd8ab641ca4d8c5591d3d2656123907287b307bc2898547088a1524349868b0d1a359490e8f3f250e01ac2b280db07b23d7a4b0c34113a523a61a088dc907311441c98e2e8f0f0dfc1bd83f8838704840a7410b8386131406280bb018216cc0f785230216068c0888133136201dc4748961107220dc4ca878723a523a694c906b139a23a24b0c1c3021604cc08880c5018216cc0f7852312c20d041a5895912ce209c41491d31f26421a4b0c1c30216068c29185b3018202ec06284c1022204cc500814317662c0c73689f701ce25846f989d507da37bc1d88de693ef22ec3f887ef139b3e4c15a49618216068c0e181450a26111473e897903fe25824d8c5130cf1042e08580c11f351e1e7c9878692f30dfc1bd83f292c3144c0f7854b0d261a3c05d80c11d26070c26080c50a4625840858e6d01ae3faa4b0ce9f07ce15644e5841a8f2308e42c785a8821703142d9810b14011a0645e919512e1042e0e184c1098a031405d80c10a2616cc0f78523021625e43c889b10d0206bc1aa88c90d561ac451347919c4e2322340c52303de16cc28980c1017603140e184c50d523c644bc84450d02130425389b1035e0d6c7b888c912c21e443588a1312ce27f48fe82b523ca271a4d8c19502d605942328f6a92f30cec0d7867903aa05a403b88e923991e1e1b7908703c61e1c74c410b8216258606481c3098a031405d80c10b6607bc291807711d2209c41488bb12ce474c74980cd12c22572474d29920d60ad4749836f055e078c3c3c2191f01042e2d98513018a070c26288c90982129c05d80c103de148c2b3897911d2284c4b3887d216a0ad474987c90f0e25844e689fd072638e464d8475021525860f78523136123a60e184c1018a02ec06081ef0a4623a4413896123a63a4c85a87c90ed23dfc4d8895c91d3070c26080c5017603042d981ef0a464a6415a82b91d2623a485a87c90ed23dfc47289b1888a0364843904492f316cc2b7d23512bd070e28985b303de148c2a48547171a1a2c34986bf084a11141f683e323ce070c2c6856e919325a478f8a248adf0df405d80c10abe3a4c8e392870add157e2b4929283871a3482b86930d161aa4062855f1402159c0e188c18ad215842d441c3818a02ec0608e930bc605442b7830f034604440c78f9311820cdc15a8979239a378c6f583b10385230612a9041066a15ac746456f817626c40a8455f8d1a415c349868b0d52031405d8a010abe03142b780c50176030446081d313ee46cc8358e929183031405d89b1210e054c1158fe1056922fe30584b323e115be03a81c38ade070c45f80cd12b922fe45f88c9243e23022b7c96112ce25744b1896b12d2147c30583930966173c7bf8643162e3fa22afc68d0d1e021c0ed80db23ca430411b8153034604447f5855f0ade08241688e6a940349644ad49f79d9a06ba4f0c565250d275605d8bc7074a01ac4d849d18b9e494a4e6d2cf20560e8c5e383a50ac601ac843825b0561272e1d4806b1d5d27261ab8678938316742d18f0a936707c426286bf0a9926c60628e6c90a70df442949738d6a1abc513493789fa13bc49e4919805e4452485c577226d164e2db85929213174c7e948ff8c32242245bc579221d17be31085ee824f049c85f47338cb2420a256c733095a29142548a3e90a716442b9426b84e209aa256c733096e12b2399ca37147212c451a42718e660a1c138828317ed1cce3998bfb04da304a399c2850e65213e03391a08f9b3dd423e846f19551bb63768c6a8f7b134c30247898f6a153a2c9c593239d1d961408c148e6709cc1438cc28e53164420785e68e4b4bc4386472183fa07e4149471d88de3492388cdbd08ee3742387cb67178611dc5ee46ed88ee3492324c1e91af512b62568a3c8c53131c09184a48c4f0a8c91e45e39d26055a2ebc46f17b9143e8e487ba8917388c20cce5d08de39621ccc1ff0f790dd61428faa86372ff41d88bfe8633180c48542f580762d82177c57702b10bb69248279189a09dc92442eb9d1602da164c2eb029d09ae6198d6104d633d214fc0fd08c908360b084f322f5071630682f4831b35745c383bb1abd062e135925c8217182c2454109848605a41a88336819f090c1a98292811703e4302405d831601dc34e805d03e2)) (q (ReplayFast.packedGroup 6 0x1d041c6857b00a708d455a402f88762a9c2908fdf150e0ed41df802f16362cdc2bf858d1d3e003c026805307522a5c55a849101be2cc43bb876b08ea2cf41f28b4316460a142af47778afe3a7c0298ab5009a2a5c3bb8703116e2d0a3b5c51d0a3e03bc22a473d81f200a221dcd731c6a2ad421d8a871b86039c290851b22d21db421e443b9cb238d455a857b0a42146c8b4843b0e7a1dac21e82b90efd10ee290851b087538d611a8e35150d39661dc8143166d38d601980e71b86148428d843d0ed61cf4713cf251685370e1dd8d73a19a2c4a4e4c517139135762d783ce9a77014c7544b81846a16047ff823302a902162618084891f2e0480b848e994b1ad429a4c9d86da185c3534c9583e2151a2cdc5a10b3615ca63ece670445318630e84a298270edc4c14b95865241a25c9d001059d2e465ca8b93075e2e4218fc15f20ce0c7a5ffc5390be92e361168ebc970f17fc2fd86a6957b186435385ff094910ee8b4876d087529167a8858d250e01c475e476d8eda1cfa51cc6530671199e32184f50ccd28b635e8ef6939b0cd4082865d0cae118a4cac6af09f61914829852e930f184c308857291830c4c3ef455fa27a3b1c1e645378c2e4792230c6b503d610e429b43d98a9e402405943a1835a029c89540858c2a128a041c46109d5000604280010105042e0268f9a808b144c2d981ef02162c5c4ca80450246130485b83d90a92151c0eb816b02ce1a3422284a10abe0e844fb8f5f0d0315942ae85a88b07440c47343a186fa019c0448f14826316543534047a34e16a2022c5130216148c0f785b311fa26541d08045171a1aec83b8047036606b40b38a3902d60d5c63e8a2d07ba04c47458583074a0e8c00785591489160e4c188c10b061a02460d141130d160e1c9895c8263160c02983f8808f04cc02381e30d3619c2023c1910cf101161d089950216144c0f78523008e2af40228bff0a7e0d6c80e81b10366059c0898b86808b144c0858995008e1e1c098804503de2e0c4fb404583f201146308087201d04c62d985130216011c3c3899503de2c5c0988c6102d20d6c0d98113010e230480741318216265447e81ef0a262c5c2d98523139a05a484381ad0242047c09887910ab2088c11c49cd808e042c289835b0366044c7cd851302160e84023835b203a07bc0d88167139a16cc289810b0742011c1ad901d03de06c40b38b1707f20f742b185a8970f0fdc1ee855b170d2af62d985130216011c3c383a1132a23f40f78b170a4615245ff835b036206cc0a1814500ee2af48c78e6a97ff05a4843813303592af60fc81ef0a922c5c291835b203a06c40d981d702ce044c0a28a01157a3fac86a92cd17fd2af61d192cf0b2a3cb435340478a2607bc085899511fa16cc2918c13008e32542a489f70d262af409881e303220a6255ece81157932560238c130a2607bc08589950a4632540d68145026644440f14c9582ce304c28981ef20c2042c47e8b170b660a544ea825c808f304c28981ef20c2042c4ca88fd18c2059c0238c6e98fb463c948922c98df41e41fc4047808e3a7c2ad8fb89827144c08589951826318402281f911fa16cc0438e73201d31860f78523035a3b340a186930a91304e28981ef11fa2c5c2d982330452160410285a91d3e162c2c6845917ba07bc58b8bff9eb21d8c1868588957b07bc58b8abc97f70c343b14b879d3e0fea517ca2f13e527de79d81ac8743042c4ca88fd03de144c291903b1e6211142a58fb30a8e1a343478e7f08423abc81583d507a627dc007801d0036047c03383a108ca421c12e8b87052a43541fd4b8786b606cc0a2830720b618148d2857293ef11144ca851303de152c3478eaf07aa39fc21083a90ad2042c7f581ad02ca00a41e988fd02d209740d98fb320760d6c7ce8053052926560f785130216075473d81ad13ee3cc422280d301ae3ecc1fb899506fe3fac0fc829523650f66085851303de06b447e84c107b12af67738f590ec60c346eb49f78a26042c4fb809d157927de47e80db00d6144c85b810b170e26540f781d5035a044c47e8b170b6601844fb8bfb21aa0a525fdcbdd25723d642598bf79c3a38d45f04bdda1de238a4fbc06903aa018428990b7021607bc0d68b17170e27dc4ca8113022223f42d98145052a43542c085a90aca162c7aa915d1f923d643b1830d1bb234ec6de8ba51ba216242398f1a8b1316246e1458387f2160c5224b8791fa036c03481d500c2144c4fb81ef021606b473d835b171a05145c381ef0a26042c0d68113234a29125c3c6bb03de144c58b85b3170e27541ee4b878ca219c24fbc99503de144c08581d5035a39ec2d9835120ee1e1c4fb8b8707ba42b432e91b306723fac233806b216d2e1e289810b157b07bc0ea81ad02263e6c289810b07f127de0f78b1713ab158c2ad85a8932b07bc289810b03aa06b40898e7b11fa26541a890410ab616f4522499584ba43d455e48fd83de144c58b810b11fa04440898995170e23f44fb8133098207bc2898b17132a07f408585230f0e289c4ea8bc7a0560abc2f292ce93ef07bc2898b17132a07f447e8113022227dc08585b30a4615245c6868f170e2f1c0ab8e830f0e055c08f81fd0bc640cc92d4bc7855e04c42b38219144d2e1e0fe87871f252c5e35f84c50a9126560858995052a07e44ca85b3040e) (q (ReplayFast.packedGroup 6 0x9f43edc40318751ba63608fda8acf112c4bc41838fe21f6c40c887f06f60dfc0c183f90a0a144c28888771012222c43781610c860d343568187821e061a0c1c7db0fe2206443f82b91052100443580cd014e031447e888b214a21544048867080221ac43f886f0ace057c1b2852106fa0e0419f810f03061ba43b086d11efe045c43984bf093d23f643f87f1057220a406288090fb6029c40c837f07021ab447e8855147621dc0b084f90c860d3472c48fd901221fc4378821868e057c32286ad0a0239623edc87f0fe21004435843110f607ac410880911fa1f6c4458ff711471e6c37584ff06f60dfc1c088a307e91f6e43f86b5080221ac218837b06fe0fcc1fa84ed0a16029c43b886f02c2043c3ed48fd88021132456d13f10ed228e053818910aa28ec43b834d22fd20860f5887f057220a4200886b08620dec1bf80c5104213b41fc4821818a1ad41bd837f0a6a1e6c3db83f90a2e143444588770c863d0419d881d86820a5c1218854903707c458b466b868e19aa40cc1e711fa2022200c5e50801205642a8643147621da3f3c877209620223b3c3931f9a12bc3b3440186fa0dfc06c8422804f3f5c43780270fce100440a85a7098e396a40ac40106fa0e041bd8123093e3dcc1bd837d0286203e5f28e39076238823f3c381096a12e425588ad2072228a200c87b209613bc43b40279fae21bc1bf83811036009c27d84ef104244fc40c40279fae206c43787e7086a07ac25a837d06fe0e042988799004e39245938e3d1c8a38a4200880f1007176420d402790de200c7eb881b0fce07ac25a84350a621e7c3738027002e0df41c088151c5e11dc08a8c96902b111c40780cd103610d40f5837b06fe0ec48ad80ea90073f5c40d886f0fce07ac25a84350a621e641bd837d06fe0e0470c8e151c06382c5868401088e203a200c81b0a360df41bf83810726100440a908f0986200c40e86290d66183434a86f909c6133c40c4fd78d823f5a825c16b209546ce3f88829056620f28ccc4470835465606c867aa0ff190c7b486ab20fd407e2ff846286270c4c80f519183da421a8c7c1ed23e546266e68d2105c637ca6a5c4bb1a95461e9188a20a2f7341c8bccdbd05ce324a8b9d0391d923e428b1cfe918d60b7c6695161a092468415744db8d4e136c8a6476d8eda10fa8a3c24306ba0a62427c84f228e17d28a6cb8708d1451e22391d6a28343d41fc513786a23e5a872d0e5060d41ce2089072a1cb165431090e4a24f3b340d6511b82e24baa754c4fd1d5144560f484f31c61444665484771c8d443e05083dca21b16ec194825c909f17644275103a55a470a877c2e31bf143563458604a17f134c28c4977918e25dc4c850bd82063b2a751d0dd1d461e8a850ccdd04f2372a84bca4120d9423621c8922a10707b45138152a0f337e4645847d1bcd41de1a689dea0e7105c1fa506b8d2e0aaa833ccb508fa3972832cdcf18a9414e01c838aa0a3069c1fd501d8f62153a768c56b203934e67688d38a09f176c02e50478532025c14950439d923b4a81cc1230c2a130c2504ee99dd245a27c6c1eb1f1940de19d8275237d3e2e3108f8a9e733ce4683503189a60c62813c24b0cb60ce280ec2470fb9405e02c80808e171c2c38a82bca00f1024907500588120e9a7f4cfe905c20ba46c44fe999160b7463b4fe7842e0aba460c617118106260af834703110e7e2ec839f08413f8e9058ed29fc308dc6e443ab84da15e414e85ed07553f4e90089329fa30a7411f4fc3a23644aa7e0c36b06b93ece29390069f570fbc14c4fa18d82112c2fa473d80861cf27c0c4bb0d6a10cc8c841bd868206f27b6c255013647ea7a1c711190d305618c908e8faf10a42e787d6980f167c2d2857284d3301c1348c14850f0a1c5fc4f399b1e0b846494dcf88de3142640cdb71b9e11dc64049fd83fa27f279ac61706093cc680781aa9e3f10248eb4f178af2443445b4f09a3c61c02783c0432352064c7664ec78a4e14a46b94cc78b5e1ee62e291270f691dfe2bd83bd0efd1e3e3dc8202837b0c34160860d0c8a1aac66387230e5a06f233fc4ff03d2415233ec4f50f95134627b90751f861f2a246c67f0cfa114424684d10f031e3c3c04ea983d23e826b9c58d074505ce0b98d729d073a7c73fc00f1ea139ee0918e6783da054272cd0370cd128f620d8a3d1d5d38d61ae83d11475389e0ba865d0669370e2c690e49ae705bc0144aa787a23aba51ec1d5082e13aa2a2c6bb0a22151251dc1751fa1196632a86590ae528d62ec8eae8f2b1c0c45b4777a4c216a42c684208ee3162c30c85728eb71ae42fa45038eb61e54281476b809a3a7a3a0c29b0b3110ee0bc8e328713105c943400187122c4c000802f9fbe2a1a000c02f0a42146c21d802f0ee21b6c07380008e73024c04c8eae8d97148428e85af079510f603f86db0ee110ee073843c871310ec1c48b36887700bc21d8aa70a3e146c23e84bd0e710e2621d8aa7005e1b2c598803d0e822cf423f83890e761b1c28f876b1636124451a474188762a9c01786cb1662147428f851b0e821cec363876b1636124451e850514751dae290851f07360e7402d8ac1045e2a1a3a0c43b154e00bc01e8e268d9700f423b83891e6a1daa017c43b154e00bc589803d07760ee41d68a87166e2c6c2c690e509222cc423b876b0d96) (ReplayFast.packedGroup 6 0x1fa44118831105e20cc25591fc8d170984954426784ce33d2344c1f903fa09aa33ec5a7209d199e0ff81fd06a63e22323c0c5254d18fe0ff81fd06a2060a267c175099d174635991de8afb12448154343866a0cc42dd8a5681533dd41a180a88acf29642be856707720ebc5e2459b801a195c32d859a8afb159c5da83b31771159e1db83bf077a37fa236c47908da385a29ac4f70a0213f4537453383d2079c47644cf83fe07f432e8338895300340ed80d301ae055c39e8152880f0a345ca44058c1e0dfa1e4c3ef03550f1e0f88511162d0e5e30b8306872b00cc87943938aee039c03e43858d6614ba1c0c37f0f0219f21bfc4511d590df60f681aa86f736f42378dd086e307b40d581d302a50aee18a823502a909ce0ec86a6842b419461c41858c2e0c0a0c1c169066104662398e52822f0ba4657410d806215e43dc40ed8dbe1b5403d40eb8aee1eea065c57704e6171476b87ba815b1a54345863c8157161c10a40a9995e11dc72940278d2a19ca011c05d0be9005e35c90130bea169c02e400d804e39cc013883d0fe2032c0c1888b06d21f941b8837b06fa0dfc1c085e90d72174443782bb09da145c2858511101221dc43d81e702c21474254801707ea111c43588670fb620643ce87990f3e1e843b086d10dce101c2028117072a0e5c1c983c9078e21cc293908f094a210c30386950d3a02a408c88870d661ea48c58647099e215401180ad015620a400683530f6a1bdc14c854f070a08042be402386f60e0407583b1186d005e3f881831116005c01182bb0a2e21bc2f480a707de031c333825f10d6219c0c1888b0a2221ec254850b10ee147428b880902c2079c27685d1004e20f406583690fca0dc41bd837d10321e643cd879f0ec21b4437586e7080e10140c280eb072e0f24076810d00ea00343c48662857721bc0c1888b0ba2009c41e87f101960da41bd837d06fe0e0415d87870ace0fcc43b80a710f61094223851d03d613bc43588670a661f6c404853102c235ec3cc833b0ec21b448058407022e0e4c9594533804e1a221a1c4a70f99060e29a81830c7e21ec299880909da13c41a145358c7e21ec3f884a9884a10e4217887f0cce21aa0c1c5331012009c344863f10f61abc3f881eb0a6a1e64437871b0c7e21ec3f881eb004e20f4357851b0fce0da41bd837f070217441fa86f9088e181c0c1886b10ce12a4443906311f91a2606291b28953129c254925710e5199e1be837f100518fe2998045101114ce29981e70fe114ce31f8713110e1aac3f385d1004e20f41b481830a6621ec33387ab0e5e429c15f868902be1ebc1bf83810dea2054439811b10861e9c43b850509c61a541878fc88f4f009c41e83690e26221c0c186ab0fce1744299887b0cce1a2431f815f0f5e1bd43d38815062e05e433084f91d7d1e9e299887b102a21cc31f83470e26221c81d887709f241fc43746678a3a148443b903b10d518fe299887b0cce21cc091863e8ccf20740dc86670e26221c35585d1004e20f41b487e703060e041bf8855147621dc28e87a70f0622fc433481d8fce0e041bf8855147621dc0b08713110e1aac0c18027107a0da42e8851d0d1214cc43d87af0dea2054439927510dd205608b863e8ccf009c41e853310f621ac333887f056e1fc23f3c37f0702191440a45338ba21c4c44386ab0306009c41e836906fe0e0428d81e909fe1f9c29987990f421ea452188148ba3009c41e837d06fe17342e885d310fe466443547e78fb6219a3d7c027107a032c3f847138e2621ec0f486af06fe0e0443787af147621540af83470c8a061a3d7c86f0e2621ec1c0887711fa13fc0f486af09523da480a85328e271c4c38dc87f0fe2009c7384713889626ca333c37d06fe1764224841a8c7f0df41c084c1093d1006062829885770dfc1c0913e8313048c24f418386fa0e04306860b1086423c43940a9993a185442188730952046c77f8530804f060c2f487f1080221ac14d837b06fe0e04374887b03d610bc05483f9014e219c0138829018a202415d888b0c7e13fc3cd86eb03110aee3ed837f0702198415d84f311590aee21781eb019a14c43cf86e701d6199c15d854f0e2a1eba013c18306fe0dec054886707f2008c00b825f018e05e401346c588ee3952333c37b06fa38dc1d88e1e8c7f3fdc85187e68687412c43b415d8c7e13aa054c0a90306169c28b888b0dd221ec3f881eb080221ac217850d10ee428c3cd87b70c861abc43788872586199c19d815d07de09f440e882882bb0dec1bf83f5018a09f441440a989da100443587f103061ba443d842f03d620240548ef720261aa444588a30a6902a627687f107de1c6c06e81830dd221ec43387db0fe207ac200886b085e202440c879d0ea213b41f7871b015602a41a1825f0bd203343f2829b06e20df41c085a70576221c38986b307863df41cb88730d8a423c0ae884306ce046473048fda07221ca40cc4ed0a621f6e25a886e8e37219c1a188090fe2060c374887b04be1004435842f03d617a4066829b06fe0e042d388870d6635bc29a879b0dd60aec38d87b50fb6153c0c4c18910aa28ec85888768fb70dec1be87da86872024200886b0fe2060c374887b085e07ac066802306f6005c1be837f070220a406380ad10ce169c44386b31ade14d43cd86eb0686215451d887722fe)))) (q (q (ReplayFast.packedGroup 6 0x2ada289c5132155199e2d1871b0be9174e217843114c9133e146819f1d6912260da8a3a830712242d388830fde174c4208489099e060c432860d0c560da443c45d383fe07ec1878f82899f12240ff81fb0616169c7c18841061a220a246c6512435112630a863c86d311243608ec08307060c3f78865085621a20c1c801030612341b48879100e2144267866710ea42c4444436986d21fba246c1831002201c43c815f0912058c19d85a711063e3c4364369808e0acc4134183891220040b1804703061fbc434882710f214842e9835106ae214444486450d5e0da442081bd0b4e220a1b4c04706d207fc0fd8f8b091a21c444184b10c163c447c648018912011440048058cfa3e82400c1ff03f220042258e049003009400a81148fff077c0f080728743075c0e783a08ffb1b9c0a8406f80de46723fdc7a703591fe605185bd04b11fde0f681ae8feb07b47b281aa8fe7035c01447f183d64b0a3f6c41f241d1fae13c88808e1709dc06e80311e1222da132c2650e1608fa3f4cbdf1c360eec72545698ad2163c2c6807300510cae195835c8fcf15e415347e58d221a3c1058a7503c639a409086e71482088a3eed0ad07d228ea3a5cfe3241e17ba2c8c74b015504c62c881308ef318bc24187790f85003600690828fb7003482647cd801a3b4239ec00d0e791ee60068c068cb3003432c4771801a1dc20b9c00d02e51ebe0068f308f53003450947a7801a403a3d0c00d13811e7e00689868f1300345134787801a3f522f1c00d0bc50e6600683988f03003480845dd801a17723b4c00d12291d9e00690328ecb003485c475d801a3faa397c00d1e091c860068eea8e3f0034810471b801a3e12389c00d0fb918de00686368def003478a46f5801a3c2a378c00d1d291b9e0068e928da3003474b4029801a00a22b9c00d0ae507ce0f98e868d1300341b78a411e2641b2175c2a3052a0baa335c27704f230ea334cee31c19191e75c835c8c7f13ec334454d8d1a15320e3c1c707e909ce0eb82728bd70d4c7fc45cd8676458a002c26d00090e7e06b839e8adb176c7f3416f8ca21c7a041c16f0105101e04b8406800300045944561801a0a6c0238f928a970c3484844d183d238c2002c57900090d3e2c0875c868b0d9c838423d8d6624aa0e3c3fb0a1a0f720b1c1fd03f2071c0238163068a08f41a74489808e1fbc15b887c82c707fc0fe81631f12011c3f68721056620920e3c1c703fe07f40b18f8910a20cf43238826838f1c840e3882704c6098424441c7838e0d163908826838f097c0fe81f90042005406382710d1207e40fe87651999060e02382b30fdd058e0fe8183038e07e40fd81630306071c0fc81fd068a0d3e9548cc2868b0a7402341839112071c12f81ff03fa0d3c1a28183100d122602381f903f607f4661829d196d071e0e38488891b07fc0fd83110309122602381fb03fa350414e8d62838f209c0e38827111218fc1a68806838f191c8dc41639a6232dc1368d3e810b048c04240478fde20ec860869d1716210441d90c103f607f476c816310fa07fc34b82a903aa0ce44288489008e0c2c18a88831f022192023c1fd03f60aa40ed90c10d2e1a8c3478ed9038e0dbc0fc85610472475c43280470ece02144384489838e21a20b1c16310f10e0625b8d6a86ff28e41ac4345904e22241a28850838f03642f289fc82c7011441d90c103fa07ec15481cd03aa1a5c34790490ae20094010856d02c60f7428284e70a9213047aa4163907643040fd904903fa3b6415480c9039a1a745c581db03aa1a5c3478571004a00740b1854909d2129c23486e7038e1fd43fe87eb0ff21f5c3f941c79076430434781fd03f60aa40e681630a960074824869703aa47142a484a709d2032434e8b8b03fe0ce42e681c70a3e0e040f3837f108e224442c889506ce183c08d815f09ee192c2468efa86ff15c4012846906fe212c424884509ee20e21bfd1fd0c1e223c446885706fe13dc3c087ca8703203440091fd1015071e41d90c103f641240fe82a902c61a5c0ea801d03b615c401284e908d21b9c4384163907643040fd904903fa3b6415480c9039a1a745c581ff03aa1a5c19c81db0d1e17342b88025003a07e4010801509da1b4425385391f62141423486e70cd61bd426880a7018e0a4c19d81631132229c42e88130de222920b1c83b218207ec0fe8ed905521a745c581ff03aa1a5c19c85cd02c6217c244880482c7148441d90c103f607f476c82a901921a745c585cd06ca058c40f88af109a22ac0f3815f038e183c08d864b0bd63bea0b1c3650a4220ec860869d171607f40fd82a90192173476c86450702226c44e88111092058c35681e7207d0e0641d90c10d3a2e2c0fd81fd1db20e0440b88a90de3079c41043818f960e040b1879310021bc485d46f58ffe1fac3f687fb0fee0e043fc466b912e211c448889310b20e0444a44d18dea13444008805102e20441c0881e89a31bdc42f8489907e216c430886306ce183c3569274838f079c0e3889f09a222aa0e3c15f06ca079c29086450d5a19ac3ea87cf0ed2071c37c848923091bde0fc81fd1d1641f441a8837104620c41c0c60f07011bd644c88a710ba204c45288a10c860d1c356815f03ce061a373c69d251d1b462a683ef0ae200940fc85610ada15a40fe85051d1641f4234925f1056) (ReplayFast.packedGroup 6 0x3c439740fd81e203f233bc0f10e3d18de078900280c703c4031463381e239b22fdc0f10f8d165e07885968ba703c431945cb81e218da294c0f11e01149e0788ece8a4b03c42e5452381e23aca243c0f11d6103ce07880f288d703c435341e381e2078a21fc1ed123a054a21ec79f0c79106666882f319750d861da83ff00b610f421f430981e201bc1d3423d8bda1cc20fbc5fb0611077e7768ee283b312bc52f41d182c24452078c1d9046603c40ec85230a4e18ec26340f183ee08f459f81df03a211ac0a881a701e2121c07b8115001e203458e40f183ee08f459f81df03a211ac0a881a716720d840788ab70832014408a80f715c1106620c848781e22b8220cc691047a2cfc0ef81d102a2076407b90cb045a121c20c8285153110665418b0f08323c6c55d448781e2121c2e98a830d322c3a243cac3090e29cc54986991521121e348837914fe2c24229874d0ced11ae2358aa902820762235c3610a522ccc59c91d708d6121c58e446b86c22ccc238852714050de6142888083ef07dc0ec80f1047a2cfc1bc8ab715c22c1c1748aa901ee11ac59c827521962a640a08a890a4a04540bc8699162a0fac5a28b2b0af2037c719469988de17de1de83868a4b003c028880d162a20bc237838688d72aa40a281d888a700c480b437983ee2ccc1b0c44f1fda11aa0fbc23303b3076457741f5811a07dc02c837883c30c841b040f183b203c416e81e081e3076457780f104661fba078c2bf03b207d40788a9f046620021bccfcf1fa103c60ec80f103c32bbc1198ab681e308f459f81a703b22bbc0a28b391fda2ccc291852502822a241bc8a990a3219845a282850af208f459f80f1162a0fac1f28ec716562c940f08b1c81e311bc1de8f3d1e361cec0788f9486f3051459c8b45047a2cfc13c83f10efe2c520facaa303b22b940a28afb04662ab40a08b0114fa15e413c803104061c0411686d91572016404083b71d8e2bca0f0c3ff1d49076618585f70b0220747f6804f10521a7c0ef880904160c1c11a81f90d32076459981e1160e0b5c57080f720b60cdc12480291d8e1ffa0f0c3791512016410581e10d460abc0fa85270a4a3cdc1448a9915aa2d1401680dd011a3f4414e870d11a2233c22986cc903b0c2c0ef881d0bed20be5448b1507622c72414c30b03be17dc2c0823503a23ffc0a748098bee08a456145f7956e20bc40480f7047a2cfc2fb830b05c63e5458381a71062077c0e88828906308f459f81a70286432c08a8a89168a2a640288285162a0ec4440480990122b822fbc5f7105f2adc1738aa88bef0c2c34f81df04160c1c0fa823d167e148c2928fed10123b1c8668ab705c62ccc5708b1d162a2c1c1bc80f720b6161c2bd81a705a20c8428c8b450bee2b5433085b104da3b92415c043022920a608a804302ad209e17980aa904b0ec4411c033220120861369124903b074440bc235029d203629385290749202616c8ab681e31dcc0784783818a240a398c27902191a463488a8107622c2a348c3b7075e29fa33bc487073911ae2928527100211ac59945d38a4e149456e846b165914b61278358899b174c525423d847a13b434c86910ce108f611e84cd1042252a266c5230a4a14d426684ef09ea2542266c5250a4614d44a784fb129908f611e8b25047a202426684ed03b2074440681ad0182202412f852d0ab63a7455b44cda2ea09b45a2423d847a2adc27681d903a220340d686770623160479b423d8a461494188823d09f6101627a8a18847b205c188847b08ea19dc291823d14460cec0ef85230a4e1a7c292835513b2286450882e705c23c0c3988783080a2714187830508d62b9a11ec3110a4a13bc47584ef0a4a14a44fc842f09de205c23a85270a4a0b9c507823d14360c545774311903a205c29184cd140e149c2948a0313ea239c17382e103d603342178345090226fc505831115dd20862918a070a4a13c4502481f8b4e113240ec5251409205e4068aa8902312cc52e480d901219dc0d1825f170620342768e8b22a643141fc480d89da15fc1fc91531d1520264088809103a13d440684ed0d321a4429181d103b206b406286711325204640686771fda20441ab8817166520467f68809103a13d440688111665207640685230a4a2862406c8090cee149427d84ef143a0d5c4b148098a4a2814404880d141920662d38582901b19dc1ab895e9013148c2788a068cef13b40e881d90a4a06c40628677101220344098815930213c44bd481389f613bc4c7480d8cee202440684fb09de149450e480d8cee2024583880d09e22832406c5250696298a404c80d03b213b40e881b1018a148c2928813102e205457b83ed07c62bc44048af4902f148c2938525130a262c228897c902b19dc409834b1021204e27681d103b206bc7f68b32901b19dc27681d103b206bc7f681b1018a148c406881315f2205c40a897d069629a240bc5230a4a262c1a58a6e902b148c29484f514b6291c49048138cee203429185270a4a14a44098a5522ca2942409c677101a148c409890f085628da409c80d1022148c292852909ea23e2408c5230a4e14945368a6f08a229a2406c529101a13bc2788a4f085e244a406c5250a52202c2178a489017243427d891a8cef13b434c86910ced2026265847314c1201e7cc920290032aa457087ef85c2)) (q (ReplayFast.packedGroup 6 0xdbc3488981007a111c1c5920f0e8a33a436d8ef084ab09f4662825f00c6258c13182a106de1a444c0822d05ca338a032c96304c6025c031825f129609540208065209241b402288fb0bb63af42fa8a2d0f5207540e681db23ae1a3446781a5046e44bc31481031cd5099e00d87a880cb258c12a804104c6025c031816304be0a84151806484ab252c4b18263012e3314031825f0fda412413a908111a629142d1859d11ca099c5b6825501ce23d213accc504be280411c898704fa2db41dd83b5077e339c674896d0afe09d24c3ccc516f60eec1da83bf1e42343c13a896c92973314676827d1a3d1fb666287ed11a623945b692d919d9239613e8b7b25b2347a469c963198a018c472827d16da33b41dd83b519ce234c67448e596f6347c1dd83b51a0a343c469c3e712951fb64b18cc500c64964697827d16da33b41dd83b519ce1fb4674442791a6109c472498583aa07340d7496d998a349c13e8cf084cf16f41ee896d09ba16f47a5896d24960cd2131ccc504c6099a4c0ccc518d209f462e4691812e1a4481a49799f0e15ba4b6c0970b7a3d2c3ee83dc92c733148df46d38da609024a5c41f148924ae1f788ce8fdb0f9c3f6468980820196032906d03da1a22348c0970c6606640368690923707b46b2491581ce143a456c36f0546163c456490d859615ca47ecde917560ec46f048cf808207342b08111035d22b62d487f78f3e172a2e9c04120da1b9c404449980ee0aba031c49904fa018c697449980c633da13ac58d2245098e131827d1999095667583ff19d1051e24c83a480cf051c09a81e280c709dc13c826104ea018c12f8d6115fe30cc93c8a57012e158c2ad85bb04aa174c2d48237176248542ad856300ce37c41f685f31bca14a41de83b11bee37b4345c497088e0e8a033c3bb0ed63792031c25f0d16018c0338239115a46fc04b825514ae2db448192150fee33b41f685f319ce14a41de83b119e2233c67447f787760ed467387f719d122b613c827718662ec412f809704aa295c4819215115a37c41f685f31bca14a41de83b11bee37b4467c497205522b61dd83b51bca37b43fbc04d00e2233a033c25f0d16018c0338903242a23f452b80970ac609548368169115a0fb41f7844719ce471c67483af19e2050c3fb48ad84be1a2c47e809704aa41b40b483430082240c4868a570ab6169c0338063115a058c6768891122a021c0a181ed005231740d7810318c60fc467782b319ce11dc4d14915a42a019c0318cf107723f7c67348fda37e019e12f868b00c622b413c8903242a23f452b856300ce0fb42238de5238e37b41d78df702862452033c2791be2019c6f68fdf075a3792033c25f012e41b413c816300ce1d7448ac2e7191124360208065119d23f60318f9e919f295c04b8563119e0952345c0630d16099a47cd081066d1a2e345806384ea098c13e80631999165e2cb822291a3052409b81e2919f058c014822302da0b141a1406384be40dc04b8a5704aa233c13e8275156222b4468906d008205a41a181ed04be09540b4816300c6227401480f718c606bc159851723a1234612f9037012e095452b856304fa09d455888ad02c608e446888f9018e1b9c0b48f5b107a1d7247cc00f0092070c11148d184be40dc04b827d04ea2ac40e581cd0c660b9463448cf8b4e0ad2456c8ad04ea09f467148bf8f4e078a457c0f7005122b666a82791b5522ae014875d018206b20b0c1610c863962454c6b7114f1bd433848a58cb221d2451c183018e22863738ede913f15ac167489d858a094c014488b861a2712217c42f1115226e1738e8689cf05cc27348998556240a271c65909c5225e1738d289123060c378830711222256346869d0be9224e08e8104912304841cb44b39eb24ae42598bdc911f0b9c6904397872e0c1c2c585a8911b0a541938298885f2234217896c911b4a5c21589749117441446248898d3613a2217c42f12dd1dce2bc8cc680071d1c3818d5d0006080a22ac5791969002e3a387731aba002c22a4887806e451443f48838da2127a43fc037227921f614285af1e2d1d5e2d7875690f7028404e86a690f31164346861b0ae617562ea85f490ef1a7c16844e189c221d62dc83dc89bf137c13948738cca153a438d2af11c521be32c84e88b370dac2cd846a90db0ffc2af417182e200a2435c46b0ce23f02434ccaf05c2366a433c17110cb05b4014486387761faa430c02d21a1217e5d683b11bd521760e68fdc90b70db409081e290b346bc199485781a6113242ac315098a07c40908b19118121461b7812303da1d346b2814f01121e9a426cfe919ed212e7b383f4909309340b88ff10559211e1908ec88a0f1aec2838548908b1aec2888548908714047a4484183e2048c8cf483f8ac20ac241ec06d00d2078a41dc1030c0644e241cc18f03c520de30a9264906b32cc6558473192520ce04f81e290630c540aa40f185462f52037c0f100dd04c60788130905f03c45c9468981e21a22414c0f122052076078912689b703c426d480d81e24532404c0f123210036078800c8b8f03c42e3480181e244ea3ffc0f11ed91fbe0788f06853f03c414f47c781e22af23c4c0f123191d3607887888e5f03c4956471f81e22e1a386c0f118f91b3607891a88d4f03c476646a381e2469a34fc0f120011a6607890868d23) (q (ReplayFast.packedGroup 6 0x1f0439182f7057e0b0419c88dc8b2f17cc2d1859d03060fbc1f1835f0b7e15cc34f8eef10b2283a1afc5a30b3a1a543d08a4b06bd13c6455844b115617cc12f85a700ee4364031840708d6181c8648321064e025c8b587f915ce109495292150676489425d8597033e06a41aa8fad10d22bfc42e830b0c5613c22cbc5a7242a22ac2f9825f00ee4364031840708d643241938ae707da3ad4761800f253e3d4456a88010472165c52fc621098d283e1f78eef06bd22ae2d392a5242a097c03b85a30306018c84085f50d1a1a4c36086b9244a12ec55d88ab19962be41b181a90346065405d80c115fe1b9c42e830f06b621640da862914be2c02455c5a70b3a168c12f80770bea1b0435c8abb254a485491284bb0d26018c04b90c90ff2283c8b5832115f20d8c0d4886915fe22ac20d929f16033a7c1f948ab83b6018c0d4825f22d6060c52e806b092204144554aff90b6200457dcaef04712be60f6836295ef067c1644af580920552177c57b05de34ba523c3390cae291a579c47b19650c6e18d8eb68c9313f43244af193063ce41d88d7495df163c386493192860c344984ae78b462aea572ca4b06b508c65ab82311881189e20380970c4e171a570c36f1e8a179420385c695bb0a8c11c4ad5a42e09e45e44ac38d3a1a3c31e465b8cae196c3dc496d92da2e8a55ed0bd1da52aee79b8062957316346304a4b86d611ac2948a4a8cc7198c13c9212956f1a840ee84a2955b16fc3b84aa980ee018c53485f48fd31fa45548bc107722f62554c3bd077e3842551ca9f17360ee45cf4a9f877a0efc6d94a599b6e37241dd8ba08cbb1a5432e431b8cd60ec452c866b07620c6c13c8c42953323d413f8a939b762e8c1d88dc0952334041d68d0a914745ac4514a7f808204dc0a4844714fd2a2690a92a509764892541c493020919762df861e8b8719742e14a8187ea0fec1eb851884c32a046ac826119c52a0613c8eda94ff48dc4144a7d9da640aa539c71f1ea929be0a58145035929b61ea8eae94d31ae41b14a65a0863b2a52fc06f03c6105c4144a5d80de0ea252dc01f01b5296613b925094af01dc361846a944f19b45134a55a1da073482085630e19099e00c826691fb338c47e8c8494a312449674a4f88fe20d2525c6570ae5099e00782668c3b3ecc30e85729117222c51045558c1a0c342aa486990d234a23f8c56b04b5155e0f587f10d0a155a278c8f311da23c447584f12231287647f84c6922713bc27d8a1c9017202c27784f1122529267e38339148f196c2b94a43988a30f41d88b5c885b2404216890e836f19640db4a398d6e123215cc30d0571134e2699150946f454428583fa88ef11dc6284a278cde11aa509c1a91d69283e193819506bd27f685f83f493f306a484b49c79bb211fc6de447b88fa11ec71049c1992e32441d88b628c3f187c30d8572808f0a6c023836f049a0c9c37381e2931f113447d82ec930f19640b984e892c715ac16a494b8b7211aa24cc499143d19ae335925491fb0b846bf481d9f663d9a3d4c3ef1ee11c1e7a38be904fe31a232fc1ed10390ae646b82b9138d126615c88ec8807038c0738b5c84fb11ac19c869f0c4509d6193835884ab30ec2018b5a81cb180432f407f91fa01fc5d483ad174d01fe1da83bb1bb9018e031825f1a76263c03f8e850b0208d411482331d3a3ffc0078011002609642b185bb01ca252c24c82550762261c4b18f51075210442f78f650f51095690a807f931e097c0318d3b053603944a58581046a08a474e8fff0932412413a800f00563d4402c89630762090438386d91de201fc12a8bec84f726ec18689f081cb263c12f806304fa09ec4e080e50b023ffc1728bf2938308cc031498f80c6097c80d498780c608d424c90190776435c4a54981818e006476183a692db36ec1dd8dca92c737b413f8c2a9297379413f8c2892572e646d083b11b4523d65a58c1b07623072472cda517320eec6d048d3970a35541dd8d52919f026c06d47ed826604fc0f1439380b20e4a3d4d1ad04b20cd42b582d08ba70abc3ed81db01363eec12d4499976209fc5a6426384c630b213acc0b04fe34fa131c0e301ba2eaa12ac27f01ba2ec2072c0e504fa09ec61240e5983209fc6d540658d6e19ca031c16304be018c662896304c6025c03282550ba609f4072827516d9039612f8063198a258c032825501ca174c13e83ed19ce41241de83b112da33a4522858d0746113494384bf0931174e031825504be258c0328263012e33140b187a916f609d613a85d31d311ea612f8063198a258c131809700ca0fb412a80e51a0a41241de83b112da343c522858d1ea211349439247001e4a742a08699018d039603182552092097c4b1806504c60fb404b8cc50536280475e8275148a039413e8cb719ce2db467485770d13090487c870681cb097c032806304aa41245008ebd12c6098c04b827504720c2c52285a707da1094662829b197a34145bd803300b2343c6b882410e0e1b6403f80e513e2120422589ec84eb0754495906c84ab097c4b1806504c60fb404b8cc500c60dbc0b182a105461a444c0827504aa33d4673803d0d122db41de83b112da33a42be9007241e33bc67583fd08ee1efc39d874722aa33ca13accc504aa097c0b1806312c6098c04b82a105461a245b6925900ca33d41f68ce70aee) (ReplayFast.packedGroup 6 0xa407981528adb16ec12b43b395220ecc1dc8cf88a5b342467e45058502309227bc283050a30620a3c06f028e078a278c58b0c45133e00c8f5089330eec95e434986920d2c4a2435f911e32a219cc85d05510c6e65482db1b2d0bb61de83b71c0d0b264348f39077a35d215ac61f1f910a9638783bb0e1e0ed4703427f82860ce20f2c1db045a0aba03bc09f2409018e76984c6801b097c00681e500ee280415282b500c6130c262898f01b241245e3822f20f619ec1ef831a80c70a9415a800d04be01dc50085a503ca314c0319049045e20c413f8eb680c70a9415a800d00c6097c4c781f1108a01141b142b5854a01dc18a85a503ca00340c1806304be08d41148fff05920ad4824885d0c62131434b85df0e420aa486b844d07ea028c1ee8f4b07f60c843de42a580ee0c542d281e506de0034031825f1e6e0bb457084c5089a23ec6a484070c4e171c11c9207054a2342176c25f00c6079403b85a5062a3cdc0068a0106be08bc10c883122d6025c52082ed1e8a468456a435f847247dc02088a285db01dc2d2876a856727f41fd42798a0a3efa03bc279056609e412f81e500ee0ad40f942c98b0208d47ff815484f309e412f807703ca00340318a4122d60c4450082ed046e08b418782af20920aac16480d51ea22bc41f6928485db097c0c1807703e22904031916b05da28044ea84c106be163c117902b0b5221742bf82ad23060c84578435f8472011484b42eda25e076c37382af011208b40aa42b987ea0fec282915084f307940068279046608b4824898f0216097c0f2807704f208b415780d520923d44006823704660ae2164c321059e15ac8c142b984be113447d8663140109e616481e5001a09e415c822f05d90ae616482791d12003412f88c903ca08e410b82b885db41244c74279801a126412f88c9059201dc0f28183014e09e403a822f00820abc82482ab14022754064844d11f62e242e98c63214109e6031825f00ee0794520916b10ba0ab45ca800d11920b2411c82170572163c0aa836f140227542d491830afe0c8457888fd0afa40ac24b827914ae289c4bc42c984be01dc0f282b58b0208d41148fff04cf217415741e5801a0ad20dccf6503862bba006c1b90dd206e40f282350b4e16742d1822f046e003474482670286226c38342678372079411a85a70b3a168c1178237001a412475e928718a603440ed81cd04be01dc1338183225e1cf40c48ee6801b018c12f8ed91d7a03445ca9049250e076c03b82671fbe0dbc0c1909713f245ac020800d0ac20b241f985f308d6097c031807704ce060c84b800d240e297c12f807706de060c26387c70ee2124c12782cf11250b2650e8f6683cb06e437481e484c31acc7bd909c83cb079413082b3846607ca13bc50d231d098613081e503720acc42e856d04ed0ace0dc836f0b46060c031825f026604fc7ff8e8b04720864150874d04ea1fb213bc5a70b4606e40f2826110ba3d947a9825f00ee0abc1148eb704ee17cc1b7818300c6131c48d835f08d614b43b842779d120bb40738c6284c3079412f85a3037209dc7ff8c531d6e169c12f8fff04c209fe1de90c50cd509864f389f1096e27b20f2c1b906de097c2d380770b4616740c18063148245ac13b81e5045a3b6420382610be611ac1f784c70ee2093c777835a84c3018c76c90491d7a4a1c12f8077030617d434686b906c60d6c0d4824f0ae6412412f80770306131c314812708b61f6c8a8804d07e507960dc825f00c6169c03b8a4122d609dc57385a30b3a060c11c885d1eca3d4c0f283ed009a17d426787e483cb018c12f8077148245ac57b8063080e097c03b8a4122d63d941b7818304c217cc1f783e309e211ac437860703ca279c4f889350fa627b20f2c36f04be01dc03184070be611ac30383ef084a290406380130476129c8b580a70306131c164880d0ee20794127827f00c60cec159862b127e281c50c8f8709ee09e44e086c51c3d18ae35989431416278c32442b3856628844ec8a190c4a44b47de42b3a13a1e743e286251286282c4f18ea884ff239c47888ed126e1f8213bc155045a3af40e681db225d06e612f85a700ee3e840dc827f046e08bc2d38fdf04be08d45448c531d163a240a48143026e018c13b87ff06423e0c159427f837218ac0f94277a25609dc13f8ab08c5706e412f85a700ee168c1198fff1eca055431581ed035a1c8c3608bfe8e4707b4164462b84be169c03b8fa104be34ec12f82330b463ffc2d38155098e097c03182330b463ffc86985a700ee060c0dc81550c560d7c2358229242a125c2f78a9905674a9463182b3256118ae031825f14d1098612f8aa88373169c2d181b9045e08dc952862b010e1c8c7ef825f00c604dc952862b034606a40cf9215008248dc11a8075014e44ac53f88d10e5e22447f780c9244a2e241f987f918c60982391c0630346010411b818301762282315d21504be018c0209237046a029c8368eb5012618ac66584bb244a18b636081f1237918ae0a188d11fbe44aa2cbc5bf0ae513c67618e7f130106e6455844b09e22b9c45583ed0b4e4a9490a80a704be01dc03192250976332c0dc8a752256082c19cc145047106e62f984250b4616740c18597033e068c0ca8aff10ba0c2c18781b90d2a1e8457241b98d6612ec23586070c5648a431688d70372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4e2d984c684c7098c07180e716990636006895a80472e7c062894300462e7c5c9823904f60a2c76c8c63051e16742c0904f0bea1d6c36089c720b624341c9818d1a7a361414e82f3132d271e840828f00960cdc08a494380462e7c5c9823904f60a2c76c8c63051e060c7b28b8911f2413c2fa875b0d820e4c6f9890d9fa6250c1a691428727039c21a92e5121a063414e8b7e804708e45cf828f0516008c35c86c1018a42044e383931656263c21a8dcc973f406c11c4b9d8dce01ca1c9c8e507252e5630f87de972722543ef4b8ba466153a5c4c0bf01722e1e3738f5a9067026c4194b85970a398a311c6370c452e1600991e88e0f2e143838b6e970b0eb41dd8b70961f0fec58783f496f7030405d86e696db04cc397903496c703dc3c44b579272281427c8a0c96970eec6ba40239db2008a5a2c7a11ddd136e24984da967f2604377cba10dde36da579d0f5052d184e3098af287930f240d746418c82376a095c659114a499a06bc12b01ad2ce62d7873096670eb45e54b2d977a037461c423d8eea08f21ecc5e907b11bbe1d88dbe81af035c37749ff84be17a46db8dd504720a2c6ab8d3913fe0f8c6e249c7872628bc84289c6965749f445949c795ce0e4a4a2c9c7190d0f660068ba11baa30846d380dd128a0f641f08dd2926f2ca45958b9b1a6e24dc6a94b2b8bf216c46ad4b299696306c6088033165109962f48ba11baa308411c80dd0512099249bc0dd126d17e601c85f8965316c42fc487190e227b2593ced7071502960ed80a4964b194c1ac462b830643d43158f668197376c6ad8dbd174a032c613481da1ee207255cc5bd0146229430e437b86f6375a4bccab90ae61dc44bc4b1d8e3e118a58ccb9705b22df257bc24b0ae50e4e6d28d35173236841c98daa93032bdc4c08b9a90bf217c6f14b178186015258ac5db0fb5272e4e58d72961f0f4428c4b0d9b6e220466f4b0b9b42220466a4af595ea375a584c58d084518ce0fe8049012e43643738632960f07347944a5d8b1a2972580c2510561179e23586a30bcd0a0614081e295ff16c46604af38c2a0ea2311cffb0ae5141686283f4826311ac09886228607187c18144f780223a7a143c28715e61414671428795e613dc1434af9857e3b4a57bc3bd075e2e7257ad0ef1a512bce60c8cd5050a36aa577d0ad036a389a199c333066a0934432426b8a6a13ec1354943928627741a38a2895cf27cc1a68934956f42b455b49c1938211ea26cc3fb07ea136443a4ae59272447c5064a3793b20d0451142b3838e0aca138c6ed1a0d09a61388268909b341c16e8d8e8b9b173442641a1946e0fd20cbc1a1032e078a570c17309d505b60b68a4895ab067c0ca81e295771a7432e494f805203ee07d894e933b0fcc210910e906b3dcc4ce8834911f451c14a428189be223a07fc0ff01f60a041674ab7a1860d72558c00d11012ab614a829906a643d24a5c5b512952aa670988811a411cae121835c8837107420d907b039a076c3954a9993320b4a196cab70c390b56196910705a92a467a28f4b2329212e2b1855b10952a26125817695033b4c818908e87b319940c083d894ff1a7434b86050bb9134e1fa84d307f509e613c83fa94d3187c3c34691a1da1a422cdc6bd0b3522760fe889c8f7b14048c9463f8d5e18fa254c1cd09511ebe0b187ae8e9b07b43a6434986921ef2509c28d142529561508a5483ef180c0fb48218af22082533c6b121691f6e86087da8f9b156c3e64a57801a474a3b2c1830ec91c4e0c18712857b003415e476d8c021db20f4c1e91db921260688848943b04947dd4655801a44a2041c6550105283e28f903e830f0d340c340cb8b62032a4e6c16d1399152e19f854a93ff15dc75149f9850a3c5a4cac34113290c7e1a3831e93ef07b44fb478183fe1e0205bc00d016d278e1748c86866f05b419b49c188f22bca4dcc9fd0c0a2a042b9447b9c3a11ec6494471937231ec2388db4937b436c125924a87570eac70d45978306165a1d5cd011a86383c1d58d68937311bc23e8c7e909715ac425435f86be37324dbc6c125e914b62968d1a931f263c51142738be217cc13946f1860a49ec37849b5852a266412e499d88ea293c70b4999852a0c8414c498f869a24fa3c3d27b0f0d1e964c78a2113fe24c44ee87a51415263e18689b9126227144de87a5137d26061db8dae84cb34e41328d56928b251477a8dd492f31c7c250496b85124ad2451c35304b90cde0b188a3066d253e07f81e2928b36dc6108dd51b8a15dc01c85c5201244f2408c81114cd24de14e826491ff0b3447f82ce921b26dc4cc89b5037a267247ecbd500323a42455cd4b21e227c2451c24b121a0cd21ccc6a5073122869009076913715ac2dd84f108d51c6e36884a08b2f1c6c2cb48938a5612b40ecc4b509760762448c6d1092201ca447c0fd101922267bc85d090b3021409184c323ae055a3f2c7a108d51f06907858d0bde0e8a30ec61d08d51ef6939896a8edb0c9416747698d2a2ab21bfc37f06c51c1e1da8cf88d8b0c9413e467ba15a119c2e1466b89ea262a272c17309c9198e0eb8888814b074c05286f08c930b448d8462b8c32292a1ccc399005203f43b446278f3e166a140c36b03c509be02486cc84d713bc4a7426984d609a413782811999177e57a85e28ba71db4792457d8dce) (ReplayFast.packedGroup 6 0x95408881130266131c2f780c500f20a5414b85810322069c1ab859d0196222c631844707f2098454a80dd15090986631827b03da060c6b28b9f013a1f1c452857308d61ccc303826525f6098427d84ef14e10996505830d137d032e09582550726055c0628079052e16740c88133022604440f681830bd20c5c0654079872601e4144823880f3008c1c9812b04aa055c26380c50bde044c0888b150266097c2f885f3084a060c14c85810b3a18ac1fc819304ca188c13d888b20b613b463181eb094e14c43ce87510c5607b4286851700f217e42af85b114f517e663184a707220f0c2d882d715bd16c606e8a8e80f3318c0c18d6516fe203404d84a504ba181c2d580790abf0b5c52180dd172d01e62f4807904c228a44ca89dc80f31bd403c85f887b303742af426582ae008c0958255030617cc2f88393018a0a642c0859d0326188c0998113022207b428b8265062f16245758b9e84cb28bc32e88e284ab1c8c0954157825616cc09583930306055408981ed02ae1b9c05c80230be22afc2f98f0d022229cc7408f3314ba08e412f85e904aa0c5c1bd826484ab0a2412a831784f6318c4458893046203745f0425591360f62095c3930472081412a812b22da3e0a132c9371bb504ae01185f11f4209541c980230472081409582651d360c5c2638e9b0b3a168c2f8818310390c5e2d18297098e04cc2f88183088e0f8c2d887690949099601182650256095408383930b3a168c2f885f303062afc799868b062e0cec2fd861b04f6111c3d2461b8d8a291a18bc27b0b3a168c2f885f30306188c30d831710be1aa4486461b852e17c430d468b911609ec2f984250d1612bc25d8a150bf716742d185f10be6060c09185fa8d17041c2ce85a303060a5c05386a9111612ec49889051451099634584c702560e4c01188f913fe099414b48f98d16008c18b889b930212b2345c12b04aa008c11c8393040a16742d185f103061a2c74d881d822a03d407b8a4906ba1e8440e83e11ddd20762ce85a30306165c3b486048bf725e42b58e8d148e0d743d085fb0b7e0f847b8468b84aa0e4c0118239040a168c2f88183052e1a2c4ff8e9b088e0f8c2d887690c511a2e14b85f1094e186e47c91211e7d04ae09584c7004604ac11c839305120954102859d0b4617c42f98183157e3ccc583889b0c463af48b3825c8257008c11c839305120a2c12a82050b3a168c2f885f303063a6c08a801f01ea186c095881d0c564124452412b8306111c1fc812b0a7917e65a685f9176119765cc80dd1831186e2ce85a30be609f60c186a884ab055412a827c8bfb1acc8ea86b30c4909f632e80230c36055411c859d0b460e4c2f885f3030609f41ae87a11dde14e430d80230be617c41c985a30b3a08e432e827d06ba060c3d0815521a611ac7778289098e060c1f0876884fb0a240aa84a721a63d940c18a4b148e0c9430385fd036a09f42cb84c10d1609ec631888b07c220d41308a0a8d173d0c2c489e68cbb008c11c83930c360a248698f6502aa168c2f881830d161f7c3e084090cb91a2e2ce85a30be217cc0c1894306ba1e84345846a9287060c5258a470d2a125c2fe81308c37055412a861a91a7048c3e3461b804617cc2f890d30306168c2ce86a907263d94311861b11a6060c354890d105e23964728c8a91f3060c1f1876891a736b42c48a2e8c37060c01185f30be20e4c2d1859d1eca188c4698f830bde1f7c30d82d30036115a469c155248e053c0f881830be617c47b2862321a6234c13d85f30be220bc0c186a9062e125c248846b0cb2146441a8ae5088e1e94472c2db1b11234e0aa81830be617c47b286230be60c5c0c186a909223d0c5728dac8c4718dc57b86228ea7104418445b19d8a3d421c9c7530b623d94869885d12360e4c0aa45b18b621d4e5c182388b6305542d8800d247e09562f781c303e2131a03cc0dd00f20ec412a86cf187d1bd65d380dd185116c6011844b004608e42c08fff1d3a003c2ce8209170217c42f98183031a00342d8836306b21bd4525802321a617c42f981830bd2111c7a888f51526131c30e84930b563d0c2fc8dbc8b6316740c185f30d5217c422385b08d531bd433945b183062bac2c483a31ea2125c00c812b08d50c5e2238d72804708e42ce8023138e2e4c102904f062e16c40888b150ea641442c0827b022207b40c18895052e17d434986c111a604cc35448d39e66159c7868a5c8ea70c5c2d8802320a2008c60f89c7209e08e418b85b1040a044458a81ed172616742c088e3154629640998c1f11c62a8c52c8183112a0a5c2fa86c10d531aa487a85048d531a4c73a8169036a2e7c31445b1862e271c827875b04720814011859d0b02060c44a90810bea1b041fd811501ee26e218bd04f0472271c1028b93004616742c081551eca2174869894310ba055425390d31eca1d6c0c1831704f6318c2d8828906ba22542fa8a470d521b040da888b0ea60e443144753886a07ac3a9870981ba313a2d8cc630eb6060c131890d1262420419b88f9066a079c12488770dce00a435486c100e6263c1c884350ea603741728bee862f097c0c185e9183e2cac47188e505120d744b688d3062e291c2d881b51e862ca438485f917352e7e03781e30612034c0144b7f80de078c04d8028938f008c0068b93247e307c45d49439236)) (q (ReplayFast.packedGroup 6 0x3740168d89045234cc5b186d70dc202cc89e818118512d8e02c80dd16c530a66ca83e51b391d4e7ef8d8e81430284468419f833e1d4c56a4c259d92423c47f4c21a596321a579c0c515e60fe260fc1630d6e167c2d286a8978304448dd40278d1a009a315c62b1bcd15a61198bc082cb07540b28568920324040d94c1d8ac6156c4534077a30601da60cc6710c9b193c32687b880ef01dc0d64bb9888a45425d6c68b0fd920863e0908e89d300dc86f8bb8800b00144104215975a0852251c4a3093e1a3434a84e910193056021815298273d542d84c118d261a6c33a4c0b808a1132603d04914892ffe117904897e70b0456c4bef888a26ca3f8c2cd059e007c3f845e79296179a5f6c4b513292fae28b835897d315ec6de4be5852a411c124835c97bf36dc88b8cde97a7338488b8db893eb0ebc55847d793ea280c4df87d713cd2f2e2c69004978f11cc8984bc5a4ee35aa32ec46b05fa20ba256c5a703b2129c31641d983b219742564bc1845208d40114bb9806e080a348c2a10d212ec60fe86e7176105c60998113022207b40fe8bb10032026c3a68170976b19942e44bb184b609642b08808945725448ca49718a2e06ca4b7c971117a10e44b748f7945610c447b406180c2036a1b3c36713752eb66e78c3c9757145c33c4ba38d1a43525d0cf0f20e92e7641a853901512e661f7867892d725ac1b14b93891a21d433844878322121a38ec71d1a5111c62388c8086eb15e41ba88b696031aec339471d8e3a341a176c2ed16012ab655683f880cb194c03249b1874a0e8c00789b097130b5c6c74b7f8e0e32342c48b1905b20eec6c74b6d982a3b4a177c4d707e50566177815896d307ec038802882e304cc0fe80f30fda05c43ff4b63805a01ea0e1c20b14ea070c7b2870c964b19c45928678969b17bc46084c6965f1dc42524b2ba29224d2594cb7d05ba2e5a593c4570acd2c065e18bcb075e2fda575ccc9053a32e2572c6a10d261a9434d886a8c8f42b432349638642258c7d149c3861a270a44fc999113e26d216ac1e301f60b52493c36313320d72266c92709992afe5258b6292d300344b44aa3816e3f9c4814a8f842e4122426c84d1bcd295605b890306de11aa4ffc18300522954063487793fe21da24ec00d12bd0cb63b8849d06591c263848bda8807100c7024a6d803e0cdc12e4865866244d4432494394da250a542cbaf01ba30c2467c2a1119d29ee6ec8dfb05c634b250ac2c5142929563d3810493830b646d046278b42189a0dcc22f03711c1e3839212928f40344f14929894e270203cc36f00f109ae295826a85ab027c16a416d9252251a012c02502d924a62768928867b0cf48e64a4f81763ea2526c0d11601283e0ea8a548f9b060c3e644e181421382457c1ff115d277e355862490f3060c43c4891801e2242456c1fb11591da634e87688c4f1af431341b9a1a606e20b0c4f902c107d601681f48a5b0d9c50743b3876614b24c5c4b72529251e1c18f7292530e0c527455f928e09ac2af44cd9326262c27c8928885b2934266842c92ef278c7468e6a918b25dc71588c5086225d20bfca71030205fc5f544cd887213321a5c7a703610cf619e834b13bd29c663c8da902fa3062536c0e701c62d62535ce791b79226605b889882af124c0ab4787861e070a110d06f04421a743c34a5b856e2372524cce5110236f24f1c9e3149233dc1728c6a93c736b44f18ce494b307ac76a4a4985ce0b8c64548e591ca36b2488c04f0d99178607d82cc822f37e408b8d28816b2d5405a8bd2883b3abc20e85e10751180e30181031221290e6ba8c1310d1244634585dd1d5d240691681ac885324442148900942b39dc014490f9952391c23a8e4e91bf0864487476784321d9a405c80b11bd283630c8f3e94171d9c11145ff81f2220a24ac53f0d850a0624a8493050112762ff849c93ff0dac16649e1848a245a4eec0290d1629b23f7c7ef0355271e5c88d8d076236424dcc03100f5263e3f9859892db379c6f783b11765258635f8f18910b221447947f39e8a1fca4a8cbc701aa03641d2494d8e263f1c48b47f38fe6483c2ac8b68924307342a4448989120b3a20dd0f50835247e5ce8028922f1584154490f85461d9a46fc90f124213d448b48db923e248446d81bd11bd250e62580dd17ad1c3e76286cd14b60452065c70f01ba032a107c20f165524de019803d16bd24360fe821b05461fda47cc0b9017e00a2450c0b9017e07b43ae87fc913740ac76585989127124c41a481d81ba3022408c49108cd1fce7a2920f0e26278415447c783aa1d460e681aa81170aac38982a90d3a1a5c2b080f701151cce2b082ac8e470ef41db8d8a8deb0dac362c8a11fa51a2e06987f28cbb224c25c84ab14d5020e04182cc833b06740c981e28c570ba4649462388de2cba30dd05b1d1a180484245fb8ca2407a275cd2d09d6341a2fcc71f1ead16c608c85b088db2584506411988da046470e45b19cb638842378e56880b1014511455f92a213d44a641d983b212b2277c8811b1d13ae2398d2488ef37e46cd82dd1a5103fe07f82d083b3076440843939be645c469043178eba3d6a130cb270b8909565c487f48047169c01141578cb213aa095c13f16d9032e5fa8477187901e60888113032615843f64023825616cc0ab84a702560e4c01185f10be6) (ReplayFast.packedGroup 6 0x8bc0568ac306e20d5402382b10c9218440b84047811203040d5813506e20d0c56181db03da060c373804704a6189c4814371826a060c5bd8370868707b40c18351226e3dbc05f86e68637399c08f81ed0306228489b41ab862a0dac0b4831b0d4e06ac0f680c10222044c198809310f6285a18dc34303da0dac0b480c10356206c740829f06a2068c2d3831b1e8a113486683fa868707b41b581690182044408983310356025c04d824d0492216c32f831a8663060c33b85e28357044c08880c102d20dac0f68183034e06ac14f80ad066a06d41688a0d15860d0c198868b0d32297408f86dd08450d0e0d281a7022604440b4836b03da060c2b0824d0fde178a198c1a7053e0694089816906d607b40c182cb0d321fbc373824906372e0457d42cb960e026c030429f82d2186c19841ab818223041178e8082e3060c05b82ca818307b40c1817101821a645bd91370c6206ac14f82cb8b36240a14fc183018207b434c817116f644dc05b41ab898605c41b581690182060c0f6869916f644dc1be8631123a143414f81ab049e0ca419081c78c0a1ee20d5c0b7055903060b881c70356030406c8902835703040c185d9103d03060b881c70792060c06086bd016e175431340c182e203040e383c90986131447d856f121e119c18d83151b9903061e481710a1a03040d482cb06d606aa165c2cb145a4a7c2d08e9e8597131447d831521ae0d7a0d5d0af07ea13648d185c681830d0c0f6817102d206ac16580c10ac2076c26189cd058a071c507908507bb060c32d42cb83da05c40b481ab01820d0c2b081db0986273416581c7030602dc155824f0f710d0e0f6817102d206ac05d8061062a21720e3c351146105c61e4816906d607b40c181330222044c3f6868b068614340d283dd106605c412590cd038d0f7626183c9022605a41b587ed022215840c1868b07ba196c8424171a2a205c42ad85048687130c1e4811302d20dac3f681110ac2060c34583dd026607b47a6906110520d0c03488c10c363a342b5817087bb0d440d181a707ee02743fc867b07ba0fec2ad90c4879305a41b581830fce1d4c3f3844703da05a41e487d906a2240a3ecc7e7098a1f642618a2a903f18c42cd47e7898a207a3ecc16906d607b40c183df07c60f8453781ad0286044408987ed0ac21a2c04e80db089a01a401147538222044c5d646df82e611a236ec1ff21ee028c4a741e183c2278a2a9c8671e9d13be2b9872114990ce634682fd10ed054e0e681db02a50c1e05b87da84832fec7ac40a5814a2aec1834181801a1f620bec12d131d02be19c8d3304821d4c057818119a62ac40488d97077230a2057c18119a631dc27780af172e3f7c6c7847d1b3605341738d80815f02446cb83391a6606046698059015e363c1dd86dc815f0ce469980590302334c63b80911b2e154c6ca80af1b3a0fc460b8d9f01be0a1407640af98ee154c6ca83391a6601640c08cd3007602446cb810b182e037c047817d015e1b7c36a89b88aa7060466980911b2e0f9c2a946dd8af60e522a9c3e5182e367c6ce80df0af20a1496b44ef8302334c00684ef222e363a277cfdf09dd03b601d80ed10fd13be19c8d3304832e5c0488d9701ce0604669800d0fce367a109c00d01ce24620efc579001a077c32a40919b3e060466983391a6613bc6c786550dfe1ec438087430dc61bec3828eab001a445c01f809107c60f8460b8d9d1fa22f1c23c847f1aa236646cd8c770dba153c1ba8553048202c4004821305361fe455688f284830ce469980dd056e2e5c12090e71b251b760068501016603740a18b968123060466984ef1b1e195437f87b10df61d1c00691171b2a3a9c36e83ef1b3a11fc332850109ea31dc6c480910346354414689248dbb060466983391a66195437f87b1001a15ec6ca8ee30e021b8c37d87470e0a305c36e870b079a0adc5cb83fd0482475c6c944ef8302334c00683ed07be0fac60b8d9f1b2a367445b85790b5e023c27486fb06ea1d1c844433989de305c1178339172d2b7e1dd90528dbb305c0c086dd19a513be6158c3315be364c02d8d9f0302334c00685790fb2039c6cb83ed09dd2b7e0388b630b1e003456f920f075208b461b4c33845a30cc6c980710b1e0ea49078b63001a2b7c61bcd811da616644c785e5080e025c1468c3722d631da61bced300ea041c0aa85c7247d30ce1d883b51b1e0fb46cb4c2b845e2e5a5b1c181045a39aa48cc3b50fb10ce619c8d9e8dbb21fc6ca433981ba0604669800d0062099e45b87010db21b8c86741818096060412f828f0512367c60b8d51046a2e5c01680dd21f61b747558fd116c5060602581810622305a0c0cd3b1b1e08cc01c82350b022e0c1148b971d3a31dc6998011001a02dc06e89190dae1b8405890fb011e35446ca85bd04ce0962025c04b1b1208cc6c082e5170631da025cd890302305c025828b1b3e354411a8581045234cc14e83391856363c1f88d9d0cf219944d74c2b8302305c025828b046a16041148d511a660a7419c8d9f070615a461589ab0bda365a615c181182e0e0c2b4828b0452160411a8d8900960ce406283ef0cf2083a19cc23301160ce20c0c181046a2e5a614c1431b3506060c08b63845234ca0c0cd9f005a097c5b18d8f1b12037402c84991b2e03b4059913d030236541f08d9c96c7))) (q (q (ReplayFast.packedGroup 6 0x3745fa828b04110236639816d18e20134649805f16ce00cc65a8577001a0a741d68c9b0fe60a3c5fa808d047e0374392428f996a017c5b3804d1926099c06f8c6b0b0215dc63883ad193616342d48635041232d45b3804d192615dc63883ad193616342c081f904ce0a3c64586a90f06083a1d6c3b10d1105b606f822918d5037e06f804d1562324a06fc0df19460134649805f16ce00cc65a83b1193616340b68bf507de32cc00685af0aee080c88b86fb0dfe1d1c3d88ea7106a13d424883cb07fa0e8a0b6ccb500be0eb206fc05f16ce32d40268c9301be0ec464d858d08120e8c1f183e109222fd40b68395850a445a06fc04d192632d48b487450e060f8c45b8bf4809b161c02683df19460fac6598cb507da2fd422a8312809b32a402f8b6721ae31ac026822d18e200340738455054d013602f8ca9072a2d9c552885d1eca3e6c0268bf501be0f9c0f884c114ba326c1da88e287cf32a402f8b6704ce0e547cd804d17ea037c007857f11f61ddc261841d08ae0f941e8842119664604405439580be05541ca823318d50e56133857f00be05541168c7116ce32a465783bf1f6e114c36a86fd09f22fd41f383f1192a23ec418839489f322dc65a43ad8e162d9a189c08f116e1d5c2d7828509d213e41ba426780be2d9c1898bf5196a099c64983ad19661684635870b10c6328c1f08ca88b43099c2b443ad8bd232d41898bf500be2d9c1338c93075a15dc06e800d116e38cc88b86ff0a024072133c05f16ce0c4c5fa80dd005a003465a90d704ce31aa220c05b076e0602189c4410626161e86b8c6a88830c4c1d6c56918d50c4e02f8b67001a115401882030dfe1ec465a85e906263b8c651431386260f9c649431380be2d9c00684550062080c37f87b1196a17a44318ee319520f8c65142b18536226a12cc3bb01572d9c02fc5871fbe324c02f8ca90156475c64d83ad156102ae65a822f20920ff47ef8c930caa1bfc3d887010ede1d0c006857b007e080402f8ca90fd617b415887bf075a077c86e854f0b8a32bc64d8ca318e616b487387f902da0fa45fa829901c60cec719867f0881017e02f8fdf1925017e006823518d608dc117805f010e02ac65782591936475c6e1841122c2210446c8881096a445a12cc23513ea31aa055ccb5029204dc0438089046a31ac1178c710caa1c043a186fb0e0a08dc6438183154a02ac5fa83ef0e5e32cc0148bc71956431c0818c9b104e02ba055c05f046a31ac1178c71046e321c00686550df61d1c2d089d5029204dc38087431d562a940538f3d1fa231cc41980ab098211348248259136a0c4a055c23518d608bc63886550df61c1411b8c870706370c2638c9b173a02ac23382f3015d168626184c505b21134057911707fa119c0b683ef07c22fd465183cd1969166e1f0919480bf08bc2f985f1196a3f7c649859b1936017c6384587846a31aa02fc58700be00342f48aa5046a08dc2ce85a318d6321c89481df0df6328c38280ab21c20bcc63980af0d3e3d9a2cdccb50bd208d478f8c6b03be328a244c2d9015d020e0da84891476020a2a2c30f059d06de30c81b68a7b07540e681ac899f435c2b444b1899e2292245c6d1165d11be7a9859d04450e569308b090b510dc65358dd88097012c5c14343877a15dc1ca41a5834a19e20d5c2290551012e114828b0356012c02482070115071e16b80ae835701242c08e9f0ad1012e0258049018a45b2025c28f009608cc0e3822903560c4e7c18240835719e40d58884838f08cc06281c700962f747c887631036081c145828f030607240538107046a167c7998a470626402c7ae85ca86272364442826b120a13fc21989db0a6649ba135c941131222ca129c3e30b7d071e062804b038e0f8c0248e9b051e060c0e485831d8a04fc272870f088a236433c820f04d637ea0e3d0d71d8a012c145828f030601244328145028619e473e81c7041e0c4a025c37107d2081c1f881a505160a3c0c180491d8a21941f7804b0466071e73e8de717124b842f68dba8097060c0258f91062a26cc3b181c71cfa23640a18bdd08660eec21a88e125c20b045c7404b8096094c0a281431cfa0c4c97082d70bda376a189cdfd176615dc1dd891484a7160c24582531bea11bc6fc4253841e4b842a285ed191e39320e3cac3015a16fc3cf81c68393094c1898ab303920d0c34d836b16021b145814343808a094a189c20104a61a4c0e783132581094e1a181c914ea082c129827f1669094e866834303922acc006825316220dc431191168793236495c84b11eb10d0e1298371034a1a6c34981d707d20d0a1b8c0f921950d0e339853c84a7094c0d18ae484a7094c59d431394ea082c13f425386de094c8668b1106262acc349869b0cea003446c888509f6445a189c0a7219a2b44129869b06d61a4c1b6836f039219d4481876311b2221459d84ff0626031437a8bf311610c4e1b5836f09fe0c4c7168b0286272bcc4c441c9814e4334568828f03910ac61dc8f2484a71a9434982530bd21a94349800d0bea0fb45888ab302b244a437f87b107c62d047718b2084a717d41f68568843f0dac1b7899a839343640eb81a306fd06ae3208dac82e3204c3358992826b0dac0e481d502d22442060c21f1729011e0f680c1035644bc0d580c1106203040d58343023a076c0f68313026a) (ReplayFast.packedGroup 6 0x90c4a641dd900a07720efc5d903d2200a0eeca0911ce10dc4f341d7941210dc47b41cf8496092453441c9810e022443341518432245a070c36f02a2240c0ef831501c215fc0e4836b1d3e1dac4ea80111f7105460708fdf03ba1a9434981cf0bea0fac86683df02a2198c22581df01c20724006869b0d4a1a4c0eb86a10bea3bbc1f68a6f10d6155c14c84cc83bf417c07041c9a1ae038607081f503be087c16180a703923f0a161cb0305320dac1b785690586272444283411c5a296c4cd42c38d360dac34986730d89087e0ef8297014e072456882c32255077e10f8ac906de003458886a50d260dcc4818a57155617d432a8acf0dfe077c3d88acb0a9e0f843328acc843f0dbc588836b21ea0dcc52b856c83eb038411d81f50392003414b821e83eb08ec07081f50526003410fca7506de0a744aa41f5846608ec07081f5014e2b4410f8aa115c60b6c56c421f94ea0a7410f8a9d05be2b5a10fca7506da0dbc172899705e62a6a0fac0e1052e0dca070c1f5043e0382161c233158a0b0c563421f846607740e7881681c30e8489580a706d60dbc14a823b21ea161c2c881592256029c1fc83f5162215b45598b4116422c4432a86ff0f621c0437186fb0e8e13b4006808f0b5e13a443f83cf1d4e05e407082b70992198410f8519063e14e4277459186de160a2c3c5e906de0dac1d0912b014e0a5487a8b110adb2acc5a081df16410e8689580a707420fe41b5835b06d62faa2a9c087011200a21d0c36f12061a9434985f506d60f841d0835886e70dbc2b48902858729d41b6836f05e615a43b1418b8af600e410186ff0f621bec7558553031507d60e4911316220dcc53a836d06de0b0c2c082331ffe08d414485690ec6161c2b681f505e62b1453b829d01ba232a0faca7515ae2b1c0fa8a788587072434d836b0d260dbc16184ed0ce231bc1ad458794ea2a3454542c383922a54588800d03920dac1b781590586069c1ac829521ea2acc1b581a706ba198400686550dfe1ec45908ea716810b0e34d836b0d4a1a4c350836f10d619c4557817906b613a414a90f5163d07d616181f48ae31244263456d94ea2ba456d455786d630443628afc8aa73b8415b823e8a4f2f8c06e8c5681671b5c37080b28a4b03740738c4c89f3039c38444f588f624a423f8e5a89df2c4423e8b3489b70eec3dd44a197260fe213ec5a304f9007600c801c8903058c2a94021804213ba189c579062504ae0e4812a88eb15dc77141b78ae206da22ac1c90a4d024635d809086731a7419c4453823a2f02210c2a311f9103e03488ce856701240638199039220e20d8c7ef036109e613c82b2880b07544ce43e783fa2ae21d6c36f12190e6626d8a7284c315dc130401d803a22421c5c5d717c107fe0ff86028667244c20241b78aca06da0f4c58d139506360b1833281d32fe44408c1a817f15cc1eb859681231944416408d81d2129c05f89f117ba413c4cf88e303063e844f681eb011a27cc35c875b1d8610943d089e51f1a1e643b089090bfa181c305860d08d6164453a408d97ba02fc82789f101d2129c4718fa113da07ac046818d126a02441c5418d83d20d34940867e81d302fc5ee80e9100a27b2074c18d13e203a413d839913e6272449a898b13cd03a65ee89f111c607ac074904f03060db418783ad13e61ae476187c10f42416423592c50c0e17f21d6c52b01d227c4330809115ce24d427f8ff70f361edc7a486850fa6279a074c9f117ba413c4718183084a03a4071875b13e60e041cc86ab10e202441878ae7126a05844f59081154e0f442548a3c873302fc4f888e3070227b40f5838b84f626ec91589e6870320145ee40bf8b4e2f72048c66107020cec04880bf145d0e060c683810c8a273c1a880bf01210e064f889ed11c607ac1a5d2c313cd02fe73a82c5058e06340c1834b017e2852048c66113e22f74827818311c627b40f5809107160cec51781690c6e199c212848113d218842d1859d1495024647189ed03d619844f88bdd209e06340c189e7115613ec1c0879b0f6e02444f5839920aa1a143f0439982d607b4185836d067628bc1728e270fa23bf402682c505fe09240898b4d066102461b686610c8618fc19d8a2f05ca0b5c2fa8169009a02442d1859d2046187c55f438b91c627b44f8855713cd0d2e10e868d08b102fe05f820515310a3e0b181ed0695095e12b825b03ca20ca133c0610731096679c8e051aea260c07391da84133164026847518a105fe6968c6b08ea34920bdc49712a105b60bf8a71184605ec64140df8942127c2ca83a6815707b43fd408d93e21acc4f6407d93da10e44f7405f8532228c14a404d80fa02340268c93196a15dc1c587450db6017c5b380ab18d601f4046822901bd02ae006807d009a2204649407d80fa32bc0268c93077a02aa06fd01718e102360268c93006602aa03ec07d195232d42f6804d19260964133805f0c122d9a03ec0df18d601f41148c7080fb01f406f8c6b009a324c02f8b670b02082c04681f904ce2a9411983b11936163492385a9072e18c40b6828904121a5c2db8853081e294439486050746090c47f420984ce037c63585810b5218d40fc86a91916017c55285250cb63d6c362416d8b1a02dc292865b0ada4a748248f5080fb037c635804d192632d402f8b670b020164046857700fa)) (q (ReplayFast.packedGroup 6 0x11ac2708650850729f44c740958062080a049c093012a19d20ddc66b02261a2a0c3c0451d8903ae284816b03de06b2029c0f9235500de31185f91ebe124c26a846a805f12fc35f844880032d0c01b8ab5030e0004029802f16460f7c58981bb01d62a5c06e82df08e503ae01783ff164500be000800d01d62c4c1f68a970d96023c3af86e510c200ba075c1bb006e2ad436587470e7603ac0c341bb806e2ad40008521046a2a1c0dd8b1307da0f7c54b8b2304db00b413641bb80a600dc55a8235150e16040fc80010a420e0c2bb8033077a2cdc1198229004600340dd8b230b5e1b2c3a387ad04da2a5c1f78b3d176a0c44582426d801a0f620ddc58d0b5218c431a9247072e148428d8409179619fc1d184b1001e15cc24884bf0bce18144ba81e911fd061e11a8a8680a72c6c0c38037156a014c54383b121ae2c4a029c03700a5061e01b8ab5030e2a1c13686c70e763f7c58981bb152e00e4792426d8a3e0e741138ac0837700dc55a851f009601340dd873b0d8e0e741148ac0837700f479241878a42147c02d839b0d8e1cec0758187152e0f2c00041878a42147c02d839b0d8e1cec3a48759000200b41e68b231e4a061a01bc03703762c4c1368b1b07623ba4141426d84da2a5c0dd8b1308820de2239d007158111061368a970a42110459183cd0f2a1d7a220c03703762c4c2c683bd166e09b454b8285000210241f083a3167a124488b847316610a0e290851f00b60ec41cd426d800209b437d87470d960a0a136c037006215e40e0c00d040506ee0dd8a9707da00020ddc03700020f7c3858b22830f0f7c5894037950e09b454b8037050a15e400086870a4207040dd86831fbe2c4c22083e116460f34752875f0e8e1b9439d90e3030e466a220cfdf162609b454b80010a3e146c59e83f91e3e2c6c2208b3708f2242c1d784bc888305340a18aed05cf0b9c02640a1813a0282136c00104da0f2e1f68b1284db0004136828387c62c8a136c04104da148428e85af07961d7c381912884db0004290851d0a36097c136828307c62b4c5828b231d6a0fb40d18a130b5e05e45898b3d079611fc28143ff87c600021dbc5bb0b8d0b56036821d05a9001e2bc85ed01ce038c5a98b510b5e0ffc2e287ad0f6a1d1c3818007040503a61db80e90dea03742208cd719b24b746714441910236ec6d7857908811bd65cd888116d51bc690c8d068dbb0ea420b86088387070c01146db8b420a52122c1830ac2091436846d38306022404384c88da31b9c0f1416183ce0582359c225019d19760f888448c9f048c0f684c9182a3c322c2d04f0be915260378f5089cf00a422e84e681f703ec01444298ca611aa143ca590fc10826190865c82db0a1c0b6892482ff02dc1568902806b00d42bf81830a221aec85481f1088a0fb41ef854921ae431474f838f0ce2460445384c10022004c32989b10c6e144433c80450d7619c43298359091a07c42a484c1203e1acc5a38183183a163c104817f1306016c12f866101ba017c214807b05361b4a01ac57f0306011428886bb0cc242a40f8844507da0f7c2a490d7218a3a7c1c786790ce2460445384c1168e0044009864f0ca616144d883590c6e097c4c18d750b1e016c02f829b11ce037462d8c090af21e3c01a46cd99ca1af602685c985c202ba214cd4f006b15e410187010dfe1b8c3d885c90b5e30346368d4701ba00d20ebc1d708511ace797804c84af24940f388ba81c3038412b406781c2019a198c0e10661067e070819e8143038405046ab81c220ca251c0e10945179e07085e68cbb038432e448781c2121a137c0e104dd1aa60708afa8bc303842f046a781c22afa16ac0e105a90a060708280836303840d845f981c217e20cec0e103391a96070870e873303841cc46a381c2234a350c0e112f11a7e0708b1c8d3703845cf43e781c20f9a098c0e102611a5e0708a728d27038452e40fb81c203ea0cbc0e1032d1a260708ad48cff03844a5461d81c218720a3c0e1028d15f6070857c8cf70384513467781c21fb233ac0e111a119ae070891a8ccf03843fb466381c220f2184c0e1061101be070806e8cbf0384417465781c220a232ac0e11019171e07085c68ca30384400464981c21ffa320c0e11f6518de07087888c4f0384397462381c21c7a30fc0e10e19186e070903c8c330384366460981c23592301c0e10d4d17f6070869e81fb038407e45d781c219da2e5c0e10b95175607086f68a47038429140f381c203ca235c0e108d5078e07081e2884f175421388708bab4a84438455f8a320fa457045358abe425429a8a6309fe298223fc47f00991706087804c8b5b076c91d45a181c220cc12e45978022459a2c3c5a70b0d1656021916c8b230d8c023835a8b0f14dc481456d87a246522abc0e1027619da277c011003e0f3a23ec01108f913361a88243044a0a4a238c47117bd08961128207040a07a21d0c3a106b9132607081ed117d11f600f89e080ff0a2403f43cf8ece1f6a1dbc00d16190e8607086b90fc90dce00982c50de109f62ce86b904f90dbe07086a286db43d41f1829686d70f84211434188fa01320fec1fd0052092474e41cf8f0208740e742f390be0bcc1db83af174d0bce6ee83bd1751058e0b1857304ba195c53642df80b24af2161c26d21b9087e4b785c1118d07d6043814e83d3) (q (ReplayFast.packedGroup 6 0x8b411781830bd2055401b853907c201e434a84c70c3a188424987690b56034c123808d04ea09940658c6281a700344af923f1e8501e6012822f0b4e168c11681550a723d9442e85f3209e16740c1846b0cb21e84263866b0a3100de012822f0b4e168c1168155241e17cc82782290b3a060c1fc80370cfe15cc22586230c5100de1fc885d02aa413c01b81c30a8201e414a83e7098d01e60aa849d1126131a01bcf5307ce112c26340258b4e413c04c90cd01e6034c90780250266169c2d1822d045e16740c1800d00f217cc29c8037098e0f8431488210d461da42078677033a04aa13ac8f5152627e4906412b9d8a088c3b2923f04ea09f40954079a41e04fc0998895210217d435c86c1098e18a44fe8193033a069c03c840f210a1d2c30f40f381324334012822f0b4e168c11480d307f6112c2f885f30b3a060c5a280f2825b0a6414a83cf17ca443455b915082570d244ad8363125503ce1fc920f0306131c35183e70ae60a541eb800d093a22ec0b892fa81a7009404c90cd0b4e08b42ce812b073a04cc06981d5033a03ca069c369027e060c069412b82560754747412b830616742d1865906d217640128099027e169c33b866301b2088c263862108d617cc1e8850481a719dc33180d301b21d7411184c701e62db436e83f881e70da476186b90a31009604c812b018a04cc09f8627009208a42d385a3045a08bc2ce82d5098e04b482780f303aa01a43548a0b115e0a8474d8293131e0094252835d0f522252079c5a70092026409580c5027e0b54263904f0266189c866867701e62da415988950eb618a419684dd05dd0cb623485190ad61012159c0f30c4e168c2ce81830be60fbc1f18281094a2cbc2718a890ed104ae099813f0c4e060c09582b300d21d7216ac099027e012402283690dd21a92130c6c1089616120ffc06905a904b6024821d025a3b4c31388ae81330cb4116822f160e09840068099065a256a04cc22f219a0cb404c82290b4e168c11681ff04f60cb4147c217011907fe14c825f160e060c074904f011a40ac0388247048621440ff42619ea602320ffc771074106660f8885a8133098402485a3045a16740c183a5039607340cc828f012e0264237876920b23b2c76987c103fe17642f986a6851f01240c1802901f2037c38d828f088e28d20ccc199009208a42d1822d0b3a060c00c821d00e2453c9268883112a0f8c3b4828d137a39aa1d2c22d045e3c320ccc22d0b3a0984062818f033201240c183a507622af4096869a8763263c3488598874b06640c78663030641641d885db0c3d098619690cd045208bc2f484ad20560034109c18104c222045de8e1b1c021cc42bc805b0b5e084c1d28e0884c32ddc6808d271a1600cc130805b0b5e4af468a80e7074b0f8c6bb418198a606046018b771a02349c68580dd25b906064408bbd1c362cb4700857900b60602196d0cd045e0e94223920f065a12b45fb43cb8b3a168c0c183e309c6112c0628b450a6a16c488b8e18865b0e94223920f0b4e08bc827822d0b3a060c19683ef07c60ec400d806d1e66128a1d8c04920b2088c52085ff00510e962d3822f219a413c0c188950ace40ac9078071065a1ce4024871b01f200a2196c5a7219a413c006832d204a43342d3822d045e0cb42b383f50b0a483c03886b907a2105c1fd81830c9e1462196c229045e168c2ce81830bd217cc2f88447241e2f2490b8579169e080c37f87b10b8a16ac1968572846308c45e489f9242d0e7622383fa872f024c4ff4311803e0b1412e42fd85fa0bfc11c4131892e04c2147c77107a6037a126c2fd08b1089e7b18f61130a1b4a000c0010de506be00087aa8337000437c416582ce059203bc9c90a2e01dc4818183168901de0cd8517035e272403b85db044e0e6c0888113162a1ccc10c8f4b049a0a3a113c9c9062201de28b819b030601148c080771e8a0aac156821903b603443a68317044e0d5622688fb06bd01de0c18517035e069433c81ed1e9609344ea8076849b068c86683f8835f07b428b818302d228cc1aa824d072e06bc84f875c873707b40d6891d03aa1b4c7b243978ca645ba0d2c6b71831066e0d2839b06ae0e5c0cd851703da06b41169206834b06941cd83571205087e10f896f086a10dc4c841a5834a0e6c0c1928b0cf62d121cdc397033625c21cbc19b008a0c445d5835706aa06a41cb839b1d92003448180d9118a15bc41a83ed121d0e6e1cb8bab06ae0c44119819b008a003448180d9118a113470243979756060c5bd868886231ae40c18b450f42455a0d2c5171ee1066e8668bab03360444089848703061a2c28b81a5008a0fe41fd809d17261ae422641a58346069204ac92908f613d423f8cac8017037c1d240038be602542d783110ad2000c68185e90e62213c5df4003812a0c442b485af0b1a17cc2f4800d1d86471c6b9920f090a1244011800319fe132c1cb800b0f5a05642e24397828a3e1a001c00d0b5e15e439885c517761eb43da84cb00050c462f9857f1d863a0a0cfc00d10c106560ca819e812b0c442c685f10be617a47618f51238e35cc9078a450032125c235839707da382c5db8023001a08cc67d8579021a02543ba86ff221a1ec44398dde872f17cc7618f51001e0c447cd83f8862317c416fc5f307be2f2c78f8409200e01ac6b98023092e) (ReplayFast.packedGroup 6 0x48c2b48079004600949078f5b0c52146422e845b05a21b32013c0170b4e131c09180070ad201e41858023004a483c7ad8f650a32007444a862908ba116c1688b7f04f500760c1859d0b4619642f985f107c2055c2354017800e060c3d086b90b4e131c2b480790b46005c2f883ef07c211ac0138769003a00de01b8022803b131c235849709260514104800d15e23ce44f388810dd9001e2d18007088e00741f884f7014900762d1876b000e111c07f400781b643341c180790b4616740c185e901da001c00e85f30be20fb41ef800301f6435c5a3805b16f22d6443e8bce80b7016c5f88c9f0e16319a02dc00d0bd239041bb85af020204342a880d3180a348c686913d011e03bc02d86c8820316bc771810d0f66034c8f18c04803b168c3b58895000e03b406d80790b46169c2ce83f71286435c006810516f22f5c5ac8579209e09842c28e33085e1ae40bc81011ea20e8c943920f001e006c00e812c820b01e406d800701da43342d185a70b3a3a0c5a38943112a09840808c4b1a3a38a445b805b1df1040600683f7085e0a547b39151020218a2003c0ed219a01e42d185e907e20fac1f290d71d3e003c7a88105000e039c06e92411672311a003c00d025616bc0038b5513f22dd2003c0e3000e2d22095cb5301c62f32082c079168e17a4082800d026e16bc0958b7113f22d4209bc079001a22542d185a70b3a060c2f48b5316e615e44fc82610b0a38cc2d584c70c521ae40bc8573249606dc28c412b8ee62d244368b74820b01e45a385e9001a041402d807b0dae1b5437087170dfa0af414d808d076a04ac2d7913d0e623002095cc47116e344a082c5e91c4a16bc3988d1081db036c03c85a302163a7c0078f5101da149c1f5852517b2038c5ad40ed8216433403c90d7168e036c2f480ed16ca32c464c83eb07ca329c1b08ca081db042c86b80db00f2003472f8c5b1c762f9c69783e500b603b4721410188b6131a07dd15f01f5036e08080db0b46042c74f800f0026133c27680790b46169c2ce81830bd207cc40e84f90be617c4225844701f6131c7a88123165e16ac08680dd18b504062d1876b00f22f9c86b807916ba036c5be80e306262f6c1ef8bd081ff0fdc1ea80a481b7036c2d185a702163a7c007801101fe1a342f986c1014a3d4431440ff89da036c2d18e9f001e03fc2ce81830bea0f7c22584e3168a202a07fc5a70d3a1a3c2f885d923423ed431440db89da43342d185a70b3a060c0858e9f00262d1406d80ff209e03ea07fc4ed0b46169c2ce81830be61b041fb84c70a6a0f5c22d857281f70e6434b865510de124c26f40db89da16cc8c7880a81a7037460240a586d2433403c85a7014a435c2638491100641ec1e88319250a0232052c079014a435c14a8e8b1176034c38440a59d821ae41b490cd00f2169c2ce80a520922a3c83d8fa7083e08b41148071248e0f941af818301f60c5c29a8dd8814b433403c85a30b4e167486b8ec10d720da42ec9081112a024c74f83f7146a28f400981cd0a321e1c3e380a512c6100c00688ba814b3b0435c9137113e100c46b88f111e606f446e40938ff23d9c2de809280f33f7c03c4093936a181203cc0790b4602240438149026e08d40528093052a1aac07f85f50d821d6c11780db20920a541fd83f510960f44963851881b701e42d18089010e052409b8235014a024c14a86ab01fe17d4360875b112a169c8eb884b04f218a2049c149010e022403c85a301263f7c07f85f50d82036a07fc1830bb2176c13340db814a01e41178237046a168c2d3859d01b503ee13d8c63086a222a06dc75b0112021c0c180930052225422c9081018a036c263851908ba157a06dc089010e00a40a1825f07e6131c07d80db128a2f4a07dc143098e03ec41a826481f7040c22f81010ae63d9c81388b481b7139c29a40a5814a003445d80d392b610ac21a895d06d22592052c14300f2028611b823506bd01e611782370b4616740c185f30be203fc0448087028604dc03c809307c60fbc2238029018e2d144c391d70da6089c3d380db0556452c1cb80d30d3d01e60a48143010e022407f822f046e08d42d1818300f22e547c181051db20294050827501f504167c1889d020a0d6c4f1410580ee0d6413e4079801a03fc2d3923f00f103fe11a80ff020a0a5207fc089029204ac07f822f046e17bc0a182351fbe17c42f985a30b4e16740c180930386188c14085730f9a067207fc22f046e17bc2f885f30b46197c0f480fe83870fbc41a82650d9904162ce85a30be617c409b812b0112021c0c181490d5600a411782370bde050c7ef82350b4e0a6408285730f9a16ec07f846b09261b3413282e704e104162f885f30306188c2fe8641020a114c3d0832a8257112c2d384c681ff060c2ce85a30be617f42b988770cbe03fc00f8529049609d43b44079846e3f7c2258425045e129c2d3800d0b460224095896912ca070c0e480a104ea19d403c844709c2181c1394275881a01820e4c00d03060fe405284ed12ae22241c241c3826e05240c186ab0c92072433a819d888e0182095c59d0b4e168c827822f0be6112c0a181370112060c1558c0720923af43ed81d5098e034e35185730b76093c2358c25150501e600681830112021c09b84c9011a25a44b28257245100de90785f30b4e413c01282290b46))))) (q (q (q (ReplayFast.packedGroup 6 0xec90441498ac6156c0824025804a32320a3c003120634ec31d8003219a0fac1f689e306c6060c0d9835b02d203ec0d685e503de113209ecf2d06dd04de2e3812d86de0412005c411001504ae31c86c2824f11ac1928636822f0ba4026410d82e220544be4105800616a2080d07b083503fe2bf92d51f5e16a207dc65b0b8d03ce815823881df03bc86b8ce481df0fac6ec83ed184e0f7c6e383131bb503b62cd91dc81b73f7c0aa40d3a302229c7b885cb0d7216a2060c1830ab2158c06040bf86421b32052c4b7178900e601c8033007e2d2204cc09905ce2e9204ccb6b14a62d7a012c02507762cca04bc6bb1fb101e600680dd054d016e2cd844c806f0edc3dc402385d60172010c2290b260a52003c67b0349000e2d380070306000c3d086b91dde0fac2c24003800600dc267805b000e43342d1876b022e249c4344007806e000c70e800d099e00dc0018007222e34a2003c4cf006e000c69485a704c20034003805b006e000c2f491290af61bfc3d880a9012a419c771854f0cc242fc71f4007800618b4267867d000e03e40118003006e003404c805b0b4616740c185e900f217cc22386970c46195409186a10cb202fc2d583d708d60fe424d850b09ae025c01087cd049e155c1ae833d185e22ea04bc08d046208dc165860280f30fec2fa86b913f9001e03c85f3089610940018037001a016c0038257124a041c2d38183011e1e8424686710ce611ac276833b0c0e2594298879b0dd608344c687e112f5023e1b183491bf101e60038023000600dc006809900b6168c2ce85a7136e0fec43c889507ea17d479f86b912b614641e8842f0746159c91f8fe0800f008c02d84cf0b46167414a807921020fd43ad80a3000d01e62238023099e0a6419d8fa1000600dc04c810700b6168c2ce85a71d8a0e9c03c8237011204bc09d86a503d216541808dd70f4a09ea03cc003006e01e2011c003099e00dc006809900b6168c2ce85e9170a398c07c80f501ee025c011813d011e0c2410992170ace0fbc1e540978306016c0018099017a398c07b80f501f2006c02486e7099e168c2ce82370276025c2ec85db0cad025e0c180bd0dce0c040478657055607a41468946811f060c2238ec3112a2e8c79f857307a6077a02dc4cf006e1674001818303da016c04780990222044c58a808d012e063c5bd80bb0d36175c5fb409782b200340bc80931c3a315472e8d29031613a46bc87f91c7d024e14c829506a2069c8a0408f80b607b426780370b3a000c2d38183225e047408f812102460ea4047823716f60e6c629850d08ca11c40548264811f2dec03ccbf70301016e26780370b46000c866876b071e3a7c4fb8e6502aa3edc00883eb232e2e3462988bb113e21a201bc0030c5a169c84c401d90ee21a200bcb910e46271a003c299052a2254395801c800700340038569006e34bc2f48079000e15a4001803700b6023c40285a7209e056400b80930066025c39f87b108ea43742a78d19199e199468882df19ee0fec6909243051a0eec45e4097871a13ac2b88d10812701e40038569006e2df2047c079000e15a4001803702b220945be405b8006001c2b48079006e005c5bc815900b62094686405b8006001c2b48079006e005c5bc80330b4e413c695859d0bd2016c22382df0746345c24884eb0d9d016e00180070ad201e400b8b79006634ac2f48d1d0776039c2e9808d07fa291201bc003222e00dc0038003002e01e42d3883500aa220413084c70922203a02ac47f222d000e00380031c4500de0038569002e00da001c017000e15a4001803781e609fa001c0070ad2056400b85a704c2413c00680790b4616742f4805b006e17cc00180551ece023a02ac6a3098d00de02d80070ad20564006801700f217a41f983fb0126015437f87b1006e0a347a583211e7100de006854f006e3882049c0070ad2341a02dc0070ad201e400681590bd2016c86e8d6c811f19a402dc7b50e06341c02ac203244e00c45b040378cca379a013c03105e900967098e07076a2f0a00ec0930529005e2d380170d8214e42c240178b4e131c003856900f2168c2ce8183002e17642238ec3073e420435c801d028a052c0128519004e0fa41e983d500aa15cc4ee85d5082e049a013c007002e3b0c35c85a7098e111c84080250a3200741169049028a15a41fa81a9018a00340468965117610d41c94025888e17641e88a3d0922200a00ec007002e3b0c35c85a7098e048c03c8023004a3d6c42e8e8f0a31005e2d384c7000e15a403c85a30b3a060c00b830f1042188476987c116da2d34540845d08b6135c094924b0cb214340b78025017e0074425809700522c5c0f04017800e01e401383ef006e005c01383e107de17c42f985a7098e048c003856900f2168c2ce8183045a051402a805b0cb2007423581d502e6125c039405b8a32001c2b480790b4e051402a814b045a056426385a30306016c0528695092e1da404783390412422a047c45315e22c54046405b89220c644c18af11aea208c79c4027804e005c2d384c70246001c2b480790b3a225402d8145029605640478519014a124418c8af104b102962d384c70246001c2b4859d094a16b47a88809032e006c16685cc811f2254286808f094a16b40a3861b02ea0b341ae85cc811f06d42138e0480b7001c44a85a7098e) (ReplayFast.packedGroup 6 0x64c0c187a700ae00b4405826302d2059c08883f9052e102c1b688df0fb500b66188baf005a003454280b300f501ce0a1811302ca060c3d3816b02d206440c7819303aa000c022846d06660514099814314f608a42c08073020a130c4a8888525f623a20bac02904321f6a070c003045a038403b81750a7214fc59240e181c2000c16a4175889a412448140e18c760384001849502ea09ba070c003016e0b2c31d8681045a08cc0a4814d1206412413082af0a72150429f80d501c23d4416f832f14aa0bf485b84f085bf08cc0a285cc85ab14e413042cb845a2262161c4891bad08860078220856715e416141f5823e07d20a8c00f02a105960e98164850f072c61041c180620702013c03f004d0a0600f837281830c3c060427d894e0bb205fc0bf13c5049e43b82ff024d09e602680af05b61b3211fcc27091230220d0c35b00ee0d620c2c3411bad05d60228260814b27bc21a8a1e80f329f40c24049809e01240088999136a2a3c82d405187f62f2c1fc4015802a0c3c03c402ba2ba122200ac043009e000c08980790472085c015804900220a6414a910d00a2005402e814900be1b0c23586071eb2221446c858309f60a1a00ac02b0092013c14a8299008608e42c78079002a02942db824b005e0d72052c043009e169403c802b009208e410b8011002a26d415a4051809e00ac02480790086004402888550472085c0468149136a024e769902b0b12122437840798056013c0218049001e044c03c83150b4e024c1134079822600ac02780430092003c03c82390b1e000c111809382ea223a03cc1450126044c015804f008601440248003045a056432e888f07023d642c184b91a9a2f8462a80791a51024e11f802b009e01440248003045a0a6414a80932092090c08981a106b9024e13c81490056014411f80030092013c04982790616004402f8f5911b2221452c80a50b0509e618a823e849f1224127423f8086013c11c800f0b1e088c0158049052a090c0898299047e0d7212bc4891b79093e40e8b18847f000c0ba40e981d2375a0d0c44d0341089e11c858f044505d60078043009e08e42c78223005601240ba85a5052a062612383ac82eb003c2c782230056013c028804900220a5417582a102ea068422685110d7612820bac04f0056012414c80cf00861e442ba868102920144008800f02ea089c346866f07f20f447ce8f5f0c520622113c0770086014402480130022123432a81770cee089c6eb8dbd174a0c741de850e844f0994631827b1116085406e84b507162ef20c4c18920f6076402d8dd70b6209920bacfe508ae28fa017c6170b4a172a015c02b028a02dc0018903005608b415781cd04c22114015822d009e010c028804902b2044c1a48363176630d467b80791a8100ae021804f0472000c4818217005609642b78227001a280425a8dd7247e089c02180030ade00ac500890300a200bc2b3805b02ea16c40428f22805f010c02785a5044e000c2b7802b04b2280425a800d043e08e42c780b700a2012400a920f2056056430a85cb005e10241fc823f06c62bd211fc04f034e2bd2017c00d236a465c624843b161d00ae113804300060144007802b140209f40178b268057111405b8227000615bc481800d140209f401580510086013c0078f51242e2f242bc82030df63aac02480150026041c2d2851304ae249435f829b0c7a00bc056843d0c221a5c60985ab042a04641f08375047e16fc18f824f12b1089e13c8043009e08e42c78003016e014402480150022240c13e85a5044e171c7a288a507f214e426c427d8086013c0018a010472240c10b858f001a01440078fe5247e0ea42c442798086013c11c80031206085c1338003120602dc0218051002a00445008279044e3d143f9844d004909e600182590ade0034464860d02261f4c49242758d7e169421e42738912373201cc039169e2dbc0168bfc84df2c941b141df83be3762130c261062a2322133c00d12ad098612c800d117607ac4b38439061e255c2aa84bb1401096600689648463283c1bf422781f641a42e342138afa083622683d5084508262c6924683e716040f7c58d0209048609091ca83c32964299893e83bf122469641cb85ca01320e1c1791d35053e4d988fa81df070c3774037829e00dc0778dcc806f08a46728037001a445c6de414f806e08bc11480131f3600340a781cb16d6445c5cd41cb877636f20a7c00d029e039c672814f17d20bea0a7cb6b070e2e6a01bc229009a00dc2bf81ca806f163c08281fb03be163c00d82230e4208bc0b7814f039a0ab401b815483bf08a402680130aba3a7c0e5c71102061b320e4c58f0209070e22b8980836f0dec88b417d82fa40aa0bac56d089905be036822d03b6072c2c781fb045208bc091811d02de115c0ba86cd0266375c0db81050afe03a405e85de836f169486280e911f209ba0bac06d0246115c0b7822d0452074c0e5822f02421aa40ed86cd1cd602dc09982ad1bae252486680e882df048408e82d10c0215741178229000608b42c781750b5206dc0b78830836f048408e82d10aba06d48628133033b0dec2b741758242047416681d303961aa400181db04863f147a28121023a0b442ae85a9158604cc0b8c4c506a905be05b85c681d33a244c080e882af0dc424484ea807b00fc49b403b807a)) (q (ReplayFast.packedGroup 6 0x15fc0c0822f00be0fbc024808c80bf017c14a82870136027c7698677205603a2015c02b05cd06060c080490b4a0a3c13d418181a615fc2c0855d0ab6084c14a8215000608bc2d2821700be43d400f8a991da640ac1fc851103b2131c1638180842b163c2ad858104260a1c14a80d3084208bc0c4857f0aba272400185a5043a0852143d0eb00bd087614a8131043a0244143421d84f6222c22683f9200e0f44498821d09e6203a10ec9c3143504c6337866d0cf614e4098805a842b1694631827b0b02084c14a80d3084208bc2bf81fb002e055410c84ef002a00a407c82650166037410a42138426033e10b80030afe16042ae855b07de033c7b88fc88427000c0c4828d01a61574167822f0afe16040fd83ef2302169406180bd04820ab40ba885d01f2055c13241898b0219e414c83ef0b02034c116855b05320a4c87e82170b4a15fc4e4825f00922cac13d8b0a81a70d4c069929b0425034e1a986790b023eac02440cf859a0b4c764915d003e017c1f782ca805f194c96f4017845a00bc11781fb0b1e0124067800305aa16940c4821d002e034c08682c685ab08bc0fd858f0092033c00182290d761adc0c482c720563b4c53282cd86a62e644cc42c7a0b20f245fb41898b32090459f40d3a05647142148a64802f08bc11482fd0c4240ac00b402f8b1e041460f8353045a08a44e4802f044643fc7628278805f000c11481fb0b1e0414454804907de0a54067850b183e0d4c116822f005e4844561802101e24b9c7f18413003e119433b82691e862062067c57f07d6034a024c58f045207ec024857f020a22a41178c1f07e20d4c14a8189218a033c017817b89ee03c2067c59921fe4a12024c003045208b411782c70092085c907841f0bca1fcc12388ad0aba16943f980cf04be19844bb82cf051a09e4089803907f608fc899867b01c605ec63187e906f636f42f68b8a80930b1c815822d0b3201241a98a6509860d4c7698ec90c42000c340915d00ba19ec165c8350b050126116902b0b323b4c038920f0452307c14c8293029243f43c0804913c50b1e11780248523144452f867a850f2ee41fc41af8d560a52039c4c1024602240d7807301f2074c2a68f3e84ef00b47ad42738682393204bc145012d07be2bf81ee84d30b9c37841f5805a07b40fa87f501121eba131c6b7062a20da0c7c123031d09560f884c12165084e2f5808c83a73b1430c811501f2002a00bd217167e0b6400b40f39b8603ca0ddd04905560aa4226868f124106c614a8898835f00b441541a38c2218120ccc5cf0d6a1e120c9c01502d506462b582c704b9063e0168e66831719143ef8f830c0e0afc93181ae81fb078c07e86de82d703dc0b3c02d0229044e1398d2082230a1c472410d9e662c1c0cc40ef805a095205dc0450176031412c40bb805a0114077833b01761e4c39a810d008e2764088827714310446781905d057e3e444e2410d81761e4c39a8045022203bc19d802d03da04340d6918f087e05a450c89d91e06417415f8063138904360228a2101761e343e780ef067613b428b8a231e92190c08940bb808a02ec0228a0702ce13b4086804713b2044c3e5897f1422113c81c410d82ce14340228a2101de059c2768111140e0cec50c816b13b2011408680ee82d7190c7a487cf0e5a06f43e58f03138a2be4508416782220596016839a8227143450c4111808a01dc51180ef062a0c3c51089c5037a2764086c35104b103be03b8045140e00b41be816b036613b40f6908b1f2e28dc0778f3b1fbe41e2077c045140e28dc50c89d9005a03bc2618a1108ca11446fa40ef940e288c3258a211e921f543e787550e5a25fc781844f057e3dac86b85cc817701dc51140b9804a0e02059c38b178501ce00f85fe80df1a642f040579156461a016c06f018a02cc0c1805703da044401685d702261a2c2a4856100e63e6c05c40578166015c0f681db00de1aac14b40b9804a0232059c05700e601bc01681110226148c0f68677066202e47cd86030166023423e824504520a4202bc1a3034e015a059c6770c121a4c2b3407380de00b40898f9b0006044402281ed03061134062868b03c61b9c52780a323ea00b40f681830222044c0228003089a1a2c42d81e30dce293c051806f018a446c166852303761a4c33b811f0426179430180771f3601cc51780ef05ae005a039c2f3011901be01680030222044c02281ed03062e0c03790cb034e01cc22681bb0d161a4c29181b110b6016c354407383da044c03b806f0222432c0d38003008a02cc10f8b83005a3e6c1fa80bb00e604340b2833c80e70444089807282cb000c022806f0166087c0d38b83053e0c3c8c4410d985a37846768df10316357a05dc5b90b6a0f6c0a485c7062a0cc2059c1a70222432c5c181131f360444089826907ea212c039c0a3176101be5c1802d02263e6c0018111008a07b40c1805703462dec05d81e30eba175c2b0868b00de113447d80b3029201cc82091b681670c542c386a880e700945544057805a044c7cd8003022201140f6818307f60fe4226868b07aa1b42016c07703aa074c369816902ce06440c7811303da060c01680730bc608cc14c833c805b060c08987a700ae07540e986d302d606440c78193008a05e401680b3001a0432059c04503aa074c369818f032205ac0bc81131f36) (q (ReplayFast.packedGroup 6 0x97c16142ed912e0b9c632421d813e19d203ec07d11c5060e47d844d04260e0c0c1412182420872175d04703f506f641d8103122d02961ef9195089900f68888e12805f02944774027807a009c017405d82da22147ac81bd0ec50076154800300ba1b0c1e4801c8307159c00041278306049a0c8c18303210ba60c1855285cb060c32640fd830603f20bac18302e90b7e0c1891e84eb060c13a40fb830603ea003c183000d0b5e0c188f881df060c07741a5830606920e7c183039d0b560c18b86859b060c43340ab830602aa165c18309150b1e0c18a7e8583060c18142bb8306139215ac18311490ab60c1857c8547060c15a429f8306199a148c1830ff90a3e0c184a884f7060c39e424783061ee2112c1830cb105ce0c181728443060c2f1420b830617720f3c1830b9507160c186e68053060c014418b84d617042c140c79206031c8248c0a82e308dc4f14169809e05aa0b0cf1d1fe9057e0cb83f8824f02240f880870af90426322884281c71aec2228fb481b700b48c740d381ee049a066c6710eda19e2010c31500410236942800080e707b4335869280430084019c57f218a036a010c3f10986435c7cd8fdf219a0fac007885d07ca107401980030472008405b403389860fac7ef90cd10ba3e6c00783e5083a435c019814f06bd00ce84085c68003000c00089f1031626ec471807313da01f40f58033094e1552019c07313da00040c5827b006622ac6eb40738002062c13d8033030601140f8808d1bae3b9c7f2807310810236000808d1402062c13d88e313e2011449a80cd055a27cc4f789bb01a600cc25389e70a0249aa066c1e703e2011413d89bb139e2cac14782c102be27cc0e2884513ca1304066834513d1034e0f3808d01c610c44f281dd2052152c4e7403393de00044f886b1031626ec4718a01011a0a8c4f981bd139e090c11284cd052a24d457380a702c227ac06981b50fb9000618a8109000227bc50088e3017601dc4f980330f361edc4e7864513ce28bc31f4033805a3c9c27680c5073500062d28033045204244e7893502be238c0f3820b031626ec1b38a01011a0b040008247075a0d744a340018fe63d1404289e513d20334307811b00020be2084c08d0066086410d8a010306090c2d2865b021224d44f3810f009a00548b68867148d032e121835102d23fcc14f87508067023450085a520922794019818b137627bc0658107002a07a44e782c1005a24d4595817113da1ad449181d113e628e44f5417191c6079c1e389e724e227ca065c315011a28043e681830f7211f406589cf04863f1c154855310b9032e1108935011a28043e681830b4a167c82489e5006611f40c589bb11c627bc160829113e6199c0b886b7106e2b0c1028ebb21ae08d44f38951098a217408780cb089a247c0818c748523057c0f385cf019a1ab4322908d0a5a27b442089e884430234500818320922794019847d008a11341af8205046a2e1a0c5c08d0a6e062c0228290831727bc4f886b1126a0aec4e7836513de023454789e50b9e085c500830f0442062c4f942bb94020aec046429193e20234500829111c627b40f5808d042e280403b89f3058e273c517864506950b1e121906b02110a4614882bb848640ba148c93513da27bc471808d1402273c846822113e5054600d8087079e2b740a84221842e0c3c7c1847d044207ec14842ada5c617aa151c8e3000601dc49a830b14020234359831513e20d9c59581e7139e057c4dd82c1038a279415180cd05ee000639380008547000c03b89350616280404686b3062a27c44e789ef0d622cac4dd815f058207144f285cf0c1a39444f5811b13d20a8c0f884c10a0d0a8e03b893513da3e3c4f341c5a0923d14105823b213607120b8c3150d6e000c0c185a502e210f2148c077126a013408789e6851f26ec0de89f0850f0a1c5e1414f884a053a143c34117c106060c08d2884bf36f41de8ba4843b15942c7878a80cb0d4c032419f86222a6209ac135066901ee03d8009033d07262bf81c8842b15fc0824213a19a384a107ce8d022506460c88af705a507ee00a88ae83f32ffc8eb41d981f240e20d9c0031205062636281e9041d06061a08d0682db266c52d89da82630ef46eb40d38486170a067c0f7115e1aac48b405f836605b202bc44d07de206a01dc00304c100ce4f7843111c500be01d8c5e8057000c4b340178006005c35b808d1bae112495c84ab0b05005e04682630006160c95c84ab0d6e18f430b87630d6e18f456180330c2206d42fc802f0056005c15d84188067023435b80ad0ce6112456185a5139200cc0fc8235051210f40d285bf10623b141f08b268067000c35b863d0c2e184401782cf09121c742c140058b1e041411681890afe16040fd866104be0604117805f0536085c10c8057051a1fcc06180bd005200cc01b80f900922a4c90683ef000a0dc488b8d5280671bd46de8ddb110200cc57f87e280af16040c0857f04be292402f8581052a0a8c117857f0aba062410b82190b4a000c0c0804900ae04c4028858880af2cfc6eb920f088a015a02fc5a50312034c2bf85810ab6163c02f8295050e43d4046805d07f20a4400b405f80be034c2c0855d011a012413c80cf059d017e0c0816f01a615742c789c922ba017c7b883051d8a088a02fc0d30aba45742c7855b0b02) (ReplayFast.packedGroup 6 0x1bf4058913d0382002466b8cdb241a12648038cdc833308a411781ab045a085c63180dd049e3a3404c400f801e0064043822082bb18ec13c407d8332173c1e2815d0335000e001807c81a3000c06840a5800602920a7c003029d05b6001816c8313000c0c440578006015a0ddc003037507960018a088363000c0d8402f800600ba050c003014104ae001812a81db000c07641db80061e420ebc00303ad0756001821e839b000c13541ad800609020d5c0030d0106a60018884834f000c24a41a3800610b20cec0030965065e0018592831b000c3b1418b8006160a0c2c0032571060e00188d882ff000c7ac4177800649820bac003120d05ce00186c282cb000c4d54163800623ba0afc00311a90546001892e827321240ba4135813e0a4a05cc0030899027e119809e815f000c0c5409f800608d4062804b10ba062c14581aa80c7023c0a28ec5052a0a640a18015013e026c06c8413115e443411385c700c5012602790cd0002005404780af07f60a6414a8145034e08e4024805300b602e458740af811e02bc14680150002013c866814502d608e41418b7e817300047f280f3004902be027808f208e0004866814504fe028c0388024814700544578e6a80a7051400a81510542027a027cb83000608a42c0804b219a013c14b80530d0204140f9858b07f60fd489986290572412405c40538452012c14b8581219a0fd442580a3048e167c0b4805321ea412426982b50345014e0b483dd0269013e1148581009e4334144808b027218d4318859f00960fec1fa89b300a6069c057867f02d22c3c163829e827307cc8668025000102be027805b805a016a033c2dd015d01860308066823f0b9c697411d96522eca084c18501a903fe5d983bf0776378a05dc0bb125903a61118e6f1f91038e14c808e81b702fc0f040d59b7a3f7c5d240c7879e1b6a032c4c11fb1016e09f86a480430c5401084c500b5008603280750d6e18f400180ad0ce22b0c2248077004205545838ec5164e184c1b580da80cb1adc0568671004213b431e86110c2e11241e3848d08c601946eb837b140e12bc501406580ca10d4071406588c601dc0f08003183e0cec0328a09140e32949108799140a257c4df872d06a641744e94065815202cc7468235018d016e25380650986284400181a511b214dc4a889c500b641ec06a40e3886e000c50f4065886a038403b81e1094e03a427e85310f361bac79580e300ca023a074c43501c201dc0f08003011e28240748a39140903a625384610f361bac3cc872d0d6a307c1a9833b03a2424c07180a701ba3ef4781823b05b60a5411a82331749038e60f833b0d6e274c83a848d13ad038603b81e1183e1adc006892506a6038449a88b3126610d42618939127645f4246893c81c301dc49f40db8a22113206ac9fb143e274447640d1872225443b1816d2572201c7e540cf8d12057a065c3470211002e0ed800a81571444071406b803e058a005c06b001501be58c8ba480bb08640ff4051805a0b5201dc02d0155007600080770076000c02281ed005a0c3c18a8237046608b48978f3b1f6e39ec08e811f00a2007418d82d700ba079428a8244807701dc0378315019615fc0f7800325aa011401680cf01a2031401d40d1829207b401681ad0a7a036c1fb8777221d033e22683ed07be14f421140cb80de0c5409c8003008a07b411682330292032c22680e12092418406286da8197033c1fd406f862a053409c8003008a07b401680d101aa0134012858d045a041418780cb069e23ec1709049015e01bc1c4878307e90356065804501a2000c47d83e501fd034621280cb862a053409c84a700060c3c185802d019603441f883ef004a07cc1c940cb89da0cec0d48197019625cc297879d0f361f143db862f144a28a47a086430a1a286a065c04500a2236406580d911b6113438440d18006105402840cf818a023e0018051801a01441308045124a15bc087808f028a0132047c051062a2324130856f03e2011400088450972023a05fc02d02a9028642b820c80bf00344a988b880a3000c05b890300be05fc55182af00a208a410c809f01421fc413c40a180be000c0bf8051120602dc1578219013e08a4551800d01f648fc05f409f802a00b433b809f01ea05cc166817680bf000c48181d503b60354068805f10ba09dc00a88af170608e473582170461017e001890301b2034406a81db039a00344b382351fbe08bc04480011ace017c050827f04f6033c2b7837b018f122438e40a182a6442c050405f801a000c48180d912ce00046b380b7045e0aac8eb80d105d2022411a814904b628740748153014203b422680c702ca14fc91f826f00bd03a611780031206034417480b70556052412d8a1d1fbe08d406a800d04fe09ec91f819c80a3000c0bf8903016e0abc11781550c6600b400a82190436433407485a504a2060c22b861300a240e40f3827513f9060e05b8003120605fc157822f02aa005407480ad04a2433400082190ace060c02d820d152206944578591031903a60018903016e0abc1178155219a05fc006802d124a18cc10c82291546096491f80e884b3000c13388c90c1a000400684571fca096410f923f22b109d60aa802d002a000c481825100b60ea474d903884a307c413a825104410bbe233827085870b0c694425f8912)))) (q (q (ReplayFast.packedGroup 6 0x131442a831517de003c4cb859f13420e9c4e88085134901ae00884b9095626b44d281f1062a2fbc42c4063809a016e4d180110a56043c05d40119352016c4d68011067602440508357125a0d4c049816c80b7232c02d89af0042267a02dc9a90122004433080a306a224b4031899f1352059435a88cb08720244008866101460d4449684ff067613440df815b03a2269c7fb879b0f6e1e743bd8799134618fc25a86850f7a113c71a807d134100464d4801100b6232c0b28439014e1984051808d008e24b44828063821e268a02dc9a9002202343308315014607d4496805b02ca232c21c834d00c6389c577808307c237ca02dc0111352023418a80910cc2028c30b81290502016a008c011135226bc60f89ad02da01dc496833f012500464d488cb02ca02444d78c1f135a268c25b84610f3a1f140368997061e004404f805e802326a460f89ad134612dc04888cb02ca11843ce87c500da265c00880c1061e00dc14c824b040e01ac0c882a2814b005408a40a3935e05b4051815f119a268c2198bec814705944d184fb1e4e1e6c3db816d0c8a43a431f4019846611da008c0110032092424040a1811a26ba049d1f913450236465808d135902460068954811b0594048879d0f8a0232048d22f08c10236917808d0d5e1894317860d0c160c2c0c681850bde07b401681b8811b02344c48150811b0d3427f81eb0a5605fc0b284391e4e05843ce86850f8a42644ef406382ca02444d3405f95ea017600389e280a717340da80928097375c003804c8057023c7ef90cd005620c4025404f85da375a025c1ab03de435c01590cd0afe3f7c025804f22be0b4a025c1ef21ae00ac8668fdf0096013e52180008097435c08589988057435c01540338b160482015cfdf006600ac11c4033811e042c866857f1fbe08cc31d8295053207bc0d58177009e00cc096832900ba014c025405d9fbe433408582330c76023c14c81ef0356013c0198215052a15fc0968329027a03ac1ae4053814a02847fe404f8afe18ec0bb81ab03de08cc047810b05320a548668fdf006a0d4c02580a5014200e2025c545011900ce09581a70a76150c0468901124d00ae866857f1fbe0e0c006858f045a08a40e4804b0722483c81580710066129c86386350216014c25f827913c63a7c15f833b009e00ac0ea8001016e0f0462780b501f604dc3a780dd208a017c112872d1e06230a027c57f039200cc74f8011045a08a486682790216163c0278999017e03c42e3404b845a43347ef804b02aa014e11681c90afe0fac0d283ed0452163c866814704f20a544cc80bf02f6171a027c10b0529012e11682290706030c2bf822d039200cc866822904f2278c025810b001a0a540ea803512c20d8a025c58f0642040405f81970b8d00ce1168032809301241718d07077a2df2024cbb3077a379a022d073250d00a62c48a48800f023c0a28029002a00b40a1827f1d3643340248045042e08640298007052a0fbc0d5800507c63a3415d81df02ae2d5a022c02902860124212827f027e00b40a28015020e07340228295014e001c00281a9120a060c22286a4800f00a40a18293052a012400a802d1d361694003805702d60b1a022c02904fe050c09f81330d5600e402280a300ba39aa022c32712920c843548f35001100e612e8ffd17aa171c0a44029828a023c0148045045200a401a800121ae005408a80f5098a165c74d804b046a4694027803903e6018c0c4853f088a0dbc1fc88750c8e25b2014c01504520514064802d027e186408a80f50b2e3a6c0f08169009608d400a84a7234a433402784250172103416380d908220fe40c1818b039a13b4298879b0dd63cac0b680fb204e00a426340c9846a46947ff40078c62001c07d835c8053035c16580f90051018e29c80628187084c1af4061806a01141ae836306460c8405e80c302d607c40e281e300c20364057406183e207140f180c9019a151c1488061045606ea066c4a7021613042338835061e1f5c0f2402f983e0cec0b188eb11ce1ad45d08f768007000c607802e818f095c68340bf85ca16ec11280e4815702e40ba835e8137026c10e409d8912376a04bc11f1bb5024e13881171ed5024621c90b080db0c342e8405b806e016c14c4065848600da02dc207040a07f201ec03d029a0a9201ac511006900de09a8296806b19e404986bb1fb200dc04b80450ce2460404880ab006a016c1fc8407055602ba02dc87509c202743284037a152024c22280350d763f6403286712302024401b83f910ea13845dc8011003e027433b883f00da062a01bc0450d76024c05890a9088a033433891811fb2101c01b80c3013e0aac02d827881633dc43ef4093808a0694002803680db19c42fd883480d307740d140638286012201cc4c50209007600e80be806f1aec5924009800208a411781c9029206ac1168009042e023c0498023833e0a52004c229035600241678999011d002611682290356163c4bb822f004600040e4814904f208fc00a80090446166400d806d00d209f4161808f027e19dc14a8327018d00260008229045e07240ac80390356085c14d822d03322e940b780dd1bb625dc00482bd0bda02c401b8dbd04f20ef41618589200e483c20880cf088a018a01bc2d11d1a00da058c20f06bd00265d280dd0002003438c87150dc6) (ReplayFast.packedGroup 6 0xc01180c906ae038401081e1147200ba011c09d098a02542538995009a03d4087804701b10036006805d208e00dc07c802313c500362d2859f0056003411c80b501e61d04038920f0c2601e4261818f2072098c8b980e9124e0c9419080912496082c129400d801a008e0118087005604ec097805704f6033404e400d804600ac00680e6804708bc015827f0986008c07340f98b4a167c11c80b501e61d0403c8abd01f102d6015808d000e09a405a406d974a04c4036406583e23f94349400f80ca003a01cc29b007103a614d80e8815f0a6c057400d801a060207dc00d19c903e614d819081ef07e400740f5853605b200bc29b002d03b6076800e81e30a6c18840eb8f2e003a073c29b1031039614d85a081c707a400740df88fa003a06cc29b0399035e14d81ac819f003457540cd801a1c72065c7f3001d032614d81a88187245c00740c191be003a045c08b001d02fe0068270817700341d940b7853626d205ac00d241902ce14d819c8153458400740a78a6e003a052c951001d028e824800e81430a6c0c6409d8536062a04bc29b0309025614d818281270a6c0bf4091801a46d2046c00d242d0226006834e810b00343834083a05a003a040c713001d01f6154800e80f7003465f406f801a3362036c00d19ad019e0068ce080b70a840074055801a34a2029c00d1a59012e0068b7c80870034697403f8536097201ec5e5001d00c60068d10805300346834027801a33da011c00d05de09e200cc84d023a0ef423b400d8402003400c802b004e014c02e80290efe008c16e89c08047008c6c182e31af9009e00c802b001a008c02182010912172413c806f018e012c00385f706f6447401e40198046010c1008031005608b4013884d023a17340ac8d41038200fc00380590e02006436c83bd010100c6006802b00b6001c03380550062388c3bf8e5c80ab010c5e19117223a02ca018c0670056080402d8159000e003401882030e021d0c02a877f222e136c72683ef1de603e42d8405580ce016c4a4802b045a01541f783e9047a084a02ac0070402387400681590062080c380876f1292388403680550376003c6a2829d1ad9015610980550bda110a036c03104061bfc3d886fb1d562524073821307c61dd42e282b71c1a1e8c6b640678056080402d8159000e00340218b4f04061c043a1806d18b62f9c7118adf00ce010c5f380dd0efe221c72683e11c85019e036804300ce2f9a036c05b0056001c00a804300da2f0c5ae8395016603e40b3406d801a00ac02d8007040205640218b4f04061c0437186d900f61dfc0368c5480f7010c5a782030e021b8c36c807a80cf00ac006820102b2010c5a782030e021b8c36c80670efe01ee61e806d81ba01ea033c05b0056001c00a820102b2003470e8c551cb6445c06e8119038638ca02dc0230d79014e0218bb305c62e9201ec0230086080411f809d04be0de406340298046375c17182d91b0d009e03380238056016c014829b004608b401380f7007a0054183403d806e090c187905a804f08040ac800d0086009c08b820317661bec3828d4100b2084417880530079016e10080230052010c11c8219042e278c4a380f705d6005405b8138805300a4011805b03260804187805280b700a402d91c1062a06aa02dc023007b003488b862a805300a40118201080206ca014c2010046278c07b80a48047064c011803d005200040068043222e0a1c04a83bb07de09ca014c001040200a402d8023007a08b4047828d00aa0fbc04a81bb0315015670983bf075500f604780010052008c14680c5007a0fbc03080b91e8a02ba01ec029008608040118b17051a03140068055222e02bc0de87f30079015600682010052056402d8e1301ce08b41538d44805300a4006888122f100a68bc8023001a00a41f782e700aa3762014d1790086080404c83bb06bd008e011802900da08b400682010362211c054911680db00a410080638c7606ac11681b1064209341674023840200a40ac805b03821bec3828063045a351402c822d000206c41908847034202a40c590490f9a075c0118e13035602e42898035124d018e100802902b2016c0e086fb0e0a18ec11681490356351402c802383620c840d082cf05e2008c14d821080b7010c5e140298052010c0aa402984020b9c04b8dbd184e0a140218201072a00a44088f428087016c02182010b9a0504735405b80b6018c22a806b810e07ea031c0430402038a02dc043040205c2021c02b046e080402d812f0276023c02b80070086021c13d800d040212240db80c680b7010c10082788087016c021816a80b7003403a820102b20b9c04b804d01aa023c02a92271bb21c0437f87430f62016c14683ef1ab60d7c2f682b280b726646138ec90e223cf202bc455035d004602b8298801f268c4cf805b002200d44d781650a5601ac03689ad001e269453387c90f861d543be87b7017614047b480cb0906269c0b6844f2211003e008852b001e05e405d400f82ca01b44d68011006a01ac03188cb086e016c4d7892d0a021304091800f06161de47268187089e111406f400f8246004426081f102ca232c21b805b006a26bc356800f1fca01d4044807d0f921894303860d243a3cfc4cb87c103ee0a3c07e407d8e6e1df41e184830722113c24f406d80d600440b288cb03e2)) (q (ReplayFast.packedGroup 5 0x4dc0da853f0c510036001800b040e04142c5802b000207cc11481ab046a0a24040858908b2035a005c00b00560034007800106be013c1dc917a801f002c015823701220002006c00b0056000c0068237045a0004042858d020a003c0448392801f0004015800f0022000c042858d020a0a340658089019d00460318298801f3ce45a58e04801b002c015835f0002003404c83bb22f50036015800b06be000c11789e303560524007828d0082006c00082790146030c00680aa801f0d7c13c8a99052a266400f8103007e02fc0518068801b040c05f81dc8017002c1f7800d0cf2004400780c90086014c33280268023000c00685cd002206ac2a2400d8056002c0068011045a0fbc0008017003703140574017851a028c06580b900c22bc2009c05906850046006800b0006076c11c89e30ab20a3400080b502fa032c0ca80ae801b002c00181ab046e09e44f180c507de0f8c1468011017a031411b89e304f200ac00183531f4a0ba408182c5017e0032008c2cf015e020a006c26516ae019a005c003001a0a5414c8149035600ac008822d00260004164808d1532211c00f801b001602dc0544013801a00441168001094e0c2c001829505320524015806315e216341048045061e052c328888d01a2095407280a3017100460018009047100360068237000605240d58279052a266454c82cf024a03c4075912e801b08dc001822f0356278c13c829513322a6404d8039059e004c00d80f701da02c401d89268007000418a8003002243340038dd7001a08d404f8ba5167e3ccc03283bd153e306c6dd80b908120ff41368db08023000c0088dd7106201d411a80d502120ebc03780e701ed0046001804d098600ac07d82351eca21742c480a500e6039c08780d88007000c053800d046a081c10290d70452037c05180e300a2053c00880070042416c58380b900fa0a2473e4011814608d40aa885d098a130c03e80b9014a072c03f400d8006003400a8007005a004411c80b5019603cc0ec80c08023169401580f7045e02ec05180e3002202e401a835c801b16940158003014e0034418815301ee08bc05d80df0146049c05c400d898a017431a815d0eda02ac01e81368007003411a809f040e081486b859f0452000c0778297002e20c400e8021960e07c430c401d846a03bc00b80ad020e2c1c7998c1f1182036c00e902304920cdc19a924b05be40e41c880950312028406c80c9012e2ecc07f8ea1095e183c08d80dd091e058a00ec6c501fe025406c80c9124603d200bc007015d000e00690d7046a000c4188003046a007400b8235015a3ccc0b4896a8007129c00384c5012a) (q (ReplayFast.packedGroup 4 0x28c212830b00ee0c3c04980d9012a45dc050400d8056002c003801500060034007823503e60bcc59f816b038d003e006802b0016001c0088012801b00240018005029206ac015800b000e00541a9915d001a08d4103828903e60b0404580d7167d0036004800b000606ac1a9915d000a00ac00382c3018e003400740098016001c0018009002e08d401581f3046600640008b3f038e0bca00cc003002e081c08282330356002401b800b002a00cc0e78e8c802f002400580070006000401581ab0022004c8e080188027017c024806c8023411c005814100d639aa004c00904520042004c0090016001c00a8003002208d410382890116000401581050b16415c5fb800301650046004800b000e00540158001011a050409780870276015c45782c3018e003e1d780308013000c0f9800f0002002c0038003002200ac004822d012225249088283131e034c0868172802301c40038015028204bc09d8057115e09ec15682830562016a007c00303e6002c000800d0282001c015807b008600a402a8013009500360058007002a000c11c812f005606ac872802d02763a3406382c303a60ee4089400b801608cc005823502aa002c119800b046a000c01581f300020094001800b040e04142c5817703e606ac102800d006e0444019832f039e) (ReplayFast.packedGroup 0 0x8f0002000c0048005006a00ac005800d0466001c0a080910172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33644 : (runProg 6 (evenMask 217) (s33644,get4 s33644 0) p33644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h58 h72 h76 h84 h88 h90 h96 h100 h102 h106 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4138,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R (R Z5731 u32 32) u96 96),Z864,Z864⟩,⟨Z1989,Z6910,Z1989,Z1989⟩,⟨(R u113 Z2956 113),Z7736,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4545 u32 32) u96 96),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1093,Z6012,Z1093,Z1093⟩,⟨(R Z2157 u58 58),Z7113,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4876 u72 72) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R Z6528 u118 118),Z1388,Z1388⟩,⟨Z2367,Z7252,Z2367,Z2367⟩,Z3495⟩,⟨⟨Z691,(R Z5402 u106 106),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6777 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R (R Z7577 u58 58) u122 122),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4188,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,(R (R Z5748 u32 32) u96 96),Z960,Z960⟩,⟨Z2028,Z6977,Z2028,Z2028⟩,⟨(R u127 Z3063 127),(R (R Z7765 u58 58) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4674,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,Z6126,Z1167,Z1167⟩,⟨Z2238,(R Z7150 u118 118),Z2238,Z2238⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4900 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,(R (R Z6626 u58 58) u122 122),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7277 u58 58) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3566⟩,⟨⟨Z713,(R (R Z5456 u32 32) u96 96),Z713,Z713⟩,⟨Z1810,Z6824,Z1810,Z1810⟩,⟨(R u116 Z2684 116),Z7633,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4426 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1048,(R Z5779 u100 100),Z1048,Z1048⟩,⟨(R Z2054 u38 38),Z7004,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z3125 63),(R (R Z7814 u58 58) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4793 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1236 26),(R (R Z6291 u58 58) u122 122),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u76 Z2275 76),Z7190,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u76 Z605 76),(R (R Z5145 u32 32) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u26 Z1507 26),(R (R (R Z6710 u58 58) u118 118) u122 122),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2498,(R (R Z7352 u58 58) u122 122),Z2498,Z2498⟩,Z3637⟩,⟨⟨(R u15 Z734 15),(R (R Z5602 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1839 u52 52),(R Z6846 u118 118),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2755,(R Z7658 u118 118),Z2755,Z2755⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4502,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1077 24),(R Z5843 u106 106),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2128,Z7046,Z2128,Z2128⟩,Z3177⟩,⟨⟨(R u24 Z367 24),(R Z4846 u72 72),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u26 Z1296 26),(R (R Z6448 u58 58) u122 122),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2341,Z7234,Z2341,Z2341⟩,Z3375⟩,⟨⟨(R u15 Z622 15),(R (R Z5367 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1551 u90 90),Z6738,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2529 113),(R Z7442 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3680⟩,⟨⟨(R u79 Z755 79),Z5699,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1952 102),(R (R Z6877 u58 58) u122 122),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2849 127),Z7690,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4148 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5735 u32 32) u96 96) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2004,(R (R Z6916 u58 58) u122 122),Z2004,Z2004⟩,⟨(R u63 Z3019 63),Z7743,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4550 u32 32) u96 96),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1107,(R (R Z6028 u58 58) u122 122),Z1107,Z1107⟩,⟨Z2209,(R Z7126 u118 118),Z2209,Z2209⟩,(R u63 Z3247 63)⟩,⟨⟨(R u26 Z465 26),(R Z4880 u72 72),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1393,Z6548,Z1393,Z1393⟩,⟨Z2378,Z7258,Z2378,Z2378⟩,Z3517⟩,⟨⟨Z695,Z5406,Z695,Z695⟩,⟨(R Z1734 u38 38),Z6786,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z7587 u58 58) u122 122),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4272 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5752 u32 32) u96 96),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2036,Z6982,Z2036,Z2036⟩,⟨(R Z3094 u58 58),Z7778,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z249,Z4698,Z249,Z249⟩,⟨(R Z1176 u88 88),(R (R Z6168 u58 58) u122 122),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2243,(R (R Z7157 u58 58) u122 122),Z2243,Z2243⟩,Z3264⟩,⟨⟨(R u79 Z555 79),Z5084,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,(R (R Z6651 u58 58) u122 122),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7286 u58 58) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3578⟩,⟨⟨Z717,(R (R Z5460 u32 32) u96 96),Z717,Z717⟩,⟨(R Z1815 u100 100),Z6830,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z7639,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4442 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1057,(R Z5818 u106 106),Z1057,Z1057⟩,⟨Z2064,Z7017,Z2064,Z2064⟩,⟨(R u63 Z3139 63),Z7823,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z300,(R Z4797 u72 72),Z300,Z300⟩,⟨Z1277,Z6306,Z1277,Z1277⟩,⟨Z2295,Z7195,Z2295,Z2295⟩,Z3321⟩,⟨⟨(R u76 Z609 76),(R Z5174 u106 106),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u26 Z1517 26),Z6714,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2503,(R (R Z7382 u58 58) u122 122),Z2503,Z2503⟩,Z3645⟩,⟨⟨(R u79 Z742 79),(R (R Z5606 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,(R Z6854 u118 118),Z1886,Z1886⟩,⟨(R Z2778 u38 38),Z7668,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4522 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1081,(R Z5849 u106 106),Z1081,Z1081⟩,⟨(R Z2134 u106 106),(R Z7051 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R Z3200 u58 58)⟩,⟨⟨(R u24 Z373 24),(R (R (R Z4853 u32 32) u72 72) u96 96),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R u26 Z1305 26),(R Z6486 u118 118),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2345,Z7239,Z2345,Z2345⟩,Z3451⟩,⟨⟨(R u79 Z647 79),(R (R Z5371 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6749,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z7448,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3686⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1959 102),Z6884,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2859,Z7698,Z2859,Z2859⟩,(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R (R Z5739 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2010,Z6934,Z2010,Z2010⟩,⟨(R u127 Z3045 127),(R Z7752 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4622 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1123 u88 88),Z6064,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2217,Z7133,Z2217,Z2217⟩,(R u127 Z3251 127)⟩,⟨⟨(R u76 Z486 76),(R (R Z4886 u72 72) u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u84 Z1429 84),(R (R Z6566 u58 58) u122 122),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u102 Z2388 102),(R (R Z7264 u58 58) u122 122),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3538⟩,⟨⟨Z703,Z5412,Z703,Z703⟩,⟨Z1765,Z6808,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z7600,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4286 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),(R Z5765 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2040,Z6988,Z2040,Z2040⟩,⟨(R u116 Z3105 116),(R Z7785 u118 118),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4756 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1181,(R Z6226 u118 118),Z1181,Z1181⟩,⟨Z2248,(R Z7168 u118 118),Z2248,Z2248⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z594 76),(R (R Z5116 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1494,(R (R Z6671 u58 58) u122 122),Z1494,Z1494⟩,⟨Z2476,Z7296,Z2476,Z2476⟩,Z3593⟩,⟨⟨Z721,Z5484,Z721,Z721⟩,⟨Z1822,(R Z6837 u118 118),Z1822,Z1822⟩,⟨(R u49 Z2707 49),Z7644,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4470 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1065,Z5824,Z1065,Z1065⟩,⟨Z2084,(R (R Z7026 u58 58) u122 122),Z2084,Z2084⟩,⟨(R u127 Z3153 127),(R (R (R Z7832 u58 58) u118 118) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4808 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),(R (R Z6346 u58 58) u122 122),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2318,Z7222,Z2318,Z2318⟩,Z3327⟩,⟨⟨(R u76 Z613 76),Z5189,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1534,Z6722,Z1534,Z1534⟩,⟨(R u49 Z2513 49),(R (R Z7422 u58 58) u122 122),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3654⟩,⟨⟨(R u79 Z746 79),(R (R Z5655 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1899 102),(R (R Z6862 u58 58) u122 122),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),(R (R Z7677 u58 58) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4530 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1085,Z5868,Z1085,Z1085⟩,⟨Z2140,(R (R Z7067 u58 58) u122 122),Z2140,Z2140⟩,(R (R Z3224 u118 118) u122 122)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4857 u32 32) u72 72) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z6496,Z1341,Z1341⟩,⟨Z2351,Z7243,Z2351,Z2351⟩,Z3458⟩,⟨⟨(R u79 Z658 79),(R Z5379 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,Z6755,Z1659,Z1659⟩,⟨(R u113 Z2538 113),(R Z7459 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3696⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1968 102),Z6897,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u116 Z2891 116),(R Z7716 u118 118),(R u116 Z2891 116),(R u116 Z2891 116)⟩,(R (R (R Z4008 u32 32) u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4172,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z949 84),(R (R Z5743 u32 32) u96 96),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2022,Z6971,Z2022,Z2022⟩,⟨(R u127 Z3056 127),Z7759,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4650 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z6100 u58 58) u122 122),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2224,(R Z7143 u118 118),Z2224,Z2224⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z524 15),(R Z4895 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1468,(R (R Z6598 u58 58) u122 122),Z1468,Z1468⟩,⟨(R Z2397 u106 106),(R (R Z7271 u58 58) u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3550⟩,⟨⟨Z708,Z5439,Z708,Z708⟩,⟨Z1783,Z6818,Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R (R Z7622 u58 58) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4312,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5772 u100 100) u106 106),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2050,Z6996,Z2050,Z2050⟩,⟨Z3116,(R (R Z7793 u58 58) u122 122),Z3116,Z3116⟩⟩,⟨⟨Z281,(R Z4787 u72 72),Z281,Z281⟩,⟨(R u24 Z1198 24),Z6252,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2256,Z7181,Z2256,Z2256⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z601 76),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1499,(R (R Z6688 u58 58) u122 122),Z1499,Z1499⟩,⟨Z2491,Z7338,Z2491,Z2491⟩,Z3620⟩,⟨⟨(R u15 Z727 15),(R (R Z5587 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1829,Z6841,Z1829,Z1829⟩,⟨(R u113 Z2743 113),Z7648,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4482,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1072,Z5832,Z1072,Z1072⟩,⟨Z2108,(R (R Z7033 u58 58) u122 122),Z2108,Z2108⟩,⟨(R u127 Z3164 127),(R (R (R Z7842 u58 58) u118 118) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4832 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1290 26),Z6406,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2329,Z7229,Z2329,Z2329⟩,Z3357⟩,⟨⟨(R u76 Z617 76),(R (R Z5352 u32 32) u96 96),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6727,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2525 113),(R Z7432 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3665⟩,⟨⟨(R u79 Z750 79),(R (R Z5659 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1906 102),(R Z6867 u118 118),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2840 127),(R (R Z7684 u58 58) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3880⟩⟩,⟨⟨⟨Z154,(R (R Z4538 u32 32) u96 96),Z154,Z154⟩,⟨(R u24 Z1089 24),Z5982,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2147,Z7107,Z2147,Z2147⟩,(R (R Z3228 u118 118) u122 122)⟩,⟨⟨(R u65 Z441 65),(R (R Z4863 u72 72) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1367,Z6512,Z1367,Z1367⟩,⟨Z2358,Z7248,Z2358,Z2358⟩,Z3467⟩,⟨⟨Z671,(R Z5397 u106 106),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6760,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R (R Z7482 u58 58) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5727 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6905,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u49 Z2932 49),(R (R Z7726 u58 58) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4140,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5732 u32 32) u96 96) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1998,Z6912,Z1998,Z1998⟩,⟨(R u113 Z2958 113),Z7737,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4546 u32 32) u96 96),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1094,(R Z6024 u118 118),Z1094,Z1094⟩,⟨(R Z2159 u58 58),Z7114,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z452 65),(R Z4877 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R (R Z6530 u58 58) u122 122),Z1389,Z1389⟩,⟨(R Z2370 u38 38),Z7253,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3496⟩,⟨⟨Z692,Z5403,Z692,Z692⟩,⟨Z1712,(R (R Z6778 u58 58) u122 122),Z1712,Z1712⟩,⟨(R u113 Z2577 113),Z7578,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4262,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R (R Z5749 u32 32) u96 96),Z969,Z969⟩,⟨Z2029,Z6978,Z2029,Z2029⟩,⟨Z3068,(R (R (R Z7768 u58 58) u118 118) u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z239 65),Z4680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,Z6128,Z1168,Z1168⟩,⟨Z2240,(R (R Z7151 u58 58) u122 122),Z2240,Z2240⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4902 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,(R (R Z6627 u58 58) u122 122),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7279,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3572⟩,⟨⟨Z714,(R (R (R Z5457 u32 32) u96 96) u106 106),Z714,Z714⟩,⟨(R Z1812 u100 100),(R Z6827 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 (R u84 Z2686 84) 116),Z7634,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4428 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1051,(R Z5783 u100 100),Z1051,Z1051⟩,⟨(R Z2056 u38 38),(R Z7007 u118 118),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u63 Z3127 63),(R (R (R Z7817 u58 58) u118 118) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4794 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1238 26),(R (R Z6292 u58 58) u122 122),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u76 Z2278 76),Z7191,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u76 Z606 76),(R (R Z5146 u32 32) u96 96),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1508,(R (R (R Z6711 u58 58) u118 118) u122 122),Z1508,Z1508⟩,⟨Z2499,Z7357,Z2499,Z2499⟩,Z3639⟩,⟨⟨(R u15 Z735 15),(R (R Z5603 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1843 u52 52),(R (R Z6847 u58 58) u122 122),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2768,(R (R Z7659 u58 58) u122 122),Z2768,Z2768⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4510,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1078 24),(R Z5846 u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2130 u106 106),Z7047,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3186⟩,⟨⟨(R u24 Z369 24),(R (R (R (R Z4849 u32 32) u72 72) u96 96) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1299 26),Z6450,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2342,(R Z7236 u118 118),Z2342,Z2342⟩,Z3378⟩,⟨⟨(R u15 Z634 15),(R (R Z5368 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6744,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R (R Z7443 u58 58) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3682⟩,⟨⟨(R u79 Z757 79),Z5700,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1954 102),(R Z6879 u118 118),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2850 127),Z7692,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4150 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R (R Z5736 u32 32) u96 96) u106 106),Z917,Z917⟩,⟨Z2006,Z6921,Z2006,Z2006⟩,⟨(R u63 Z3024 63),Z7744,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z194,(R (R Z4552 u32 32) u96 96),Z194,Z194⟩,⟨Z1108,Z6050,Z1108,Z1108⟩,⟨Z2210,(R (R Z7127 u58 58) u122 122),Z2210,Z2210⟩,(R u127 Z3248 127)⟩,⟨⟨(R u26 Z476 26),(R Z4881 u72 72),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1394,Z6552,Z1394,Z1394⟩,⟨(R u102 Z2382 102),Z7260,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3519⟩,⟨⟨Z696,Z5408,Z696,Z696⟩,⟨(R Z1735 u38 38),(R Z6791 u118 118),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7588,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3726⟩⟩,⟨⟨⟨Z35,(R Z4274 u100 100),Z35,Z35⟩,⟨(R u84 Z1004 84),(R (R Z5761 u100 100) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2037,Z6983,Z2037,Z2037⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7780 u118 118),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z258,Z4706,Z258,Z258⟩,⟨(R Z1177 u88 88),Z6174,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2244,(R (R Z7162 u58 58) u122 122),Z2244,Z2244⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z556 79),Z5087,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1483,(R (R Z6652 u58 58) u122 122),Z1483,Z1483⟩,⟨Z2454,(R Z7288 u118 118),Z2454,Z2454⟩,Z3579⟩,⟨⟨Z718,(R (R Z5461 u32 32) u96 96),Z718,Z718⟩,⟨Z1817,Z6832,Z1817,Z1817⟩,⟨Z2700,(R Z7641 u118 118),Z2700,Z2700⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4450,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,(R Z5819 u106 106),Z1058,Z1058⟩,⟨(R u102 Z2070 102),Z7018,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z3140 63),(R Z7825 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4802 u32 32) u72 72) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z6318,Z1280,Z1280⟩,⟨Z2300,Z7197,Z2300,Z2300⟩,Z3324⟩,⟨⟨(R u76 Z610 76),(R Z5177 u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u26 Z1518 26),Z6719,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2504,(R Z7390 u118 118),Z2504,Z2504⟩,Z3649⟩,⟨⟨(R u79 Z743 79),(R (R Z5607 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),(R (R Z6855 u58 58) u122 122),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),(R Z7671 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4524 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1082,Z5858,Z1082,Z1082⟩,⟨Z2135,(R (R Z7052 u58 58) u122 122),Z2135,Z2135⟩,Z3201⟩,⟨⟨Z375,(R (R (R Z4854 u32 32) u72 72) u96 96),Z375,Z375⟩,⟨(R (R u26 Z1311 26) u58 58),(R (R Z6490 u58 58) u122 122),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2347,Z7240,Z2347,Z2347⟩,Z3452⟩,⟨⟨(R u79 Z648 79),(R (R Z5372 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6752,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R Z7451 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3690⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1961 102),Z6889,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u24 Z2874 24),Z7700,(R u24 Z2874 24),(R u24 Z2874 24)⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4166,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R (R Z5740 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2013,Z6935,Z2013,Z2013⟩,⟨(R u127 Z3049 127),(R (R Z7753 u58 58) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4626,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6080,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2218,(R (R Z7136 u58 58) u122 122),Z2218,Z2218⟩,(R u127 Z3252 127)⟩,⟨⟨(R u76 Z496 76),(R (R Z4888 u72 72) u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1430 76),(R (R Z6567 u58 58) u122 122),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2389 102),Z7265,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3545⟩,⟨⟨Z704,Z5414,Z704,Z704⟩,⟨Z1770,Z6809,Z1770,Z1770⟩,⟨(R u113 Z2633 113),(R (R Z7604 u58 58) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4290,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5766 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2047,(R Z6990 u118 118),Z2047,Z2047⟩,⟨(R u116 Z3106 116),(R Z7789 u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z271 u38 38),(R (R (R Z4757 u32 32) u72 72) u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1185 24),(R (R Z6230 u58 58) u122 122),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2250,(R (R Z7169 u58 58) u122 122),Z2250,Z2250⟩,(R u63 Z3270 63)⟩,⟨⟨(R u76 Z595 76),(R (R Z5127 u32 32) u96 96),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1495,(R (R Z6672 u58 58) u122 122),Z1495,Z1495⟩,⟨Z2477,(R (R Z7331 u58 58) u122 122),Z2477,Z2477⟩,Z3595⟩,⟨⟨Z722,Z5486,Z722,Z722⟩,⟨Z1823,(R (R Z6838 u58 58) u122 122),Z1823,Z1823⟩,⟨(R u49 Z2719 49),Z7645,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4471 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1069,Z5825,Z1069,Z1069⟩,⟨Z2096,(R Z7029 u118 118),Z2096,Z2096⟩,⟨(R u127 Z3154 127),(R (R Z7836 u58 58) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4809 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R (R Z6347 u58 58) u122 122),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2326,(R (R Z7226 u58 58) u122 122),Z2326,Z2326⟩,Z3351⟩,⟨⟨(R u76 Z614 76),Z5315,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1535,Z6723,Z1535,Z1535⟩,⟨(R u49 Z2514 49),Z7424,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3656⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5656 u32 32) u96 96) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1900 102),Z6863,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2826 63),Z7678,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3875⟩⟩,⟨⟨⟨Z139,(R (R Z4532 u32 32) u96 96),Z139,Z139⟩,⟨Z1086,Z5956,Z1086,Z1086⟩,⟨Z2141,(R (R Z7081 u58 58) u122 122),Z2141,Z2141⟩,(R (R Z3225 u118 118) u122 122)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z6500,Z1343,Z1343⟩,⟨Z2352,Z7244,Z2352,Z2352⟩,Z3460⟩,⟨⟨(R u79 Z659 79),Z5392,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6756,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R Z7472 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5716 u32 32) u96 96) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6899 u118 118),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u116 Z2902 116),(R (R Z7717 u58 58) u122 122),(R u116 Z2902 116),(R u116 Z2902 116)⟩,(R (R Z4010 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4176,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),(R (R Z5745 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2024,Z6972,Z2024,Z2024⟩,⟨(R u127 Z3057 127),(R Z7761 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4654 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z6118,Z1129,Z1129⟩,⟨Z2229,(R (R Z7144 u58 58) u122 122),Z2229,Z2229⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z531 15),(R Z4897 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,(R (R Z6599 u58 58) u122 122),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7273,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3551⟩,⟨⟨Z709,(R (R Z5443 u32 32) u96 96),Z709,Z709⟩,⟨Z1787,Z6819,Z1787,Z1787⟩,⟨(R u116 Z2678 116),(R (R Z7626 u58 58) u122 122),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4326 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5774 u100 100),Z1023,Z1023⟩,⟨(R Z2051 u38 38),(R Z6999 u118 118),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u116 Z3117 116),(R (R (R Z7796 u58 58) u118 118) u122 122),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4788 u32 32) u72 72) u96 96),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R u24 (R Z1204 u20 20) 24) u32 32),(R Z6288 u118 118),(R (R u24 (R Z1204 u20 20) 24) u32 32),(R (R u24 (R Z1204 u20 20) 24) u32 32)⟩,⟨Z2259,Z7183,Z2259,Z2259⟩,(R u127 Z3293 127)⟩,⟨⟨(R u76 Z602 76),(R (R Z5142 u32 32) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1500,(R (R Z6698 u58 58) u122 122),Z1500,Z1500⟩,⟨Z2492,(R (R Z7342 u58 58) u122 122),Z2492,Z2492⟩,Z3632⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1831,Z6842,Z1831,Z1831⟩,⟨(R u113 Z2744 113),(R Z7650 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4486 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1074,Z5834,Z1074,Z1074⟩,⟨Z2121,(R (R (R Z7036 u58 58) u118 118) u122 122),Z2121,Z2121⟩,⟨(R u127 Z3165 127),(R (R Z7845 u58 58) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4834 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1291 26),(R Z6442 u118 118),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2338,Z7230,Z2338,Z2338⟩,Z3359⟩,⟨⟨Z618,(R (R (R Z5363 u32 32) u96 96) u100 100),Z618,Z618⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6729 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),(R (R Z7433 u58 58) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3666⟩,⟨⟨(R u79 Z751 79),(R (R Z5660 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1907 102),(R (R Z6868 u58 58) u122 122),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z7687 u58 58) u118 118) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4540 u32 32) u96 96),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u24 Z1090 24),Z5986,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2149,Z7108,Z2149,Z2149⟩,(R (R Z3229 u118 118) u122 122)⟩,⟨⟨(R u65 Z446 65),(R (R Z4864 u72 72) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z6516,Z1369,Z1369⟩,⟨Z2360,Z7249,Z2360,Z2360⟩,Z3488⟩,⟨⟨Z688,(R Z5398 u106 106),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6762 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),(R (R (R Z7488 u58 58) u118 118) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5728 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6906,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u113 Z2952 113),(R (R Z7729 u58 58) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4030 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4142,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5733 u32 32) u96 96) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2001,Z6913,Z2001,Z2001⟩,⟨(R Z2961 u122 122),(R Z7739 u118 118),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4547 u32 32) u96 96),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1095,(R (R Z6026 u58 58) u122 122),Z1095,Z1095⟩,⟨Z2189,(R Z7116 u118 118),Z2189,Z2189⟩,(R u63 Z3237 63)⟩,⟨⟨Z455,(R Z4878 u72 72),Z455,Z455⟩,⟨Z1390,(R (R Z6531 u58 58) u122 122),Z1390,Z1390⟩,⟨(R u102 Z2376 102),(R Z7255 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3498⟩,⟨⟨Z693,Z5404,Z693,Z693⟩,⟨Z1726,Z6781,Z1726,Z1726⟩,⟨Z2594,Z7581,Z2594,Z2594⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),(R (R Z5750 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2030,(R Z6980 u118 118),Z2030,Z2030⟩,⟨(R (R Z3092 u52 52) u58 58),(R (R Z7775 u58 58) u122 122),(R (R Z3092 u52 52) u58 58),(R (R Z3092 u52 52) u58 58)⟩⟩,⟨⟨Z244,Z4682,Z244,Z244⟩,⟨Z1171,(R (R Z6166 u58 58) u122 122),Z1171,Z1171⟩,⟨Z2241,Z7154,Z2241,Z2241⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5077 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R (R Z6628 u58 58) u122 122),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7282 u58 58) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3574⟩,⟨⟨Z715,(R (R Z5458 u32 32) u96 96),Z715,Z715⟩,⟨(R Z1813 u100 100),(R (R Z6828 u58 58) u122 122),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R u84 Z2688 84) 116),Z7636,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4430 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1052,(R Z5784 u100 100),Z1052,Z1052⟩,⟨(R u102 Z2058 102),(R (R Z7008 u58 58) u122 122),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z3128 63),Z7819,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4795 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1273,Z6298,Z1273,Z1273⟩,⟨(R u76 Z2287 76),Z7192,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3317⟩,⟨⟨(R u76 Z607 76),(R (R Z5147 u32 32) u96 96),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1509,(R (R (R Z6712 u58 58) u118 118) u122 122),Z1509,Z1509⟩,⟨Z2501,(R (R Z7361 u58 58) u122 122),Z2501,Z2501⟩,Z3641⟩,⟨⟨(R u15 Z737 15),(R (R Z5604 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,Z6849,Z1871,Z1871⟩,⟨(R Z2776 u38 38),Z7662,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1079 24),(R Z5847 u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2131 u106 106),Z7048,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3197⟩,⟨⟨(R u24 Z370 24),(R (R (R Z4851 u32 32) u72 72) u96 96),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u26 Z1300 26),Z6452,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2343,(R (R Z7237 u58 58) u122 122),Z2343,Z2343⟩,Z3380⟩,⟨⟨(R u79 Z645 79),(R (R Z5369 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6746 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z7445,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3683⟩,⟨⟨Z758,(R (R (R Z5709 u32 32) u96 96) u100 100),Z758,Z758⟩,⟨(R u102 Z1955 102),(R (R Z6880 u58 58) u122 122),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2852 127),(R Z7695 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z3930 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4158,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R (R Z5737 u32 32) u96 96) u106 106),Z935,Z935⟩,⟨Z2007,Z6924,Z2007,Z2007⟩,⟨(R u63 Z3025 63),(R (R Z7747 u58 58) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4562 u100 100) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1110,Z6054,Z1110,Z1110⟩,⟨Z2212,Z7130,Z2212,Z2212⟩,(R u127 Z3249 127)⟩,⟨⟨Z477,(R (R Z4884 u72 72) u106 106),Z477,Z477⟩,⟨(R u26 Z1398 26),Z6553,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u102 Z2383 102),Z7261,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3524⟩,⟨⟨Z697,Z5410,Z697,Z697⟩,⟨(R Z1737 u38 38),(R (R Z6792 u58 58) u122 122),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7592,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4276 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5763 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2038,Z6985,Z2038,Z2038⟩,⟨(R Z3096 u52 52),(R (R Z7781 u58 58) u122 122),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z261,Z4716,Z261,Z261⟩,⟨(R Z1179 u88 88),Z6192,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2245,Z7163,Z2245,Z2245⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5091 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R Z6668 u118 118),Z1490,Z1490⟩,⟨Z2465,(R (R Z7289 u58 58) u122 122),Z2465,Z2465⟩,Z3589⟩,⟨⟨Z719,(R (R Z5462 u32 32) u96 96),Z719,Z719⟩,⟨Z1819,Z6834,Z1819,Z1819⟩,⟨(R u49 Z2705 49),(R (R Z7642 u58 58) u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4466,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,(R Z5820 u106 106),Z1063,Z1063⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z7020 u118 118),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u127 Z3151 127),(R (R Z7826 u58 58) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4803 u72 72) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),Z6334,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2304,(R Z7200 u118 118),Z2304,Z2304⟩,Z3325⟩,⟨⟨(R u76 Z611 76),Z5183,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u26 Z1519 26),Z6720,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2505,(R (R Z7391 u58 58) u122 122),Z2505,Z2505⟩,Z3651⟩,⟨⟨(R u79 Z744 79),Z5640,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),Z6856,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R (R Z7672 u58 58) u122 122),Z2806,Z2806⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4526 u32 32) u96 96) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1083,Z5859,Z1083,Z1083⟩,⟨Z2137,Z7060,Z2137,Z2137⟩,Z3213⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4855 u32 32) u72 72) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u26 Z1313 26) u58 58),(R (R Z6491 u58 58) u122 122),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2348,Z7241,Z2348,Z2348⟩,Z3454⟩,⟨⟨(R u79 Z656 79),(R Z5374 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6753,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z7452 u58 58) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3691⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5713 u32 32) u96 96) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1963 102),Z6890,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u24 Z2875 24),(R Z7703 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4168,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),(R (R Z5741 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2015,(R Z6944 u118 118),Z2015,Z2015⟩,⟨(R u127 Z3050 127),Z7755,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4630,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z6098 u58 58) u122 122),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2219,Z7138,Z2219,Z2219⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4891 u72 72),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z6568 u58 58) u122 122),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2390,Z7267,Z2390,Z2390⟩,Z3546⟩,⟨⟨Z705,Z5416,Z705,Z705⟩,⟨Z1771,Z6813,Z1771,Z1771⟩,⟨(R u113 Z2634 113),(R (R Z7611 u58 58) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5768 u100 100) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2048,(R (R Z6991 u58 58) u122 122),Z2048,Z2048⟩,⟨(R u116 Z3114 116),(R (R Z7790 u58 58) u122 122),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4760 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1186 24),(R (R Z6231 u58 58) u122 122),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2253,(R (R (R Z7172 u58 58) u118 118) u122 122),Z2253,Z2253⟩,(R u63 Z3272 63)⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1496,(R (R Z6686 u58 58) u122 122),Z1496,Z1496⟩,⟨Z2478,Z7332,Z2478,Z2478⟩,Z3596⟩,⟨⟨Z723,Z5504,Z723,Z723⟩,⟨Z1825,Z6839,Z1825,Z1825⟩,⟨(R u113 Z2738 113),Z7646,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3817⟩⟩,⟨⟨⟨Z87,(R (R Z4472 u32 32) u96 96),Z87,Z87⟩,⟨Z1070,Z5828,Z1070,Z1070⟩,⟨Z2105,(R (R Z7030 u58 58) u122 122),Z2105,Z2105⟩,⟨(R u127 Z3162 127),(R Z7838 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4810 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,(R (R Z6348 u58 58) u122 122),Z1287,Z1287⟩,⟨Z2327,Z7227,Z2327,Z2327⟩,Z3352⟩,⟨⟨(R u76 Z615 76),(R (R Z5316 u32 32) u96 96),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1536,Z6724,Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z7427,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3658⟩,⟨⟨(R u79 Z748 79),(R (R Z5657 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1901 102),Z6864,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2834 127),(R Z7680 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3878⟩⟩,⟨⟨⟨Z141,(R (R Z4534 u32 32) u96 96),Z141,Z141⟩,⟨(R u24 Z1087 24),Z5962,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2143,Z7100,Z2143,Z2143⟩,(R Z3226 u122 122)⟩,⟨⟨(R u65 Z437 65),(R (R Z4860 u72 72) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1363,Z6504,Z1363,Z1363⟩,⟨Z2354,(R Z7246 u118 118),Z2354,Z2354⟩,Z3463⟩,⟨⟨(R u79 Z660 79),Z5393,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6757,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R Z7477 u118 118),Z2541,Z2541⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5725 u32 32) u96 96) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z6900 u58 58) u122 122),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7722 u58 58) u122 122),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4184,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z951 84),(R (R Z5746 u32 32) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2025,Z6973,Z2025,Z2025⟩,⟨(R u127 Z3061 127),(R (R Z7762 u58 58) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4662 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1130 24),Z6122,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2236,Z7145,Z2236,Z2236⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4898 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,(R (R Z6600 u58 58) u122 122),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7274,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3563⟩,⟨⟨Z710,Z5450,Z710,Z710⟩,⟨Z1789,Z6820,Z1789,Z1789⟩,⟨(R u116 (R u84 Z2680 84) 116),(R (R Z7629 u58 58) u122 122),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4328 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R Z5775 u100 100),Z1025,Z1025⟩,⟨(R Z2052 u38 38),(R (R Z7000 u58 58) u122 122),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z3120 u122 122),Z7799,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4789 u72 72) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R Z6289 u58 58) u122 122),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R Z2264 u12 12),(R Z7186 u118 118),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 Z603 76),(R (R Z5143 u32 32) u96 96),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u26 Z1505 26),(R (R Z6699 u58 58) u122 122),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2493,Z7346,Z2493,Z2493⟩,Z3633⟩,⟨⟨(R u15 Z731 15),(R (R Z5600 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1833,Z6843,Z1833,Z1833⟩,⟨(R u113 Z2745 113),(R (R Z7651 u58 58) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4490,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1075,(R Z5839 u106 106),Z1075,Z1075⟩,⟨Z2122,Z7042,Z2122,Z2122⟩,⟨(R u127 Z3166 127),(R (R (R Z7848 u58 58) u118 118) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1293 26),(R Z6444 u118 118),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2339,Z7231,Z2339,Z2339⟩,Z3372⟩,⟨⟨(R u15 Z619 15),(R (R Z5365 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6730 u58 58) u122 122),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),Z7434,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3668⟩,⟨⟨(R u79 Z752 79),(R (R Z5661 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,(R (R Z6873 u58 58) u122 122),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z7688,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3882⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4542 u32 32) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1091 24),Z5988,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2151,Z7111,Z2151,Z2151⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z4865 u72 72) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,Z6518,Z1371,Z1371⟩,⟨Z2361,Z7250,Z2361,Z2361⟩,Z3489⟩,⟨⟨Z689,(R Z5399 u106 106),Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6763 u58 58) u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2567 u52 52) u58 58),Z7568,(R (R Z2567 u52 52) u58 58),(R (R Z2567 u52 52) u58 58)⟩,Z3713⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5729 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z6907,Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R (R (R Z7732 u58 58) u118 118) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4038 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4146 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5734 u32 32) u96 96) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2002,(R Z6915 u118 118),Z2002,Z2002⟩,⟨Z3018,(R (R Z7740 u58 58) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z4548 u32 32) u96 96),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1096,(R (R Z6027 u58 58) u122 122),Z1096,Z1096⟩,⟨Z2191,(R (R Z7117 u58 58) u122 122),Z2191,Z2191⟩,(R u63 Z3239 63)⟩,⟨⟨Z459,(R Z4879 u72 72),Z459,Z459⟩,⟨Z1392,(R (R Z6532 u58 58) u122 122),Z1392,Z1392⟩,⟨Z2377,(R (R Z7256 u58 58) u122 122),Z2377,Z2377⟩,Z3505⟩,⟨⟨Z694,Z5405,Z694,Z694⟩,⟨(R Z1733 u38 38),Z6782,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2610 49),Z7583,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4270 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),(R (R Z5751 u32 32) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2035,(R (R Z6981 u58 58) u122 122),Z2035,Z2035⟩,⟨(R (R Z3093 u52 52) u58 58),Z7777,(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨Z247,Z4690,Z247,Z247⟩,⟨Z1174,(R (R Z6167 u58 58) u122 122),Z1174,Z1174⟩,⟨Z2242,(R Z7156 u118 118),Z2242,Z2242⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z551 79),Z5083,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,Z6637,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7285 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3575⟩,⟨⟨Z716,(R (R Z5459 u32 32) u96 96),Z716,Z716⟩,⟨(R Z1814 u100 100),Z6829,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z7638,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4438,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,(R Z5785 u100 100),Z1053,Z1053⟩,⟨(R u102 Z2059 102),Z7009,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3136 63),(R (R Z7822 u58 58) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4796 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1274,Z6302,Z1274,Z1274⟩,⟨(R (R Z2289 u100 100) u106 106),Z7193,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3318⟩,⟨⟨(R u76 Z608 76),(R Z5173 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1510,Z6713,Z1510,Z1510⟩,⟨Z2502,Z7373,Z2502,Z2502⟩,Z3642⟩,⟨⟨(R u15 Z741 15),(R (R Z5605 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,Z6851,Z1885,Z1885⟩,⟨(R Z2777 u38 38),(R (R Z7666 u58 58) u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1080 24),(R Z5848 u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2133 u106 106),Z7049,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3198 u58 58)⟩,⟨⟨(R u24 Z372 24),(R (R (R (R Z4852 u32 32) u72 72) u96 96) u106 106),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1302 26),Z6472,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2344,Z7238,Z2344,Z2344⟩,Z3395⟩,⟨⟨(R u79 Z646 79),(R (R Z5370 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6747 u58 58) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z7446,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3684⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z5710 u32 32) u96 96) u100 100) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1957 102),(R (R (R Z6883 u58 58) u118 118) u122 122),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2855,(R (R Z7696 u58 58) u122 122),Z2855,Z2855⟩,(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4160,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R (R Z5738 u32 32) u96 96),Z936,Z936⟩,⟨Z2009,(R (R Z6931 u58 58) u122 122),Z2009,Z2009⟩,⟨(R u63 Z3037 63),Z7749,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4570 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1119,Z6058,Z1119,Z1119⟩,⟨Z2214,Z7132,Z2214,Z2214⟩,(R u127 Z3250 127)⟩,⟨⟨(R u26 Z478 26),(R (R Z4885 u72 72) u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6564 u118 118),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2384,(R Z7263 u118 118),Z2384,Z2384⟩,Z3536⟩,⟨⟨Z702,Z5411,Z702,Z702⟩,⟨(R (R Z1762 u100 100) u106 106),Z6807,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z7596 u58 58) u122 122),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4282,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5764 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2039,Z6987,Z2039,Z2039⟩,⟨(R (R Z3097 u52 52) u58 58),Z7783,(R (R Z3097 u52 52) u58 58),(R (R Z3097 u52 52) u58 58)⟩⟩,⟨⟨(R Z269 u38 38),Z4726,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1180 u88 88),Z6218,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2247,(R (R Z7166 u58 58) u122 122),Z2247,Z2247⟩,(R u63 Z3267 63)⟩,⟨⟨(R u76 Z593 76),Z5099,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1491,(R (R Z6670 u58 58) u122 122),Z1491,Z1491⟩,⟨Z2475,(R (R (R Z7292 u58 58) u118 118) u122 122),Z2475,Z2475⟩,Z3591⟩,⟨⟨Z720,(R (R Z5463 u32 32) u96 96),Z720,Z720⟩,⟨Z1820,Z6835,Z1820,Z1820⟩,⟨(R u49 Z2706 49),Z7643,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4469 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1064,(R Z5822 u106 106),Z1064,Z1064⟩,⟨Z2083,(R (R Z7021 u58 58) u122 122),Z2083,Z2083⟩,⟨(R u127 Z3152 127),(R (R Z7829 u58 58) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4807 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1283 u90 90),(R Z6342 u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2312,(R (R Z7201 u58 58) u122 122),Z2312,Z2312⟩,Z3326⟩,⟨⟨(R u76 Z612 76),Z5186,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1520,Z6721,Z1520,Z1520⟩,⟨(R u49 Z2510 49),(R (R (R Z7397 u58 58) u118 118) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3652⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5653 u32 32) u96 96) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),Z6859,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z7673,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4528 u32 32) u96 96) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1084,Z5865,Z1084,Z1084⟩,⟨Z2138,Z7061,Z2138,Z2138⟩,Z3219⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4856 u32 32) u72 72) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u26 Z1314 26) u58 58),(R (R Z6492 u58 58) u122 122),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2349,Z7242,Z2349,Z2349⟩,Z3456⟩,⟨⟨(R u79 Z657 79),(R Z5378 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6754,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z7454,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3694⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1965 102),Z6894,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2880 u52 52),(R (R Z7704 u58 58) u122 122),(R Z2880 u52 52),(R Z2880 u52 52)⟩,(R (R (R Z4006 u32 32) u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4170,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z948 84),(R (R Z5742 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2016,(R (R Z6970 u58 58) u122 122),Z2016,Z2016⟩,⟨(R u127 Z3051 127),(R (R Z7758 u58 58) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4646,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z6099 u58 58) u122 122),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2223,Z7141,Z2223,Z2223⟩,(R u127 Z3254 127)⟩,⟨⟨Z512,(R Z4894 u72 72),Z512,Z512⟩,⟨Z1447,Z6581,Z1447,Z1447⟩,⟨(R u102 Z2394 102),Z7268,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3547⟩,⟨⟨Z707,(R (R Z5432 u32 32) u96 96),Z707,Z707⟩,⟨Z1772,(R (R Z6817 u58 58) u122 122),Z1772,Z1772⟩,⟨(R u113 Z2635 113),(R (R Z7617 u58 58) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4310,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5770 u100 100) u106 106),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2049,Z6995,Z2049,Z2049⟩,⟨(R u116 Z3115 116),(R Z7792 u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4765 u72 72),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1192 24),(R (R Z6232 u58 58) u122 122),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2254,Z7177,Z2254,Z2254⟩,(R u127 Z3291 127)⟩,⟨⟨(R u76 Z600 76),(R (R Z5140 u32 32) u96 96),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1497,(R (R Z6687 u58 58) u122 122),Z1497,Z1497⟩,⟨Z2479,Z7333,Z2479,Z2479⟩,Z3613⟩,⟨⟨(R u15 Z726 15),Z5505,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1827,Z6840,Z1827,Z1827⟩,⟨(R u113 Z2739 113),Z7647,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R Z4474 u100 100),Z88,Z88⟩,⟨Z1071,Z5831,Z1071,Z1071⟩,⟨Z2107,(R Z7032 u118 118),Z2107,Z2107⟩,⟨(R u127 Z3163 127),(R (R Z7839 u58 58) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1289 26),Z6402,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2328,Z7228,Z2328,Z2328⟩,Z3353⟩,⟨⟨(R u76 Z616 76),(R (R Z5341 u32 32) u96 96),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1546,Z6726,Z1546,Z1546⟩,⟨(R u49 Z2524 49),Z7429,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3661⟩,⟨⟨(R u79 Z749 79),(R (R Z5658 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1905 102),Z6865,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),(R (R Z7681 u58 58) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3879⟩⟩,⟨⟨⟨Z148,(R (R Z4536 u32 32) u96 96),Z148,Z148⟩,⟨(R u24 Z1088 24),Z5978,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2145,(R (R Z7106 u58 58) u122 122),Z2145,Z2145⟩,(R Z3227 u118 118)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,Z6508,Z1364,Z1364⟩,⟨Z2355,(R (R Z7247 u58 58) u122 122),Z2355,Z2355⟩,Z3465⟩,⟨⟨Z669,Z5394,Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6759,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R Z7481 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3706⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5726 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6902,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2912,(R Z7725 u118 118),Z2912,Z2912⟩,(R (R Z4022 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4186,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),(R (R Z5747 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2027,Z6975,Z2027,Z2027⟩,⟨(R u127 Z3062 127),(R Z7764 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4670 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1155,Z6124,Z1155,Z1155⟩,⟨Z2237,Z7148,Z2237,Z2237⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4899 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,Z6614,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7276 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3564⟩,⟨⟨Z711,(R (R (R Z5454 u32 32) u96 96) u100 100),Z711,Z711⟩,⟨Z1809,Z6822,Z1809,Z1809⟩,⟨(R u116 (R u84 Z2682 84) 116),(R (R (R Z7632 u58 58) u118 118) u122 122),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4422,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R Z5777 u100 100),Z1046,Z1046⟩,⟨(R Z2053 u38 38),Z7001,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3124,(R (R Z7811 u58 58) u122 122),Z3124,Z3124⟩⟩,⟨⟨Z290,(R Z4791 u72 72),Z290,Z290⟩,⟨Z1235,(R (R Z6290 u58 58) u122 122),Z1235,Z1235⟩,⟨Z2274,(R (R Z7187 u58 58) u122 122),Z2274,Z2274⟩,(R u127 Z3296 127)⟩,⟨⟨(R u76 Z604 76),(R (R Z5144 u32 32) u96 96),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u26 Z1506 26),(R (R Z6700 u58 58) u122 122),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2497,(R Z7351 u118 118),Z2497,Z2497⟩,Z3635⟩,⟨⟨(R u15 Z733 15),(R (R (R Z5601 u32 32) u96 96) u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1836,Z6844,Z1836,Z1836⟩,⟨(R Z2750 u118 118),Z7655,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4494,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,(R Z5841 u106 106),Z1076,Z1076⟩,⟨Z2125,Z7043,Z2125,Z2125⟩,⟨Z3175,(R (R (R Z7851 u58 58) u118 118) u122 122),Z3175,Z3175⟩⟩,⟨⟨Z366,(R Z4845 u72 72),Z366,Z366⟩,⟨(R u26 Z1294 26),(R (R Z6446 u58 58) u122 122),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2340,Z7233,Z2340,Z2340⟩,Z3373⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5366 u32 32) u96 96) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1550 u96 96),Z6731,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2528 113),Z7437,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3670⟩,⟨⟨(R u79 Z753 79),(R (R Z5662 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1951 102),(R Z6876 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2847 127),Z7689,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3883⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4544 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 Z1092 24),Z5992,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2154,Z7112,Z2154,Z2154⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z4866 u72 72) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R Z6526 u118 118),Z1382,Z1382⟩,⟨Z2364,Z7251,Z2364,Z2364⟩,Z3491⟩,⟨⟨Z690,(R Z5401 u106 106),Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6768,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7576 u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5730 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,Z6908,Z1978,Z1978⟩,⟨(R u113 Z2955 113),Z7734,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4046 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33644 ok33644)
