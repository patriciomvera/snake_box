import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s36293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391763) (lf 891794094777597964) (lf 57349)) (node (lf 10805813393) (lf 1080981569252753494) (lf 8707809069770579001418) (lf 10805813393)) (node (lf 97926681115943859833552900) (lf 113260972589096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 936823495659749384) (lf 1876163) (lf 1876163))) (node (node (lf 756683911430455428) (lf 3260741) (lf 7453286327881157722132) (lf 756683911430455428)) (node (lf 1044936279962468488) (lf 116557896908816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858300615) (lf 8265096203806836424750) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040960235) (lf 1004423673115541524) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570207763) (lf 3211625) (lf 7748515307749944885286) (lf 5570207763)) (node (lf 33538661834773) (lf 113254932774936) (lf 33538661834773) (lf 33538661834773)) (node (lf 46734814781461) (lf 1080963973643862070) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 909834883244310596) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361547) (lf 138549404860440) (lf 7674728341350577111096) (lf 10537361547)) (node (lf 138001394393259) (lf 138548935098396) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555816989) (lf 119860995244116) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606779068) (lf 1062924286097981448) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1204363) (lf 3440927) (lf 990889780730806284) (lf 1204363)) (node (lf 30239724216359) (lf 85771570872336) (lf 1044950570056351826) (lf 30239724216359)) (node (lf 1035945575865442498) (lf 8265096200508301541416) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047258181) (lf 105015306240012) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624369291) (lf 3359055) (lf 828743703081713684) (lf 13624369291)) (node (lf 1540266) (lf 9298239956233342550032) (lf 1540266) (lf 1540266)) (node (lf 53331750412305) (lf 1080966172666970164) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788191944845590604) (lf 91267250511910) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 29138736029715) (lf 3277173) (lf 7674692304856976687146) (lf 29138736029715)) (node (lf 31339772796967) (lf 756690502795198492) (lf 31339772796967) (lf 31339772796967)) (node (lf 120960574963908) (lf 1080966172667117626) (lf 120960574963908) (lf 120960574963908)) (node (lf 7986667575) (lf 945864779774967878) (lf 7986667575) (lf 7986667575))) (node (node (lf 85835946946058649289785356) (lf 1134999476013858856) (lf 945857084602859576) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 8265123215508996046876) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718491165) (lf 1008922871206674508) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105535) (lf 7674593206973476683784) (lf 2105535) (lf 2105535)))) (node (node (node (lf 565253) (lf 3326251) (lf 990899676335603724) (lf 565253)) (node (lf 6715398561535624495238) (lf 95667175669776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206509461643) (lf 1080959575597154350) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986798663) (lf 115461539381260) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154239495) (lf 3342675) (lf 7674737328758622568468) (lf 3154239495)) (node (lf 4362461225) (lf 1008898681950502936) (lf 4362461225) (lf 4362461225)) (node (lf 131955422773392) (lf 16107044916) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040943823) (lf 1004410480989077554) (lf 16040943823) (lf 16040943823))) (node (node (lf 116558702747794) (lf 3408255) (lf 846774594265645106) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 837755296490618908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167513) (lf 954868679756578880) (lf 5839167513) (lf 5839167513)) (node (lf 140753999036600) (lf 945870277333106768) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 990895282853224596) (lf 107215269232704) (lf 8560280145480326545468) (lf 990895282853224596)) (node (lf 1564735) (lf 837761893560385576) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520860) (lf 9298140914424935563348) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 7674674271766769500168) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 115456506216460) (lf 11208351879)) (node (lf 466985) (lf 1134986279256490000) (lf 466985) (lf 466985)) (node (lf 51132727140421) (lf 8265006131814288850990) (lf 51132727140421) (lf 51132727140421)) (node (lf 1621353597059760168) (lf 801722103908155412) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 18143082815497) (lf 3342685) (lf 8560280123490093989908) (lf 18143082815497)) (node (lf 32439284441139) (lf 102259682131992) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 1135030259721961524) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303419347177) (lf 1062950674377728056) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759301653) (lf 954852740864573456) (lf 7748569357542543196210) (lf 31337759301653)) (node (lf 106115288719529) (lf 8264979100320919928860) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510733439131) (lf 8855446067257749012544) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 120954064461916) (lf 2072701) (lf 2072701))) (node (node (lf 1564823) (lf 15033983072) (lf 8707809066472044118084) (lf 1564823)) (node (lf 9445602264933595545760) (lf 9297978760649094119464) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564942032) (lf 105012487356424) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3285391) (lf 7748569334452799012872) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3326229) (lf 990873288056143884) (lf 155655)) (node (lf 15100813457) (lf 1135030262339436640) (lf 1062960570519355466) (lf 15100813457)) (node (lf 125357547602052) (lf 123156577386536) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892547) (lf 1004423672310235144) (lf 1892547) (lf 1892547))) (node (node (lf 92368641532038) (lf 3211591) (lf 8560090972305744085012) (lf 92368641532038)) (node (lf 1342104577880973322) (lf 131951059927056) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 114912858267791) (lf 8855446057362144362542) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 81371645861908) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 3178861) (lf 7748569350945473429542) (lf 82814444134824463330082835)) (node (lf 64324987412501) (lf 123151745384472) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820693) (lf 864793388137316410) (lf 6241820693) (lf 6241820693)) (node (lf 16309182643) (lf 945863680263340100) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698111123) (lf 10940022812) (lf 8707746009480191049784) (lf 14698111123)) (node (lf 138001260109979) (lf 1008892084881031196) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605901) (lf 119861129461846) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056891) (lf 6567707497755597504520) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597587) (lf 3195173) (lf 909828284765110284) (lf 1597587)) (node (lf 56628003266567) (lf 756683905725431824) (lf 56628003266567) (lf 56628003266567)) (node (lf 8486466157489704943750) (lf 9298122875837170237480) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893029) (lf 122607894986764) (lf 893029) (lf 893029))) (node (node (lf 42332338626571) (lf 3539279) (lf 7748479269057321205780) (lf 42332338626571)) (node (lf 1933500) (lf 85767007469592) (lf 1933500) (lf 1933500)) (node (lf 62127843418129) (lf 927847081589604404) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517101) (lf 882798991828877354) (lf 16980517101) (lf 16980517101))) (node (node (lf 29138736029701) (lf 3449251) (lf 1062942978333311018) (lf 29138736029701)) (node (lf 93696104730989123407855654) (lf 756690504405811228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120960574849172) (lf 8855446063959214129210) (lf 120960574849172) (lf 120960574849172)) (node (lf 2023607) (lf 108859436556358) (lf 2023607) (lf 2023607))) (node (node (lf 85837127663781805736230924) (lf 1335348) (lf 1062950674914705464) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 9298167905236374257692) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218715) (lf 1008923970718318668) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 7674611221371986198536) (lf 2023663) (lf 2023663)))) (node (node (node (lf 107762072748165) (lf 3309873) (lf 909835981346619404) (lf 107762072748165)) (node (lf 8486322024707295297670) (lf 8264925050528321617936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 819750794793762862) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638257863) (lf 127550328922124) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745239183) (lf 3277145) (lf 8117477200926966628372) (lf 11745239183)) (node (lf 7583834159) (lf 11677319192) (lf 7583834159) (lf 7583834159)) (node (lf 1728595) (lf 119852807847988) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 1004423675128807474) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 105564055560256) (lf 7748515314347014651954) (lf 1237015)) (node (lf 1515577) (lf 927827290380206108) (lf 1515577) (lf 1515577)) (node (lf 1549291054145634328) (lf 1135012667535753280) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389615675) (lf 1062963868517261392) (lf 8389615675) (lf 8389615675))) (node (node (lf 778267) (lf 1080969474624847936) (lf 7674755369545411149892) (lf 778267)) (node (lf 516143) (lf 927833887449972776) (lf 516143) (lf 516143)) (node (lf 794719) (lf 8265123247394833252438) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 828737106011947016) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 127551134302220) (lf 13356032135)) (node (lf 7046897705) (lf 8855256889685120040976) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 119858445107246) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789404841) (lf 1004406080929234964) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957257) (lf 3440993) (lf 1044916485195890708) (lf 5435957257)) (node (lf 11289920813158069854226) (lf 954868679756480536) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8929206034056162730178) (lf 105565330604086) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445818464107210014928) (lf 882810542942093372) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3825410069) (lf 1008895936393117712) (lf 936846586813218866) (lf 3825410069)) (node (lf 105565532897448) (lf 864776895462899740) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003407855819) (lf 14227767372) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 129750157590623) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627507527822) (lf 16913031292) (lf 8707908145663846449220) (lf 8191210140627507527822)) (node (lf 581699) (lf 7822257249148155150376) (lf 581699) (lf 581699)) (node (lf 1153045214564843680) (lf 1004384089891045384) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424519) (lf 936823497069035528) (lf 3424519) (lf 3424519))))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 801731996492808204) (lf 1138821)) (node (lf 1400995) (lf 79168327057424) (lf 945870278742392912) (lf 1400995)) (node (lf 56630687883271) (lf 954855485617045544) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925283) (lf 105012488208392) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3342663) (lf 7231952420594004721684) (lf 2885787659)) (node (lf 11745452171) (lf 1080943082922934288) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297806) (lf 100060658843700) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 1004406082137194534) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 3309933) (lf 936839989743452198) (lf 14161191059)) (node (lf 7852204085) (lf 1080977167783411736) (lf 7852204085) (lf 7852204085)) (node (lf 64327672045637) (lf 12482871354) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 1044942878508122180) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8043618171440365453450) (lf 783718705078321192) (lf 7674755362948341383224) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 8043735265026314502172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057749) (lf 123159932829786) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 7453151213295266594824) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 101162854842380) (lf 1409359877)) (node (lf 10847144912192706764806) (lf 756683907336044560) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 58829979623499) (lf 9298239969427482083368) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906709733) (lf 107758515421196) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887580933094851559428) (lf 3260753) (lf 7453367392674450538516) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 783718697226534936) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716465226540220432) (lf 1080969471201902644) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584211023) (lf 122606955954218) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840616371656237074) (lf 3391869) (lf 7674674294856513683506) (lf 83418980840616371656237074)) (node (lf 101717107957911) (lf 8855193845887406506012) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 113262583201856) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 945866978798223434) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914654638229) (lf 864791194952532022) (lf 8560172059089269456956) (lf 103914654638229)) (node (lf 139101174472891) (lf 95668786282536) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053766813) (lf 1135026961187029068) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 7231925392399170682888) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 990902974870536204) (lf 2617368583)) (node (lf 2751782921) (lf 9664102416) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162635) (lf 837765193303277614) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781959) (lf 12818743308) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222791) (lf 3391835) (lf 7748569341049868779540) (lf 11745222791)) (node (lf 7583637521) (lf 426008) (lf 7583637521) (lf 7583637521)) (node (lf 102158438002440724053245970) (lf 963883575726948404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194665) (lf 1004406083345154104) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838659603) (lf 89619861766160) (lf 7748524321546269409330) (lf 5838659603)) (node (lf 35737953558569) (lf 1080949679992504348) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 8043735284817523802176) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 1044950569250971730) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319055) (lf 13826023502) (lf 909834884653596740) (lf 1319055)) (node (lf 1564847) (lf 1008898681950601256) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 9298167937122211463254) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 7674728314962298044424) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 79790579942186610048679940) (lf 3408193) (lf 8707610881700160389140) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 864770298393133072) (lf 7046766601) (lf 7046766601)) (node (lf 59928551661581) (lf 954858784151928878) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241449) (lf 891817739512496148) (lf 15638241449) (lf 15638241449))) (node (node (lf 87970662170760) (lf 3539297) (lf 8707664934791293583398) (lf 87970662170760)) (node (lf 837769598262853778) (lf 1135012667535654936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 116560447045686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731804368) (lf 1004413780195098684) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1269787) (lf 105564055535640) (lf 8560280139982768406578) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 9298023790048298139676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8191345281055680184474) (lf 16107044940) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180221) (lf 828737101985054728) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4362346525) (lf 117658683621452) (lf 8707773038774536716358) (lf 4362346525)) (node (lf 1630403) (lf 105564391079976) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 1004400582565707784) (lf 827459) (lf 827459)) (node (lf 3260681) (lf 8707908112678497615880) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 936842186350477324) (lf 1138823)) (node (lf 160535408869380) (lf 954842291477086224) (lf 8707908152260916215888) (lf 160535408869380)) (node (lf 12027736550504384708614) (lf 1080956277062467624) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 81370235961356) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033517067) (lf 3293515) (lf 7748461254658811691028) (lf 5033517067)) (node (lf 15771984011) (lf 8043744265628499492880) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412365) (lf 12482723892) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792478797) (lf 945860936248999974) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161240211) (lf 3482023) (lf 7231925411090868355114) (lf 14161240211)) (node (lf 64325524299797) (lf 1080983764853276696) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785989) (lf 138550948364346) (lf 121510330785989) (lf 121510330785989)) (node (lf 112434676543674628493180980) (lf 1062972120760156228) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 33537050976269) (lf 864783498371137576) (lf 7748569360841078079544) (lf 33537050976269)) (node (lf 35738222026805) (lf 8043744272225569259548) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057693) (lf 138553498501216) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 8707529810309797806088) (lf 2105595) (lf 2105595)))) (node (node (node (lf 106501) (lf 3162411) (lf 103361878130700) (lf 106501)) (node (lf 100616656707719) (lf 9297915697060171284496) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291233316286277107722) (lf 11677368366) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1892455) (lf 111057050353676) (lf 1892455) (lf 1892455))) (node (node (lf 9887797112474236461060) (lf 3195219) (lf 8560172037099036901396) (lf 9887797112474236461060)) (node (lf 1071961176664260774) (lf 11274616856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595473) (lf 14227767348) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 1004406082942500914) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108525670547) (lf 3506557) (lf 7231970451485188653106) (lf 117108525670547)) (node (lf 100617327796375) (lf 783712102170083356) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 123158187999296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17181884648) (lf 1062960569982378058) (lf 17181884648) (lf 17181884648))) (node (node (lf 846764701413228692) (lf 12483584058) (lf 8117477222917199183932) (lf 846764701413228692)) (node (lf 16980123837) (lf 8264925063722461151272) (lf 16980123837) (lf 16980123837)) (node (lf 139103053717661) (lf 8043744299713359953998) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 8117369107938839773192) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 990906273405468684) (lf 9597689991)) (node (lf 7046766631) (lf 963849490866274320) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 864786791067549742) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 1004393986301149204) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3178845) (lf 936830094138802196) (lf 1187857)) (node (lf 1369155862459121680) (lf 12214255640) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 133605092925651) (lf 1008923970718318644) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184976) (lf 909832140437930040) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12282159239) (lf 10939924496) (lf 7748542335944778924082) (lf 12282159239)) (node (lf 35737953542169) (lf 819740899189112860) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608357357961242) (lf 8265105220901695832128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 122609640308818) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269903) (lf 14362894422) (lf 8707800059272789360708) (lf 1269903)) (node (lf 106115557171361) (lf 100066832859176) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843297) (lf 9298240000213807661152) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 891787500795248648) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061028098951421958) (lf 3547567) (lf 6789203541226405904404) (lf 9740061028098951421958)) (node (lf 128105521160329) (lf 8855301925681393827856) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523139655) (lf 1080959575597350958) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 936830092729516052) (lf 7315742795) (lf 7315742795))) (node (node (lf 936836693155233928) (lf 3260771) (lf 8560118003799113007142) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 14362001432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433491) (lf 138550679928886) (lf 7852433491) (lf 7852433491)) (node (lf 7852679219) (lf 122608163913788) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107144219) (lf 13086851096) (lf 1062947376379822130) (lf 6107144219)) (node (lf 103916399648939) (lf 117658213859356) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 119860592590926) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 909801896485683208) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509830169) (lf 1080977171206242382) (lf 8117504252211544850506) (lf 6509830169)) (node (lf 11953940565911115702338) (lf 8265006128515753967656) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13060808272824844976194) (lf 882810539452432392) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3244301) (lf 801722100888010764) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 909808493555515404) (lf 90117)) (node (lf 12953329821) (lf 1135024764781297750) (lf 945866980207509578) (lf 12953329821)) (node (lf 125908377182341) (lf 116559507521576) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 945830694914506760) (lf 1876131) (lf 1876131))) (node (node (lf 79174032212100) (lf 3293509) (lf 7674647256766074994708) (lf 79174032212100)) (node (lf 127555698237576) (lf 117657408552976) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405666967755) (lf 8855392014166615818286) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 1044916484390510612) (lf 16846266603) (lf 16846266603))) (node (node (lf 5570224147) (lf 3260777) (lf 8560172046994641551398) (lf 5570224147)) (node (lf 64325524299827) (lf 116553870311448) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 1135007169977614390) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 936856487451033668) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550643867) (lf 756694358065217564) (lf 7748515317645549535288) (lf 12550643867)) (node (lf 138001394393243) (lf 954848888547278876) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398294605) (lf 123159530176596) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445872513899808129212) (lf 74774575415304) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335435) (lf 3490079) (lf 97864319909900) (lf 1335435)) (node (lf 56627600613383) (lf 702640711807500304) (lf 1062964968565866578) (lf 56627600613383)) (node (lf 963883583311200390) (lf 8855392010868080934952) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 860261) (lf 122607492284428) (lf 860261) (lf 860261))) (node (node (lf 13624500363) (lf 3408207) (lf 7231970434992514236436) (lf 13624500363)) (node (lf 15839232170) (lf 756690501989793816) (lf 15839232170) (lf 15839232170)) (node (lf 62127843434513) (lf 1135009369000722484) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177963) (lf 122606687518758) (lf 16175177963) (lf 16175177963))) (node (node (lf 29139004465171) (lf 3309941) (lf 7674728333653995716650) (lf 29139004465171)) (node (lf 30239992635415) (lf 6715371533333206204444) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 1135009369000869946) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023667) (lf 990900776048754758) (lf 2023667) (lf 2023667))) (node (node (lf 85837127663781805736280084) (lf 11678277678) (lf 8707854095871248138296) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 8855419025868775440412) (lf 68723570860061) (lf 68723570860061)) (node (lf 105181121531399715726983244) (lf 1080980466318344268) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056439) (lf 8117315064743311228936) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 1044942872669356044) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 783705505100316688) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173398212802) (lf 1135002771930906670) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 6912794663) (lf 115455096930316) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301985295) (lf 3178841) (lf 8560181044298291658772) (lf 5301985295)) (node (lf 3154452497) (lf 1080956277062172696) (lf 3154452497) (lf 3154452497)) (node (lf 1080987069898670224) (lf 16912449588) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943791) (lf 1004411580500721714) (lf 16040943791) (lf 16040943791))) (node (node (lf 116558232961156) (lf 3506559) (lf 7305793456577180106802) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 864776894657495068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272537) (lf 981890277923455040) (lf 6510272537) (lf 6510272537)) (node (lf 17181769912) (lf 990906273606893648) (lf 17181769912) (lf 17181769912))) (node (node (lf 270363) (lf 927847087293972544) (lf 990895279899902012) (lf 270363)) (node (lf 532543) (lf 864783491727261736) (lf 532543) (lf 532543)) (node (lf 1135028616763703452) (lf 8855446078252865290324) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105597) (lf 8117396129536604045320) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 1062970465587003404) (lf 13355835527)) (node (lf 335881) (lf 7084369458605781860368) (lf 335881) (lf 335881)) (node (lf 59928820162629) (lf 8855301942174068244526) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621357445551800360) (lf 1004400583371014164) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 1140957193) (lf 3318163) (lf 8707854076080038838292) (lf 1140957193)) (node (lf 32439150206995) (lf 1080966172666970136) (lf 32439150206995) (lf 32439150206995)) (node (lf 120410953375891) (lf 1135039055815114804) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507057856721) (lf 1062972119954849848) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910037) (lf 954870333050617872) (lf 8117504239017405317170) (lf 1677910037)) (node (lf 12953526455) (lf 8855274910680699322396) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139083) (lf 9298167925027583557696) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 122610311397468) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826967) (lf 16107462768) (lf 945863681672626244) (lf 1826967)) (node (lf 1153027620231151776) (lf 7084387486198430908456) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1013431976714698912) (lf 74773166129160) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293443) (lf 8117504215927661133832) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3375385) (lf 1044916484389896204) (lf 155659)) (node (lf 15101075617) (lf 1135039058432458864) (lf 8117513262709334491216) (lf 15101075617)) (node (lf 1026937276495052932) (lf 131952670539816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 1044909887320743944) (lf 1892515) (lf 1892515))) (node (node (lf 92368641532036) (lf 3227975) (lf 8707664924895688933396) (lf 92368641532036)) (node (lf 1342130966160039946) (lf 138548129792016) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 131405532717255) (lf 9298167915131978907694) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 122605479559188) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3195245) (lf 8117504232420335550502) (lf 10134659219)) (node (lf 4094107701) (lf 131948912148504) (lf 4094107701) (lf 4094107701)) (node (lf 7852433477) (lf 7822284280641524072506) (lf 7852433477) (lf 7852433477)) (node (lf 1126035163082014898) (lf 1004418178778546244) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12550627467) (lf 13087506460) (lf 882806689819557944) (lf 12550627467)) (node (lf 138001260044443) (lf 1080949679992700956) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398229021) (lf 123159664394326) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056887) (lf 6789068426640514777096) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 936849882931986444) (lf 7158066364012550996100)) (node (lf 10846928735012546469894) (lf 6862945479326081286160) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1663051) (lf 8265123222106065813544) (lf 1663051) (lf 1663051)) (node (lf 7852564549) (lf 103360468844556) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 3178833) (lf 8117414150532183326740) (lf 42333143932939)) (node (lf 1433647) (lf 1008892084880637976) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 954868679756480564) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484325) (lf 936842187357421610) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801155093) (lf 3187075) (lf 6936804531906789441586) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 7822176177757792567324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 9298167921729048674362) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 122608835002438) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186389) (lf 131952334995508) (lf 7453367414664683094076) (lf 103914386186389)) (node (lf 68723570810909) (lf 783718697629237288) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890977949) (lf 1135024762163740748) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 765686711228645384) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3162419) (lf 936857579513495564) (lf 1105927)) (node (lf 1384489) (lf 8855220860888101011472) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 7822239238048180518958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257831) (lf 129755190755340) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892722831) (lf 3293529) (lf 8560199058696801173524) (lf 13892722831)) (node (lf 7583686673) (lf 95662612267032) (lf 7583686673) (lf 7583686673)) (node (lf 50033618214931) (lf 123151745384500) (lf 50033618214931) (lf 50033618214931)) (node (lf 8855513644349823500462) (lf 1044932977064927282) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1677910023) (lf 89619861536784) (lf 8117450195821876772914) (lf 1677910023)) (node (lf 35737953558581) (lf 954848888547082268) (lf 35737953558581) (lf 35737953558581)) (node (lf 189121772027928) (lf 7822347334334842257472) (lf 189121772027928) (lf 189121772027928)) (node (lf 8255135803) (lf 114356994695248) (lf 8255135803) (lf 8255135803))) (node (node (lf 86441664369572614215221262) (lf 1135012670153392192) (lf 8117477227315245695044) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 954855485616848936) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 8855419057754612645974) (lf 778331) (lf 778331)) (node (lf 2105585) (lf 7674692286165279014920) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 129750157590540) (lf 7305658333200028598407)) (node (lf 7046766601) (lf 102264245534736) (lf 7046766601) (lf 7046766601)) (node (lf 59928820162573) (lf 123156980039726) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257833) (lf 882810540257738772) (lf 15638257833) (lf 15638257833))) (node (node (lf 82209907356971112272592904) (lf 3473761) (lf 1062930883705405460) (lf 82209907356971112272592904)) (node (lf 102816619585683) (lf 963875879145439256) (lf 102816619585683) (lf 102816619585683)) (node (lf 8043744303020015894674) (lf 864791189114060854) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837160) (lf 882808887433527356) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2214797321) (lf 1080953530431176720) (lf 8117513246216660074546) (lf 2214797321)) (node (lf 1531963) (lf 7822284264148849655836) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 14362001484) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 129757338304620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 113260637044812) (lf 1044942873474957380) (lf 1318945)) (node (lf 614467) (lf 8264979106917989695528) (lf 614467) (lf 614467)) (node (lf 843877) (lf 860278797419986952) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 945830696323792904) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 828753594659684364) (lf 1204357)) (node (lf 1466531) (lf 864770297587499024) (lf 8560280156475442823248) (lf 1466531)) (node (lf 12027736550504854511682) (lf 963862685006004264) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990851) (lf 74774576095240) (lf 1990851) (lf 1990851))) (node (node (lf 5033271307) (lf 3162443) (lf 7305739396888977145876) (lf 5033271307)) (node (lf 15772016811) (lf 1134986279256686608) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092566125265038) (lf 954863182198259764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 882810541465698342) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3342701) (lf 945847188998209574) (lf 12013723795)) (node (lf 64325255864341) (lf 1008922871206674456) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 116560715481146) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798452) (lf 1044942872669577284) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1286173) (lf 92369915904040) (lf 8117477220718175928376) (lf 1286173)) (node (lf 9224227824150619963546) (lf 8265096193911231774748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767837) (lf 131956025983066) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 7674512142180183867400) (lf 1007711) (lf 1007711)))) (node (node (node (lf 73733) (lf 3162407) (lf 882808885621522444) (lf 73733)) (node (lf 100617059377319) (lf 7600815242275805528080) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385855918146) (lf 819750793317351470) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638241477) (lf 122608700391436) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797105876965343236) (lf 3293521) (lf 7674728321559367811092) (lf 9887797105876965343236)) (node (lf 131403384971431) (lf 92362466721816) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078771728) (lf 1135012667535654964) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584210991) (lf 828760194346844210) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 8117396152626348228658) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 9297915703657241051164) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 116561118134336) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 990902975072010314) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682645) (lf 12215148598) (lf 882808888842813500) (lf 121506840682645)) (node (lf 12685107357) (lf 783718699239850024) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218709) (lf 1080987063388209228) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445859000902036996286) (lf 7453286321284087955464) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 1044946171204288524) (lf 2617434119)) (node (lf 7046766631) (lf 79169937899536) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 7822257252446690033710) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781927) (lf 7785406476) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706439) (lf 3473755) (lf 8117504222524730900500) (lf 13892706439)) (node (lf 7583834129) (lf 5100699672) (lf 7583834129) (lf 7583834129)) (node (lf 102158438020455122562727954) (lf 1008922871206674484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584194641) (lf 882810542673657912) (lf 7584194641) (lf 7584194641))) (node (node (lf 5838921751) (lf 819744752043212816) (lf 8117459203021131530290) (lf 5838921751)) (node (lf 35737953558553) (lf 1134992876326256668) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626206978123) (lf 8265096213702441074752) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 1062964968028889170) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564833) (lf 14228414548) (lf 7748569367438147846212) (lf 1564833)) (node (lf 1581121) (lf 1080956277062271016) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 9298239994716249522262) (lf 1827035) (lf 1827035)) (node (lf 17248952513) (lf 882780301540491272) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9739988966106397196292) (lf 3440961) (lf 747678909788897300) (lf 9739988966106397196292)) (node (lf 101716168335497) (lf 7822284257551779889168) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625468941) (lf 963865983540887598) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175145129) (lf 1004411578487455764) (lf 16175145129) (lf 16175145129))) (node (node (lf 936836693155233928) (lf 3162467) (lf 801732000922091558) (lf 936836693155233928)) (node (lf 1089973376620322978) (lf 622616) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 117659958689846) (lf 1744981) (lf 1744981)) (node (lf 1153054011597586640) (lf 936852082962071612) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1946378259) (lf 1335320) (lf 8707854092572713254962) (lf 1946378259)) (node (lf 94905178124558541550665770) (lf 10469605404) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675162) (lf 16912449612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 846751500762972168) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6509830173) (lf 123156241842252) (lf 936857581929496646) (lf 6509830173)) (node (lf 1663171) (lf 864783492532666408) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 860288693024784392) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 1044909888126124040) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 828760191729549324) (lf 1204359)) (node (lf 1315106070263562244) (lf 1080943082922508304) (lf 1044949470544724048) (lf 1315106070263562244)) (node (lf 98531217821735768159698950) (lf 1134999473396219944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 91265840758796) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3342667) (lf 8117396136133673811988) (lf 11476787339)) (node (lf 102816082649227) (lf 8265105194513416765456) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434573) (lf 102259682132020) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930637) (lf 1004418176765280294) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161436819) (lf 3506545) (lf 801734199945347114) (lf 14161436819)) (node (lf 7852171285) (lf 1080987063388209176) (lf 7852171285) (lf 7852171285)) (node (lf 121510330785941) (lf 954865381221695546) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936101521842143284) (lf 107764958265412) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 51129237020685) (lf 11275624488) (lf 8560226100085774745656) (lf 51129237020685)) (node (lf 35738222026781) (lf 8265105201110486532124) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556749) (lf 138554572243056) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105591) (lf 666607519426314248) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 909834881834975244) (lf 4630618117)) (node (lf 100617059360903) (lf 783705503489703952) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 95662612316206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274567) (lf 122609103093772) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3227987) (lf 8707745989688981749780) (lf 1171471)) (node (lf 1071961176664260750) (lf 92364077334552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353681) (lf 14362001460) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 882803388063408178) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670533) (lf 3539325) (lf 7453331380370105925682) (lf 117108525670533)) (node (lf 135801968418983) (lf 7822203199355556839452) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 131954281152576) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753999036600) (lf 1062972121162809418) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 990879889489084564) (lf 1080966176089964602) (lf 909830486607085628) (lf 990879889489084564)) (node (lf 139101174472861) (lf 8855220874082240544808) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135030266232520916) (lf 8855446074954330406990) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067521) (lf 8707664918298619166728) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 1044949469739221004) (lf 10134560903)) (node (lf 31338833174537) (lf 981863889644191760) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625469003) (lf 7600923345159537033262) (lf 59929625469003) (lf 59929625469003)) (node (lf 1621357445551800420) (lf 765693306889125908) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9346855575561) (lf 3244381) (lf 8117513229723985657876) (lf 9346855575561)) (node (lf 1369155863667130384) (lf 100060658843672) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 118211795902611) (lf 1080981565829988404) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192107241) (lf 909828286174543928) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642887) (lf 13087408144) (lf 8117477217419641045042) (lf 14429642887)) (node (lf 31339638497305) (lf 7084387479601361141788) (lf 31339638497305) (lf 31339638497305)) (node (lf 104576584825608357357895706) (lf 8855401031261475225664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 1044956066809110620) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564827) (lf 14631067738) (lf 936856482417868868) (lf 1564827)) (node (lf 141300197728441) (lf 819747496258879528) (lf 141300197728441) (lf 141300197728441)) (node (lf 106390194929471084095471648) (lf 122606687084582) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195139) (lf 7674755336560062316552) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061028098951421956) (lf 3178821) (lf 6936777493816350752788) (lf 9740061028098951421956)) (node (lf 101166412513416) (lf 9298023783451228373008) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929465358) (lf 1135002771931103278) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 945837291984273428) (lf 7315742763) (lf 7315742763))) (node (node (lf 114359947894920) (lf 3309923) (lf 828753598686363686) (lf 114359947894920)) (node (lf 3825639475) (lf 15033171992) (lf 3825639475) (lf 3825639475)) (node (lf 5704933397) (lf 954863182198439990) (lf 5704933397) (lf 5704933397)) (node (lf 7986896979) (lf 891820491177246788) (lf 7986896979) (lf 7986896979))) (node (node (lf 3959644179) (lf 117658683621400) (lf 846777892800528440) (lf 3959644179)) (node (lf 103916399648923) (lf 119857237147676) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555817045) (lf 123159127523406) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104127525053) (lf 936823494652559368) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362346513) (lf 963886881576763476) (lf 8560226109981379395658) (lf 4362346513)) (node (lf 11953868503918561476612) (lf 8855301938875533361192) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892581) (lf 1004410478170505224) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 828743699054886924) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 936830091722391564) (lf 155653)) (node (lf 15100813469) (lf 1080983768276009050) (lf 8707854105766852788298) (lf 15100813469)) (node (lf 125358554259650) (lf 117659019165736) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925351) (lf 1004418174752014344) (lf 1925351) (lf 1925351))) (node (node (lf 756683911430455428) (lf 3342661) (lf 7748434233061047418900) (lf 756683911430455428)) (node (lf 1400875) (lf 119856431841296) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 9298113871936450363438) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726091) (lf 1062930883168428052) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570256915) (lf 3309929) (lf 882796794214907942) (lf 5570256915)) (node (lf 3557187605) (lf 117653516156952) (lf 3557187605) (lf 3557187605)) (node (lf 6241820741) (lf 8855401025763917086774) (lf 6241820741) (lf 6241820741)) (node (lf 16846315731) (lf 936856481008582724) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 8117450199120411656248) (lf 14698127515)) (node (lf 102816351084699) (lf 963856087936237596) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 131955623329876) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548160517701820) (lf 6124985639985762959368) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597579) (lf 3522847) (lf 882806686598234124) (lf 1597579)) (node (lf 30239724199943) (lf 7822122127965194256400) (lf 1062970466124005468) (lf 30239724199943)) (node (lf 1035941177349128326) (lf 9298113868637915480104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852630117) (lf 105015708942348) (lf 7852630117) (lf 7852630117))) (node (node (lf 909820593553129611) (lf 3457359) (lf 7453331363877431509012) (lf 909820593553129611)) (node (lf 1933482) (lf 864776894657298456) (lf 1933482) (lf 1933482)) (node (lf 62128917192781) (lf 12885426228) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484331) (lf 860288695306485802) (lf 16980484331) (lf 16980484331))) (node (node (lf 29139004497941) (lf 3342709) (lf 7674737340853250474026) (lf 29139004497941)) (node (lf 65424633258023) (lf 7084306414808068325404) (lf 65424633258023) (lf 65424633258023)) (node (lf 120960574963860) (lf 8855401027962940342330) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023655) (lf 1004423676470984774) (lf 2023655) (lf 2023655))) (node (node (lf 85837127663781805736280076) (lf 13087653934) (lf 990893080876646456) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 9298140883638609985564) (lf 35738221977629) (lf 35738221977629)) (node (lf 105180088500219139439820828) (lf 1135023662652096588) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2056431) (lf 8560036922513145774088) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 1062957271447273484) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 7822203192758487072784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 7084369475098456277038) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040927463) (lf 120952655151116) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956875) (lf 3211609) (lf 8707754996888236507156) (lf 9731956875)) (node (lf 7583686697) (lf 1134999473395925016) (lf 7583686697) (lf 7583686697)) (node (lf 1080987069898670224) (lf 116553870311476) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911055) (lf 936846585403932722) (lf 16040911055) (lf 16040911055))) (node (node (lf 954848892909928580) (lf 3539327) (lf 7453367409167124955186) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 10469408796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 1008911876090331200) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 1004423677142073424) (lf 2056315) (lf 2056315))) (node (node (lf 221207) (lf 981890282822516800) (lf 1062952873937961020) (lf 221207)) (node (lf 516155) (lf 11274715176) (lf 516155) (lf 516155)) (node (lf 1135030266232471708) (lf 9298167936022699835476) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050865) (lf 8560117987306438590472) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 120954064437260) (lf 11208417415)) (node (lf 860201) (lf 100065222246416) (lf 860201) (lf 860201)) (node (lf 44535388872717) (lf 11677564974) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621357445551783976) (lf 828743701672427540) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 44531361882121) (lf 3375457) (lf 990873289667346452) (lf 44531361882121)) (node (lf 32439284424723) (lf 12885426200) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605092909203) (lf 102266795671606) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303419347153) (lf 101162855161912) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 31337759285257) (lf 963859940119330832) (lf 8560226096787239862322) (lf 31337759285257)) (node (lf 12416639145) (lf 9297996768450533867548) (lf 12416639145) (lf 12416639145)) (node (lf 121510733373595) (lf 9298239982621621616704) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 1062977062656868447) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564815) (lf 16107724912) (lf 8707854102468317904964) (lf 1564815)) (node (lf 1153027620231119008) (lf 102265856147496) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564941984) (lf 860268901815189512) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3318163) (lf 8560226073697495678984) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9518817189505810874372) (lf 3408153) (lf 1062930883167813644) (lf 9518817189505810874372)) (node (lf 1008911880453062800) (lf 702640708586242064) (lf 8560235120479169036368) (lf 1008911880453062800)) (node (lf 1026937276495052932) (lf 138549740404776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990891) (lf 1062924286098661384) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3260743) (lf 801722105317441556) (lf 1138699)) (node (lf 1342130966965346314) (lf 954842291477512208) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 8781650092566125297862) (lf 864791188308672564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250187) (lf 860285396503117862) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403094675) (lf 3244397) (lf 8560226090190170095654) (lf 10403094675)) (node (lf 64325524332597) (lf 138546787221528) (lf 64325524332597) (lf 64325524332597)) (node (lf 5704818709) (lf 8265006138411358617658) (lf 5704818709) (lf 5704818709)) (node (lf 68727329169461) (lf 990899676537126980) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 8707755016679445807160) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 1134992876326453276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605853) (lf 131955757547606) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 6936642379230459625480) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1089541) (lf 3260709) (lf 990893079265738764) (lf 1089541)) (node (lf 10847144912193109426215) (lf 7084306408210998558736) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 50033081294923) (lf 8855446054063609479208) (lf 50033081294923) (lf 50033081294923)) (node (lf 958565) (lf 122608163454988) (lf 958565) (lf 958565))) (node (node (lf 42333143965709) (lf 3211601) (lf 8560136008302017871892) (lf 42333143965709)) (node (lf 3154468903) (lf 1080949679992307736) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771788) (lf 981890277923356724) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1135039063399416036) (lf 1004423674591936554) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46732801187861) (lf 3219847) (lf 7231952437086679138354) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 8043537106642709839900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839151175) (lf 9298239979323086733370) (lf 5839151175) (lf 5839151175)) (node (lf 16577880247) (lf 936859779543466058) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572230805) (lf 131948912074804) (lf 7674728343549600366652) (lf 121506572230805)) (node (lf 11658900736126696718364) (lf 6862972514117985091624) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 139103053766869) (lf 1008926169741606988) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023615) (lf 6789203534629336137736) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 936859778536783884) (lf 2617319431)) (node (lf 335911) (lf 837748699420852240) (lf 335911) (lf 335911)) (node (lf 44535388921925) (lf 8855256906177794457646) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911047) (lf 129749620613132) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 3342681) (lf 8707773011286746021908) (lf 11745222795)) (node (lf 4362412049) (lf 1080959575597105176) (lf 4362412049) (lf 4362412049)) (node (lf 102158438020456222141603906) (lf 131948912148532) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 105015306780722) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 734172510832263184) (lf 8560172053591711318066) (lf 3691192343)) (node (lf 31339772813353) (lf 981870486713958428) (lf 31339772813353) (lf 31339772813353)) (node (lf 189122443132952) (lf 8265069192104676802624) (lf 189122443132952) (lf 189122443132952)) (node (lf 16980599027) (lf 990907373118521426) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319067) (lf 1335372) (lf 8560199085085080240196) (lf 1319067)) (node (lf 1564859) (lf 963862685005807656) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 9298140915524447191126) (lf 778327) (lf 778327)) (node (lf 2105569) (lf 8117414143935113560072) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1122313) (lf 3350935) (lf 7231871355800711905300) (lf 1122313)) (node (lf 3825541129) (lf 837748700628860944) (lf 3825541129) (lf 3825541129)) (node (lf 59929625468997) (lf 131953073193006) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175145189) (lf 882786897200971796) (lf 16175145189) (lf 16175145189))) (node (node (lf 114908697059465) (lf 3490145) (lf 6789203551122010554406) (lf 114908697059465)) (node (lf 133603213631667) (lf 1008911876090232856) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929188018558074372242) (lf 8855301946572114755638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919587536) (lf 1004410481660166204) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410057) (lf 1134996725959720976) (lf 8560235103986494619698) (lf 3825410057)) (node (lf 32439015923739) (lf 8265006121918684200988) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855771) (lf 14630469708) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792886373586534460) (lf 666607512983797768) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214830105) (lf 116559171977292) (lf 1062957271984472132) (lf 2214830105)) (node (lf 680003) (lf 8855274917277769089064) (lf 680003) (lf 680003)) (node (lf 876645) (lf 1004393985495842824) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 8560280116893024223240) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1044926379994693644) (lf 1335429)) (node (lf 160532187643908) (lf 9663873040) (lf 8707854109065387671632) (lf 160532187643908)) (node (lf 12027664488512300269574) (lf 981877083783921704) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990819) (lf 122604674252808) (lf 1990819) (lf 1990819))) (node (node (lf 2885804043) (lf 3244363) (lf 7453313349478921994260) (lf 2885804043)) (node (lf 12550758539) (lf 7896161305839299887120) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 1080963973643681844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930667) (lf 1004410480183771174) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161207443) (lf 3285391) (lf 1062940779310055462) (lf 14161207443)) (node (lf 4094074901) (lf 1080980466318344216) (lf 4094074901) (lf 4094074901)) (node (lf 64327672045589) (lf 123157785346106) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781667380) (lf 1062957277017636932) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 15944730714125) (lf 819747502097350696) (lf 8707773031077955321912) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 8855392004271011168284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057741) (lf 138553095848026) (lf 68725987057741) (lf 68725987057741)) (node (lf 974959) (lf 8117233999950018412552) (lf 974959) (lf 974959)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 936852081955274764) (lf 4630585349)) (node (lf 96218610196615) (lf 8264898028930557345808) (lf 96218610196615) (lf 96218610196615)) (node (lf 99739700883462732043010058) (lf 837765192095268910) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676933) (lf 108858027065356) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797112474236461066) (lf 3342673) (lf 7748515297854340235284) (lf 9887797112474236461066)) (node (lf 131403384938639) (lf 837761893560287256) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353743) (lf 622644) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449927727) (lf 1004403883919212594) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840616371454885892) (lf 3441021) (lf 8707691962986127622194) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 7084333436405832597532) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 117660629778496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577798329) (lf 1004423676739420234) (lf 16577798329) (lf 16577798329))) (node (node (lf 121508719763613) (lf 1080963977066709046) (lf 8117459208518689669180) (lf 121508719763613)) (node (lf 16980091067) (lf 7600842277067709333544) (lf 16980091067) (lf 16980091067)) (node (lf 123709890928797) (lf 1135030259721961548) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105473) (lf 7674647250169005228040) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3408183) (lf 1062960569982205964) (lf 4765048839)) (node (lf 3825541159) (lf 927820693310439440) (lf 3825541159) (lf 3825541159)) (node (lf 51132458688581) (lf 8855274920576303972398) (lf 51132458688581) (lf 51132458688581)) (node (lf 15503777959) (lf 14966226956) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892968591) (lf 3490139) (lf 8560226080294565445652) (lf 13892968591)) (node (lf 1369129474180055056) (lf 123151745187864) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 102158438020456222074355730) (lf 1080980466318344244) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8657969257) (lf 882806688410271800) (lf 8657969257) (lf 8657969257))) (node (node (lf 12282159251) (lf 837759150552727568) (lf 891810590539431986) (lf 12282159251)) (node (lf 31339772715033) (lf 7084369465202851627036) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398212635) (lf 8855392024062220468288) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 115461539659858) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826977) (lf 14228676692) (lf 8117504248913009967172) (lf 1826977)) (node (lf 4362575929) (lf 1134999473396023336) (lf 4362575929) (lf 4362575929)) (node (lf 1827031) (lf 8855446081551400173658) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 8560181037701221892104) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9740061023700435124228) (lf 3506497) (lf 6567806583544469602324) (lf 9740061023700435124228)) (node (lf 128105521160359) (lf 7896071233846752313360) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947140) (lf 981880382318805038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461608) (lf 909808494965243924) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114358941237384) (lf 3195235) (lf 7231952430489609371686) (lf 114358941237384)) (node (lf 1089971177395601554) (lf 13825064984) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820755) (lf 123157516910646) (lf 6241820755) (lf 6241820755)) (node (lf 1990771) (lf 1004418178241675324) (lf 1990771) (lf 1990771))) (node (node (lf 1946378251) (lf 1597464) (lf 990889782341763122) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 113260167282716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 116562057658446) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 882780298318807048) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214797329) (lf 131952334995532) (lf 1044943972986585158) (lf 2214797329)) (node (lf 1728707) (lf 7822284270745919422504) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 1004403881100640264) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 1062924286635638792) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 846774590507466764) (lf 1335431)) (node (lf 160535408967684) (lf 6198808649475800924176) (lf 1062963869054238800) (lf 160535408967684)) (node (lf 127008023109831) (lf 8265069178910537269288) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315726437) (lf 105014769303564) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3391821) (lf 8560117993903508357140) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 8855401004873196158992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523155985) (lf 954865381221548084) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429788193594314408036) (lf 1004423674323501094) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 7231952432688632627242) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 1135039055815114776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 981886979388571706) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 107759924928580) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569877) (lf 1008898686447255592) (lf 8707800052675719594040) (lf 51131384569877)) (node (lf 68723839311931) (lf 8855401011470265925660) (lf 68723839311931) (lf 68723839311931)) (node (lf 51132995575837) (lf 1008919572671742028) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105583) (lf 6567788562548890320904) (lf 2105583) (lf 2105583)))) (node (node (node (lf 172037) (lf 3244331) (lf 936856480001851404) (lf 172037)) (node (lf 127005875364007) (lf 6715398548333900709904) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 954858784151732270) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274535) (lf 114355585286156) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154255887) (lf 3277139) (lf 882786898610257940) (lf 3154255887)) (node (lf 1071961176664227982) (lf 954855485616750616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131956429430990) (lf 14630469684) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194319) (lf 882810542271004722) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771907383428) (lf 3359103) (lf 7674692309255023198258) (lf 85771907383428)) (node (lf 135801968320663) (lf 8264925057125391384604) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 138551351017536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17181884600) (lf 111058459811914) (lf 17181884600) (lf 17181884600))) (node (node (lf 990895282853224602) (lf 12886237248) (lf 8117504244514963456060) (lf 990895282853224602)) (node (lf 16980091037) (lf 9297942731852075089960) (lf 16980091037) (lf 16980091037)) (node (lf 1008927827197329564) (lf 8855401042256591503444) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657969249) (lf 801715508247674888) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 1062963868517138444) (lf 11208302727)) (node (lf 57728185999399) (lf 1008885487811067920) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688525) (lf 7822284274044454305838) (lf 51132458688525) (lf 51132458688525)) (node (lf 13282160193960349040680) (lf 801722101760671764) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1140973581) (lf 3277149) (lf 8560235087493820203028) (lf 1140973581)) (node (lf 1369155863667081232) (lf 1080963973643681816) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 133605361361107) (lf 1008926169741606964) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192107217) (lf 1004413779926663224) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429905047) (lf 89619861962768) (lf 8560199075189475590194) (lf 14429905047)) (node (lf 35737953443865) (lf 102265050841116) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439179) (lf 9298122889031309770816) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 1062970465587028060) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826971) (lf 14631329882) (lf 8117513256112264724548) (lf 1826971)) (node (lf 869299194305118368) (lf 7822239234749645635624) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 141302345474257) (lf 122607492390962) (lf 141302345474257) (lf 141302345474257)) (node (lf 3219847) (lf 8560199052099731406856) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454791) (lf 3195205) (lf 7231925398996240449556) (lf 92918464454791)) (node (lf 127555698237606) (lf 9664299024) (lf 127555698237606) (lf 127555698237606)) (node (lf 100949364644900102929432590) (lf 8855364992568851546158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 1004418175557320724) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 3342691) (lf 7674692302657953431590) (lf 1204243)) (node (lf 31339638579221) (lf 16107044888) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045651) (lf 963870381587398710) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332435) (lf 1004411581708681284) (lf 8255332435) (lf 8255332435))) (node (node (lf 6107389979) (lf 117660831105048) (lf 7305793459875714990136) (lf 6107389979)) (node (lf 138001394393267) (lf 123155772080156) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555817037) (lf 131955220676686) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609606910172) (lf 990866690986311688) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6509830161) (lf 1008923975214694486) (lf 8707800062571324244042) (lf 6509830161)) (node (lf 11953940561512599404548) (lf 9298023796645367906344) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925349) (lf 1004411577682149384) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 846758097832804364) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 945837291111350284) (lf 90119)) (node (lf 12953329809) (lf 1080987066810892384) (lf 1044946172009840714) (lf 12953329809)) (node (lf 116561454579844) (lf 119858042454056) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990887) (lf 990866691188293640) (lf 1990887) (lf 1990887))) (node (node (lf 92368171745412) (lf 3162439) (lf 8117369114535909539860) (lf 92368171745412)) (node (lf 32438747488267) (lf 123154966773776) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405666967751) (lf 8855401021365870575662) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726059) (lf 105013293514772) (lf 15906726059) (lf 15906726059))) (node (node (lf 5570453523) (lf 3342697) (lf 8560199068592405823526) (lf 5570453523)) (node (lf 7852171315) (lf 119852807847960) (lf 7852171315) (lf 7852171315)) (node (lf 7852499029) (lf 105565599039546) (lf 7852499029) (lf 7852499029)) (node (lf 16846315699) (lf 945863686705791044) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 864780749122306076) (lf 8560172056890246201400) (lf 12550627475)) (node (lf 138001260109995) (lf 981870486714155036) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 138552693194836) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060608667254972) (lf 6272559592575707807752) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1335443) (lf 3178789) (lf 891813885987192844) (lf 1335443)) (node (lf 56628540203047) (lf 6420223621556246741008) (lf 1062977063193772136) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 8265105207707556298792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 101161445556236) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944059559947) (lf 3490127) (lf 7674692292762348781588) (lf 15944059559947)) (node (lf 15839232170) (lf 10469212184) (lf 15839232170) (lf 15839232170)) (node (lf 53331750395921) (lf 105558217064500) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177957) (lf 882810541734133802) (lf 16175177957) (lf 16175177957))) (node (node (lf 46731190542357) (lf 3252619) (lf 1044928579823796266) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 92369446043676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112082825364) (lf 8855419042361449857082) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023639) (lf 1062958370959122502) (lf 2023639) (lf 2023639))) (node (node (lf 85837127663780156267462668) (lf 105564055535668) (lf 1044936276405190712) (lf 85837127663780156267462668)) (node (lf 68723839311925) (lf 8855446047466539712540) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890978005) (lf 981902372551442508) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056415) (lf 747672312719130632) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 107759924707340) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 7895990169053459496976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 100067235512366) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577798375) (lf 122610311200780) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956871) (lf 3227993) (lf 891794097865015316) (lf 9731956871)) (node (lf 4362461201) (lf 864786790262095896) (lf 4362461201) (lf 4362461201)) (node (lf 131956429430928) (lf 117653516156980) (lf 131956429430928) (lf 131956429430928)) (node (lf 16040911023) (lf 1004418177570586674) (lf 16040911023) (lf 16040911023))) (node (node (lf 116558702747780) (lf 10939293748) (lf 7674728338052042227762) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 85767007666204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189122443133012) (lf 1080969471202000960) (lf 189122443133012) (lf 189122443133012)) (node (lf 8389615707) (lf 1044949469739343952) (lf 8389615707) (lf 8389615707))) (node (node (lf 221199) (lf 1008911880586788928) (lf 7674737355146901635140) (lf 221199)) (node (lf 516151) (lf 92364077432872) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 9298239993616737894484) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 8707691939896383438856) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 1062977062656868364) (lf 13355901063)) (node (lf 3825541129) (lf 819734302119346192) (lf 3825541129) (lf 3825541129)) (node (lf 59929625501773) (lf 116559910174766) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175145191) (lf 1004403881905946644) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957261) (lf 3408225) (lf 8707908119275567382548) (lf 5435957261)) (node (lf 63225878470707) (lf 105558217064472) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361344659) (lf 837769591349788726) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303419314385) (lf 122607895478328) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677893641) (lf 981874338628845584) (lf 8707800049377184710706) (lf 1677893641)) (node (lf 12953526441) (lf 105563585773596) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139035) (lf 13825065036) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419772) (lf 127551134302303) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826959) (lf 16912769148) (lf 990899677946413124) (lf 1826959)) (node (lf 565315) (lf 837761894768394280) (lf 565315) (lf 565315)) (node (lf 9445746397716005126304) (lf 666607518017028104) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326211) (lf 8707800026287440527368) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 81371645247500) (lf 1106053)) (node (lf 1368227) (lf 783705503086870544) (lf 8707809073069113884752) (lf 1368227)) (node (lf 1630279) (lf 927833887450169384) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 74774575833096) (lf 1925315) (lf 1925315))) (node (node (lf 1812045835) (lf 3293511) (lf 6936804515414115024916) (lf 1812045835)) (node (lf 12550791339) (lf 1008885487811264528) (lf 12550791339) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 12214255668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 860288695038050342) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 3260781) (lf 8707800042780114944038) (lf 12013707411)) (node (lf 3825639445) (lf 1008919572671741976) (lf 3825639445) (lf 3825639445)) (node (lf 7852433429) (lf 8855301948771138011194) (lf 7852433429) (lf 7852433429)) (node (lf 64328208916533) (lf 1004423676336767044) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 14698373275) (lf 1080953531236483100) (lf 891813889074315320) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 7896161312436369653788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767885) (lf 138552827412566) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056863) (lf 7305577260705321746440) (lf 1056863) (lf 1056863)))) (node (node (node (lf 872488965) (lf 3309861) (lf 1062950674377408524) (lf 872488965)) (node (lf 10847144907794660253702) (lf 92368640737296) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 58829174317131) (lf 9298167911833444024360) (lf 58829174317131) (lf 58829174317131)) (node (lf 827461) (lf 107764957872140) (lf 827461) (lf 827461))) (node (node (lf 42333143932933) (lf 3244369) (lf 846758101591228436) (lf 42333143932933)) (node (lf 7449468971) (lf 1134992876326060056) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 1008911876090232884) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1957999) (lf 93466273767466) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 3375485) (lf 7305739413381651562546) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 8264898035527627112476) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 12885524544) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 1004417079669555274) (lf 16577781975) (lf 16577781975))) (node (node (lf 121508719730843) (lf 138549404860468) (lf 8117450201319434911804) (lf 121508719730843)) (node (lf 12953559227) (lf 7084333443002902364200) (lf 12953559227) (lf 12953559227)) (node (lf 121510733455517) (lf 1080983764853276748) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958111) (lf 6936777487219280986120) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 945866977925742604) (lf 4764803079)) (node (lf 3825541159) (lf 864770297587728400) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140427) (lf 102266258800686) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911015) (lf 129757338238988) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706443) (lf 3359067) (lf 909808496374530068) (lf 13892706443)) (node (lf 7583834153) (lf 105557411659800) (lf 7583834153) (lf 7583834153)) (node (lf 102157552558725185994768402) (lf 138546787221556) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722695761) (lf 122607492825138) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838675991) (lf 756694357259911184) (lf 882803391284674610) (lf 5838675991)) (node (lf 31339772813337) (lf 1008892084880834588) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 7896161332227578953792) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 1004423677276291154) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319063) (lf 1597516) (lf 8707773037675025088580) (lf 1319063)) (node (lf 1564855) (lf 981877083783725096) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 8855446079352376918102) (lf 778319) (lf 778319)) (node (lf 2105537) (lf 846751504521461768) (lf 2105537) (lf 2105537)))) (node (node (node (lf 22541666230281) (lf 3375425) (lf 7748380189865518874644) (lf 22541666230281)) (node (lf 7046897705) (lf 105562780467216) (lf 7046897705) (lf 7046897705)) (node (lf 51132458639373) (lf 138550143057966) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388457) (lf 1004410478975811604) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114909770817673) (lf 3514795) (lf 7231925408891845099558) (lf 114909770817673)) (node (lf 133603213598867) (lf 1080969471201902616) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206032956583854226) (lf 12214435894) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837136) (lf 1004411581171810364) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84626873552489231146975240) (lf 100066497314840) (lf 945853786067976242) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 8855301932278463594524) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407790235) (lf 15033172044) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 801715503818178568) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830097) (lf 116561319460940) (lf 7674755370644922777670) (lf 2214830097)) (node (lf 1614019) (lf 9297996775047603634216) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 860285394489851912) (lf 942181) (lf 942181)) (node (lf 3227913) (lf 990866692597579784) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 91267250044940) (lf 1597573)) (node (lf 160535408967720) (lf 79169937670160) (lf 990906275016179792) (lf 160535408967720)) (node (lf 12027736546106338197510) (lf 1008898681950797864) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1597603) (lf 105013292728332) (lf 1597603) (lf 1597603))) (node (node (lf 2885902347) (lf 3260747) (lf 7674674278363839266836) (lf 2885902347)) (node (lf 15772115115) (lf 8855391997673941401616) (lf 15772115115) (lf 15772115115)) (node (lf 1712209) (lf 864793387331960884) (lf 1712209) (lf 1712209)) (node (lf 62129722712141) (lf 1004411579695415334) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12013756563) (lf 3457393) (lf 6789203553321033809962) (lf 12013756563)) (node (lf 7852236853) (lf 1080981565829988376) (lf 7852236853) (lf 7852236853)) (node (lf 64327135043605) (lf 131953878499386) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 1062957271447494724) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 18143888187405) (lf 837761900606865448) (lf 909828287583830072) (lf 18143888187405)) (node (lf 1548349) (lf 9298113862040845713436) (lf 1548349) (lf 1548349)) (node (lf 53332555702301) (lf 131956428636256) (lf 53332555702301) (lf 53332555702301)) (node (lf 115457138689183988937637950) (lf 8559955857719852957704) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 990895278289027084) (lf 1409392645)) (node (lf 127005338443943) (lf 8855193839290336739344) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 864786790262145070) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129757943210180) (lf 111063492804620) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 9887797112474035109892) (lf 3162451) (lf 8117450179329202356244) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 864783491727163416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709085573265) (lf 13825065012) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449731119) (lf 846774592856358962) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840616371656237060) (lf 3473789) (lf 828760195756130354) (lf 83418980840616371656237060)) (node (lf 135802102669479) (lf 95667980976156) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 119859653066816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248886969) (lf 1062960575552520266) (lf 17248886969) (lf 17248886969))) (node (node (lf 121508719730837) (lf 864793393975787578) (lf 7674755365147364638780) (lf 121508719730837)) (node (lf 12953559197) (lf 7822203205952626606120) (lf 12953559197) (lf 12953559197)) (node (lf 139103322218653) (lf 1135039055815114828) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 7748434226463977652232) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 79187223900077411688054791) (lf 3424567) (lf 111058459639820) (lf 79187223900077411688054791)) (node (lf 2751782921) (lf 954842291477315600) (lf 2751782921) (lf 2751782921)) (node (lf 59928551710789) (lf 105564793733166) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 860278798225293332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842263877932630150) (lf 3539291) (lf 8707800032884510294036) (lf 7600842263877932630150)) (node (lf 1369155863667130408) (lf 131948911951896) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 120410953392339) (lf 1135023662652096564) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584161873) (lf 891817741928415288) (lf 7584161873) (lf 7584161873))) (node (node (lf 14429642899) (lf 864780748316999696) (lf 7674755359649806499890) (lf 14429642899)) (node (lf 35737953542185) (lf 100066027552796) (lf 35737953542185) (lf 35737953542185)) (node (lf 67626072694859) (lf 9298113881832055013440) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 115456506323026) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269911) (lf 14362632278) (lf 8560226106682844512324) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 6863008542915004121128) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 9298167939321234718810) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 8707754990291166740488) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061028098481635332) (lf 3522881) (lf 765693308298412052) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 8265006115321614434320) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 1008901980485681198) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 1004413777510744084) (lf 1925227) (lf 1925227))) (node (node (lf 114359947894926) (lf 3228003) (lf 7674674288259443916838) (lf 114359947894926)) (node (lf 1089973376418857106) (lf 14227767320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5704933445) (lf 131953610063926) (lf 5704933445) (lf 5704933445)) (node (lf 7852679251) (lf 103361878417468) (lf 7852679251) (lf 7852679251))) (node (node (lf 3959660571) (lf 10939367448) (lf 1044932977870307378) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 116558702215196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 117661569302606) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 891787497707765768) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4362346521) (lf 1008919577168183374) (lf 1062958371496099910) (lf 4362346521)) (node (lf 1613893) (lf 7896071247040891846696) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1004406080123928584) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 765693303332175884) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 936846584397053964) (lf 1597575)) (node (lf 1368103) (lf 702640710196887568) (lf 990907374527807570) (lf 1368103)) (node (lf 118211393151111) (lf 7896161319033439420456) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852597349) (lf 93464864047116) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3457357) (lf 8707691946493453205524) (lf 11476885643)) (node (lf 15906349227) (lf 8855446040869469945872) (lf 15906349227) (lf 15906349227)) (node (lf 62128917192783) (lf 1008908577555300404) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148749317144652) (lf 105014501474342) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1220629) (lf 3195253) (lf 828755797709619242) (lf 1220629)) (node (lf 1499191) (lf 6420223628153316507676) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1008908577555447866) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 122608700784708) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569869) (lf 1080956280485314600) (lf 936849885348102200) (lf 51131384569869)) (node (lf 33539064504349) (lf 9298122869240100470812) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718556701) (lf 981901273039798348) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 6789149491433807593480) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 945863679390810124) (lf 4630683653)) (node (lf 127005875298439) (lf 7084333429808762830864) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410416439435) (lf 1008901980485484590) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449927751) (lf 122609505796108) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301739535) (lf 3293523) (lf 7453376399873705295892) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 963862685005709336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329751184) (lf 15033172020) (lf 123159329751184) (lf 123159329751184)) (node (lf 16175194287) (lf 882803389875388466) (lf 16175194287) (lf 16175194287))) (node (node (lf 954848892909928580) (lf 3383707) (lf 8560136024794692288562) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 8855220867485170778140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 927847081589702720) (lf 6510272597) (lf 6510272597)) (node (lf 16510681272) (lf 122609103437898) (lf 16510681272) (lf 16510681272))) (node (node (lf 990895282651873428) (lf 105564055633984) (lf 936852084371357756) (lf 990895282651873428)) (node (lf 1135012671898730652) (lf 819747494782468136) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9298167940976811344028) (lf 8265123246295321624660) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8657969217) (lf 7231952413996934955016) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3277113) (lf 114356994572300) (lf 13355786375)) (node (lf 57727112241161) (lf 1080943082922737680) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 7896071250339426730030) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282160193960349040680) (lf 860285395295158292) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1140973577) (lf 3293533) (lf 945837293393559572) (lf 1140973577)) (node (lf 1466419) (lf 12482723864) (lf 1466419) (lf 1466419)) (node (lf 120410819158163) (lf 1080987063388209204) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192074449) (lf 1062954527768805432) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963870385950048390) (lf 927831143100301328) (lf 909824989048946738) (lf 963870385950048390)) (node (lf 11511025036863824265240) (lf 837755297698627612) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 138003542139091) (lf 8265123235300205346880) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 1062972122370768988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237135) (lf 15033720928) (lf 8560235113882099269700) (lf 1237135)) (node (lf 1153027620231151800) (lf 8264961092519480180776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709890896033) (lf 107764958093380) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260675) (lf 909801899304763400) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92918464454789) (lf 3227973) (lf 7305712375291212873748) (lf 92918464454789)) (node (lf 127554691580040) (lf 113259361976336) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644899552838074382) (lf 7896161322331974303790) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7181262891) (lf 990873288258060308) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422724115) (lf 3178857) (lf 7674728331454972461094) (lf 3422724115)) (node (lf 4094074931) (lf 16912449560) (lf 4094074931) (lf 4094074931)) (node (lf 64327135158341) (lf 1008906378532192310) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 909834889686761540) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537361555) (lf 131952334995480) (lf 7453367412465659838520) (lf 10537361555)) (node (lf 103916399583387) (lf 131951865233436) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 117661971955796) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606910140) (lf 1044909887320064008) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6510092321) (lf 1008923977362178134) (lf 936859780952752202) (lf 6510092321)) (node (lf 11953940565910645915652) (lf 11274911784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990885) (lf 909801897895477256) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 882786895388639244) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p36293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15de2e985768ae7174c2b945718ba615c22bac5d30ae948ee1f9923a8bc717442f145e18ba217822f3c5d10bcd185e1f89356803f185c00f52f384064bca936c5d524d94a9e10992a6a4f70f3c93d5261841e49829b3c8e9101f24a440742bb8482091c32782baa6cb04440a25363856e03440648080903f207c0e548579252215a9b0c6bf0dd544160c181b8a0df41bc882535f80c24d54122535d8ca6192c39d535b8c6a10329acc7b3056a07a29abc0690caa10a29aac0d1019a00aa1ffc3e707fd4d4e2d985e4a65f13e4287850b21694406880932f15720d4c5ec532f86ba4cba880cae519d20d545f8506d8a1e142c836506fa6a641bc28b9100a6a7140c27f906ca6a30f440648140a69f07c41cd934d82ee068a8efc5170a06477a9a5c1f311e2068c40dc87910350e3e3a9838e8817011420546bb8d761ae430c534988ae11c482b5347a17a13ec8f153458f361e8c3be5343830206e2889c7c50d521dfa882d07322261404882534187e61a4430c401f8c12007c1234391879a0e4299fc67b012217e414588fd108321b4420533d822213ba99dd3372673017412353378ca6193c3d95335851e0e3a276c3f5022213b2999c75307214aae3e292aa87c31f241f0533187ea13b2997cad906a22b92996c9050fe7238c3f9532b841e192c1214393879a0e4a994c3cd0ea60e4a993c20101ed0af61e882bca64b0f2c10183dca6471884330532181220a2298fc2b90d871b1c3618618a63b14b42a5531b81220a321f2c7d507c94c6698c931b2082115c831531ba6324c6c22a9044a637116c98cd05520a211b481d531788d2119422991caa62b039c0748f70a6271e8c3cc8740a62336bc6db857f1b654c3e3db8768a61b117422c91e4a61700ec983530981320a32983c6270801220e4718882a60b040401e831b0a0649bc981d2690265201e4718806901321b440453018c0a181c3af52ff8bfa17fc3af52418caa490297ec12d03454bee318864b258d4be61e587d504160f8297bc7d504160f8a97ac0c901ed4bce1dd92f18f920f8a977c7bb07ad4bb62e487bd0956176a975c20707c54ba61f384630c4e0ff2973c6290cf60244943828b25cb20e441352e3a58e1f0c3d945e98faa17a2970c7350e6e1eca96fc0990515212e1488293089103ee495884a81eb03ec0e880f4a5bb0b141678a3e8bd3174410585e881e7032c07952dba5b64764315921ca5b7189431391daa5b3046c278432b878e0caa96bc7ed10f94b5601a83fca5a70fc403180d508514b461979240a59f06140c08444a59b1754923802b02fe07a2965c8e7259324cc40a52c78e9e1d3430c4245841e0912920c20f24814afe1e587cf06c60f928fed1fd23b24afc8e451fda3fa116422b905ca3fb47f4238904ca58b1a34223844300461d5430c52c387960f922d8c7510b621e0a960c1790ab54afe22f8457207912462eb80d509214af63aa84dd0ae54aee3e187b30e9a1a3430c52b9a5724764237905ca57311b4239903ca56f416490a847123a94ad606480f4a56721d4476c8ef11d94ac61dc877ea55f1d2c0be8374a55b0f343ad92ab8d721eca954c5d10b6a1792204c04708114a9e384811b05e94a9606481c1840e03c20dfc1bf039a0702951c62304354a86321805508314a7e128929d84324a6e03a929990521fb649687eca52f1afc37747438326170a39fc7430f361cfa949c46b25254a56486882aa527039436784b0a52309ac10c528f8ec611cc350528d805e11ac07280b2a5171f6443d528984ca0862943c03904394a1633c869ea5070c5c10e528190fe2436493890ca4ff09f4044527d862e1d9438c527b8e6605741a14893912624ac43d52798d9a130293bc0190022020a012c0250022102293ac6e10db61eca939c7070eba0bda938c503020204d2937c62d06360872936c73302ba14e2935c13524d320b4402c9151009499e449892b0fed499635e86ee828f07440e782bd0f520d120a0c6bf0579022e0a3801302810226045800f0111498e2e885e88fcb0fcc3f252618c9609d419a8065048d1bce92e813c8ddb1bb43ce86f28fcb1a4405184468fbb187c3f687f30fba1f9448f89050e2e17d4330525f8be6197a92ec10d021607a292dc3ef0c6a1022248c6c9092149661f78481081217f4223525787a20aea3c3c5d70d9212523c2c7850f321e1a92ac5d70921223e471888e910f24ac44947d98fb2221a929c0010c7a08ba44fc919113d20e64958838917b19ec14547e18fc222f2480c63b082d22263ee8900909b1f744444835906a24b44264899913220fa928c6a1112624ac484524f925a20d2926c3ef0c66102215bc3d1056d492e1f7840891331f9444c5249906a24b441d4833925620ca41ec92710791ffe48c87fea48f055c0ad802aa48b05640aa802a87c70f2c1f152438dde18c4378524180d2091a91fc10f05e948f603e807f0055464e91e918508b2464a91ec45d08de45fa91dc181030a11228cad23b232a11c48bf523b88be11648c45239a47648f491c501da03a0c1c81c523d86220bec8a0523b861648ea91cd23924770c5c17f9136a47344ac183917aa46b48d491892379ade12ac53e52359ae248ce6cb84a7151148c6252849b1af548be030806503d148b627b850521b50fee1f3850d07f548ae019803d00723db2914c1ff07ad) (ReplayFast.packedGroup 6 0x4baa9bac7c726e94fae0bf818124794fa61479328a77f05dc9df53e782fe060401553bf87464efa978c20725e14f960c281bc9147234445153e38ffa244a9f0c28f05414f7e39587b2a7bb10b49edc6b708f54f6638187b2a7af1f4c1f153d58cc24f4e4448828a787060c9e153d180be020a9e7c68f05394f36147939b2797076499453c983de4f1c35ac3a30d694f1e2cc87b90bb54f1614787990f3a0e4c0ec939aa7870a3c9e0d39b0f4a0e4a9dfc74906ed4ef63e885e6a7771f4c37853b98ed64ede47e8870a76b21d44368558a76708cc1a281df02814ec60659326a75f02ec0e39378a75b20c444253ab8b5217929d4c74b085a156a9d3c07f01e94e969228344a747030c23e53a18eba15da0b9c17303454aee35386188e3f15dc2ba84d70b891ad63a48177078a16643dc81f30b9223944738861259223f41bb8375034606943b587692576024433d86f901fe02b434f8909107203ec411828b05d21c7c35a88f4a73f1d5c0c382ef07294e76064939b851e495a9ccd2a707294e5e34d87b70b4205e43a3842d0ed64dfc2ad5395a592207a9c9c76b1277206c49d539182fa1d2c1bb538f853a0a929c6c0c9264d4e2e02e8244a63f4c7c2ed53898c9609129c3c635080916de10285b70bcd4e161029262a707195421353818e8e156a9bfc86d12714df60c7875d0ae94dee3d4853aa6f30ddc1429256a6ef032492b53758b6e4db29b9c0c926bd4ace95985daa6e308242f2480da59220329b7c20924c54db610285e4a6d74bec042535f8d7e495a9acc6c924ad4d4e3259338a68f18cc202533b8fc2220299ac7470ab14c7e3b5930d91fa239a1f2c3cb07c94c2e4208820a60f080c96152fb80b2016c0f448f7839623da977c01901011ba635e86e8a5bf1d1c48c52dd819a0ada96ac6bf057121a643488f0a58b046c38482f6a583003c00d8144a5771da4312876aa5730fcc95d52b787a24d6215dc20f05754aae1e8931ea53f083c99d528f80664a7a944c20f26bd4a0e9979346a4fb18b493e526f8c4a4a3a914d2b9256d25162e893529287117c986494188e24c2a49fc74f255524f61e8933492670b4496e4931841e4bea496c3c325dd24ae1f3930692530f9c96a49278cfe4b7a490c7d30ddd212e1f9884a9233172c960414783a6051a480c3e91201245e01e926e91df18b494148e387e64b1246ac7c30f0121e6311928888770fac21d45db8b92176a209c3e9082510661f48418865b0f1c196443787d610da194c3c706510c9e1e3832686e70f141b943fd878648a21ebc3c307ad0fee1f383fc807f00fc1fd43f987ce0fe2200c3e7080113461f684d0882b0fa420a441787d2105a20dc3e9083513361f684cc89ab0fb426a44cf87da133a2adc5cb0ab511ee2e7847a900321e4400487790f221da434c87910d1216e43c885a839723bc0e5481991de2062453c8ef114d21b647788d4801b21b4006483190da20c23fec86d0ff91fd643687f48fc7238c3f148df91c6237a465c8e3119522ce47188b28ff7238c3fd48bf91c622fa48ac919122d229648c88a480af24a402b485192522142084c933021123f6499893091a324cc468489d92662272431c93310c5213e499884e91eb24fc47a47e7927e1f9a467c93f119d228649f88a090c324fc4304853927e214a47dc9151241237648a88dc91932454464486b922a21aa42fc91510bd236e49388da915f249c4574895924e2252423c927108d1fe649387f8918b24b446248ad925a22b242ec92d10b921164968844904724ac41147d792561f5a45bc92b116d1e5e4a2879691f325043cb48f792861e5a47ac93d0f2d17e647c85f891e723dc2fc482591ea17e2411c8f30bf1208647e85f8903b23ec2fc41cb9046072a400c82503951fa641081ca8fcf20740e541099002042202bc7e900ad00363f3800c8fc71f8c00647df8fbe00323edc7db00191f5e3eb800c902b07cc2e485db11ce24cc40a8177034624c43a4876911ca24fc430830906e94da63129282a6b7011c28f840c86e30f141b84375878a0dd21bbc3c506ed15662e5855888ff173c23f447d8b9e11f221ac3eb086910e61f5843888670fac21944d387da134a916c50d24594d5e1f7935a871f0f341c7440b87de102a1f0c3cb07c10f9610583e4a673083c99c534184224d02999c3cd26654cf61fa933ca5a3195496852ed83fa4bb2984c67f26114bd610392f4a59f0fcc96752d98e124b62943c629250d4aa610292a8a4e7084c93952af878a4aba950c3e9254110261f78408a57b174c95e414187a2050215cc3d105710afe1e882be892b175c24a440787de101a206c3ef081910161f7840488970fcc225444587e61112221c3f3088548fe109923e891f175c247448d8bae1232249c5d709250d061e78340868b0f3c1a24347879e0d1a274c3f509d10e561e68394871b0f341c64247841e091a121c20f04850926107824885e3084c17842f584260bd2278c3f509e113ae1fa84ea8483083c120442787e2109a29ec5d50a7914ee2ea853a8a73175429c433f879e0cfa1a1c3cf06850be610982f885e7084c17942f784260bda14ec211053910a61f88428884b0fc4212442187e21082211c3f10845111e1f9844688930fcc22444ef87ea13ba29ac5d50a6914de2ea853687bf0f2c1ef43dd87960f722f2c5d10bc9)) (q (ReplayFast.packedGroup 6 0xd41ff92d700e954de31583112a3f0104a8f553589e6050aa98c2a905421a1c14e4df3879e0f44995824b04ea09dca738ed31be618bc0208219105e1fcca9855338cfe4c2c98440ab81561f5aa98ced71c4a013ca92552f8c4618bc788552d8c0a1ab2a95c2d305963172a94c04f00ed3a3e7478ca4aa4f0f541d6552581c601d2a91c4f307fd5486007801b02851a6634c8822aa3f4fdc10d551d879a0f3c1e8951b85e60bc4303801b0491546604880b2aa2f222432f551590522224a555513888e11dc4805511905e220c1fd549ba9360feaa7ac63b006653d2a87c3cd07a2543634880a30539542ea7584d0aa1300cc18392a2a9e353c431994b2aa0f4f4c32f55058e2e52bc95155038fae209c10d55018c0a111aa78c35129e2492aa76c61f061253b2a7fc4190bea1342a7ec7e111194f5631193d5254553ee071929ca9f34a6410c54f78c4653d69ea8218a9e7173c06181caa9e30f3c1e8800f0492192ca5954ef8c4603fc1828219105e201c0b38132a4f311dc06c9278a9db1be4a6654eb917e20baa74c7e3105d50f6a1e8d7b093a2a1aa73c3cf07a2539632a80690491538e01e830f02ca5302a70c6330811537e413882f1056221c3fd890d086e02cc251869ea9bb05b403b54db8c664d6aa6cc4810fc9535e9fb821ca9ab18ec20954d380be109aa68c0990cfe10e2a67c093016d533628787168e2720b447d8712a9970f341e794c982361c2417c54c78d0a1ab2a61c63329753a7e10a8deb01653a4e3b086ac9d1b32c41638c4099470e6c6514e578042050a5dfc67b26350d465df8e8d06a20c1c74f4deb8ff220aa1a8ce5706a252cc13c8deb00662efc746824b1d263a7c31686f9297a086a749d4c31d2652cca62c4f3268d530e72b8351296609e46f58033049618bc10d882f11060ffc2858e9e96832d0c5a0839d16a553060999269254552de31d804f083152b601e813324d2086aa55c63b26453a6632484269d1f30e41648cc09caf3a3c1e783cb191b323c5688353194930ce3d087ad0e792efe1a8824b079a0f3c95394211d32395c74f8503063600f4316821b105a23eca5b4351879a0f3c1e5835118663a34953942129563a6472b8c8d177e3a7c982835d295952fe10e94bd8e2e52be47d882c98670f3c1e594af079e0d441e58c8d177e0f441608c32a97701149254351879e0f2c1b48350a9731be438b54b7879a0f3c17986f50e2e3a7aa58c63308150d46a5883cb1d1e52dc1a88355159d52de5598353178552d61e783cb06d152ce3d087ad0e7152c6a558e8d079e0f2ca57c2fb295b0da474754ab879a0f3ca108e5706363a7aa54c3cf07a2529e02e8240a7eb12d49fa54a5874e24b2a51d4a3194a0e7464c54a387420e9c68354a1873a054c39082e106960cac496885310dd527e5a28cc307463262a4ec04107f2526e9d68218a92f181c2129496a933084410782b8a92f139429e54958f9619cc37553d98e0e4f62a49c7490ed5524684b831b233d503601593552819523e01e8214a91b02b40f781a4a917495c15e8293046e1862a44c20909764fd2a43c2a9290b1a1c356548383ae15da9edc0c327b552063cd87a90dd5216e2bf87470f7207cc9e383ab10b551fe94c821aa8fb1f0c39e547b8f9a1cf2a3cc0c5018e00aaa3bc5b528eb1f349b64175815605d40d2547382ee1d241ba5329876a4ca2a38c7cd28df1304931546d876e0f8aa35c72102a60cb2a34c20728cf0d9ca2e546590ae2192a31c86311f151861318ff0a8bf18bc1ff545d8f9e4b0a9c9c3a32725516e13182651f895166923853a9b8b16342c38dc4a8af057429e52058e8e4c7a8e5d3191286472c2389204822b046408a81e8a8ab16542cb857d1749514e0228086a8a3135c29a4aaf955e16542cc8aa8955f2c342cb8aaea6cf4d9c0b7544f8b2a165c2c78b969a4f1d243a38d26a89b07dc1d387bb06b20f5aa25c3cd030607a2a24c5ab0bcd511e0c18392a88b1b2406a8492a837054ca0d544383624972a20d421247150fe4318870a87b12642538a7ea87705e42c392fca7d3060c9f4484b8d9205cc06a82bd109608d411b84270929205e0a9872103962164195423b81a208ec15e40df89ae14e206ec177078a07bc06f81a101ba038c3f4880f02dd037e40b8813101e1f9c06f816ea83b1b24a0e543982e61302a1bc2b7286b077c1a354338faa1792a18c3b725ed50be0e2816ea85b04940f681a2a8571d1c3b55411a822068aa14c3af25ed509e0218082a84b055419f417f82fe04e40dd52af85c24abaa11c2e106e91e5e0a98796a843043c178530d82ba14ea42dd30d0ed11e5e2e683c50e420b84195885b0f2d4c7e3dc931ea83f4d5415e541d81aa0af2a0dc7210655506647285daa82f006c09e54158e1a04b487248a9900222a2a09c361258650263cd879d2811504640c8866a72705dc3a49393034920562cc8814a81f1b448b2540d8522495aa05c86d10cd501e11982b9056e1ea4a03540984660af4a03c1df0689501626b926ca7e30ebc9f85359851e05ce06a93588247048c0b953bd840a4ef2a01c04325f600aaa00c045080d4ffe3288426a7fb043c0a153fb9fca094c7d053f9903221d29fbd3ad07fd16de3e385b6a7eb1f4493153f38d7a4eea9f8d3c5051e0f8c0e681d127814fbe3d2939a92331d2c48c53ed8fa6) (q (ReplayFast.packedGroup 6 0x208c31e90710e2e0c4417a832f213d3db61bc82f68d2f17fc2fe861b0bf63db4861826b0432209c3ec869721b24b948678447090211dca6090c68d2f09ac10c88291112209c1f686f71f024b9434b84c9217e109c93682f49f031bdc1358219105e1fcc41388b70892153c26980092a493db630d8f6d104e4a427b6c8b70bfa3db4846955125ca153c22490ce9edb186c13582191052222444390c307da1bdc7b6830721063e0483f86978c76208c6b486970cbd3e062fd842524a211dc8408f77812619e48054f6d8dee09aca824e178a9e13323a1c5ff0bfa186c1f68f991f363db437b8743250e209c417882d107222dc3fd88fb0e3249f43b087631f1a3e544028f892aa2153c22485c31f22064c049845f016d201617b836b06f22efc7c347438bfe186c183831706223e247c68f8b05ea0bdc197836b06f23e147c3863d0cf64c2c5df45f98bfa186c2fd802d0022003c70b8fd50dee04041f6831b1fae3e047ee84d109a614ac2a7842708923ddc7bc863b0cf215442fc8f7d11f6201438c92710ec21d0a7ebcfdd1fad538e41889169faf538c37b810109a214ac213852d1fad538e18d86f7250e20b447d94cca98318ec8e2c04f082d44a637b94cca02f0cbc1234fd5863609ac08081672981385e2ff861b005a004c7ea8f8304d6385ca7790229c2f040413594e3206209ac17a831f065e405c31e804d0462385c10c4fd5820217fc016801307da3f547fa826b29c646a4a81917919720c5417a82f7238a0c7c1978379222a44a431e804d012208c492787daaa0709ac01694ee9fab04042ff85fd0c3600b400980112a063f549438827105e20ac45b8807121a04d40c9819b1fde554c7de95510a9e11242e18fdf0ec219e422f86a0aaa70404943882f100e04d40cd8fef0332554c7e75555884e3f62aa9c193198a0bdc22f846b015a0ed47ef8fe914ae171425b84469fab0c1418a8fbd1f9e553c17b8fa706d60de41298fd51f55553e18782f5065e3f22865d0cb0825540e080861b005a09ac10c882f100e1fcc0b38d6900f602b409752e588be35a28fac901219753f426750c388d635a2805c45f086d3dfe19782f4917f17fc2fe85fb005a004c008800f117e439c874900b1efe14ac213852d21853dfe7bf8d7e9fab19ec10c92e526353dfe37b84c924da3f549438827116e13440838f7e9fab0c1c7bfc2f5211122fe26488bf084e14ac9368f7f21963fc47ea92269eff41a47bf8fd582ce3f52865c10123ea059c86551f582023f548fa94eba6064a1a8fac30505ea45da7eac1010dee13444608809063604ca45fc8bf23ea3f54a6bc1672609432e7f986f709a23f76a758916917f14b42648d691afe2bdc0b38ff11fe63dfc22f88bf105e245a45fc52d0a6a14dc3d481df117e111c57b90cb02ce3f72a2bc4fb09f243a245fc8bf111e11dc24a84150826112400485f50a9e135299ec73328ad49462fe85fb0902109400c84469eeb010410e4e51812619e422f9251086d388601c80331ee9387631780410431385e9278828993b157499e4c93808218bca6b48358082517a113ce2f044e13cc7208e211c2e3944182862f0082540c10e4227844e38ba07dc0fb104d0b9e1738827043617bc2f582e9106a08b2173c83301f6553a143cea7055a0d42113ce170a1a390471082871c3a03fc182862f00820f9c1a883cd079e0f446498c9d187a0b9c110821b104e20c41134e4b88ae392a143c0ff060a143414347e78fce21ba143c351079a0f3c1e88c93193a0a1c61e55038df252f2143c2870c5e01041f38221044a540aaa8c1070dfe134a410c4570cf21a82113c351079a0f44113822510421f5c33b808d0539553e11685f505d15536419822e9c833904317954b8c5a3c6aa65c24d04314a0620092810d3d3c1e1ff933b09a1390678380412a8e532caa48e411c2e394418d954b0435552612683509e0f551ca6583511e0e39ac01e95491e36552c126821aaa971bdc28194bcaa930c6c78d5547879a0f3ca1053f7a7ee4a8aaa2c481098149be33d926eaa8720c410b5535a52a1a7aa91c6d70cbd54460b481329bc3378401a802f1c5d37866fc803b1bc153ee31d865ea9e31fdc4438436a9cf0b2c34f4e5f85960b4c5634df3879a0f44a984defaa22086a1a8c35129e252cc6f98e5f29ce01041e783d10c960924025932b049609dc317952305f654746f794fb1c41548e31783cf07a24cac125821b105e220c1e783d10c96092400d800f2a46050aa73d5351e353d56306829c9cbf54d46f983cf07a2192c124804b2656092c13b8e5f1bf239ac0198165061e01dc738c7ed1052085272fc3cf07a24cac13b864b0492012c12594e70c5e01047aa8de51ce2397c10d9541905e1fcc0b695289cbf0beca8e8e5e9eab0104317830f043620bc40387f30a1a05a409980ff02023d5403b8dee9eab532c7aa55359be60f3c1e8864b0492012c995824b04ee54d4aa0954302da05a46f255438c560104188821b105e220c3f980771bca145c1ff55419bf239ac31683110066059410d882f0fe6550c03855359be60f3c1e8864b04924cac12582772a6a5502aa1c0e31c5d55063168df900660c4410d882f0fe6012c71780e32a7f05b4038553d8122024c753950f1dfd54d61e783d10c96092400d800f2656092ca9a9536aa7701049fb8218aa73) (ReplayFast.packedGroup 6 0x23cc31e92e11f2d015e86184f308620114023802d002600440078f9b1c2a384408080571fbe02dc7fa862920163f3c0608827250e08648388305061e092c7f98fbd1f921bec09a86890d1a4b8209ace111c2a111c22486bd24e64b82060c045005a011c7cd8101218613cc05b8ff50c52402c7e780571fbe004c0088839116e03041828fbd026a11242a784d30dea4b9209ac60d0d220bdc7d5836b177d030645b8839008a00b40238f9b0202430c27980b71fea18a480580571fbe383c709801107da49aca758197032a066c7f78163026a11243488fab01222efc97387d70182072c400886711ae1bf448c84d2826b13cc2a785a7099e035e2a18cbe816f011402b8fdf008e3e6c08090c309e600b400980110d0a11242a780b7107222dc26995510bee17bc37a8fbd20163f3c14f8fab26360dac17b40b7a186004402280571fbe1a14224854f2002011c7cd81011c2238542798431005a0054009800f07de0fb441380b7060a0c541878fbd1f9e3f24939829f20e224447d58ff30bda17bc04884d311822104006931b103a0dac30c82f10e0649d41b286fa816f209c40186851c2238542798135026606640cd8fcf1fde1dec2b186ad20e21af40b48ff325c23f2202bc045008e3e6c0808e111c2a430c2798431005a004c00785571fea02dc1148fef00ae3fcc06b87f7100604d4099819902d23f3c7e4877b053e244c7d58fe908a6422a06bc09302020fb445b87d7103a035c2f78fd881af0fb404981010fae20e41148fef0dfe38447078e151c26402c10e8fcf105e1dec14f88071f5604d4099931b124e065c0ca814b02d203040e58fc910ce244c37e8fe908a6035a37fc5ed0cfe402c7d5829f1f9d08a60498101033611742a881351006221c45b84390bee134a02bc1010c46402c7e780931c1e384c1f6829f20e23eac413882f0cfe20e43eb88072636249c09a81330182065c0ca814b03961fa443386fd104608a431d80568dfb1bf437f8374816f01142ab8ff50126011c7cd81011c223854218802d0026003c1f68305062a0c3c7de8fcf1f9202dc22e84531fde3fa43bd829f1f5619fc4898ff30c4641c4413883926360dac17b82f10dea0cbc1148fa692271b8c35686830d024b8205bc011008a011c7cd83051f7a0c547e7830f1f92155c7fa80930202430c2798431005a004c00780b720e224447f985ed0bde244c06b87f69227003c009802d008a10c486180471f36155c7fa8011060a3ef418a8fcf061e3f2405b89110bde17b48388ff30126040427983ed0166244c44d8897001a1f8440e8fd989a214ac296955492270364049843708ee244c0738fe892271b8c26040d787da221c45b87d7086e134440e84770a5a10947ec40b78126384470a8827105e20e444387fb016e02cc0c9819b01b23fbc3bd829f1f5619fc98d8927086e10e41b582ab08ee153c17883bf0322035c19883d903d124461878fc9062a3f3c1828fbd1c22385483882191fe6092c37d86db0dc24f64aa7824d1f4d155e02280471f36040486184f3086200b4009800f0c52402c2ab891312224a1a489c45f104e20ac9858887121a1a5c7f449118126117c31481012016155c05b8125061e3f241828fbd1f9e19e47088e1507da41c410c8ff304961bec366869f1212244444387d711963ddc23b881d084a4c747ec481d8c9619247d380551fb11bee33a86070c8a0bdc1be92e08aaf117c33c86290126383c70983ed0fee1ff43fd8887122620bc7bb84390d3e1a8483882190aa2155c36687b70d624c3c7f9824b0cea24bc31c88f50df62072985c0930cf2537a972c2f706d60de497253098c921092972cbbf1f554a4e9498134845319fc41c87d7104608a4493526ba4d64a1a949c4d3116e200a93cc4271f1d49c6a7e84cca18b14b47c750c38862101285fd4bd122d422e0739518a0e3188c10e8219060a0c3c12582531f7a3f247d3832f2a9e181c123500b862a0664935821ca0031a142234ff98e223fde34d865a9faf18141224fd58d2211227c0d3d3043110c60228047005a00440078635080618cc21784fb0861385e1de82a88d2f19e422f8f770bf249e434f45f98126117c05944318862515a047c3ed020a023c3eb4431886213e47cd44318bfa186c2fd84310bf21a5c27c90cf04d6111c10c8477104e20bc3ec88b32982431c240929321b122fe2dd81850b891d0e0c285768d2f43ac86686f704d64a442248447104e20bc2a784770fb222dc3f994c1218a109c240852b21ae1354072800900e917e62fc84f921d517e622f8679012609ac10c8827105e20ac44387fb121a3ddc21c928d016602dc34f86a108ee153c2c280d903261b343b084c10b86434a218c4f9201d10be2ff85fd0c3617ec01680130022003c1f684c9117e17e43a1842f201a403c37b8431104e20b441c87d9116e23ec93e8ffd0d2e400c33c88230c764004213852b1f023fe470b8ff7261249b41b582f89c2f17fc009837924da0be234bc449088e153c23b84cd298214ac2139000886309ac30d8218885f17fc2fe861b0bf60fb434b90eb0dee09ac21890c51ad210bc4138218885f18ec3ec8823298210bc23b8447219910c613586f7084e14ac7c0908b043210c441390cd116e385c2244f8184d61bdc083950b2a1110c613586f707da0864413882d116e23ec6b484cd0862)))) (q (q (ReplayFast.packedGroup 6 0x24a2ac4c0c9056d23ae47589150db1561e15986caab0b07340ec80f0ab0747b4904845920d54b7636592dd088d560610081b8aaff2224332557d80be1092abdc20101e10ba607f82e8aaf30b2c32f55778bfe17ec197901700360be2a85c0332a1549ae01c926aa9d700e4a75540da9325032a45c6c32915205e2e68816a51f189494752e78c424b9a454c03b115120161318804a01700e4805422988ae08a2902c57f240950562cf9414902b0e8440a529fa9524a7aabac50b2ad55576322955c9bcb18bc6f2530f8c464c3aab9c03904314fde01e93f69c1f00ec70748218c4e2082a79c3c929e537162c08dc4a7bb030c9ee53c387664f0a9d4c17d275155c63179570aaab0564aaa4fd980663f62710c0411c4151ce1d19472a7d30ed49f45449840a51229e3c1f3278d25163e3894492830f9c4a043fd8f820ff2ab8c04107f555be0e681d901ed516e130945aaadb303c2508c16917b024445e556b8c560ffaab4c55d08914c36399930caacf191432387b2a8db080ca3655638b5e558aab2c3b304bb0a3c12e556389ae06142b95561840a178aaafc7a90f4a1c2c35d54978036055ca4b555d8d0218c430c555b84f20222aacc64d0849555e03181e8aaab08e41a25553894e12ac6b85551942a1514540554f9b32550e6c3854515fd54ce10080c703d15496a928305063645a2a92d0d9060e420aa91d523060e0c148635523a0fe0c6c8aa5511aa2245dc18d9088aa230c1c18290e8aa170944a7c8070aa134f6417b497d8bae032c0f4497b92f625f430c4b4391b622ea574cb432a1232ac0928ae8aa1304b40938ace96872a945a1812b16d554161cc839b169d540e170831ca9df434c18d9216a9c70ee497854df8d821862a19c20b286553360508565089137960208de4a97b1e743d2877ca95f1f0c39c537982e207649bc546383e6068a758cf3f177e3ac2174c6f905d13c1e0208f06a8af0174041428985122e4a9fbc30f043536266c4842d1ad54ede1479328a75b0de492b538389363072934c88f105d05160878144826749a409953578ba2175c25f533f843620bc403810109f65442987c26b04354c2ea57821a826700f409952e780824fda972c6612a86241a96cc32f05e54a4631182652a451a5634a865aa51f1d8c3885281855a4cfa93ec021027949e6026928ea4e7043c09e50c5807221e285fc77b0b8141c64438f769fdf18f4026825f045d3f6631192909f9f188c10c46fd8a361bf2454c45907f51556454847a8aa715542a988f69f57010c1398fa780ba021a792c04726ad185e74e86171e493e6608782f69eeb18bc7ba4f91802200847c7c19302793e1e3cf81d507c60da220bc0550c86105a3f3c7e707ad3e166bf85431b051f7e3f087de9d2717542eb84389c2318d49ad4e0f88b210026f2c401275a3dd26e3cd571b8e0b246424bbf8ba6175c588c0a30d22112a580c499093e2c2a492cb01094a2c4248cc79f0f561ce23b3d3b70ecd24462ea85d30df523ce2ea85d31b4e15fc6d5483d918a21f240ec74b28c64aba402c02f01c6200ea7c807a8fd30ab411746ff865e0da237ec5d50ba6044427546fb87ea4b622fbc31b0435155e2e985d709971a14221443980be108a144cb970afe2e4212ec75d031e0e4a114c6790c4e4a02111c20f04f9065e034938282c71f2c3a0413584ba198202bc61f2999002e02b862d218613cc005831b0dee42fa05bc055045d002e02b862d0dee430c2798045008e00b400580c1297d002e02b862d0dee430c2798045008e00b40058f8b062252fa005c047008a02dc00580570c5a1bdc86184f3086200b4009800f02c60864413882d105220e445b88fb11121344295852d1f1e109c30386390c9204d47cb8f990cba1c443668e9282c7092c0b19017020d058e30382f5065e041e1268f848017015c0228047005a003c08381011f12002c4138162832b19d435e92e082c718b410e83111f1608641258879049a3e5c7c2814b8c96405a005c011008e011405b8101020e3e2400580572186004c00784c91072221c45b8163062e3e340a58f99100a181c381819508923e4433c845f1eee10e423b84cb084a14d46b541958dee13cc0228047001e153c266852b084e43120a5c101008e011402b90c3016e058c18883171f1a041c00584c902961dec292414b808e01147c588391bd237947c4862d086200b4009800f0d5a0a7c0a586cd1f0e181c381870724ea3e5c43c82651052222432e85f30c7a0a2c7c282ab065e09220b1c62d0dee13cc01694be82970a7c17b82f51f0e0dac1978289055a3e1209ad27d100a3e3205bc0570dee430c2798045008e00b400986770c1a02dc08381011f1218b409a8827105a20e447d8717062e0bdc7c6836b06f24c6c7c341358c5a183410e831105ea3e2c19794cb1f0902de8618057016e183433b86f709e60114023802d0026003c1f681351f2218b4049814b104e0874060831706220bdc17a8f8d1f160dac1bc832f1f0e3e1498d82192a6620fc11187e28297181433b83ed116e208c3eb84d10a56104493c413580ae430ca71862d06361bdc27989250e2d02de279862d002600b40238045016e1bdca5f40b7816e0306183831b1f1102de30686f707da0bdc17a836b079a1a4434686890d0a19dc18d862d062237a47cc8f871f162efc197883d1f0a) (ReplayFast.packedGroup 6 0x31345314b71873e0e845b84d2b875634aab51c5a11a5d5a8636b86d3244d54ae18a90d898d70b2c6354a97aa5635541638c8294e707b40929696948b29cc54b82c914895a7e34086ac9cbf1aac30c4c4d9cbe0b4c62655e78f82579ab4cc11b09dd53e62d4877c9cbf53e46764a69a87a29f2531ca631cbe29a2a7cc2cb18894ac62da93bc8bcf07342f34e8d92d60b244ab4c4d858e313272fc2c91479321e6438a3a9ab73a3416982cb186d321e52f82c9149d317e3d2879d25612a7eb4f9698953b29bc72f8a88948f2a7c54e8a469493317c5244a9f953e0b2c1638d5a98bf53e416996a0953f317c1698c869493292454f4a9d94ea0b2454e54f99ac20b1c6444e5f8592290250dd4f900ed284e50d8e5f14260b2450756a18596318250dcaef14360b1c5664a77942a2bf41658ac8949329241648a76ad3f0b4c1658c56ad3b0444290569b87422d72b4ccc6d058e34eab4bc2e12c3d5a563bd9370ad270e7c6835691a9c61ab2b47c2e10b3259a2b46c7b10f5e044caee50e1a1c20c148b8568b852a0292ae2c18b2b895a2610480cb096e03dab43c7bf07ad5a1604f96709a8716046a1568385fe45a2b40d13d060e46fab3fc14d064d596eb2d8d2eacfb0b24640567b88b242ea645c2c9191559e634d9204acef59dc2bb4ff18d364c7a7f2cfe50dae1b447f34fe59fca1b4c7f84d0f8196123a5b1cb631962343c1cf8b6eacef15d426f85c489cf139c3855675809e4a76019929ca53700cc94d82149747165c2be8ba2954b07fc0f981f9154959ce3d887af0de559c6345829cacdf25f425e4b3d967a2db2b36d371097959ae3268420ab2f073cacb56598bf65962035c01d0032003c11c924500d533ce0a7814d19e55166b0a945896cb0e641d283a716c958b60e7962cacd30494b0f566795da07b45b6566584220a92b31c5971a5d598669c964bac96365ab2fcb7f05922cdab2ecd850592319ab2dcd710592319269fcd3b1a72127c2528d3e967b2cf45d356598bfa1b2a59ec2c91679595e4308370acab16842c68dacaca707c41d2963727f20682b28cd531ac632bca0a8b6c96c72d8c5a8839b19412d8e1d2839916c559163d887a50f5e1e74b22564f8d12111ab26c0cb0979592e1648c6aaadb337c61fc2c9187d28ceab68a33093228c2b24c11706f60bc2031c0630849591e170941aac8b4cdc12452cb83e64b2ab21caab025a2b52b20d6130a4d581669c96051a5d58fe03680f4ac57073cb154c5b893e316ab1ec05b02bd50de108820f042650daa1dc3a528753e861318fa0ab3f1934acf563b8c8a19d2b1cc01d084958de0f883a507ad58d6107827aac67181c30686caac6316b495e562f83460684234845d27b505661a1834102b20912b16c1df01f158ae0ef80f6ac530e7c06e562780da05bab12c4d90a711da62cf8768ac47083c1098340ac434b14936561fa8e60e8c0bb9410ac3b00cc94d8fd8a9bf1b14a6f561b8416519ab0cc12d015a403ab0bc4d902b714e429a815b084958561fa83f10a69584e10983f50e121862a09c361282608cc0a3561184c60302b07c067068d58363a5817d0ab1582e108820f2b114ace0ff87c10b2a4accb04c3572949579e0ff83a52bcd57be29d95ef0a69581e9d488a391464f723b4c769127724ec0d151b7885a46dab02c4991a61580e3a483728edb166c386876cac03215c19555ff84ca09347d255fd88d6118c82355fb84ca093488655f78f8207dc2ca92b328992036406816e903b172c40e485390a657daafcc1b72a4923962ed88e911ca215cafbc861064e0ab41b952cb87564b2aab6c5d9094e55b2afac26524352e56afa8b9516a157d6092812719a92e560958b94903b0f1c40e534ba696176aaf9d5250dae544241bc837016d15ce0e68572abe308044be55ef82ae13baaf5c2652bd51f6e03a87ed0fb557b60078424abd7098c7f255e78b2e579aaf4c7c12bcf4acc1fe55e58b5215d2a3fd47f00e136f62a18dbcab2b5654a7d55e3a4ba057aaf0ccb5272e32f2aefc4b726dd200e0198802abbb045c0f45195a32a40bc81284572051576e3198fd2abb300cc7ec804f2535575e0ae8344aa9b553441355d58036020aa4dc041293502de32180b6ab63045cad855d3908a20a410c55d183e20ea449655a981e256a407a55cf8072070ca8c4deb8072000c0e1cdeb043106a6092816e818303047cd83051f79069e0d381c3035157362bc9432a59716649e392cb035120563dc8814ab972f4c6188b31282a308aae4c42501a20adaae3d5b500d21b24aac55c5830e48f2ae1c065048d57069628346ab7f011404155bd978a56ee55c8125164d56e66c68d970a862bf2adbc18f072956d60348244ab430194ad055b38f4a1e74ac955b186f60bdaad7ccdf174e370ca0a8dd8ab5b1d243cb55ab8da24762873d5ab0dae1b4c87355aba1ae1b4486a55a9841212f2ad3c79d0f521d02ad2c0110032021aad1d26103d1492602e805b068d08be924822e906f20dc44792a0ab430cd4123559f890e01a42125539809e54e2acec87b2b371f6420c4ff3a0d2038c7f95599836e022a96ec4830fca4b72acbc1df01e156569968074ab2716cc3be5591840e4b0aac7c11509e156363ce87a90e7102e624187e4816b1fec2fc40038172000c05a52d7806a4b5aac5c05f26114b5e03a8929a5ae)) (q (ReplayFast.packedGroup 6 0x210e15586cd07a618bc7ef412187d20f9415583d323da530c3198f8320d65d44204804f005e038c3f290eb2412024c13182d71086212442287d70fe620a40388121291d068e3e981a30d264a5c25d83e505561b341e986291fbe556c7c1d5db1fa610149258f8300163fac28c94329fbf00cc7ef41a38fa61a4c94b84b50976082c0d185e4aba74c24324806300d205027efc26310cf574c16b41a58c96091a0d1c7d307ca1afc36693f128da5d4414287e52ea6068c9a48d1083474d242bc92f7072e0f942e883cb02ee4b84aad874506ee219c40c9755034a068c7ef812d024e2b4a7efc03b128208a44428fdf10622c92baac1ed03de285aba9c6bf07ca5d443f29752aea30ae492b80612ea15d4e9a48b72aea309d4325974f86c6091aba6ca7d17fe01bc579574b915e21faba4c6e30bd15d1e1dc92f6ae8b04e409d9354ae8750fc1b957418f964a5ab9fc7250e461862b9ec6bf2e771aa4a4a4e5f8d4a397aae0c7332b815ce610487d525855cde2d985e0ae6b1c9c39c52678bf2499c7bb5733896a1af43e886f0ae631f3cac8572f887e1252b96c7c30ef92fee0218086977714c4033842680f71c9c29d407980f6000403c4a978c66103251bca2d177628dc1638bfa948b2a5c52257258ca21eca54fd4a32e492a7654f8a9c990f356c6434a2d945a0b4c1648a26945b2ebc1658a2cacd7065c15e86c92cd55cae3e685e4ae535264015935500ba0af215fc20f057d5c9e00a801d01095c9669e83991a31488691091eaac73182cb1c57238c0e018ab90c3b725d55c7e0238406ae3b1a34221531990e621bc42b886126320caab8dc5b90f095886b10927aab830574986926d2b6a5702b8cc7990f461ce2b8bc6710cd64b1ab8ac66d0cce4b1ab89c7cd24c55c463398e718f961bc209bc0e31ce201c2098c0451f4d001609b8005026156563248674a9d31a0c9704b3184a20134a748214964b098caeb491b809e1b4430e82712b2921b60e881408ab710b435887b70d3616243a386d9123621b4453855b038e11ea58fcb1f16620b24592570f820203fc8a448bf917e56042e2570d8c6a1ab2b85cbe5164e0e6c5f85709964a2ff41d18be2add70accb754c618f7a1ee46b24c5b858a316a561cdd51bb216345d348a998c22b0a310c6211151561e3459586ac4b1cacb1255e58ea257929d1c6b72745525e3959496aaeb00d4aba530f80664c3aaebc6292ae5571e39995d6ab6b1954ada45538b96154a2aac5cf0aa9244e3188912832b175c0ca464f8c9e571a243c4872ab15b8e36d96e2ae0f365c6c9858116fd5c1616782c9176547f68fe9055a0aa118c235845120755c0eb81970508c611ac8125705a05611c48c05703a33a4624232902ea39f004c00d80868c8b19143198674a0ab41542298465239d4156822844d20a95c066058c09094a2ffab7fc015003a021ab7ec05f2ab15bee2a28ae6a5074a0c997850d09ee437a58acb151b855be6283850523b55bdeb6f96f718da0b0469d56f7858a0b3c62b56f5858231e2b79c63529755bc6326848b2af95bae02e96eaa09b115482656ef8b16165c6df5383814215ac0c84def8c5e01046f7503f8a0640fa910d2210a0243a2607cc0b181e12949c14c8385820b3c6414c7d858231f2b76c6df01e95ba60bc881681e7082425b80f2ad9303240784c898c9e090a58acc89162a36f629f8b16991315146de4c6198c20b041678c88977303d4ac295972cdd2b0e5dc8bf895632b0c55b82c91561309e2a08c2691d71ef447585daabff1164a4d4bed97da2feaac3c64f2b0d303e60b849f181d4a6632684870d9543e6b648d70a1b713ec284921e9f8b143c28384f921b53e9613195fe97eb2edc5fa82c91845304e6098543157509a684890a109fe426210ec03300e64a6410e424fa1f23f14134824f1f493f16b748fc4a1f3099c135825121f15bae3278244add3094c7cf56e7adce145c28091a0adcf462c28191828e331be438c56e58dee1c62b71c6452dc318c433a4ac7858a2b1a630cd61058a31825f6cbed07362cc25dccc2d05922ee2a85c04d2a155b7e5d88bf10592302ab6ecbff1816126c60056db95ca151469956d99b16150457d5231a46235ba9fdcd2f06ba2bca911d22327f55b5e24c8d7ca44709ac128910ca3c3488c8f684f923c1488e27b850b24455a6638496989d3f024474f56d58c5a573a555c6cf1ae12a965558aa4ada734ec69796d1894a34e2b33c5811b3d4f7624d93dc954b2a94b3356cf8f5219340ad966aad9b07fc0fb8afaa46348c46cb56cb8c5e526ab64c49f1acd4b9e28592e6a37346e4230844f235546e68dc844d235d5b1e14882a495572a940fb81f115555b1608d852687270a3c0c183b307254dfe2c4937ead871d240bb893aad830a3c1da82a2927724ec3b556bf897a4e32b5ec3f5002e0fbc01496bb827a148a44ec89d11cd21a69e38869277d5ae606f85c0acef0624b3b56b789ba17128c8c45923215ad642895028b630ef42d856b39f92038c818485390de218498c8852ad631a242418442ad0b1ec43d7868b053a5a1404d81e8a63307141ba51cb8b5a1df24a1d3192396250c239846f239d4dfe3dd839d27524dfca4956af87423422b56c08304fd58a60a69628ad5740ac0718fc0ad53084415056a780aa08c2b52c69b292531362d9878094c7) (q (ReplayFast.packedGroup 6 0x3d942579287122e0c1c7418ecb008e147c0a244af8c6618d47b2846b0b9e172c2e4882f116612bc0728e0b008a35bc6b685a7080d22d67b2846b1eca172c2e484970dda1b4c6d78db30b565582458c8b1116a3a2478b846b1c613a263188f131ca338c40bdc5cf0b921b5c86280e702f52d0eabf8828916b22c445a86311e2638c42e785c91686431245ac8b1116a38c25a1c82f1166039c25748b591623c5c01885ff0b9e172407384af116a1ff44188039250e245ca8c9369060e39b47548eeb1d7e043c7b6492b9ca21c34943490ba4d25352458c8b10061241645b841287f3118c1fc48b18c3622b602085cd0b92142c41e83fe91570c6c98743f98b9a172428583f9107b20f42a344358b9e172c21a488b8a363272136c5cb0b9209b227ec4ff07fe4cec209c5cb0b9a1bdc266428d8b96173437b84fd051a2d0c266428d8b9617243b184fd0b4500fe2e585cd09fe1bdc01f892a84db1d8c2d1403fa6761332018c031007e532c78e403f851a3a241368e130d3e3d5c01f84131ca51a7e2e685c902ce13ec2a4974b0a9b22dc4614413806211ac22984691ed23cf47b086850a3255a4008840c84db52ec01fc0310c6a3da42358e52806300c4772803f1ece09bc209403f807e3c7413694c31c2512ce464888c882700fc78e826d1c2601140188ee5051a3a242e785c924b63da4367861d095a22d441893f684db173c2e4854d00623b941468e8902ca22d43fa80e904da01e2018c413006110ce2e785cb0cf210ca018c0312e923d9a209c0311ece12cc709932f116900c61468e890966384c01885cf0b92104c12582751d4203a402684af00ea1fd445a44138966384c2e785c90826222c457854d81d212ba209c03f1e3a18cc2598e13051a3a242e785c908261b3425688b1119217342e481670a99104e20986750c923ca2259c03f1e3a0114259924d1ecd12ceba788ab0fb212cc4598905115a242c01f8f1d008a496c7b486cf0c3a1a7c32f824b010d1a7e022925b1ed218742f9869ea9ab173c2e694d4ae9f173c2e484af01b25d24aad8f6690fb23242a4403f851a3a242e785cd0b92143401f8885110221f441888c9115a1524257816902ce03647728e132ab63d9c8628e528827173c2e68413082a4a8431c804f1d4219d413b8e12886b024c21a45a583361692ba5c5cb0b9a040426748d9910e2362ba4c5cf0b921b5c25655e9822200aa708c7d10bc10a36af4828d1e3a3da470880470b9e172424b924b0c663d9c36786e99ae2359c6b787d10dd15ba60278414abd30a3478e95db8c6a1022708ce111ca5568e28f971e9c230a3478e846b08d23da47088f60a997119472944b38b9e1734025805f082a3ca2146c5cf0b92394c23280e72ae25d2c257417b896622bc41540979072025c146817b0fad52fe3e483de8473006c11c82f0a87b18bca655411805e01d2a05c8271fb14fd6448932f90623f6295dc7bd0bb54a5e0ff95e894d329a4a1e8d6f0942359a917c3cf0e521eca196c71d0f520cb410f82bca40f1a8c95d51eb8d7e5c427eac0a31fa9449e35f86f10dde1924ae9817309221a1c05184490baa1afc1e8924326824f64433872b0eaa1c2a834c53112f9408625c80c9028236560348d949feb19b433386189fe71c9c39d4feba45e09227c1c31b060e41f200fc3e506ce007a075c3072041007e3e986bf07ca4bdc0759361053e0ae435386a32932007a7bccad100de29426cac6550849007e1b1801f2e7e1ce23ffc72f0a7503ae35f85e90dc652540754121a7b20bca075c6bf07ca1ffc3e992f727e20ee409085d10d9a0f2c07586332496004ca8494330c6610142d384f326b6530c1f282ab0ba20f4c1e592e10ebe1bd4316922b1f0620423ffc2932ea103ae3e9946d25ee0ee435f83e5041650cc2e883cb01d6498432587ff0b8636540f480d12e9d36562b392e08fff0f94930946d27e250cc10585d10796169cba88291056207a40c8810d022a149a075c66d01d50f16a0593be81d71afc3e9946d25ee0ee41f29433024252642e883cb01d6170c97086672b321d542af932f13aa1862075d2f7291217a43e9946d0d7e0ae4142814103be02ec10593f509764fc41dc83e52ba650cc2bc8497072e17442d383490fa60f2c1b192e100f6556c3af88670a4e047c7bc80eb0ffe346467c8aff1b1e36545c083c505c207d4b7448118c5a52fa075cf790ffe03ac7f58811164e01bc553481183de20427f5cbe500de2b7a408c17728224efa3ffca6b150a28845418a1514ca0f140be81ed05c2205a075c0eb154e2b7c56c81ef2d2d03ae0fa8cf302de202c40888610ffe03ac7f593bf015a34427f5cb5716ba4abc5bd4f79978a32d45a28cbd15a2294465b806f085a02b47bc4fdfab4605027e9c019019a091c0a044bb8fca12ec2234f839fbe0302433c7050e021eca16dc72b0f661c1429e412185561f4c36683d302424d84a1982db20d209943118f83208e01044334f838c6a3844a5d922b10cd0b6e3e982ab02424d8435f86f1096a0f9497b88430d9a0f4c0d192070d9a0aac0d186bf0d4e0a7c15c9127124e20fc41d8883108a0b6c7f994bb1f5647ac874862f0a1a383a421d0010fca12ee066925685af14649c341a3a18a0994415884705ad04860d183e50d7e1f4c3669749252e12d425d95d323ee0484421955b1fe9) (ReplayFast.packedGroup 6 0x12fc00f84c0a61f0244981418983120472981d3030bda17ac117c22f05154c0e10c8d7b104e17cc41c828aa4fb188c13594f49af7553410c4d758fa61baa5a1c2e128e604b4b5a886493df56d406a8d9493db073c96149638e4e14d2482c3d10d8e1eca462c201037922be3248420831b06346bd45e3876e4f5a1eec20707b912b610485e2891f0494669445196fa32fc0928afa883f1d6430c843d0ae90fe6a47803d01fe4c0a0e4c18f0eba0e420a2c64929a500c624b8031028a24141fc88af24fa178493185a90b4e073c0e884ad03922d0c2029255091e1ea436286c10d7a5a7c1f8853908a213844e68618839312b41fc849724fa498c0e981d1039e24142f085a726de22bc0a285c7118a07244f789ed083d23164b18961083f107c46287a929be138429c48c58eb21ecc92a872b087a18620e4c4ad07f2125c93e89050bc2169c2d48579270a17a42548b771a66361c3c981c90f1e0ea4a46881912721dac34992651b0912b61fc8905092e49f42f085a70b9e35d41fc849724fa498c0e788af00f612b40a2890507f2125c93e88af07e223141fc849724fa498c0e989050bc2169c45781450b8e1c9c95188b10abe101493a8450918b498c0e985e10b9e171c4f587272546157c27086bb0f6512b61fc849724fa498c0e989050bc2169c2d488af028a173c2e387272546157c3d9969f080a359c228c031028a24141fc849724fa1784228855d118a12b293ec7cd07f1107e303860b083a107a457c3f90f9a173c2e68d7707f2241424b85e10b4e17346bf83f9092e498c0e889050bc2169c9b785e9028a00c42e68405095a124492a86bd148d114645784511e012d0e5a184ac9d07143c7414b4389e6103402385071686157428784f91cf535ee0c4802a9af3141c5a144ad8a16141c27c8f0d0aba3c2221fc01124f90fe62e785c91af624140a285c70b92125c1fc83f50a9a13844ef94df083e14bc20e87590c3210f492a81e501961ecc54387cb1b2e12a46b7441fa9be1234249843d03be1ffc30c43f98b9a17246c58905092e4c3c1fc87a90f4a122ca41853887f3125c987841d07e224140a285c907f2277c3ac43f9920a125c76581df24aa10fc0ab930f083e0fc41fc8145006235e47a884ad08261f84440933b07f200c42e48f1313be18ac1ff802d005535e624b930f1d9614cc2e381e10f66077c92a841d07e249b40a285c9265e2bec67a8d6f0f96365c97187370f9e5b446cc94c706a635e299dc5c91ade2bec20284092976558cb168b7d150e02b470c81671bc54cbe2e489dea61f14dc29a81df0f52124a951c7270a72073cb894f6da7720f5a770d3f907ad3b2e39385389ca31f1cb9b4d798d363b82482c9050f9a241472884970bd2172c9b78ecb0b9e172c6bc8d37150a1af492a8fd5058e05cc6344f25ae2a1eca765cd931d9635b2772c7cd26dd394624b81d124c61f442e785cb1ca235e46b680cb1d9712a45424e518b96364a482c5cb0b923642466d4bb01e912b627984ac916b063c9d045e78f8e16a42f395e488a3114478b48af88ca113471c47598eaa1d6430c46cf8196124a32dc0470819168ea7e841489fb18ac27e454d8b9a17246c544af8c8e1cac30c44ad9ea2101427f8f1287f300c425783f90d9e173c2e685c90b46153432d88b508ce141c25688af0a8d15362e685c91e1213e42a685468cb7168c0a280310cb6231628784f926b639ea32dc031095e1b3c30f81450dd2230c46488c5116e240c48f84130cb617d49ad8717063639ea45acf4d09f224122d1c4af0d9e22d43498659092e168a45ac4af00620fe42358e31095e11ac23381451c8a1f7628c840487f3187c1fc467f8a0e3c32257c0310c3e051433f84af116a23342068f25005a011470c8de3063609ac28781670fba01dc00494ac919b00c427988cd0a321ba446188b70826390a466ce51028a23342048524919b00c427986e9119a20c428e8e191156378a744c7cd0bc122d633f88b51ca30514a5d48b58cfe051420488b4915f22bc463490591b23d322a6c54d082522d633f84af006222d472884f3120a1ba427988c3119a22dc41884131d1214644558e7e9d1322ac73d490589e6381c3748519118624147014e518cfe4e1c2574e0b824e24ea6f3c50f1bcd2d0e2878e7e916b15e423493870a4a172c2e688b4895f19fc0a284af29763832257c0310b9a17242578f5d0a0e151c33f88c3116e104c7a98145119a20c45a1851d11563a125a1c40d081600b40238e0d16863a12257c67f028a00c42e685c926b63a142878547118622dc2578404968709ac18d92a28cff394433f803091b3104c45c88c50dd122b601d843511260fea33fc61f115902662e785cb013219fc21d44338866236413648b18f965cd20bdc7cd2e69051601888b102f60512374c5cd0b92151a2d1c5cf0b921ba20bdc6350c3605ec72686cf0b46101c02380451c32378c18d826b16864c3a2d1c6351c9a172c2e684f30b4622dc2098e430a32391423388b59ad6135c6b645a389e617342e488c30a8d12be279851908263d4a0a2c8b10c6a18cc0188f651c9211ac45a81451eb60a347a884af0a3a3a0c0cd8b72895f18cc0a28f5b0c6a22d47b2846b095e011c74185151ad112be235828d1ea21d8c2e585c9095e20bc46f85070b4512be48b93651d0505163198635116a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c925fec011271d2dc613595d894f729ec51c82d317f929ee16782d114f52d6e15688bc96832d045b28b7116b53c5631886e30d593c463b083be9e1f0b848954f038baa4f7a77fc595263d3bee9ec82f89dd317fc3564373850a0dca769c17706e1178e10185e29d9314a4ab485269d7b0dec17c4ead8202402c18a85ef25253a9e02195e8961f0f1c0a6880096031294b3c4925924a2c6c584849b161d249658089249d031e441ba4e6b8fa60f7a720c28506e138be1dc94be9bf31edcb524de18fa656426efc207257d356e3e783e298b31f3ca364bbd8192562492b81e90d8e570a599cc3117fa2ccc164839b177a0a3c5f74c4786c63116394874084d35b9c13449c18c0a183417b815892f327044df802a92ef25e44bb802a88cf11a42339044986b30d42328471243130d68f4846b23ad2ed63428448975f19cc3764b558cd619c430c4b31abc607a229ec7a30a7928fe51f9025205611348144a3f947e4604229917e947f11948c84a3d947a2fcc62c82c51a8d28f6b8296f51831289e2318e80941f0facb3247e79f06453c18290bc8dab18bc31191868cfb13dc285906087d7184430186ac8783183c30086ac857f084415f42e7840a5c4a172c6730f960d943a04287879e0554aee82578e520d0a116d3e7037102d635d86ea80a302d402882a484431204ac540b59c5e02d40718df92a9208841e883cd2a1a3bfc0288f1508be19e41a895d701fe209c3688833110e3c4405b8f771df611dcac540b5aa9202d2110c3d1079a543477f80511e2a38bc22f8351079e0f2c11682c1044233aa116c3d1079a543477f80511e2a38bc22f8679016a0b2c07fc6292a6a575a05ace2f07a20f34a868eff00a23c54aeb803900a702d4417405180a20f341e88053050e1a1c14e8e2f01fe0c5c78d40ff807200841a8824d042a209c41787fb04ae3af407f8f9100720f441e682872a1a3bfc04980b101b2038c93b8df8844b18f432f40ff87a20f34143950d1dfe024c1f5839706a2074c1e783cb1cd64d0c0cc80ff01621f5c163822516a9014e02883cd07a2014c753950d0d0e3bfc14e8e2f07d6024c717803900420d4412682571d7a0bfc116821505ce209c00488330455095e1e683cf05e108b671783cd07a20bfc61a8351049a00e417f821505ca2cc46fc822d01b249da116c82b108e20bc3fd82d5073602c2029c397050a0a82028c3511dd20a7c753828700a237e402682571c5e378498740519dd2014414f82871d4e0d447178a0f0072093477f89271072209caa5821880a33ba414f82871d4e0d4410f8ddf07823c4431e82590cfa38bc13e953d007243141a48a3d104e20bc415805500a6014441c88330ff6211c77d8927264208b477f8a3f144e1aa45d782d505b202c436a81f102ee1f9a5d7c0d901ce55147814a279c5e54f414f8287079a0f2c1df8a27032602c40738f03090249dc8004a3f9c5e00e4a9e83cd079e0f441e585ff0d561a9c17983bf1d7a064c1708d5b016128b62408446944f036416c86cd298d19f671783511e220964774829f050e3a9c33e8eff124e20ec41c924f104e494c43c467daa7a0d4478882590c7a0f340f283c103a60f441e5842b2a1e3a9c1438bad175e54bc01c8879261e209c417882900aa014c02888390ff6222477d828b0cfa289c06c80f70162125c24081f102ee15545da4a27945a1972507d50f007254f41a881e503a60f44143824d147a015477d958b141e12047698f0301ee09e40738a26947b3a9c1a88287049a4c0a507d50f050e0f3c1e8958b09023c0c6238a3f1c5e039c51e8353141d28fe1a883cf07a20f2c6228a3f0642039c7208ebc988f3b246238ead2b153a760f281d301ed311eac587b103ca495425c8c472b2a18c474e4c479e1e0f3c1e88279188e3b4a787c1e52b161ec492a84b9050e3c3c74ece9d1e293c3e3189595053e09e477483d51da53b261a882550c621924ac583f10f62079475692550dc638bc01c8ec9050e084434386ad0c321d8437a8f1b0e2718b4188871304313b261e883cb18ad3ab60f281d3090203da74ec0d908ee3bfc717803924cd311e623835315913a061fb922908ca11848314e47a4ba382602181429bcb397c3bf46a18cf61a82531cb831b4a16646d0491b81221f5a30bc34f14c513ae071891a87cf17542eb88ae845318bc131949a8007391c1f38e0927723c3c30b803909d624641258f4501b208a474e86750c623d7c7b1847112823794442831b060e1ff47408ec90006010c0878f8e9d3b13ac74e89188453036472381e703aa1b341148f5f0dc603da114c471128208a44428f350ffa2efca8c8eac9e8b4d5c2e885d714d23d129dcc3e726de382274ec64b049a3a72275c3e71c1213ac787936fa98624627a7c31b102113ae72380390c5e086441788830c2e383c2758f348c2f142c7b144eb92824ee21f3ce47007217542e986171ec618b49b78f35177e3ab404882630432209c417888327ee3c3c1f383ff0fae13cc27f80fd09d63d3a9fbc5d30bae110c22285fd00494ee62ab8f5ea6df3d8c3168e4704c6024c1f58617007208649dc88271e1e1f5c9b78e8129c224629dcc62f2bfd185e2ea85d7009a013c30b53a18a5a52da985c62d26165b929b7c10101fe3b244888f4ea6d3129495d45038202140c269c6f709a54cee31a94c6a65f) (ReplayFast.packedGroup 6 0x11248a784810032008c31286f722863c6cb8b8643098e208c06c8bfb0fee3ec401780b081b7219c64e409788e201cc8a6808f08d6451c0288ec108e6452c22f9145041e192c04b91490aba3274b5885ff10ce1c042ee92b90b75025e2388073229a038404780db02a2025c29581970a5a450a217c5632e390546238807302a1104605c82a482a313e48a740db88e201cc37b914e812f132403984711f6200bc04b824b04ea44b459280e3104e20bc45b87f309a20024a9f40978c9611c42358073228e014476084732296117c8a280970cea1b9c36f80db0d1a1a449178109848e4cac030925681b71b7c373864b041e0fccb9f86191e361ecc3aa88e3096a16ea04bc07308e23ec404b8f5e811f11c42358073228e11cc8a5845f228a13cc28d914f2292189437b808f1f6208848a1852d01b60384877410380863e9a06dc64307da117c2388073228a036c23b87e525024462070c04300ba09dc04340db88be11c403991450c86015420d8891111a21043f08b5b099a44642a78fd4811f11c403984732296146c8a4914f0dee13cc235914708be4514047914329b21204324911926123654210801921de14ac222854f099a2304055c84116b5023e279847308e201cc8a5851b229e452437b847100e63aec047409788e201cc8a486f71d7611ac8a3845f228a4944047914280e711cc04b807301565c7a039c47308be01cc04b80db082239748449087268e1464279908d210a1bdc047c263011d036e21880ab2112530c7c440ab8812147c3199170812f1044039845f08e6025c21880db0c3a421c28c908d0806421204bc47308be01cc055841101b6025c217908481b71874b8f851f0a3a45d4201916a812f1044027802f00e611cc8438e611cba0fa4264855d1faa41d4048867b16e2502c9fa87d701c2036c04b94b702a2042440f408f8a5a013c01c846b08be575c413882f0fb222dc04787f308321054268952900ea18fc081816b01b61552217d3f52741100e296863b07d213e437b84030012106444687d9109a23ec47f88250d2a1c42208c07308d6117c23980ab0822029c8b195a32105104683f95a322a502ae8ad95a32101029e92884812496003c0089501084901ce239845f08d610bc0398011014e10442798037023e492c26784d324a245a4a9280aa89a713cc8aa95230155133e01b8f4e8823492c208851922a245849289158882341148b144038dee18ec312852d09a222e445b8889123a3fe2055c6f71021029e201842f014e14641f48073002213cc18d8917104e20b441488b711f62224269869902021bdc05584cf0822134234cd24d22d9134e312902a899f189437b86992dc9100e21780a70a3213cc8b7800d1f7a530ca5d91770c3618ec10e82650cc10876483812f90624312053c47322ea11cc21784f30c4a029c267863322e20c6c48b863b105a20a447d88891f05029e21784f3009e059c0974073885e13cc235845f08e6100c30284d300e614648ad916322ea059c0539153009e04be312821c814f3edc92c407389a628b448084d3080617f4302842f09e6117c7c8924b001e00348aa84250902457a006c16702020fb401b804f0a5a3e3c2fa8419112220243fa800d025e029c0394f9189a6059c080842f09e63e427c7c167020200dc027852d09a23e3c4604fb7801e3d162408424945b134c21784f308d64584080916902ce3e42269c42f08e6100c2fe84cf0a3252ec7db800b2495133ea5d8fb8880710bc2398403099e52ec2698fb90a323eda269c4cf085e134c28c8901a2de18942d1c1671009134e239845f08d6133c7fb842f09e6456c8b584471e8a1204312915302ce013c10ec31b122e087441780ad100e0012267c42f0202100c279811f08d6492c00584cf2a4a059ca7544cf885e13cc201924b0016133c22f94d722be28b48aa44cf8202117c02780ab009e457c22484470a5a153c23b85a3099d100e21784f307de11ac22f84730c0618cc20184d30056012c480915f22d245dc7a28449088e49448b7854f08ee4554080852d23e924061f7842f0806180c269802b009618cc235845f08e6402c7fb8917104e1f64480851922b645c4a899044920318cc8ac916d088e494423b890122a141168ad925122a5402e1f7842f0806180c269802b009613cc055c10107da00dc18d891724d602ac41344d3885e18cc30d85fb09e600dc22f84732016134c8ac8f4fa2be1bdc7a744d3803603f408f8449088e153c0c4847702ae109c269916f22ee455431d852d2195134e18d8917104e20b441488b711f62224269916d22a240ae31d8f82a017146426f844922b53e4618d94ea9e8b457cab49174885f10bc0098406885f40ac7a2842e9f1f20243fa812f015a01ca217cf8f00da047c3499347080a101c217916d02ce3e427a2cf452056402c7c7845f1ec6059c9a38f9122b93d167c7847322ea0c6c48b882d11f63d149a39170a057402c22f84730a1e13ec8b791751ec6457a805c5ff08093fde8b191572ad245827d9c47729813e4630e80371fb209ac4178803100e1fcc0568077001204ba7c7c45f08e610c27c1cff70e353d8e2ae84ee88631014a0084070bfa3ee47d98011086255a47db4f5f8c66453a7a2c26b007a015c2fa93d49e6b0c1c18b831b20f53c967928305062a4502792d0af05fe423278dc7c30dbe)) (q (ReplayFast.packedGroup 6 0x3fd476581d30e0a3c0a5e1cfb9178526464cf8991059226627dccbd305922eaa7dbc6810d061eca7d8c999129e0b1c4c84f91978628a41638baa8fef1fdc1f14f8f8bf654b27c1c62f2a753596366880905a628c2599cd6519622ccc52f4d659aca293c1688bc29acb0b3c1698a2895432a841668d649ac70efc1504d5d8d8618643439256955b2e54556812d15ad2bc66b18af10a8635727afc7990e153d3e8dc91bd235a11bc81a4f1b8e5251f275dc7c30e8139762ae85be9aab4e6c15494af077d2d6ea0e964f16b529c616782cd15212026538880917e52d6e3f282b8917322e45ad8353069e32c2676c5451b9d136e26d8c9d82ae3b2a64ac3bf0551320e509854514911106067844098c70edc9924c4799be129c52f4c35986a1b5cad54c35a3ae1b4c8f44c1d895620525fdc7cf188d2e3e10480f696b72b5c1a58aee96670b345e94a95952a428c28590ae952b143428791b294f350743f24a4b96662d041d49708945b055c29c49338f4a0ae2480d18309f2462a45ccc9515ba0d64676488fa17a141c85b487d8a1a142c875484d8ca21c9c214484588ca00ec1fd421d843a4a42231cc3520ce30d4231905a8c2f185c5094463986a118c82148418e520d1a41fcc8318ba0b146aa483bacee1702412c03b2115208e04980b2903f099412691028feb09941269106831318340c447e392661fd43f1480985a2351a3fbc1d105791fd616182c114f11f8e52582cd18c51f5e24e8c1c8eab032c06284468e031e6c3d486f085471aa415144418882495234cc62f2a3d1a563e68ff28bbf1f0c3bf87a3295d156e06482bc8aab430c20344eb81961af425c925489a74a2cab844318936156a208c55d2d310fb614b82598eb60e520c4c293255504d61d082e1255e5194a0d40978c7a04d2039c04d00e5003627d800c80e7096ca6e403780e611c404b90ef006e431401b82590da218f430e9506812f00dc30e845f08e201cc8a2846b228e1b448628265012d02ae0f480ef0111027622482551fad025e0709143011f18eca83406b805e13aa01bc07308e2117c8a2846b228e025c87780e1228611cc8a5914d011e0274325907d0d2602ac01b8019014609142089256806f11c4039914d011e41f404b90ef08be4514235914701c2450c0558473229602740288ec1006e0174032806b01e2177c1038431023a4b848968257220104763468563089100de2388073229a023c83e809721de117c8a2846b228e03848a180ab08e6452c04e864b041e00dc1f980511d82091412382550aba159408e914907da49840c481e9005603bc02443eda0fa44b43148261061e4cfa055c037049609dc13a8fb1225a013c05540e189023652035c07308e2025c877808f20fa00dc8a6804b00ba3ec4035824b04ea44b4055c30f02ca04da035c06b00e611c404b90ef00d2450c22f914508e6452c2359147229a023c04e864b041e41f41f980511d82090c12a855d0ac615940559149090610f407084c70dce1ecc19ec66d2e7d09567ea8173088901ae0398471012e43bc034806500ba117c8a28473229611ac8a3914d011e027432583f300a201ac08e8445089217f4346819504ad0476238807308be4514239914b08d6451c8a6808f012e43bc04e907d00a23b042ae85630aca452405584830902450c07084c70dce48ba070c64b00a23b042ee85df0f6607a427d833d001a570c13b8fb0815715942b1864b0fca593c26084bf24ae1b9c2ef8feb0f660cf40f4409d841e41f41f981d903be018404e848501564c242ae91432292047401580e1097e169c2d585370a5a13ec5c780ad152903860768048812f01cc238808f20fa00dc235914708e6452c22f9145012e027424280ab088e1f942ae860522325c3c8a4806301220fb48a180550fc620fc5ad409788e201cc04b914300aa038412a911908be4514239914b0d22028cab4914908ee190c12695d7104e1f64296841a84ab0244238846b00e6451c22f914501c2120c23b80972286015432183e9011e41f401b914d00a23b04239914b16b60ab441f883b111e1f8c927841b01fa5c3c05b852b0aba0954278912d0e6e219a267c87d11190386238846b00e6451c04b914308be45143f29119012201541f4808f20fa00dc8a680511d8211cc8a58b5b055a20fc41d87e3249e5c3c05b855d04aa5ac4b8e92e12259025e0398471229a11ac8a380511d8211cc8a5845f228a1204984801900ce11142b281e90bbe133a047c47100e64534235914708be451404b80e109a6023c8a184812612036e00c8444815702742428444811f01cc23880e121de11cc2388073229611ac8a380511d82117c8a2808f0bba134cb5880db229214b47ea9119254202ac44844d380e611c4239914b011e16ac04540e180e611c4877808f08d6451c0288ec108e6452c22f91450d2603842a7855d0ac6452421892e1229e44b437b84f909a61f9425e84bf22324dcca4a8255055a2eda269c4770902450c32180550a5a49c420d44cf88e211ac039914708be45143f284bd097e446436680d9055a2d6c41d8845049a0b62218c6df090612f2070c47308e201cc8a5808f0b7a06dc2dd86930f8603840a8c7a30efd0386238807308be4514239914b1d820144047846b228e5ac42dd87c301b645241f68fd5223219ec04885bd03260fcc3d9868d2e3a) (q (ReplayFast.packedGroup 6 0x27744c589d112b610b405683f087831f344ba85b30b4e0f044e789dd13d2279434d9191085a274469695df134a0b2c4ad43f187e20fcc1fa90490a5a413a4ecc49f0d6223aa4eacb6513b1262e4c589d4a37311648dd51b1875250b49fc944c916b22d42e04975a36225d28c8c3f107e60fd48c851b18a8227524c5c5b513154646900852d23e1461e5b2917193b2150c4ba516d885a4b7a8b5c7290e793e76131824d1f3945760f6961ea2b71ca4a3d515983ba1eca8abc7290681454e0c1838ca2a318bca4e437f8f9e4baa055c37f0155453601c930ea2971f3c1ef51498e520b92494c92900ed45163d187990e79450e32196a6a24f054439d51078afa581a882c1b70a4d12361f883f30d7a12d42464f3583f24da2792cf351e49440e19b8246a1cf05341e3939528590f8610194668777080c1dd83e081d703ac83250c38e924202810c1d126bd3a4e0e894669cbb1afc99789208d6b4f1c40a86b49acb0ee41544d6186ce38ba3b4c12d0e1a1da26aac3a3292534b636483f107e6035424a4ca38e52058a5b2c7272c292d0635e848c949707fc1ce92048f0f03543c349ef86c60f7a3dac3630e520d0c0e792be816b17ec303866701691946394834126ba05622b6d24128390dfe1d48b4081572d045b28ca2813b0274055837e82bb50fcae840ab81121f2c0649021224e59aa04ec37f07a23a4c04e86492b16565482294d3283a035436485fd0bfe18c49a9815d2b4a4e6c8e782a905ee0d0c97085390ada02ac92a8569089115b62b68191077a4bfa1ffc7492e8502761bf805f013a06140648088813b027404441719aca306204ec17125a2365402f837f13de065c327924102e61944b448087008a010cad2815d013a14e43da83ff01ee495497a82010d223554a578ec9053e292c72e95cb152a57cc5e543ff86fe02740b881972482057432892d11b2a017c74989ef0c9e05cc0438045008600b41e880e10156377ca5783ff055235540d7894317fd0ffe149829f0d5a186c1ff8bc516030c5c79243ff952a0864417882d110623ec1ff90a3236246cca7691388f6b193c9ce417186fe065c32792410ca2057493d81710a710616a0e95590579027686192410ca252bc04e4171a73a4b1204ec1712186065c9208d950112017c04380450086473cad2837f0c9e27bc0c282cf0f6a03dc92a92f521ce0804574940501391ed60cb815d0ca214e46ca81730caa083c1e88e9307e2038407781e90f6a0a3c149819109c218dc30c47b582ba0f440f482cf05520edc0d789431a5d06160b890c3032e49040ae86511b2a022402f9689010e011432789ef06fe0f4474981850f6a038407781e91b66250c6b091188f6b022407b92f5040235520c2c1712186065c920815d0ca214e46ca808900be5a240438045008656941bf864f0caa27bc1078e9307e21ed40c2956f01ee49541009119013a138431b841e830b3654b44819702ba1944749849701c203bc580819702ba0f440f48d952d1206146b081bf076e34b26b0c1af055134b64a181bf1a8e4c441cb835d252d2c0688c89431ae11ed604481731bbe2b5c58e83d122062bbcb0483a710de0a3c154886115c60efc3a4820126f207a20b8d0c3032e49040ae86510a7213246ca808900be5a2404380432b4a0dfc0b9864f13de0f4474986871602441488385792ad2446414f86ad09220804a2595810bfe125c96281710ac21d7c1a187b306921ed46ef8d612206176c4788877228634b457794a51639450e6508cb119c60e7494b4d2d9a764a5ca2683991a5935866b08d291636337c6ea8dd9289a1d2c9da510786fe430c044805f010e010c0228b01220a36540b991070a525a2439f92d12b5e450c1329510a2872b5c2a28cd4a20b430c9208651295d2c061bf90c3032e49040ae86510a7236540b986872b4a0f4416791052ad22c04248512b8eea1dbc3d94b01811203bc6ca9689032e49040ae865113de3a4c6ef94af223202aca2581851a7234f46528d0715ca34bc5808d36a2335ae42e25105859e0dfc86192410ca23654044805f2d12021c0218173295e377c8829107853e06fa882c05f010e010c02285292db65942580c1f907422c02881c1f903fe2bba861c37f07a23a4c02f941d2ab20af40ec81d101924dac0228ff9103e1304861437f86fe0222877c2c51481432e2409000a18757ec073846514f9422e43384eea1132fc41638bb0a10f0ecc882506398160b2c5d846518ca21ccca694fb983165a2a5fecb27102a2f925c8c1f30b024d2a2c7c57d0b2e163c5c84439819612e407b437f9f7210e482290630c92562caca822129a612dc2fe86310c662ff4b988a3d05520a944a1873d0f321f0c1bf9085ab4a0a721bfc3b306fe1c7c2e0507da0560a925fed0630872565431885fd1f72017c2438e9305520a9404395a517fa40ac1e692e0844f089c0288f3788e2116479b5063a0fa418a840c59903e64c7a83ec7cf208a1ce283dcc2f17d62cbc833c2e103da1684b34506388725bda822c6510e4e534a815c68f07020a7280ac05f28a510e67dc84b92b1622c421c500b903e1fd422c8ff9849a099480a4ff78b2a163c6124fb980be3ee4b7b83cb0f9e081cab7962b12fa562c42687389f730fc43e58fd70de21bbc324958b29a6032c7dc4fd78d7a5bf27dcc4eb0d0a1f2cb7f962b01ee) (ReplayFast.packedGroup 6 0xe0e1c183bea5c71d443bf52df8f6e1a6ca1552d18616085a276c51b09d94b362d385e5039e037a963c3bd037d4ae602381110a3a050a6aec68f0c31199632582770ce9198e33285eb0cc519363269724802f005c6ae4e5f802e397a05ac01701694ace00b941e867b005c19e4189802e0622753c0171d4d2d5600b8b549bcb005c6f2441f802e107a3acc0170eb112be00b84ae831b005c0c6422d802e08b2955c0172e514aa600b9744a527005c9f3528b802e5c52944c0172e7d4a0600b93a49feb005c7fa5207802e481a938c0172b8949ae00b93eaa4b3005ca6f5253802e557a927c0172ab9491e00b940ca48b005ca3c523d802e522a361c0170d8548b600b9402a40b005c94446bb802e1aea900c017255524c600b8930a3eb005c97151f1802e4b328f4c017258d478e00b9244a3bb005c92351cb802e48f2015c0170055186600b8618a32316aca19480d90e621bc42b8861101945b6382855f09e1282615982a486df0dbc5045159807a28de37c8a3693e30ecc09e4977804e0074011801512ee150c4f85069a0d24c228abc7a50de1076e0ed91589083084c1078840940b17fc50249ff8a0e27fa890c58922d926461e980aa902f205c4c850fd876a4f32580c397160120962328824944f125c51348ad88b222b286dc751239527e6020943c8e571cac4fc5075830e41d24f7c7cf13dd3af608b8ebc91df00e44774f4b8e4652ba630c7c118c1110636084409cf300c473c4f0580623c12700c0311c013d1e0188f469e8700c47a14ec580623b12755c0311d5538f60188e3c9e9300c47a44f2d80623cb27a0c0311e813bce0188f4a9d3f005c15580bb26a93a4e1d196c29d1b07cc9a54a058c0e5902501c0391d3d2806135961c93f3181cb0b49d98b3a5bba4e4c50f21b526fe0f8943a86db0db44e549b5817626d416382cb139126d674680ba9347032c92a497f804e005409e49658c06182c33a4817902e02ea47bc40f1361205e16080bb058a27223b4c58d2859154e3e892a8881f084c107836522ad0f1e0188ef286df150c501436d8b2a26fa192c36722950c8e0bb8768857f080c9f241ff92b201bc4b940bb9346083c10895890176268c15f919123d2130a05dc9a3064a02ecb0591dd06da12848f4896a81770c948f189a306de084c10782112c16526496a82b7129e1ea435787a512d602ec0ec81d103be50dc1ca94670f7a255c0ff895512a617242078323078e25b44a889d906964a5c2bf85910aa50f1e0ff83c7077a25444a6834b05c205dc94b88170b2616044b2855392c2037c4b34323878e084c1078211227a448419190fc86df0dbc19291e31346084c107821129320adc3ce87a503b207441ca8553132e26641f1899328da0ee44c188151341154e4d1836f0aa626f2390c01d002a020a2a9c211041e3a4c15b436f864a268c169836d23d20dbc207c3972d510dbe05f81fd041e0844a4c82b70f521abc3d281d903be50dc4da836f06a625fa1b7c7c107860ff494b88750af2229c23e847b081e10ac29d85751402281439081530aa50db615f820f04224b544fc4325a322268c8f1899d23d2281c10782112c160adc4b481d105a6519c4e3432386da0dbc191832511ed47a6107821125a9478e4d1820f04224b544d182bf2c1647a48f191dd12d612844fc51e38426268ca4c87a50422083c15b81d9072a1ea4a1b960b049600549b191e305a225544a9895105c23e728f1c21312d626ec4da897f23c626aa8f4c9a32c16464450382d112d1478e170806f1f6947768c889a3057e478c8ee8968a3c746444d182bf0956128c4fb51dd893e257a8e8c79926d946ee24d84a912bd0afe06a86c9057d46464d1960b2932083ca0e821125aa0adc0e8879d28dd461e3549664a2a7129494b438f842608441da838e93db1d443c04341842608441d9915285470ee410882a2867f0d8c109820f06820cfc3cd89ec9d031f3cb90480d9d020caa1e0c1ed101a0f024f0c18f13c145c61048944a20f1ca41b450b586ce022283ac2eb0729415e364964ea093192c13b93389d5b3664b2a8b7c9baf18f431182530cc134b63928656810b01140424b9792b2266c4d489df139a26f44f384a725652d961d38b8c9697005c3ab875b1fe929c60728958946f0c1c40849ff8a1613e48ee49fb8a0e141427a91e293d3161c2cf85931bad279681a91bd0336429a4f0c21304221d741ca49dd83e207bc4ab49d992a6255c4a8896d12aa52844b247e38fc628da2b8c5770ae21d442e249d593aa0e9c1d28b9693ab335c1d48b4a901306647564171901229c40b849d18c621ab24e7c3670ce609f24d2c7cb26c121761af885d105126363d2878093171ca41a249298f9e0ebc1ef4035806a24a24bdc46509fe415a4bac753076a444a432d1932059184e3d187808c1f560c9a491d108be411a304c499220d180610096c887eb41d4183907687df07449cd43c187464d3200bcb65002d00a6b008864802f0f048b8897513fe51d41e0802907de005c1fa96bb22e225d44c6860f0c121804309897b078200a41f7801707ea27ec09f8127245a42dc27a90b492eb0f044c596bd12e9262e1e0947513c12406480850b09ee46824adc4bd098e123606584948783461c1e089e087e70aa415283af05390fc60f989d8878327541e08975139e169c2799489091a)))) (q (q (ReplayFast.packedGroup 6 0x214c6a2857903ba0ecc46282c7151d216e3d381dd07260a3c99488008397174401281cb1a8a214e3cf81d507c651b41dc8800872307dc58441cb922200942e883911a3e332c2bc87a70f3e072c6da87810ba2009466589110722347c0e58db50af21ebc3d381e70f3e0f0e3be86a9053e36cc92b82c918ed072e1cc83c30ba2174c6d6817d0e96175c6ce85d51b521ebc2e38b09029e07dca26887510de072ca798861275e31da1c8c7a703ba0e441da83b31001206e6a18b68900300942e885d30ed236d46d6858d17111da63b48b8d0afe2e1a3e0c8f30a862c342bf8b068ed316042cc8db08e430c6c7ac46b58d6a3a2c1838e628d6b0c6c1828ece8aaf155c2c996668aaf2e1c2bd8b82804b009439086b50ba2175c25e845d089e38fa012c5d30bae155c01284428e431ad42e885d7097a3cbc2348e3a8d6b24643b485d70ba61c8422186b51c761b8c2348f2e8ed3175c2e987210886113c22e89191c7e1b8c35a47218e421814308860d240d02f602780bc8e43009435ac6b51c9e117479d46b588e6116c71d40258bfa174c2eb8445004a1ad478c84731c651ad6236846f1c9d179e39287230f52481ca4a45c380224bba2dbc1f9024a1664a17942c8547165494b41ff87961f4c43340eb9aee150c57a40bd8a5a059c080854911861f6445b94fe803b26a407597270426009c00a801d017a03042db813d0286228ca3b8968817b07fc4cd401d8b8600743e580bd0d7a179c37786930d6a03acb9385b7003a5aa41098027002a0a8c1db83af13ce262409e89b90f7216640f9952514e24e4a35ac01d0d5217640758b968bcf007437196648b8703acb93833f841e0cfa075c01d041e03aa1a0c0bb0426083c1a082ad21f60c1c87645b78426009c00a80c112b204f2291c34f06b223da216d03107930c1c80d438f863641e21b7c971069625ba1b6c7270e790d061098211222e0c1c88f416182f21da2040d7350f32558a00ec9b5003a00540b080810c06083c3058675067f3e944cd431383da5a3a0b0c01d002a0d9c0419634818725dc2ca836f130102f605e80c30626058424b833f0bd2270a19fc023092e009c00e8015093a17a44bc4313a672030a0b0c16113d612844f94161893a129c4fb40c392a2030c189896b041e273c06196a902c20ebc4aa416182c20cfc4a94161929e084c00e820f002a0b840408f9c8187257c189896b017a0e3c4b487d1018625441a0895512ae0db44b6895f062625ac05e84970c060054958944912c210344ae89670e1a57f49bf40c3929a27744ab842d129a0db44b687bb0176257c06180bd00625aa41cb83c900461844223895d093225a44a5852312c2169c4b3912102f2234c46b88a5103621dc400962f02c20f5a291c95d0af225344b68603002a13cc093840d0b8641544f086931d262552216c95f062625ac05e849712ba1264708896886db257c05e849706da25847288969071f12644ae436d92be02f424b96a9004e180c0118611002a13cc223895d081a12644b485b70bce253409f89671296049c2ce9055085a1dec8644313817a46ec4ae84a313d502f605d80bd05960c4cb54896d06da0ee44ab436d81760b2405e4313817a0e3c05d836d0592255c4ac894d0626254440a8954871f02f4366836d12d226d405d820b28ce0b144a7436d81760b2c05ec0bd0a460db435a87c113be02ecb54885b26720e3c1d787210586265a390c20f139d0e3eb548397136e27841c789c513961c840bc87b910a5216eb5480bb130a0ebc163898690a7216c18d8b908f831ad41b680bd129a25a44aa831393c2259c2c081792d520e5c1d7838f12ae25b44a887c1252e216c1898b908d6b0db429180bd0176083c42982c3058e239435a899d139e271a472c20f130e273c4c146b58176214c1618523041e1ad415188e5102a273c4d048e5935e251c9e446b58176214c16385231292461c35a89ca90a70db429180bd129a25a442988e5230e25b2472c36b1e225aa2429c2a312a220544b6436d8a4602f4b5483970176083c4ac8853058e228c4e383b3077a07f44db89cb134e1d243dc840f13620b84339827d069225c40a6836d11c9214eb5480bb12d2255c16083b3077a253c4aa896d12a21d24429840f12a5214eb54839701760d2c170885307f925661db96a88a475aa44ac8523131d256605e8a072d5226d41dc83af141626ac40a89ba817b02ec05e896b136a0b0c1f28367133d02f68c393250179228e05d82ab05863ec205ec0bd13511c8605d82c7134d03ae339872104fd02f610980bd12b227344f389890b4202b407540bd92fe02f44ac89d3139a279c4c4870d2c3102f62bc801d0c16109400a860324965aa41cb80bb0c2a009c29385a709e2228c98680bd13b626244d989730b9605e40f790e6914702ec4ae894d12be25b44b388a322414c9699289592d520ef41db801d0c22083c00a9339134e599499f93431e2a5ab29a1d6a9042657e49de533f81760b0c4cc5339858e02ea992d6a90a470edc4da44df89be04e4291532180ce555a988c4dd0a414c3e2ca9368a6074a4c0dd52ff81a600aa47cc4a52bcd0c8e3a4832291a351f4a5792e1249e52f2245c6850c6a1924925800f002210942138449091612bc3ac92750f661f0c99d405381c600cc0298b2488f31d1c20c84150c7e11e447c88d12701) (ReplayFast.packedGroup 6 0xc89548a580062cc2451c0031df522060018bbc90ff000c48248678006391a143c003050d0b6e00182da90b7000ca84485380063f7a410c00310cd206e0018fea9023000ca7447b3800648ba3d7c0032a651eae00195668ed3000c489472180064f6237dc00328851bce001944a822b000c08a46b5800648b2320c00325f518fe00192b68baf000c49f45d580064cda2e9c003253d174600192e08b8f000c8fa4551800649d229fc0032559133600186f28997000c92e447980061eca0f4c00303d110a60f8839b1dc24d3a1f3c00310ce563a1c8caed0a7e2baa172c2e5072230842a18c1e8723151461342e5957a2afc29f8ac083cf4a2439e41e380064c8421241cba8aa1da20bec05d04ee4e220b5c3a9252d052e94a9284820b181c2ff867481b705e45c84025adb214fc2a28af88007000c0128ad081af34d42a18ae4804b000c2e885d501ae32ea001c00301b624641f388111ce5000e0e580db0df6009400181b70d421c8406d86fb004a000cacc851f09e606dc35081e302fa24642148ec31dfa052c0828e9681b7072c1c886fb03c605f4012800301b63b1c1728e05036e5664350851f09e63c2c48c814b1d3604161288f8281b7072c0f389190a5a1bec01280030baa174c2658105036e1ad406d816b009e362420a416b9c2a0c6c6f4410583ce132c1c881cb020a1bec0f1817d004a000c0b595990d42147c760814b1d2905ae0f384cb0722072c082852d0d6a05ac23c40db83c6174c2eb84cd0636396473b80db029513362e985d70f56036c79f44799e3e0c6c737416b8c66078c2ea8af916f2492c092800f02963962082c52d0baa0fdc27b81050a4e35fa082c4cb0df6078c0be8025000606dc35087ab123204146f8814b0aa1041629684f70082517c43d88b70dee13440048919020a133444088c911f6132c31781e302fa4c740b587af0296377420c86410c7e00942e384788f5f1064320863f004a171c6ed84798a8e1c443a387b911ea11e4a0c47ab83c605f47678ea3029624620f3c1cb0df6009400187d910f6079cacc881b09e620d20f3c88d1192072c35a81e71d16385427d81672639079e44687e10a5a1bec0f187af03ce0c6c31686f709f237a448c84d101fa1eac72c832f04ea0bc49d6932a8f5700cc44888310f55206e44888310df6078c0be8025000606dcacc86a10a3e3c7c6fd8ec10c5a00cc48c814b1d2a1eae12882188f3f147cacc47219bfa10a448c41cb83961c840f185d70f561ad41728e8b123213e4ac5879f1ce6396402a864326de39bc020959d28bd1eae1c886fb02fa009400181b70086566409e927309e6147c07e8ecf1d8e3b0437b862d1e0d072e1c886fb02fa009400185d50bae1eac0db804324e61a8421181ca8f571c842eb82e5123214b4ac58e728e430e442eb811f0e422464ac594c30a4e1eac296881186363caa3d5c3910e4213ec2ea8d7e8dfb11c4b6546fb82fa009400186fd0df63b3c77c83151d16043c48c87ab1c123854131880129b63c7a400c4f71f051eae37d8ef912320c54745817d1d9e1bf40f180250006175c279851f1e3e010440082631c2a562c795945f10f61f64265879f1d451bee18b891902fa3ae418d8e69021e1bf40f180250006175c27c86fb0086562c77781430a3e38b4776803928be21ec3ec84cb1d221e7e02e814a8df70c5c48c831b1cd2009400186fb29b63bb237dc3171bee1bf448c81e32aea21ec3ec86fb04ea3a4426583e71ddd1bee18b86fd09f205f475c81e30f3e0cbc37d8f828f3f3e1c0f1414b84ea052a37ec3911eb20c5c77a4391804a000c26486fd05c9078e3cf8ee703c60c5c76841e38722078c15243918f3e00940018ee70636399c0db881083c71e7c773831b1cce05f475a83791f32181c3d581e328420d145df8edd021e24643d7829f1c523b8c0298df50086017413b9247271505f616f839102fa1ad2350c00f282d05f6012800305be0c1cacc817d004a000c28f8f1f0c5e13cc0db85d10ba617043b0877b1ed611c44a0887f121a20843508eb09023009400185d10ba642fa3cfc3490f3e1eac39e4801804a000c279851f1f063c7a214c5d50bae192421447c185520a943d3c297077d0d5e3d3835b06ae2b923d3cab906b22fc23c1c04302790e461c88ef905fe3b3a3a5c64b0ce91c666cc81d515fd1bee74882511bed15466f68e05099714b495043c3807220421c8c307062e3ae2172c5d30baa1ad437d87211cf9077631683070e3107562a18d8e83973b1c2968ec282fb39541838e22804b15e40be80250f4e23520bec1cb077a0096012817d0ba61f020e5c17d004a15e43d787a703ce1e7c2e988010772206c3be86a9053e495c0e5858117160b2459c41cb9b5e0b2463a417d804a17444298d45039605f42e883908397072c2bc81d503ba06f20bec1cb0ba2009442d8d1f10a6351466585d51b520ef46da94a119fe05f42e887af03ce495c63b87ab05920b046d982e5182d05f62e883bd1b6a0e642e98dad02fa1d2c142837710c22c24437944c839700942e888531a8a15e43d787a703ce1e7c40083c30ba200944298d451996216c68f83990396174c6d685790f4e1e7c2eb8ef50f0615442658ef090b7174401288531a8a072c66585d31b5a077442d880117120ed499483a5177e3bd42a88ef090b71744012885b18ee)) (q (ReplayFast.packedGroup 6 0x41f42e849d7ab4a1f2c1b492eb075e22fc37593612ce20a9245fc7cb0d461a9c6fb41d5917e06fa001c1d300065bfcb1c962d00f625cc2a189d68007000c07a40eba7da0da2001d1cf0e02074cac580031d2a19b435d904929863bf43e585d906d24bac1d7878305e2494c71f85290bb210e407582e503aa1264126910a80071c040e9958b0cce19b4a6195a5239e3bf43e585d90dde1a4c90390011d2a0da41e592eb000617443c183970a4e38ec3a287590b8a07e40e584392a8637d498f47018f961c0439c4df59d824c5c6fa4efd8bc60da274ad62b00f510e674a8af283ab2abc2ca81d483a71f2c27586bd129610e434286f12486074c33387350aa203d4ad296ff0eb2112277dc0ef01da07a25cbcb9708f13be694585d09deb1f2c05a4ef1ad1a0bc222bd3d31c39052e22b814a9ddf1afc6444eed849a098c1308f9e9dcf4a24a574ee386fa0bca4b5c26112d53b7648282449da3098c1268fa29d9f40c423991a4827f010c8e7813e9d8f473c2c745d586a21752761d5b50c92583c2134d59a59e3562760d1d5262e410275ecc0d1812166459341bdad5206f40df804325253ae67e6826b23812cb62be859716592f262ca8bc89d6b0f3c8f1802b03d2045c1a34a07940e07a26d0c44d20a51ade6068bb117b230045e28be5181230143dc86b72b5930ae8838738985335a46c18d87054634ca55bcab717f127766148ac50a8630ba227c469089e118481d49b39d7a27722b0c5290a4e06bc2b085c08b1f19044d945878aae36b46d085871711155e2c785568b03162c2c08d6e979f30ac2c58b2e9793168459747ff978e2f045e48bd1175618245e742db85b61ffc30c472f8e5e195a758c5c1220a16ea756d28912a53a8e63282c117fd3a6e1e681e8974b00cca3f457b8af62e9274bc4cb022a149a74ac5431ad53a4619e873c9d174fec5ff4e7d888e47f20acc3cf0c321cb439081589cef00641204e73a2da149a737d48102c539a60e58eac9ccf2d142cb8cbe9cc74914abd4e59861e0c4486c4e558e423fd2727c1df24c20af2723c1771d190506a1a81409be337c466f4bf79c5209ea55bcab70a862fda71fd6b70b812ee610383cb17712bae1ca875715d538ee293928315ed38ce50c90e49c5b548c3f39539018138a6325881a9c472084293495592aa11e270ac2b304f538262ad8e058f521e7439e4dfd8eae1d6c5aa4bbd8c921ffa29fc3cd08f214fc5de4dfb8f5a078429d4df7a5121ce26fac44d20a137c658d8125174d37b63ae95b69bd31c941244ddd830e07a40898394940f00645034ddb8c5e1f9a6dac821266107960e981e501e11e663cc91569587072c5614db1920a09026d7c201037536762ea881a94af1dcc52b4d898e5a11e26bfc061048d26e600c89b89aef2ae460485451805357655d8b29024a2f1a6acc1af1285353e3e187b2979b150c5e64d438d7e0aac05d83d10f964a2423c4cd783f23bfa63ac5d5048d309e19b8478983f4dfc5424bbf8d062ef63ab86189373003c4dc4b979e061cbc30c4b958b322d1a5c8c391170f353c6a9854315ed0e461c885450a823562598ccab19ae334c1518cc4960f1c2c08a84d902bd2bd69cf839515d71d6c30c4abf81c601e2280c5010a2e4182556c115266129c67ff900f09fe401a52bc77908f12906b3d90cc8a2b3ffc80684572005144e52085130a2a462a520d1850a2e4692512c51121352866286850f0a12479a398c64d08491cb6398872d0c311a363468478941b2d146618cc12bc232da505c6870c31281e010815e93ef1bec0d881ab1365035e06b8d3893e72e545568af693d71dc43bb847893cf33a41a78ae493bb25fc0f4453380ce14ca4edd1cb248a029239dd2890e75273eac2958093971f948fe49c5938a40d24e3d5a72929271607380e31f95270e329910293771f0c3bf49b980364aaa4dbc173098526d61a98d2e9367057c0f4494f929e20a24d8d17b0636423a4d7c10f12b926a61e882b30c9626824afc95f237d268694485c68fef1f243fb499f8bf609224cbc20701ed263eb19924e931317541244987821e00aa4c2c985130e28440968a0c930f049c0958a1e930b286452b8125144904ce099948e93071e6c3d486ee8cf319e4a734981832207a24bfc11302bd25e614f80a492ef0b0c1668c368bef18b401e85f692df070c2f6896e92e318a431690ea8387039c01c81c3104525be073809329e2208a291d1dd0a6d0dbe291836e904700e441144b38966151a4b6c72702b525ae12690f692d3494c3774967980a30242a18ab892c3290453782c1145d257e18d90a692bb1c8417a4959862e0bfc8b749578eb215d21c5c38b053925563ac83e692a70f345a58478893f330465b849f197d2546ba0817c8beb17d432e491f923e253e44486628a6714cc9ff494d919a1bb4a6180f4919b18d4466494b897249924a4c7cb0ce64d824a3c365280d250606780c509890a6e1a78f0e83170a6c0c593c0927f18d400b49198c625652489c379258924463e393aa920b019403081e885d30c24174421d8c7a087247bc04309990ec63a983b10f0123d6ada94e506ca49ea0d4c1f106b206a2479c93113a123960f49293099907fe1e587b50f661c846ae4003800607fa326c0030c99234600188d08917000c24541218006048246bc0031f6d234e001908a918b) (q (ReplayFast.packedGroup 6 0x2864447494d8a1638ca429c0030111210672c94908a2f460484b8517233d175e4b082c3059a315a29fc2cd1a5d000ea44800285db30345f28b27157256ec8ae40b5a4923ad2001c0b50d52000c73941d382ee50b2001c1d30cda199c05a86a900061ca41e796ed2cca171a0e9c66d0cce000c39483cf016a175c3548ca92dfe56944d082a50d7e25d4b3840b5816a000c3e582ec816b14fc371962b0a7e1b8c07a87cb00060f3c29f86db0cce210490388210e52154433680b51952095c0e988e3068e365403d875906921d14371894d0d26377c7d5817d1c464a0c9b9938d0b8a0a7c552954f170e27547a78587018514fe001853f0f96077c0e781d712a21b7c3d98ca9079e5994acb95a5054a0aa4815868f10a63a421aec35d15a1252e5b58c288a7f1f2c4a580030e5202d41a38d9504ae01ec336866712a21b7c420853f1bbe32a41e789552b0a325430087af271125561a48347092e0f3ca618fab01da3bec07782a912aa15841cb928318512546b1580030e5202d41a3895101e926464c88f0a86870d0cb1191e29e17528c69e49d3996a274c6b7489d88d2118481945db88ea22742ed4df5889e47e482c845923a9113e2278df48e5b2b940928b6685db1ca439c40b58e5a1f2c05a86eb26c2000c78c8ddf05523b7c78582011ce60efa05ac2ed00061ca43e5872d04260f3c05a4f1985da1f2c39680030e5232a41e78f1926c21bac35c95a51e3f0a9476f829c9e331f2c10980b5816a1b7c33684790e421864788c68f05490bb610980030f961cb437786ed0cda1aec17686b92e8232a407a908505493c3e1318fc09dbf0a941bc82a89d8f1f941524e558f96084c36d8e549d473e0c8c04d5784ca466a45fc35717891cb6353800304261a8c39683cf117e3fd4383855096d7298c4ea8d5707562daa45fc213117d255ea9880c52af513b62bb84ed12ad32b6b119280995345240014c978aee14644ab4609986e325c6568caf0c1232a24e3c8210a71088e93883be804719cc35489c68007000c011867304463a562f3816293c332341a5835915b1008e4f08022930730cc4d04227876a0a72011c9831d2a5bb40f280230d52599400186670cda171c4d08727044e4cac6f0ceed12cd260e74a904926a2008c35487c5298659940018de12516260c36f8ec708f23b7c0288e2508e23a8a763c00300463a544c180ed01de41249a88de1239e569435496652516530c3d68727268a163c4ba9113035e06442b291951d45260e35487c51305356608b81e893c3000c6f0910093371f2c4c1c9830e79266675e8c09252e2fc24c9c7cb1d21008e0018e95004603d437196650dce3a44113932b12d73bb439e872712cd089e14993728047008c11382a88bf317e49f19284844f3a5437086a300465aa40018e908047000c6f08e9520924d447518e9500461f2c152866d2cca000c6f082270f4e079a113d4c30f96252c15287e523fa03b407786df128641249a883b31ab206dc4b590850d1e089c23c496b8f5a1c9c76341cb83964a5a275c7cb0e79008e74a802304c21b8435180031bc2264c74840239d2a530c37086e30db61a9c35190490006008c2758f0f13363ab2275c6a31331008e74a86e10dc61b6c35386a32092000c6f0896b1e223ab401180bb13c2112427582c12c093c4674a90490d461b8ca61899900063c3e6f083be9333000c9a88de1264e1d5451f8ea2932b2c9c60683a917e1264e4c9899506962662783cbc5164e3024af38bf09e07031414e4efd9f7e11c47e34ea39d4634ba74ac0030e7d327e74a8c9f195e0e7c6864c9faa0a0e9464f4e9596da54145b0481fabf61fd4226881e9c770d9c1df476785e2525c17944b99b32360c69c8d152d9a32fc3a4870d0ecd074e25c81d281871eec7b64003800619cc061415d9b322df469c815d1d29277e13f820f1bed1d9e3dd87671259000ea44800313be38ea74acb7d277e345271dce950185275e3c292e30b79030e4eb80c2966336645be8cbf282a360a09fc7590e1503ae7d28d76818703ac09f80c316620794b7685d106d24a947874b31827e030c82495a526a20da415283af2ce238ea09fc7cb1e06030e3e5948900061a8c35380c30cce1cd437186db01ea3a744a696ff08f23fd477e875910421704290813f2506360a061d4890006030c45f820f1f4a2672061c7cb0d4e1a8cb7f8df68007030c35480030ce639ca531cb3113aa32aa458ca631f9902ae05592968187030cb5480030f9619cc78840c3800619cc00180c31e0e083c13f40c380060d9c1a4807d0e02125c25c8f07137a58e41cb85d9252e22c403d80c29163009c458815e9e23179c39c4f0780063a562f38e949dff5aa494591128007275c0014e738f8a3c0a4ebd4e306d1274e6b98d11102a2dca4b9c09f0539164e2ec944f0b25185673985288c232d1465283a91985000e2ec800313ae00543088603004e1854b54924b1dfa0da41e583af027a0cfc36f85d10ebe3bfc29489730a8a274a19fd6ff067d3bfe2e2855f0a4d275e4eb8369254a000c4eb8f070f963bfc36f8369079617449758f0f854a0704062902a9e17565cb4282a49e0f1f2c77f8f03a9021ce2531d1c124fa46d22c9ca630b22164c5c64eff80061b8c45f4ec18d4e4a2474ac7cb0e71275e4eb80eb0006569436f86e320924d441b48e3b8796) (ReplayFast.packedGroup 6 0x2d345a98b4916a210c45a34be3887a02243e693710b4e04d407780ed0f9a1cfc293958d2e6a52d41f34ab5887a473c04e8853261a2ad40828e32956b10f4520c7291bf521965208ac0887b022421e973110a65bdc4328ab520922b1609a8853283a12f255ac43d0e7d21964298135013a0224076843d01de0a1cad2930d1c0a21921bdc37b035e0efa1e2c179078a4cd2551ccc3193221a45a24a4194822a8a21ecab50f9e02246ef813501da027442995a5239e12f421e8b8720923b24a0e84952dc60fca21ed7352b1a10f255ac853026a027404480ed06d24c34ad291cf156a5bda3ffc7ff17852ad625e86c910cb12f421ec43d092911568c9886517c611548144ab39ae22ffc1628c6494832acc55a88151589145628a8a4108be11c485849d597b6306c59489d517cd2c566768b1494b34314132951494232974508854314b12b5e66f8ad70a86336a571c2a515c60aa261bc2651f05304e25e805f1c0a30cc24a923b0c81303e0d58d5a979332fc568854319752cfe2a28af291030bd4178895d2c9258cc1bc888093e755a43068f6285770aecac4438581de03b41e78729016a3becad882f7070a0a9a08bc11702263a6c17946898d1211224c0c3cb07b20ebc4c0443d9d92149c306843d09e104d65e48c0f01124bd409a8b3f132d26164c282d113e52f260448c0f132e031458e8bc88fff1ffc16782c5186d303e04e88532dee0224064962b171e01ec7f54b3f818a2cfa5e6c26518152f268008134967f0a9434883f28d1b0ebca8646898d121a3258ec0cb132d2c667c28af6962f2f1c561cc3b058a333255bd1ff08b2417a4eed03d08ba472245fc2f12a49207e10090868fff32c41608c408d6f375c31fc6231f010d768eb8b3f23f50d5e45f835706ba329224cc87f2b4218fa09ac0891dca022424c94e301123a7435b881f10a64054a61962b00f6126497a8bfb294e0a94b988997018a1f3c10383e3075e5a14090902b008a599479d83b70692343cb3b81348933207c044962b0d6e405403d8d0f29863a7442987ff0f860a941548397077a5c6458e892512ea126451e47f59a9e0da224cc8a909321fd42cb8ab7252e0d2439f4925ab1a156a3ffc85301121adc40f82a505522c5c45488172c56405403d8d0f008a530c51e8499158601749c586050ffe25d41df8597052a0e04015883b1f4648523ffd32707663c0a09ac83b026a27746098c0f0ffe2f248b18307242d04d6afd87f5124a04d41628b18973b52141504ac391521fd424c8ab713ba2ac4afb8bcc826b2b0c66681351b652c7602e96eb0f6631d258ccc730a8631da58bd38d15c70a3c1df481fade61ade0448e9d0d6e207c7fc92f5040e1f3c4cb973102fa0f8c0628735054a0ebcb388f6a95bb41241b48e08903f1adc0448e9d10a618c47ef8ff8826b207c58b8add163a2b8c09a8b18903f150c6828dd3173a29cc69246b7813a0224b15807b1a1e214c7e58feb25ea081c5fd87cf2e620f8c1a494e3075e1adc40f84389f9702247e58ff9813a0224b15807b10a63fae4b380d7059e56e27efd73110225a427e6c5c713d65aa27e5d2f517f6529a21cc4391add3f1e08887828feb57ec3fa84531ff12f4e08796c497573f1c5e98a2905962eaa7e3cfc705860b446204fc794be0b1451d4fb79dbe0bda609cc13182d3ec61e7872911ad3eae6668a530956332a7d1d1f908be416216dd37b05b52f8e8c99024975b2f8c1648bac907f1c9c41f4f599eb241b451b8fa29eb301047ac4fa3a02200dc8784f9f8b2e2e027cecb8713a120fe7199331250620fa7c3c7c30e753d2e6c28c67059234ca6fdc7cd0e7136266fd8b969a7f0f3c6c44199a37a41640cc90d298fb2d6c0e44b3f88b2416a59acf4b1cbd2c7e3558ee68adb15b4a224975967e2cd41678b1e893322a46078d3f12ea126463e4f6da6624a0a7aacf5505f136f6b988088970f18142fe867487232e1c279839105ca0b3c676cced1b7a2c6a676c54119d93dae23c855b20552fd609383c0970f2c545c382cf05c920fe41f8bf49eb300e401e8ffe9e7f361460182cf1a652c46588950c96df12f424a81c99faa0724a864b3f967e2dba79dd245132d3cbe3d487a50e164962588c1c916213cae3c384bc85d343e46b740fb81f60ba278ccbff1a5e3c2e1678d708c2b18542e84ee98ea6274240bcb6b102d3b8e6388da30592350275ac6c3057939ce3a9953098f30b0c1688c78847708ec9234b3f963e0b0459f4b35963e0b1459a42bba9520174a5380c9057539663068ee89c6714a429385a709e1195e19787210cad2266493889929a125be229896e927f2dac49f45f58c3e17d20e1c4530385254e3e5895286470e84191401796d6005a4eac70d13a908b6b54822c826f098c09b444f892e113a4c7c6db131d23ce34188f28b13162496f4e238b5a4c4226fc5af09bd32a6a4c92b2831317f40c44a058c1a281262dcb6b247930a65b5920083171c1c77140cd819a062a1d8c7c907612daeb05801c9687157428c85fd089200842ff84ee8bab087c2ea4a198ca611e24bdc44d12f522061e888808807187c20149d587462d0a09bc033026d25d61678c5a92c3000cb5f4955800656a2404c03d1011204634088108d7728cc60b46578d4e000c00e92070d76195a4a8c29f02e50c5618a831721412536282894c911f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f5669e8c6f0592366a44ec01b202d1186230889d08de46b24ffceb91f0646ba4fdc9fb13fd161e46a8931295d15962ab85650b0d2f4657b8c0300de2a025e0c5050a0e46ca5d4c79b178127fe4ff91e709ee487a5d0d1c30a1646ba2c1c5870b0616745d04585975216145d04bc18f461ea45cb411982324e0a5decccf168e0e8c64d425dad3209749624b839ffa11648524b77902227425b0cba907422d8257ac527254e3c9256ec3172d052b063d187a90f5a2e5a08bc11705e923e66c28d831ad234cc47c8b7692bf119c79292a72506361454084ab1b0516462c88faa88cf119c4af454199b2150456a45918b22311a538ca95235a257c6494999a442477c86e84ff217115c600d85708aef1d642bb450194e2140481f904688c340cc81a8461206d26564ca8998953f2d9c06d8d36945b47a43bf49c5938a039c0748f72915f043c42d40d3915e109c00c80d3176a4952163ca7d1a5e0b1c6324a2597be2f441a78ac093cf1c9454f49b5991a27844f3496b890a07a21c3c38715b9205e4da8cee8faf028c63e4611902e1842289c51321222894850446d92d611b42378471234511b6817846d20591aee3eb86ba8b7b16f44c9c73f0f96000c00e86a31d2116f613d85bd1cdd14be29385310a5d0be617c94c9145925ae8c4918508e640922dec6670b7a000c00e896b0312264a4b5c96b07ca000c2ebc5d715e9271e393947a895f2ef430c84af138d2d967e4831b1f152d3641084e8969344b4183918a96332f445ea8b2110d22f024cdcbc717ce2ca460d8815182d25ae001801d1dea25ac2dec99b0dbe1f2c001801d228a1cf43d9833d0b7a090a4b5c7cb12d52bd68448a2e946737b42e045bd85260422012c025163115c62de8db50ae11f5e51987d71469064600d819095df28bc5f882d318152b76347875e959b30349cb8c06958f016c17a49c1938244c225fc003097d2b168a2972c956b06947764ab3a62a5aaa253cbff145e129c6044ab1a28a1eca54fc727084d27660728a2e8a5f149c294852f223104263258108832300640c889048e37142c28690a08e2b4c341aa45ef8e3617bc38a49c1860e467a1add389003627021aad2412b8601ea1a6c35513b20d341ad8ad89483000c5284537a4da490429a85370ca6570a513d73106ad2776319959493b32ae41a78bd886ab323c56883551789253602d82f68b2312a42528a5c8af727a42c8857a911f5abc6a4488187320e9c6914817902e34f41d58b6687eb0fd4182831b223520fe4a6888e902f0e9c1d28b808d6b528c54f8cc288cf0c5ca95444fa452289c23391e508d64102172c44f1bea0b944ee45d391ae27422b2c9d91725111e8ed8307228d0ea67fe8453214904b6096812b15510e461c88ca7168e0ea46674431862e0bfc8a7440b8d4a2c7a1e0c1f926ce4da21c8c3911a920eac5b44391874a2d921c2c4651b410dee8d591ad08a640ca172c46f209906be0da81af03d10aee0c68576830f061c57a4135879e016ca12411396720b145c540b595620e4456682c115dd016e0898d5880b3016c1e58059026a0224b7f95a5239e03bc35a8c0f0f05021e265814280b70164021813505763e9c043805b10a6205c04480ed01de569408291cf0f061bcc7cc80b502862e1ca3b8c12816b0da439a80b4857701640218fa70112214c49296f680b30aec04480592b4a01147d396f3298652ec2fe958d0ab60fca02cc2bb2986016420585ff0e7e04d4a29805b239e5694b7f8089008a3e9cb79838506d1016615d94c30e7e04d415d96f30112514c15480ef00b2016c8e795a52dfe01147d394c3296a0da43208729070a52bc05a870906f6149215dc09d026a214c036808901b203b407782bb05ca12dcad291cf08622e1c08287cd088e15941e583d31b7a4bdca198ddf069222042bc90490ba64a0c99884ef00f64644488855f02923e742e8963b2cb250a41558b49107e1f9c2868af31ae634441e08b72907f2d1c5698ccf17ea326a2e9d049286615e41e595a5170e111c8e7809d15ee174c2c781af19722ddc678942929c607b40928d132d2e361a2e9d4330af21cd41e983cb020a03644b195ef0abe464448885d11f3a58ecb2c942905562d2468d8da5198a33ec5398b828acb15941b4885301120b942188105239e51ec56e883e8acb022409a885308620aec07780ed079e041404e930d155a4a0c79f443d8f9a3112218c2e5086250cc97b87d507ca0f2c0448135239e569415d80ef01da214c6ef97192b1a1ce42e987230e4e156c556858f2c7a4a0c0d789810aca2acc8058c0288630b9439f83c594820da21c8c2cf158d0b961728089078a538c42983912b4a41245c38ac513a20fca1e2c39110a60b940448add2ded0b961c882bb026a022407780ed10a61cfcb8c958d06d20f2c3e787390ba61c8c393855b155a4a0c1728b15058a2bdc640854318fd0e4615d8089013a214c6ef930d07210aee55a8089026a10f48e7885317c6041407789451f3a2e1cad287cd1c661c9c39e836907e62ad421e87cd011204d48e7885317c6041471987270e7a0da41e9852709920bd407789451f3a412432c84b72b4a4dc42d384450af251dc06c82ab05760a14a148b49078a35cc6888cef15e629cc5b943c5878a10c25a4c60f0a2a245c7ac824d1056211c16a43c59992333c1e28c9a8863) (ReplayFast.packedGroup 6 0xefcac683ef2e252c7e1698d408c231a1c150415d82ba184413f4af5841203c40638d5a8c2318440ae48b18f9a37da308c611043e0d4407580ab153a0824ac28f8f0419212e10496c88c2305740558233049603ac42587cd043e0d4439c958d26da1794393861103a2065c5d0939b116204842188cc3196a16845a2484b815603ac4254aef9e4a343a425c7cd0e725634393884b02e64ddc4a6d25709820744b89484b846608d410f8351051e0ac409086b5129a13cc2d3884b1faa25545c684c112f625664e28a7c929b253404581ad0216057a4a6ca951e4a32e24a5d41d0ab6130218ccaef06322a241678a6e88c305cc7ea878681d703ac0aec3c5015503ae13f820f081502ae055894d2ded02ae075834904220a7c230894b18aa25344ac80f5092e322c14795970d0e0a141a4815d1322125c356957713a62a8c4bd901d17c60384237807b0156035a4a6c0eb08c22c7c4a58af504220a7c62a827f06ca3e3c4a686a104913156ac28db52b012bd607a8497050a0d24300828f02ba13cc125829f051e09fc119828515462bd4a108430929b184472c8c5492970d24075829f08c203d424b8b1f097a032cabd894b0b8a18445d044b9842208dc15989a088c32a74075829f051e0a444a68b1f1b420ac41598687098e12e427986b51a16349423084930ada1244b35956924d912e61a484b8963f03ac4acc68704222c7a4a6c0eb051e0f4414f824b04fe08dc1598da50d6a0d242638e591a164b6425c84f3129a31d462e895889731ad43498dbd0971374e6998d8505a62a026dec4c7138a55426d2c68704221aac4d04da1a83a34926acc27f06ca53926a8c1ad258133ee6b48d831b0a12944a542e9a4620ba425296d6991709fc7d2899499070b4c67b4c5586922fb454a8f2511f22f4c7bf4bed996a33046528cbf1cce454a304c609194d2eb664c8ca507362d122c1d7011e0e2ffa2b2c19724da53922abc5570b0615925bdc97507362dec5f682c118a92dee1678bac967f31dc1648db28afb15f42cb8b7a9663322c6ec49df9bb638b2421ce591f310c6616882cd1a750c0e0b98d9518525c8c15b43018602420c18c916886030c0418190d88dff397c8f4870a8b77210c17245618b724b1a271ca7d150e29bc52895e714410e2612483650489072e0ec81b583a206e2075c1b501d6072c2b081e52b0a565c07a833f840259ba0e5c1cb067e06d407597192b1a495c0ec81d10376012474f81730b76210c3a184e30049072e19f82a101d606c40d581cb07120794acb966f01e9130e10f8350871352cc7c787e3041b09fc1b2881a839706d415080eb188e06c4acc833f07660e5c1a481732d921a4c261900105ca12e459f8d6881d70cfc72c8f8f054206d4045839706920efcb8c958d01d609fc1b281cb2b0a4e741ca824900363dfa0e5c20d153a17140b9838910860b949be8b3114d2072c69740eb81d60da483a8049065e48141ca92572b0a15866418a44836b0cfc37f827f19f635441b282a10766012410f83511f1e396496c85290ac206d440d81732d92277c1c484db14d254945e44d5199f61bfc150833f06ca38ec2b08d5099f71bfc13f821f06a20a8419f836519f606c409c813b035624144ef8d5899f71bfc150833f077e1a841b2827f19f635667c7824899f70d94ac6925703b25c641ca8e59247d1bfe37f82a119b63e9467d83b31b420da267dc33f0dfe3e941a48dd3067e1bfc7d28cfa8dff1bfca5a82a1067e0da419a8d591b4a561430087af1ab5369619a8da51b7a01846ad4dbd835e14a26d2c1731a4935661b4832f05420cfc1df8d592ded1bfe150833f07d60d241b487290dfe3e946de9597068e043c6d28dd381ea125c4ca4dbd99b60da419f8cfb07663686ae0896699f70d2467d4cdbab1a0ae237fc6ff19b656146d08db58272369609d8e629b43352c1df4cdb86d20cd4a5a8da1036204e409d81ab120a239466d8d249b431bfc35083bf1ab2356e7c782449ab3563492b81d91a95354629397192731352eb8c83949a4b2bbc26292352bd533ee67d899493bf563474f9256936f3ee41df433f85421ddc35286ab13be0cfc6fb4389ad9226da198c33106660e240ed81e89a33527c68c969b170134661d5839f1a31343e5288ca505a63302685ce5913fe31f465a4d05ab6a0904644806109292e367108d0487432e341d08b5e9a0b324c8d98a37227125ee80e8be308b225ec183913a99f728bc60584ab181133b61d5839f1a45336e06792fe9977235c94c8478991b329c5b4839f1a1132061cc8b5c93ff48dc6b8446188c227fa63fcf8323a931f62338f9903652f3e92c84c088633e0c2188be2931b1e744c64b2d965a2f3a218cf83086131d67c190328c271e6c309472facda130220ec41d0e5d31ce6608a5105a22f1262ec46517c525aea66896a97eb2b0429c467d978a2564911437b8cfa13dc285845924050bfe0d98bf506f60c5c17f4bf588ca11345fa4adda2be1164811497ba37240e20d9cadd2d0106b60d981ad03d125666608a51095232d217fc2ff12b225ec8a74c478022395a622d0ff04a23f42620cd5118ba342cb038d4a982702948ee4c0fa39a114c8214bf592f6413a5e0c63d1af52e865e08ba097e35aa435591e90f012f8e89c830723651c1ea10923f0e0e511a4a6cf8323590e260f483891299)) (q (ReplayFast.packedGroup 6 0x3b43d08e59158d1e864f192711a950e0e18180ab137225e403f80ef01da0e0c1b282a12d523a3c79284cd004237cc02d44cda3960a541784383827a042c266967300421eb43d083831be526e605590b5137130a65288bed99822bbe1658c388c8306c40d5864093732a744bcc0ab04e625e414f8cda92f302ac13982a1051e2fb4577938d2b1a26e4a13897895df09cc4928c2906ce0d945dc82f115dd30a6350942697db02ac139958d12952ee600995d4967f0a448e54b3594fa34bc1698d7092f737cc265421d8a0241bc10e89988e0b1c1429a497983960af24afc33306fa11e247bc05512bd1f5e3eb82a08aef0f341784081ab1a0202297c18d0aed0c26148830883ab017c2434081815601641398b350ab60c0c1a4808106ce3b94822805f1f1e109421393b12c563b2c88c8fc70a5220fc67d40818156017c02c83031f1e0fac2128427096e12041b394b301020754297852724d62eec77d41d581de03b41f5807f11ee49ac0ea897923e123de2e2883f1e950206055805906ca03bc1818e5901da52cc563836700be3e3c2128481096e109c1f5807f10ce239447b84cb03ae4774298808113b60a542908eb11d1e1ad44bd965a966b2cd4055830300b209cc1b3836500be020c0218013208a1ce43e68f8f1cb2109417a941d13fe54947474383877e0f341c14b35815641146fd84c6960339cc3c04303860602ac02c827316025634a7189e31a5a2cd20dcc8670371278e05d89e3059226f2580c0ab208a52ba57ac27300b129e61648c3c94e31f1c9b8495f855a35ea4abcb3f1a892466064867d82e62552038c03300e113c60c894e4884709d43a5438383d20e0c23c43238a4215f4278419182e60642068d66b01a203542114303803a102a12ecc29273e0c220c8c3031b2a17ecae440ab84ba02ac48c81910cfa0974055801d286227447ce8275064524660f2876901e919f612e8191015619f43e688f98e6a3e742e983cd1c7519f612e80ab0c2227422f0c04f253a50442dcc5eb2b361faa1e7d0b30636476a12ec19126ea0644ba380ab0c620974b71874b079e156cb7b43cf83220974ba3831884bb02ac0c887c704ba08240f2884b2d1203c406296952d5254c44c787530ba109760558275032209743bd97470f8e0f3c2f0425d85420644ba385b91ca2022c6e98a9d25062a54147825d16022eb22dcc0ab04ea0644ba383cf89820cfea0e8a9c83230cfc1e5819116ee02aa1d8c2d115ad0cfe055833f03220da41e78b76867f02ac0c8833f03ca2dda19fc0ab04ea064400e89d10647062454e41b38a8a2b920cfc19d033e40120c8c191077206cc19187c925e21e041d8874d098e27fc63e8c72864706cc0c887c9079602ac318876f067d06ce1b38191864606cc055863103ca06443a98737067f1eac33a4191836603d40f28323015618c448c96e30e9612f439a8190864706cc19183cd01ea565cac2833f06460ed4055853b0366561419183cd2b2e03d425e897d03d602ac1da82a1051e4ccc24b87530d4a18c432c8693069215e43ba87ab0e6a1744b098cbb1d1e1abc29a843901ae592c47595e716fd0c8e0d98323077a18044ab457dad3a14a229dc7370cd62fc2191c323015609d40d986a50c620d240f280f52b2e561424b84bd283a1cdc39a866b17e23f341cb877109064a64b2d85750a76035cb2584e38afa4a5a0c8c9eb03210c8e05581b30ef61dbc1a481e501ea0a8425e83650ba21b2424c967100220084178813d1e4906ce05581b3079a1d4c47c84e303670c8c055831913fe131c1de873706ca19ac5f885b91a1e06cc4af4191a83a0a84a9882ed03210c8e0558323079a1d4c33e88f9adc6174233ec32309c70ed40558275153a0a3c9e582b686470c641b289ff098e02ac125801d0d4a0d24271832309e619f43bd8c7f16aa148471184d92e0e0b4c06b467d869212644ff84c708ce06cea1081b286470d2424c88f906461decb7c815c89332eb45f643238116119c5d68a7085db29e4a86419181361252055c0ab0cfa4bdca18820b072e0ee41d78191254a56147c78c5d15ea3e946058c0d178a2c9c5f28bff02ee16846fc8939103250b455c419181560d8c055867d28624bdc14f83b9075e586c639832305da3e9410583cb032217a2176cbe517b20b84ae682ec86474bdc1dc83af04161f54a18832317723e94179870309312ee6a18808b2c210c8e5178c0b181a2c9c5f28c030f6e07bc19142b5aa36048415a8ef0832350cc2d38f8f098205cc0c882488cfb02ac5dc867c97fb30345fe8c0898bb0f2c1b0881b04fd19f6055867d076e0ebc1dc839713fe1a4c1b3836318ba322c26395ea99172ae46068bd9164e3af463aca7317c931766618cbf168a430c64c4499ac92062c24c951a974341ec5ef43099d3e0ada180c301214e46fc184913c96c32d841cf8d2a8cfb02ac1bf8ba11cb23e3c4ff84c7015627bc3e7836728da317491f86a10366091c33e4c5d93fe131c2338c5c93ff27fc91984a9094a2a1a62ec4c70b2257ac5e24be380f600925d0c0ab0f921a9435596a91bed2e365298ccd059630ea1d0cced0741057682c80e31fc503ae96982bc815703ac055815d10965bdc1048f8f2b0a0794106415d82ba2a721f7c1b728e90b9e1728d6882bb057414f8173098202ac173815d053e05cc26080eb0156) (q (ReplayFast.packedGroup 6 0x2abc59e85a112ad2abe55785950a8616645c24af180062bc45988aaf0a8636acaf38b9e870f1c841c38478953f000cb308e8f252e31843968a9e87430e845de47db87d2013c3ed422f855a0154117415399e62be40a98ad899ab18f41184cbb9ede00dc7dd4c4d989a370a4b2cb8712ca18c4b718f9d25122312659c81f271d32ae3448f2a992f330c660869b1969322e3ce87a50efd13d627a8507242132061268fa098ff265c06283f298fb4a24a3d4c5d818209aca88464d8c9a109a5d6c0c520f92d4e5d68b53074a3202618c60f0a163e0a0edcfd508ad028624180a11862076a1c5c7531375027e04f81db0d1e0e2a4cfd347080a267c13f4a79995629e466a4c4dacfa354a433c8670da24382621c00309792fde5fb8282987f083c034802a98775964b1d4c318ade1122609d6a923d223525cac0d108c12d4eb498b6694172e545058b52972b333c5ca8cca981f02ac15241518f360542600cbfd17892b360018acd01e92fc630f871094b7099452d4a3d92ea28f42cb88a89793310c67182c919652d4e5a9859719c12e0e61f8cae96df10a45f54b11879656149528db0959b59340784a339802302c5938acd17fd223e2c58dd490cf438c18291728b0f146c0db8a330fca161a160c86705812206440888e960f08cca0e495da0be0c6c80245778aee2572580c1ab02792b1e9af8d7f05710e1694b96fa86bb0e141ae4a3394660efa382c7430e0a3622560c2611e1d2a861308d5694f716847494a3b8d5228ea52dc2631fd9293e0cf807a94770ee40614a198baa0922503cae716160b4c50b47478e921d1c68e4973848632249808a1881370a744b9809b140d282e2ca85a1169d27d66539297199525de7d78271227d219e4bb8f90858328a452782c1147504fe2e08e3f027d0576433815c93cb1a944d049db8d0a260ca634385870a303a4dccba3174d01de3f9800900ed26c631192e490bb05b442e49ab9706428a2c2c66d0b0902f627d80bc9353510418a499980065a424c6c7c71899261e5b58eb4830f009c0c3441d8d8a1072305c60b1de906265b5818892f7084c4c349798422282a4b6c01d000626aa4a6c01d000627d247cc1df160d13b63ac84ec91cb083c4d448bf80fe276a0ffc7cf03fd16de1d585b6916b41a474c487f8eb2325a2c2c7cb1d5915eeb548de485130a242bd8584833f075c0ef8c12827304ec09c802a8333067c0cc486781d2039c7be47ad8f8e16a44f647a18466571a361c6c324ad0e766678ca7073a326a18ac6ff062a26c23a1c79b15811bfe187830b062242ba229d0cf08a6403a309cccd14a60b4c653461180b60bc2280cca718760b2466643838c6a072e20485608303060405240c38156140430880c303961f3431a970d1f1e52ec92584051f62003ca3b8369049223e413f41cb818602ac280829f0c2205cc31a969f1299030e54e81cb0a021844061829f015618d4b4f86ad1cb2492c15c9257002607640e88f7f03760e0a061c501053e05cc91a84c50156184499d8397039618d434983490af25c3416b8f8f1cb2492c34185870e86004c1d9896d05ee035c21c9525252e030c67046118a020a7c0558635080a184472894391539184605586352496004c28081cb076a131c4ff86110fc6321c1b288be8c2327fc26380ab0c6a00743529289080a14043b8877b076a1f0c14f81cb10fe18640b9872b0a4a4b14a9280d714220b4c56b40c38c220b4c0fd8d270185184652d8a4d26fe29522daca931a920b4c6db4587916a0efa280c0ab0a0214ee308970c8a03140405586350f86184c4c6853b249600445808e890b0e252a29dc501039602ac3e184c717e218d4a5d924b13fe00442338b01166614ec11b827e8a0302ac31a8b9d015618d428085b3080914060558635003a1a94944876f0f8614040e5924b05ae27fc1508011002652bc2338df31666321c3d58365051e0bc437f452786ca09fc15996448a0302ac31a8b9d0c6a007435287c30ede37dc9a38c4d098d13365be8b790a862a9a22bd2410f0e3412218ca1f0b2e29721e7c03d007240120cfc19f13c90f3653d8aa118610e0e1f683be86074e1c05542ff85a62da210ec235248d072eaed80ab815602040dec27900b105264f58f8e8103020402c80aa81030d9c055814912f209cc0408303037a092c1b28e8f079a4a9c2938bd51d1e3d2c4cc821d0a021c341e78a5923e506f605589b90292072c99381bd036e25e403e807f018a278c9228ea7027227ec7a541cb937205240de956f053e02ac03f8303077e49cc6a541bdad5202ac4dc807f029225e40de932727620a8492281cb021e04e40888b111d1e3d2c17f965a837b02ac4dc814912f20d9413981bd1d1e3c9495384672d520a8410e84cd17a63d2a0dec07f049604f4045927309e6136c7728431179105261b38365070606f41d9830302923964179414992f2092c04081491d1e0f36a8895230fce115ca5543c190623872151c46f1bd5052618180ab1372125c4bc8bd5070606f41cb80ed01de0faca59811f00fa01fc036834911ca219c0a494772cb65984151859515ca0f0469d422d8e4e51620dec383015626e407680ef00fa01fc4bc808106060a840de822d1cb216d4010829505ee0f322dad6a912f6472a1e6cc470b6a56345b7438386ca0c0c1c183bf079a0a7c05589b901de) (ReplayFast.packedGroup 6 0x51a4338962b1316000c2209589131e3a74ab782a113ca0e5ca6389d1117e1a0c5e9883b15d6161c26f89b50c11110600189790e4651f472c43e79d8e58ac03d91fd08710a6634582991ed50a563168217105a23ec38b94b90dee458207bc0bb134e0b244b6402780b209e4702805901ee009c3678145052a139464e42958ce219ac4d18b5526821a1415240f780b209e4a34867104ee58ac4c582bb2396110474e866b0e3a016413c866b28d219c413b962b13160aec8e583e700b2472c06580f7040251a415282a9052a0efa38ece0513410f9e2208e9d00061ab41a0ce0513c90aee4de82bb12da0dbc1a042bb859202ea157d1512309060677294c300b209e413b867103020844157868718f90abe3e684b700061cbc07682a91866016410483e5055e1f9410882bb23960a6463e42bb8996045415d437b86a60d6464842bb80063814941855b1dc64654307831114f10abe10887cd28ee079c2d987a68303016413c83e51dca12dc13b9589054a19c400187cd0e5e0a843bd807f2b16531c5078a4f2cb6016413c8c3300b23b9415287cd0ce2000c25b872f05421dec3568fb10d065a7c72c8a0f298e09dca6180ed04f2082403e807f11ae1c740c085a7155a0aea0c0c0ed0412016403e8003054a1f3425b872f05421dec72c89b3141e15e4ac4849707ca01fc1f382af0302132c941837a830306048e5422f8c8608ba1bdc4cb1d2e1f9c53c42af85420e5c1bd81810056132c6ee8e971882371c53c87bb055d06060c089b693731eec3b549898d5619d4323947c8fef0ee43fb481d8c62268230bc6491e8915ce30b8c8687eb169c26b92cd0bca1e8c2b942af87ea36046788c671a260abc40e488f8066286a433c0d10f0d207e6b88a7d0946359a3d7c3d10eef0f2c2eb477184e650723b2c6a901551b2e28586988a7b1e1c24a81d903a2077c29e8d9c883b118473b844887db10743ac4381954e168457f425994fe29ac5378a8b183e29f2106d41d0d92309a063c0c5041a000c1c082590006031410680c707035384055420d81ea0aa4062820d040206dca3a8acc841b0314350808b087e083439b873504ea000c1528f6b0f4a121c1c0881f2e5a16b41da8cab2ce10e06062820d2b2e1a8439a843f0e6e09d41528f6b090e01ecb32868b16aa19ac00192dd2b0a19c4204838107da3b7c079813f128610e2106c20d01e9176eb8c972c841b08341008acd055208341f780c489c7135c734420d8552083424b827f072e51a4acb80c50d42022c21f836506920a942ed902b29ca262403d87c30006035cb258aaf252d0836ac2820910961f3439c8725041912663cd8f5e880f0edc15442db8eca4c2a062c2db2d52031413a86590692000ca34866b0ce21cd439b84990d26174c46b8c130b8e2d542bc86af0a7602ac24b8867268e2b3425e89cf2b2e58940f5941d0006138c20380d7074a2df44758b7e89c7000c06b92972cc1126616d82a887db0a940018edf052a0a3c1f686cb1ed50e0615295971c760804abd86010f5d0b6e1c094e30702031407a84972b2e56141cb82750692000c1de84990c6202ac352877b0eee1dc414f924d268e1eacac4800f002a397c4d0848705b64af49b880d70872138cb30449987020ed41de80c501ea09d412583490006599415282ed103e12f4a0e866b0ce20d9439a85c72ce20044010924d05e212643f38c312cb5207e15283b52b2e082442587af01e10e06a3480c501ea1da4acb82a507020804abd8601103e1ebe5d696850ba10e0606280f50ed20a940018a0f072e0efc76f8381051e0a5c06280f5092e09d41a480030cd61cd42e88b5525ba1b2c38580f31c7e4df47348a9e8c130ba4a9286088933000c24c465383e207b456740c5818a03d229dc003119a02aa0a4c635015503160a480c504b3000c05582590d4a18d4b548ee684b3000c29d80aa82930314063c29f04fe5614acb888f06ca083c00180ab0c6a0a7c0a4801b018e1ebc0e0840b0d5a39641df8f7f04b10526b2282490ca60522447d58d26ed219e10480030156496c9c396c905420044343829d2e1a15c63a9898c818b51a4062440780063a3a062c0c5055108e636882d8818b101c13f82a5018a3b7c1df823925b21f0c2938720880f561413f80c5080e0d942ed857104121f34b8c8d9c8ae3101c06285710bb70a94064828f077e1f0c86d9735172a25522b8c2a504960d246ac8aa5072e125c00180d90ae20fdc25e958d10ce1234215950d076a282c5e489f5111e1a6c3db85db1705223e658929719bd182630492972ad915c6279800301b2277c747454193722e8c4474407818a0a9453184070ae2212c1478541077d267e5a7812715a915061cb854101a21c9ca574541ab2e0d2424b80d92e3201ecb96857910ce2e4494b854119a5219e060951116e2548a203c527001e101a2b8cd5906ca0314531958504fe15c41048905133d15c615283972b2e561424b8349000615c41da85c500f62e4458a8aaf252e219c5c14571877e54343e1971900f65cb42b88988818b5614100957b0c02031465986050419298e31b82a504fe083c125836514c608dc149828f056626841df4a63ab1a539431b82a5041e125c1a480d915e20ed414b88b10b8a20fc4ef8a6295e353941529585077e54343e1848d188608240788bad1b392abe0018a0b15e2)))) (q (q (ReplayFast.packedGroup 6 0x43cc11cc24d2d9503fe04090f3049a038c7de96f32d96453a040c49922ee03fc36891790dae45a4040902301c63ef4b79914f00ba431441488890d9a036413284c72956455432a817b084d03fe0408239093245dc311826501fe453c70e8829111253ec8aa882f110603848af8621204503fe07f917901025bcc3a740ff81fe12648bb865f22aa1c747de804501020364a2b465f8102197c3a7cfbd01c6408a32fc0ff00d2020406c95be847345a4073902281ff12648bb8265229e1bf48114081893245dc040917920461b441328623006e03fa040c2391f7a020424c873e84733b34036823909320a0c063917716e245547ec8829111220ac4238265096245e4368866289630a0c25882ab1ab112c616c82d50d9a197a11cc49922ee2dc48aa8fd91056211c03682652b6a193c155819105aa08e41e99179145e12648bb82650c024e7414f970b2281126638f8fbd204600e41318499105e0854424874f229e18cc071924d0812003c846830f226e09d421193890d9a0aac16c4499a0461c7c7de80e304c61fcc24c875722a9126645987fb0e9e453c811871f1f7a038c131820f1d9a365423b849922d225bc8af848b22f200dc36984b0893301a4325874f229e109c6ca90230e3e3ef40718ecd014e567c244915f00a6208c8bc845d0dc623cc8ba872711ea0b5c23c8499127d1d3e811871f1f7a038c131862f1c3a20bc3f987fb11061d3c42291690eae45543bec0690c2d1d5e02794108e9f408c8af8add10451c7e13b80588b7314b4027929d0b7201d238ec62304d6023c7ec46cf8ff64a32360c0031461197e1e980c28c1315747ea4587a986453a040c5872ab645dc0408907106243148114587800602e2040c2650c4619642c390f304e602748aa863b2de6197c36680808b0f18f413286230cbe1b3405c40ffabae03fc41485f32a2d154e5cb864c8a5f24140d243a38e920e8c8404501892e0ba49d889fe89cf1aa41c181cb01021a9435583bd2d523e1a261d6a918a90e0e1c18e168397072c1de84c309cb5aa43e1866b0ce228b226fc0272af5130e1c1876509850e0e1c1938689870ef435581cb098619ac60944c3877a1dd435286ab2d52079a0e5c1cb0986385c3b2898889970e6495741cba68e18cc0e544c3877a3bfa25fc6330e9512f66a08d1b0732331222ac5cd0b96369a1f5c77d07d61d3c3a68b54888309f402c440f83ca031a1f5d3130ef90e16125805928b50dbe279933113f50d0606384c304fd0cc6a5980c71855045e198811685df17fc2fd889d1efd0aee00187d10bd2498c43685d6855f5074ae9429999024994534422f8446154c2604223897e12f20cfc2772839063632c873e8303016407a40f980b203e207bc2070f9e0f8c1cb804328d20d8c588818101ee0f2cac2959712fa4a9400a801129c60a941f983af0532543430285fd0c1a1cd43938fa509da000c51941818006011c05540f7808e000c077c0ab080d02e6b7980aa80a3132c58088a4804f016403f867124960144117802700b251a40c08277000602e407784bd15ce2b6ca0e834b0a0103be05c8051045e0164a3488168173016413b82792b8e01440c0843880a308bc01380590ce219ac0c08279000612f405c848300a2531c34280ef1305014602882a481730144152805100b2000c0c08027097a19c4a34807d00fe02e407b83eb2d3e12341508145033e3bec949822281ef02e402c822f0ce219ac13c834101df51a4207836f01ed02e602c82791865014602c80030ce219ac13c821101720144a8780ef12f21a1c72c87b1130503be79b8e4b1c6d02e602c8181004e19c413c80b90422000c25e86c10f3a079a05cc05900fe01f413b866b0ce2009c0018181097a02e410880ef04f20bbc0a290450b8e137c4a1818d24d622d42978eb1055106368a285c1031a1c7a117c02700b219c4335827700fa01fc13c8441045e0abc15d80b98c2e02e417742bb85760844001919512f21c8c72c8e050b8d0aee0288e252a1e116476c42af845e009c02c807d04f2092c157835100a2389475282ad08b2453476c80550c2e3b5a157c2a5055e0aec1178027088203b402c8671030201fc13c80032d3e531c1f5848d08aa0a840a2819f035e446215dc44100b219c400187a9208a1234a6382a4855f08bc013844100b209e4335867128d2000c15787a90e52411424682a50576276a157c2af232a11b42418a572d52171a157cfcd09060a843bd8454845f009c1178221208a0514272844100b209dca0e8279092e51a40c0807d00fe092c0018c330e7a1f0c4ab82a1141e0e5c0cf8efb252606342e08e69070a0aba117c4e500b209dc13c824b01b208ba272c05904f209dc335867100fe01f422084e51c0a0bbe108848d01461a449a082ed1faa00ac944875705de139a272c211004e110402c847704f219ac338807d00060364243904504421394028902522fe171c01c926709be4622272c05904965b2a26fce5912f111060138181188508be11796cb223908be22085ed0c5e409487a917d012208ba220d5cf204a404c81380410c8623da1f3c62d0c5e462a013d62b004e562c0c08be300b209e413b962b131651a415d805904f209dc0c080272b163a74ab786710cd6000c1f384412b12263c26f89e5298e15f445f44df8af2009c02c827904ee0604ac583e70cd6) (ReplayFast.packedGroup 6 0x75486380550c8602dc8a187e905560c7c190907700e23d541bc914b0ae50756126827720e627e441388870296009c00e8e8703aa0884ac58649219e11dc80780931eee116421b90eb0cee18c440e86ac849b009c044414b804e052c13b808882971b8c87594c3217a1b34839824d0296433a126c6e70dbe1b8c87594c3217a13ec86390730cd2189c01385c30c86015400e824d008235ec15582ad20ee1a442c2829c8cd3190c02a86cd1d0e092c13c86690cde428470e814b104e433c41991430fd20c8483b80710e424d0227dc6e321d61b3404e822104ee433c0a5907284bf403c83987570066097c7e7882b121a20bc3fd8827110e13ec311874f21d61ddc37e90bc8eef029c34b90ce8eaf49f4863474fa0e613ec311875689f700cc86c907304be18f427d46ff85f601c212dc6310dc6125c0368e8704b60d2405584230ed2101483983830d4a09443a780c513322ffc8b88f0684b71b8c850816d214218c437f874b1572096c83946ff95fa428412586ff053e403c83b80e3157e20140488a150fd617b4a34883905160b2457246ff8dfe2b423abc03304a2086441788290fe622243ab80732142375c87486e301551d5e0198251043220a4444882f0fe601340399279214203643a790e9044a0b2c5e0474f8c6a3a1c3718769080a131c383c9450416030a277c6850aba55a4b58802109de234c2ff87750dca531a370c6e10b4216545be46e19f3e36621f6c3ed172d1b5665a835915e519e67ea82a08c7f3cbc24a455185c23eba29bc9e101ad0d1eacb834685830b040018bc28a6b07ec49644bb83061c1c1c6442184c63dc21cdc6d51f063efc93c90f4821b0434580433d9f920c1c7d642e7818e0a0a08bc721022d0aee08789f128410abe3a481ed02ee167c70542598f9e0d8c8b54195a7de24f20aec7c313ad04fe646813f16be0e645a3413f87360e9464d410981a6000c00e86a70d4622c2069c67302120164069410982ba1a8c15786a90dc61b8436d86310006007434988530212175ca22813f270a498c15d81d10c964d7c9cd8759053e26444e28258827f1b8c00181090bae511435186db0976057415786a9032a1b84318801d0cce3fd43ac8821027e3ac44fd852105cd04fe31886e30d52214c08480030bae51140ae86a3055e00743498b4b0cce1d6412c86b5138904260ae86a3055e065437186db0bd204249eb81d10926000c53485e30f461a8c35486e30c6200743338b4b1fea39544718d1913a604fc7a741098dc617a42f1885302ba1a8c15787a30d52065437086db0c62000c00e829f0cce3fd472a8759104204fc3da8e690a4204247688d76832b1a8c0ca42af8006007419e8550832b18c437181951c224e1c2d9935b0dc24e142f480032986057436d801d03ce17445a58e55077e264479289c514a1065631880032986034c0ae86e10db600743518195175214d44108ff4832b1a8c35486312496004400194c301a64e1c204815d0dc61b8436d801d12ce199c7fa81e71caa20842e885250eb204742e08b4128da29a406b9525059a28420aec0030ce61eba069c6490c621b8c37086db0006007490386a90d460abcada85370b7a057421080d30eb21ddc0ca415d8eee1c8c318801d0ba2208439084af0eb2056c95181df24aa1f5c75889fb0a42360c6c38a811ad216540ae45378c9218c49259387001e4c24213962503be07842459254855f0f4415780d1104214da2c3c3850c963bb211cc275097d086e131929c833b05b440140058a12067400240818c5a00cc1888267043501c60388039204501c604090f3047245dc31e825300e245a427dc63f252108e604090f304723ef4026825100e245a42c3914f0c5e13ec07492d68b0f538401a42398b0e020487984fb0471197e41889f889f701c433c9168806b423432f84f3006a3ef4a58850d229d00d632f84f3211a1d3c8af8035229e18cc20680110026142427d917513e645ba01ac08121e60134128908d00e245a433c80348e9f0204879804d04a2197c846807122d21d3c8a7844d006b18bc01a812b1bdd1d3ea62865f80e245a404090f3049a197c8a791510cf31194811465f8cbe530c33c915f0c660204879824d00e245a49259023001e25bc23b93088cf302048798fbd009a01c48b480e9049a3b3407a801d091645e4314929c8cbf423401e807122d2020487991550c8601541268f83229e19e4314917929863ef4074929b0cbe01d233cc07122d2455404090f3049a3e0c8a78055082e530c7de441781d24a72038c08121e609340389179082e209caeb902289331b44a7d44178932457c20b807122f20204879824d107220cc05b915529b2446c45e90228933408c03891790c520204879824d0072575c413882f1056221c3fd890d0d2d105e03891790c520204879824d204600dcaeb882f10561fec486841722be19e4411441780e245e404090f3049a408caeb88270fb20ab488d94d90fca455423b8416829718a40a589f881ff18f44fc88291112209c419862f049a3fbcabc927880e3408c07f914f2de63ef4071807081ff03fc811808121e609344fc8add08de20a48ba8889093245dc31e932289331a1478a877b0fad03fe81180ff0932453c038d5db010243ccb798fbd009a093484681672a1604dc03885eb0cbf3c943f588330fd20a7c88d44998102)) (q (ReplayFast.packedGroup 6 0x52ba0f2c6ab0d0e08440f282bf8f864a246fb873d004e103a0f2c6ab0d0e084402c81e50f863b9c4d092890f56192446287510e5e3f5424642818d0e2744141425f82921ab212dc3571329089e11386a901565bcc0cc8d2f1ae2030c20782cf17fd089e0cc8d2f0d5235c44e686ab0d4a0b3c5ff82271f0d08c636a8d2e844f066469786a91ae2273435586a52cb60b4c1e88a7d004e032462d8607103a1b244aa41fd81a64eea0ccc231044e066435493d70fa635cc10581fd092e29a435e80d30de107f69eb820b1ade2bcc2f18b731cd60d249e388e911ce203c9648cb50b6e0c94ba64199846229f411386931ae2066497c89ff03fa15e497c8d6f04b62dcc1dd82bf1ae615fc6b6425b8af24be46b785990b0235cc6b687c913d907f697c8d6f0f7a07f495d88e711fa0b2c63293f118c652fc6888b731aaa35ca0ccc0ab029210241188227139a4bdc15089ff098e1a1c35683830f922dcc1f18199039e0b5c5fa84388463089c001820725d61f541ee80b91599089e1138af3000635c41e5869329c60edc1d78d731f1e2dcc65a8d110f6e07b40928e930b3235bc1f2836716ee086c5ff422787720edc1d7829f044e0d9c1f289d3092e27fc53480d327e5089e53e8bff044e0b446b8422797fe29f41618c65003e05cc53489d28437081c1e580591f4a4a94ac28edc833b49644d1414bad0e0ff46cb412f887e25ea074c0d324c9031657d8a1509562bf2059c6230c5e475a058c0b10f7e1eec6db40b19a8e1edc6a4409789e63db2042c2a9044e0a92041d27f050101e65448c6d0586302a035c06b217a01e4875862701060214874900f08e20fec0978884810b052c7cd807921d601ac85e82630dfa403a041c06b008242f203cc06b00f2020c055873e80f3020c03580ab214242f4317807902963e6c04290d901d20672042c14b04b63e6a03cc263010901ae04b806a80eb4af420f406b80d6052c7cd900f016602c4319840509e6492c007808300ea013c02690c720e6192421382390a5642840b680790a9623243f840b180d6052c7cd86330106092c128874b20e501d6035814b1f36403c05986332496004c915808300ea1fac3f787ed107220cc3fc88292bae43ac10d85ed0be217ac94d80c520ee0244a8c891b05164c6c05882e305560dac1cf807105ee42bc72c83b90ef659842cb90e4818b01ac319924b0026052c0418e87053e0c54792842320e608c418f82f5020a0d9c06280c2843701ac0a5821b1f3502ce04180d901ca131c86c4097812e43ac035900f04be092caeb88270fb218cc9258011001e10140a58f9b1d0e02cc86782c715e605b485080c501c629f2163c06b02963e6c235847321b2439430b85190b4e431c86f8445009e14b423b841484bf01ac807809712e218cc202814b1f36020c3a5907328ee094493c8b27015a2ffa059c09721d601ac807814b00a63e6a04bc06b201e18cc202924b02963e6c041825b21b23944072933b1f3a4e9c2298a7c80d701ac807408f9b1a35ac34d8d8e808b01149e8406b811e43640358f9b21d2020cb7990eb08d62aaa047c06b1f3600e487486232de643ac04795d7104e20bc4158829110e1fec48688890eee431c87590e90c461262047c06b010b07547cd4073812e4cb4039406ba01e43a401780e300d60214867809301661fec4178fd880d743a403590eb0c6a038c04290cf08a6117486c90e5011e431c9c382d709e6437c8628a0104be209c00486551b2a065c2b288b7091214ac00b86f509a1023e0718b70810b43a40718085014e2dc4863408580da020c86c80f50dae2a22035c06b218e0214235845f09f64362042c06b218e1b4430e80e3005e01b404185f9219e029c07a8a908107020c7cd900f010a43ac04790bd04c61bf2047c085201e020c7cd897101c6023c8638225809e086a047c08521d6403c0418f9b00a6433c366826301c62c94415884705b20aac16e83d30006029c86c846b058d021604280831f3609c41124085a01e0214047822581a643a2047c0831f36038c36080030cb227642b990d8810b020c7cd80030d9a034c874871d1fb2431c415884701c612c2041c14b21d2020c02e90730d9a094c3118225120e20c4ab9900e810702148638585008a000c0414085829643a43118085011e403c85e8039218a209c417882b110e1fec48683212de61ddc875432182965bcc376408fad96052c13290e8810b021485e8585218e017c7eb8553201d02160a590e90c46000c36696f3297643ac807832108be11cc86c90cf21ca029c5a190c721be14b420c80850496023caeb4419829643a431d86230096017420c90730fb2094c47f82248aa7000c00e846508e243ac86c86e50aa5161685e814b21d21b34020862304ca023c7e745539d0e11bc22c90e5219e49443428481085e154a2b9d0e904ca1b3438e8fd904be431c41588470ae6029c867900f08ba038c87282d905ae0aac2b24573a17a03848678459201d13ee05390ce886f0364058437982da099c447432188d6119487596f32179075612580588297016480781d521d609dca6190bd20e627e441787fb04f2052c86c8027104a039c2329077053e0c5452941d584ee530c85e907313f220bc441804102964ba486c414b8296530c85e414b8296009c126824b04ee09e483990a113f2209c4198bb924ee) (q (ReplayFast.packedGroup 6 0x17e604580af040e01aca3397311bbe0d2458b870d13aa36dc1628c7a825b064c2fc8b03025a2b4a2fcc125024e33122fbd4e3015d0d0e3e180c787961c9cb9a873d004e031a175c01305d60d0a2f8c6731d2917ae00186a70d461f2c069801d1bed175e065957a8b873be47174323ae5a1d443a683228b73098c7cb450d8a1614340354079849601e20ccc1990a7e29f203cc07905a243ba2dbc24b00b23e9227fc237177d0f7608289870fc50ea60cb84db187d0b368388826844f089c154423180b209cc39f4227844e5bcc85183a9059a000c05c81990462423a113c3a91f1a089c856827109fe5b2c851422787ba429c37186310752089c5ce4589804e03d21eec589075216dc00180ab211e0f7411845b78b12428c166c3a903320b322c4c49707522334b79895889ff3ff41d496f31f1a038c08b8a7c859b0ea453e8d2f059a5b2a234c68501e61d544aa43a987523e34b7990a30b120f2c2db84ff0ec20ea47c696f321461dbc3ba806b0eca423c23487ab12ca15ec12580410dea1c4a2dbc6a909ff0ea47c696f3214613fc2c4d0ab08de3ff227fc3a91f1a5bcc85184691ffa26ac23286851e2a429a234d0ad08d21b5c853826507523e34b7984ff00d511a685683a91f1a5bcc8518265129e38721d4c06d0b1218d4915826305420ea4a4286cd00d6034c31690ad129e08621d4c3a908d242aa1d4c6a90b120a8408b8635080a16b42d98fd5098e0ea2234c6a9022e3ff4234845d214e429426387ad0cf116a61318f828b13428c1318a951f05161601985b889ff0f2c85196cb1f0626ac27984ff09de42a21c6c04724e50976147825c832b0a3c1c681d9032911de23b84c68b03080c1b4457f8066094435b40778c5a0c6c03b43d18c4655ca1e5c3cb07a115d6a61827a8ae714148a8415182a20d9c2acc3d10d5215621e8c3d1015d05463e1815109ca1ce22acc3670d5602ac06194bb018d0c064ff84c7060104a60948dae8aa734cc60182cd1501152e0698e7087530ea4853452d88f204145c3875e8a4f05dc21484732ca5140e5a18519081a004400989f28a031d8c2f74077807a17dca568077105d132631484c889f700cc268c2630431132624c891689732e94004813289533f742814499905a23ec18d91288857551c4d7405187a60142164c7c70591033e067972e82931a9c0a441e5800607921cec2470c0e083c2fd86c304810cce199865683c3078447c435b8a4e0a0a1a8c35b26550d061db8980856b0f4425c41ff87a62dea0e2c21103fd069ea8e82b482f722041ce4175895212746be4153ad9640920a5c72d194902be24c811700a2126400180af077a34f41d98d071a761edcb7b89e302520e5c62b965b0d36052c0a996891a62126c0ba859b28ee34ca0bac7490ed6581c49c8d37114e4f6c21591d10ae9054e24c800300a234ec05783bd1a7a596c34d83b31a0e1d241cb8ae52cc25b4c66b414b8932000c0288d3b015e0ef469e869b0766341c3a487b7072e2b9462b85790ed624e447688a702963cd4b30414b800634ecb4485ab1a624f7469b40af872e12640288ae5000634ec5b381ed015e34f41da8ca51a0e05dc0a9942d10264b2446788e72cb64da4b30814b0b6616a4699808b1a6e0d04b06415380a22d9c24c8003015e34f40a996632cc1054e2bc814b94e21262057c05116ce5a8c0288d2f0932000c0288d3b0f6e1d845728b6703da0e5c62b86b32dee1a6c65283bf0e5a02bc2c4876d1a6e34cc09196612da64c3c74688eb11d2071432c880f0e7e0d24b13840e824708242d3972a815f0144652849915ca07b40018d3b18ae1accb7b824b01b224d449c8937101e23b440c88a7122a4da40ba942d0246069cb3081c502f202bcb448d371a621d7424d93a30db21f6c32c816f069226d4ad387cd0f65014624c800300a2052cb2591710f86278c0a986ab0d4a4e1c94487650e79054e24c800300a2052cb2593752cbe596c8b8965d0b3a08243e1852d1d1e022c0bd82c91b2605e44df815310261e244678559068313242aa928285931d44a7c417b8f7e0b240a98179122231a20a9c1f7074a0d6477092fc8297014424c800302a6597c0a585972cb5054e1de811682971264001852d1d1e17640fb8003074a0d64092814b252e21cc43a8497101e206407a946300da50ba094d26b2b09014624c800300a259845ea852d2cb63a3cafb8359289a125c252850110e621d45bf880f103258fc2db411780060aa40f282a080a3045c24c800300a2009cb7b866b04f6087c1a88027041256148ad881a822f12640018051004e103cb7b40518932000cb7b84d109f63a3c5ea852d289a21cc407836506921f3410481f704960d040bd806d00fa01fc0a987392e26577ca59958d109a03b4154811702de0144a9181292a2214ee31d94f68a5b2b241648afc89f7000c05c834089a3126400196f7050601f413e87cd0e8210f46f443a3874621a434984b1850a0a92250c6f101a61bba24cc5d7153a00743e585e70931127e1a58a6489332a742eb86730e7111de35e822288a732fc65b849f0942290220fcbc518720b0c5284419808e14749b243fb8b425a5a1ddc00314d10c86001829f02e64cba171c0c706d107960f282e3004e14ec39f42e381ea079634381e513a21ab40a4873e83cb07943d486ab0d0e084415f82c7adc6) (ReplayFast.packedGroup 6 0x7bc684828785a634820f7c3b50ea6030c4dd4151822601bcb9e82c314da0ed40a841b9826a044c6738d03028f0ed49f04023828e008c09a8adb034304d40ab811300de5cf42a88a6719d634043df8125102e10a42bc8a7119fe150c1a18cfc82df000c0dc402385c20e7c0bb815700de092c0b78023058603640dc81ed024a05341a7880d03420cac3c583d71a5d0686170839f02ee216442a8819109e218c0d095032daa0dc20dcc2e1073e05dc0898ae7161607c41a5968710e621bc42b886106e20dd414287912b12087c194416f87960b8418f839f02ee055c089834902de2b9c0f881b90d7e2c2c503968705c621bc57a88611c8256220dcc3cb00de055c089973b140e0b8c57a855a82df0b8418f839f02ae01bc092814d0ab20f2c089806f129207b41a48177166a0b8c0368af502de562440582852cad05460a8806e828f0e7c0bb836b02ae0efc6a481351a060d2c1708b0d024a0534113880d284258dc05880031d6e0374549413580de044c1b282330e52051c9d981350585055e037946900de0d9c0f782c2826b03245b59407046604d4148855b2396385208ac3cb02260b0c064806f16d60454abd938d12c201fc9358efb0d9205ac0ab8438822b0f2ca3b811300de0b0c14383e1040203245b5957b09be01f4935940103721a544fb858f022a2bcc40b82691ad10a1e0378201022603245b5940704660a1c59f830885872cd46318b351c5e044c9f883e505860e845858b0d15c22b4c5548c1d16110e8659a8e2f02264fc416183e507422e2c5c484ab13a50e8659a8e2f02264fc416183e500de504c1d08d011922339c67f8c1d1a050e8659a8e2f02264fc416183a107ca01bca09814d0b86332c68f8125069e0b8406e8eb3284239922e1cb351c5e044c9f882c32aa62cd4717811327e20f944e9455199d60b4c680453f8ce2079a296c233280e0a4465642ff97160bfc511430984f601ba010c021061106660cc8da286630efc4e882a8843b0e941cc8b8b27d234820cccb1f151905ae10e8ca881b716640b5406f97fe066453e853f0332036c1988a9318360b440378db6866301bc19843b78d7e4afc0e2902080df066408986bf00de19b43338b6b076e4cbc0b9941d052607149208d430eb211821dbc6bf0a965d02198c19901b6044c1db93f118b20b0c1688b8b199a3484baa8330833301bc0898027254a000c78c41718d920ba206dc1991a5e01bc0b880030332072c089852d18321efc2a890fd17ce036c2bc8b291d16357421440db833201bc0b880030396044c2a890fd027e4ddc0f2852d18321efc59480272e5a1d446ae85891096305424b80db182d15460b8806f02260324364802712a914b60b880031e1505c60cc806f02262dac0b886bf0cda199c9458d431a9e0a4c563419980de044c0cc852d0d8e5b8462f452d879638bc2e887f7126235920ccc3cb16d61afc2e1406f80de066429680590c02044a296c19902260324ac6937703ca4e6c0cc8059022603240e08c948333066460d83b70226130e2f589a4876f28c40898171183231649f88abb16522f9c5e38c1d182e0f941b1943317b615e45394199822606640b88c5927e20b0c1688db716162e2c6908ccd03ea0cc619885790b3250cc6d9433196160494b4b961f06623402161ca93142e288c5368a532eaa049416196972c3e299c198c2df0f690b0e2bc859928662a3a0ccc11303322692037d58d00de1f1435486ea80df0f2cac681130f860b0c0b892f300b243f41dc97471c5e27bc1a4812100de28c455d8b2917ce305c5e38d5d17b61724b14406f86620b445c58d2116163334680806f073e1542198ca6d14a6288c533839f05c225da161c11326ee0a1402c80c90f8643f4a71957b1d1604fc19882c318322aec5948be70f7e07b40bb83d710de21841bb83710e8a1ecc5ed82e1178d0b0e02c82c286630164a718bf30587516ca7187c3066107ce5ca822283df1b344a681ee822707cc089800314fa2ffc1618c6483e7044c366894d015e07be1b385f0822702bc08981f3152231e460c83b71b6e2e34b0d8db303de31645c541ef83de1664a33832506ce2c2c0e783af024a3484b0f8a7305be095c68043b783e6044c5488c791832358405741f3822602bc0f98a4305a22ecc1db8d6118f50ede0f9811314860b445d980af171a0edc62c8b38876f0edc62883af06490ede60e961b18ed07ce08980af05960b1451883b71446130c1cb83af077229b45c68a9306ce1edc0bb874907ca2a3c0f988150b321b4c49d8125142d130e08982cb058a28c419280ae876f31640574113815e51a429685f7015e016408983b7098514b605785f90c2e538c29686270c3a19a432b8c170b320dfc6ef83af17b629cc5f34657858a195a334cc770b320dfc6ef83af189229cc62846579b6616641bf8ddf075e34045398d208c3b187463d4627958617e45e3452d8bf22c5c1e585f9015e5ce42fb805901e61f54a1494e30c4e2ecc6ef812312e614b42db4627879617e430b8125015e5ce42fb805901e61f54a1481ed29c618746ef812312e650cc2bc852d0b6e2f9cb4b8bda8a5b0f2c39a8c3b0a5918766db82c5183517e6a3480ae8bef17dc05794691d02044e0898b288bef02bc2fb85f906fd185e5858acb058a2aea2fcc193015e0ebc09685f918e2368c16294691821))))) (q (q (q (ReplayFast.packedGroup 6 0x40c22e1cefd01c6170c31786fd2cea46320a9c1530b6a038cb6585c3a31245f431482248b6b5b2c7df45b18b5a01fa184c0272d920c22252c7d10dd5123e05582a887f70b3c5b142318af229c20d0c3fb04620682173cb13091e2e4a118c003059e36120d0c1a107f62edc02c823110963082118cc1101920164abd823116562af40fb800318461efc2528597257623c443b83d706b22f2a118cb2b074a2f2a0d0cc6703420b9c30080b104610b9e63381a1046e03241fd83d301760b9c0138af50b6a16c40f295a724ad16c601380c9055216c41df45b5804e032475d872318b6397ca0086368b63569c9cd42e798ce068406483fb07a60b9c338827518b6183408b85b1077e38149cd45b18192239433e45ab9286008a0d0cc6707f60f4c2d581a106ca0b8a2d5c0271249156e8e5884a834303242ad81a1056d0fee69987cf2e4216ac69987cf040e4afc1f18c4b0b562cec2d58c3d15ee04940f68d3329c60ebc6428c5307f631c22d5cd33040e0324a34805901e1163e043804301e1074e1cf81d287f30c141fc455993923f1403545519a7e15da1c7c38f00d60c14038438f860e0e3a1e5ccb917a20302171c3cb05c513be1e584ee87db0f2c1f6453d879657c2043c3cb010d0b9e1e582e68a6b0f2c320452f879614ba27fc3cb1039137e1e5864c841b0f2c10644cb879614f225ec3cb12c90e1e1e58386895f0f2c5fb448b8796184223cc3cb12bd10a61e5861487fb0f2c4f2409b8796026a1ddc3cb1aa106b61e581ac87430f2c5bb4391879625aa1bdc3cb115d0dd61e584ae86e70f2c5a643718796174a1a9c3cb0d11016e1e5805a835f0f2c0d7434387963f32199c3cb1df10cc61e5833286570f2c4f5432987962e5a18ec3cb14ad0c261e58e2885ff0f2c39842e9879636c2161c3cb13410ae61e5890483c70f2c0f1428987962342143c3cb091504861e58120843b0f2c46b41ef879623120f4c3cb114906fe1e588a283730f2c42d41a9879620820ccc3cb102106561e587aa82f70f2c3b4415787961bea0a8c3cb0ba1051e1e585c6827f0f2c23c4135879607a2096c2891b8a27a46e085991b7d0456188806a82273e0432e40c787760ba2058c0c909bd008e01181571a5d01fe230822280df0ef4b8d402180220082011c3cb0046055c037811316d604d408a8349018e04b40a380c9040255ec9c6813f278601f403f926b04e602e49ba947702f6021c9818efb0ab65b1c05885ab23ba1abc1eb81f715b62b4c5868ae1160a1d1c3cb4147825a04541a480c70046055c0898a070c2607dca2685b526ea4fa40a38399043a0b4c5364147ad0e0ff46d9412d822a0d24063806f02ae044c001973d065205ec09681f7125a35ca096ca170a6a2c3208ac02300de044c1b58114818f21bc430806f0226031c09681ef0046055c0378113022a281c064957b027e2b4c9e180b9054a4dd44408ae1050a2c341709602825b031c439885710a2008c0378113029a051c0968309022a054406484df027e0cb46fd415182ae066430983a702561c340ca831c825b0f2c0a380c7025a21c447e802302ae01bc0898b6b28ee054435f87cb23d625242f3832908f21a4c0bd82230e8a26e40b9941d0af20a4414f8235027206fa0cac02302260b7c170828702df0ecc0ca4151822601bc0119477022a04fc0a84147818e04b46b9413f819255ec3b88960825b21bc430802302ae044c9ba83bd27d2139c3e185b12e3604b468f8ccb099636b2096c12d0a8a367a096c86f10c2151425e8d1b255e3312011c023018f04d467740238372000c0ab8023016201bc089812d15522b9c569834b2c6e05bc4398ae110ae0a3c9ce95890f3a087ca3580c7160904b60ab8d2f0796053418f812d0372000c0ab80230162044c03781f706a60f5c439886f101e215c430813f028e0a1415c83bf058606a403682e313510b0e64d93bf199d068600186c92b0e3854013827c828f044c03781b906a6000c0ab8023016207dc09683d710e6215c6b1813f96d60a3c9ce95890f4a087cb3f82df072a49c4ac2412d82ae044c1cb93e1027d008e0d0831f02ae044c03781b9028e04fc3b080030572008c6668ad3194e194c3df837b07ae21cc42b812d043e51ac1a18cc6825b055c653831f15a60dec3298003199a1efc1eb886f10c2044c0a38c9b2b12156c14281e50f3a1e949c88cc92e5a436c2bc812d08510ae618f813f0006044c5548b8b16d22d7c5a381f706f60534b4382e110e621bc42b88612cfe0cac10f879106e656220d0c1350226051c6738b5915b6068464841b982ae0c2417f81b90ec2008c30941b985725c640dc4287850e29b215cc30902260b0c03782750312055c1988113051e0ae43d281b886d72dac2f84329879625243538b6b0bce1afc3e58479051e2efc11b92d48613044c03781ef8bd625220dcc3cb00de044c5b581510d7e1f2c2f3847882a3055c59a40238796008c0ab806f02262dac0dc81510722348c14781ef0b6a1afc3e589490bce4b5423c86a709fd07be089828f02ae35241a581f100064e74ac48db7161a1e9410f9687029a21cc4078857035259fc03682df2b0a0e520a8c13502ae01bc08987c32e7a05440a383cb0226032409f8d091a422b840f8834b2d0e0534439880f10ae06a4196806d05c61cf20a8c11300de5cf40ab82c302a2) (ReplayFast.packedGroup 6 0x141c74295a31eb9002e00280bd1e2e029c79c80910016383404986331eca43144138887116e10d4209845d1ea6500428c8f5c8127001405e94bb1e2d002e00280bd1e2e024c00285cf0b9617342e4800b0c3618cc7b2826b0a8e230c4648887120610ec2f98660801700142e685c901fe3d4c1088e8502ce152446388db00161f747ae42118a3a196a07fc0050d3e102474240bd807600c404840bb88e609b2018c50b0061026671e8f050c56142c10840318b9a1724198400b8b96172422e85a4800b024401880ff000a1a14053925b002240042418bb5002a4e1c31a94bb0b9a172400582510a9a12d42d394c728661eb44a88a4680171a1400181e508d226649bb94c7057e22a2002c0310c6a0244a5d95db270e13cc0058e191bc638e448b831b104e20bc44388b7100e02642098e1f1c860a7c28c8e2b1c8a059c002400b806202449c384f32bb618d4a5d800b1bfe02f473a400b806202449c3925b004618d4a5d845d0176002c70185191c0d02ee071802308ba576c9c384f3061a0c5c28c80bb1cfd0c5e73d80bb8c5a098c18d80ba861b024c2e785cb0826230445d8831112a10ec2f682632ae503fe71e8635270e1024b7984f31cf2380405ec31b01c618b413180bb82ce12e2018c091006202f405d8e3d1e0a18ac1088f2d0d0a0c347a3863101a603fc4e8430d817a0632108c459086a224c70740bb817a1cfc05d86e30c6202f435680ff8b9a17243e1836d0e7a4a24b54801d2d2a27f205dc0bb017a0244342868701fe3b547808ea90132226c41883d081ff1b8c0188b870496008c34280bb017a024422c95371db502ee71880ff0dc602ec3428687170e38e470f824b042102ee07f86e30c6202ec05e830d0c92381427f86ac861b00c407f8631017602f463e86310b9617342e48d911b06362c128c74328a1084604c83c1113503fe04880311c6202f47138e4904de54da05dc211041e02ec70f82ad1c3502f60188091029202ac01186a3017a03fc36e86e30dca09447188c371c910946001801d0d9a0944789861f007209947e78827105222dc44484131e1206a430c86390cb90946011846f186e3d6a07fce3d1e8611bc78240bd81561a8c0118091017a38f4782845900763cb407f855d09fa3d0207fc5cb0b92110c35e84a10fa2364205ec0ab0d4605242e585cd0b921b8c37280ff0dc61b9436e8003003a22c400e85cd0b92088c6c5832907da158c3ac855f017903fe07f97351b9103fe001801d116102f632a84ca806302442858f051c620fa401880ab00061b8c00e8f1304a20a7c754803910f2209c44380991e0203fc18d83071cda02f475f42518122142c01883e91dd6142c78280ab0dc63c4c30f80030d9a38c42e785cb04a2099418b8827105203fc44388891e02024c92f843a806302442858f0507d2008c71884f30b9a3b540188eeb07aa0c34056811704c20f44415884705ba1b3426385dd07ca0db453a441189f23c22186c0910a163b542798e3107d200c4775830d1e0a0f44150882d0d0e21aca9387611e2a1cfa018cf05004615e434980310f261e3c1cb829f1d5200e413083d1104e221c04c8f0108ea13bc44f8f09126e1bdc3b5871287d30244285867e87a318b41309572866320f4ab542ff88223b12129c62d0931094618b88ef1eea38c2110c83111c103fe342801d0b9e17342e4814901561d940bd86dd0dca03fc1948cd9096a334207fc5cb0b9210bc2b1973319b902f637286dd02921a14087842b06621544240842e8123394c04880228153088c21785dd05fd02461288f6904a63cf434282211c263bcc0488eaf03ca53647ea8f2901fe3c7431a80bd01522dc47b386e31e2a131c14f87ac81ff094c79e8ef301223abca6c8f290442384c31785d28123094c79e82211c2609447b48ef3012218c49288f671e524fd4a6a40918122094c79e82211c2602f478e862f0be2088470982511ed23bcc07090cb09023a8400c930901fe3d9a05ec2531e7a0884709802f04a23da477985cf0b9a172492d95db270e029c008801500d613cc7948bb520020fa402780bd07a23d5c2b580750c72059c26791c487a35d2c08087de817b3bcc0538f2904a23da4aed806b0442384c2e48503017a3d5a129c2511ed2172c1298f1d2bb64e1c03584f3004611747b082d71eae5d2c40488bb1dee225414f85d08443394c1288f6904423cf4b798f1d04a711640114221883609447b48ef32de63c7407082211d423d9c729825307a220bc44184f71069106e79482511ed23bccb798f1d0b9e17342698f670c621b8c3328ea100aa190c20d865f1121134e79482511ed25bcc78e94d50fb221ec41a86131e7a134c729461384a23da4b798f1d09ef13cc1288f691de6141427b8f5709de3d822f8c5d31e51174604c8eae89a718bc45642518be2174478e8e5308e2094479484d30c21094672985d11e3a17c43148ef30dfa22b4128826b1e7a3a843be8f668c23173c2e696e88ba3394c2f885cf0b9a1844794804f0ba22c942f846118be23bcc05380531e7917c67098e530be23c742fbc471004517c67298ef329863d9c2f88f3d014e3ca448590c48be3394c22f80228ba701042e785cd04c6013c10c85d1a4d21052265d33d0995171e3e1817305265074472873a8b871d8c28381dc882f013c20b415382a6170c8128f830a16)) (q (ReplayFast.packedGroup 6 0x7020acca4d143e29744348a6081830ec4508409b83fa1f3c12580c10c16026c2db86eb26c2090c12286b90f6a006478f409b8f9e026c1ef81fd01824c1c1f281dd075e19b4001801d0c16092c02c8eed26564e2439486a102b21b7c560845304c6078e05d8b6483bb026c06081718f9e4b0c0e8935f000600741498e90813703043368003003a07f4305824b06c6026c777932b034a49846bf81511fa6006c3ac83410551026e060800303fa397404d409fa3fa008a04dc1fd01821f3c001824b00b205c439a83630cda000c00e860b0f9e1b7c15282a902a2254c04f83d90d1e026c0f181dd1fe905c62f48298818307f412587cf28da0f041b183d1170e0304350843f034a0fcc1258059058a0fac1d09235190103061e083d1049604141b180590182041c995874b0c96069411c835505de006c04b82c5079610a416883a107d605c4a9242c580b24a92083c263020d03061e083d1049604141b181fd00b20b141f68cc10182059c57e43ed9dbe0bca1f5c05904164a94a3842c584961f3ca368059058a0fac9528ac9166e049461c43eb87820f441258059074217a491a8c810e960bbca9282d087a30f442db83c106c6092c02c820716210fa613285b887a30f041258059074257ac91a820b28e10e863e783a1098a0f64a3843138626366a1e3c9cb00450b4666082d114a10f0612580590f9e56441f283c107a10e8697b83e3040e13120fec1fd0742092c02c87cf078e56441f283d1a46a2b021e3c24b029206042f492352bd6108c64041fd8742092c0fe86bf0db616dc644836319450e862f5824b04460f9426097471f1e0e8410d43c1ab220f9426240e5883a115a003c0e50c5255cc94e882f000e1b3a1dec0d305510e6e00e8e94870f07949bb438381c6542a1a9c56d04810c5e013831704462b343648207015d0d4604582010b1d08fe0138003047d0cc60138329881e09ea18bc209096e1e743d4802700065b2461d840f0e7908fe322840f1c0905069e7838702810566121835102b10186030823f04a21252186c7a30e4e137a17fc72b1fe90b3678887b281d7000c00e86670cda1f2c3d987590e52051c339868f070e3fd40d4926d1d86065c07541af89ae14c40d785c0857f088c911428d85520a941d981b72a1a16aa136cedf077d094609f875906a5093e84b919f233a13248cc422182ce0fe20eec60d0e0906fe15580ae822b3fa43b18fe681ff15dc23c81b881bb3f542d540bd9dbe06fa05dc30f022902a6127839a81331754122405d84fa0a0c02e8a18800b00145874093800a0372048c7c307d5023e1de81cb09ce177a03dd1a5060e44ca02fc5931b322df42cf8d828077077c03d40318902017c054400b88e6008a002c091001600c40498e19000a4d1ca008e491bc622ac41788cb0a1e1ba2002c00b012638640028e4d006200ec04884f30176390c28c8e45011e38e40538e3504da026472494c31bc502ee00580931c3202442e584a88127002c0028e4d006202440498e430dee02ec279851f0826391445b8763123a2fc4a708e4881775c7c01840998b9a17240b384cf0c21024e95c8030811f116c219403f800606841558c4c8063002c7188091008200c201dce3d0017002c04880051e9200ec7a1803f1e82141c05d88e111ba237c418890f124623bc93785c3078e3aac4898ec48077002c04880051e92023c782850b007618942388401110a20c404c8f2d007e3d0448b92871cf20c1c28d82fe811f00fc7a085031e5a173c7bb889b10621ff422f803f1e8200e448b94cf017a39e201fc03f1e0a023c7a180930a3e132473c4093811e3d0c27c8413118220c448b88ef1cf256641e3408f88e60a3201fc03b007d002e00585f7011e0afc12880930016024407f92b9044239fc3b180bb11c2237446f8831121e248c477926f03ba089c72d89131cc10886048800b0126094415f808f01fe4ae41668221122e209c3ec80a71e46173c2e6826d1eb6530cb748e068443024c005822101210b367998e75044302ec110891681ff17342e495a30a0639d448b882f1196151a047c2bf04a2024c0058091011e3cc420988c1117620c446d80bb1e66568c48b8e74811f0afc049800b012217342e480a7061a0c5c07f808f12c636a423982cd1e461494a708328859b17342e485af0b5a0b32047c0a70662023a07fc5cd268e50042aa8f5101fe380a198d4510f360fd2047c0050592002c0478ec6865309b47ad408f8b9a12d404743178b9e172c2e685c9062e11546e48db9096a12dc6e58a990d3602b46e6838317310c5e0538962861b224444688310fc2237420980bb1e9a245cad18e7a859b37445cd869b015a373c0018a9a857f0244005809304a23c0401188d91e1211cc7868609000a0a92128c0930016173c7bb889711921ba205ec1930831024e04884f3012602f42858d792e3e3c3205ec4f30016024405e850b04a2568c15f8f01111618346239568857f173c7bb889b10621894495425189e6142c28785cf1cda4d1c28194011d0639d46f382cd1fb102f605e850b082100fe238803e817b13ccad1850f017903fea5b8f20817b155473d40938a0e0242005c005017a3c5c07f800b1e4e0944706826d1eca18cc049426d8b9a172425994d484a3001405e8f1701fe002c79385cf0b9a172402784b3082903fe00280910a1e) (q (ReplayFast.packedGroup 6 0x2409b906481770c6c05d800c824318cc92580150232493c20286e30022397c325864712960cac08b95310ae2131a08cc633080a1b8c92580150c0e18343918e590e9a0b0c11f847728f628ec4c64113898e1304a3d87cd02e61ca450c410786ce02ba080c13f06fa06e2075d0d708ce01ac11382db21a103a67fb8c2f0b363082072c3110dfd033e3188282818313d490584f9242d029e0cb827a80ff487490d95f50da2417c01c921b1f9e20a44448663243501b631e803480a719cc126401f8d7e000c00e87cb0986034c336801f03ce0b34029401f8986199c33986bf02a201b400f8363158e1a3c03f406d8986000c00e86bf0e6a254c19980d3192a130c35f815100da034cba0800328ee01fc3478173045d01fe26186670cda000c00e86bf02a21d6472780d32e821f2c1ba81f280db1afc3e584c30006007403681510cce19cc03f8ac70d1e3fd40d4873512a60ccc3368759050a034cba08497014e007c62c85bf025a022c2ac8af700322fa46128b19165629cc5ee40a7898601b4339836900ff01b41b184c30cce19b4001801d0d7e05443ac873512a60ccc72780d32e8219cc3e580a7052203ac0a0871505620dcc060808b035a4db403f40c18ce6000c9a392830aa5029e26180d3054901b6029872909d5014e261866d0cce19cc35f8ac7228a0a4c6a1403584ca188c089403180060074760400d80623f24b7991a9001a3b3c01140318016059c018831515a100c60058167001a46942848031234e01b4818819b00a600d4131822080db0034292934680a74b141d98aa6806301b400581670cb209ac053400d8016003402991a901823f240729031234e188c01e95d7104e20bc41588870ff6243406786970061039612581310b6d033e8d3863b007a016412594f6818300348d3826b00da002c0b380a785062ae2029c00d234e188c00596f31f92168c818400d80164d1ca61903109e614647e491a102ce040402991a90dc612f4125827b004604cc0068315231e0a7c0c8856480a7530c7e490310046014c0068031a32e029c8c7400b800e427c31480e52122002c7c580c11ff5002e003909f01ca4244a6180cf1ff5001e07290910016001c84b863500623e2c035862d24960b5c7fd800f01c6089484984870e7e1b8c25e86491d3209ec393926d0aca0d0c27882931e290396072909f00623e2c131871b1f0503962fb8ffa80173fec84d800b213a0994072909108de15ca072cffb2136041c7fd800b213a431441387d92136496c011801108ba03a484a400b9ff6426c00390970232002c84f86310dc6039492d93870046004400a845d212a1a14800933b0892120c24285611c5e13fc3a886070c9606544c3827b0f8e28f2072c1191f163fec072909a80173fec005909a82333fec84d8031020f002c84f40e980623e2c0039097014e40047d9909281cb03a42379090800f3fec0038f8b0062427c2358022800f001c316806a800f098c072909d092e162400e81192122105c0e19093212a0a1c003909e81cb196408340318242425cb79909101ca42747fd802308de116484d9095006229648494121ade6424408cc02308ca3fea072c119212e009ca61909100b209dc33980e500460f9422680af212a00860108b5a8233009c31886e3098e1304332941d07ca02ba067d09d019e01aa083c18d213903a6114909081cb131c4ff9096819f008c22f847108d611cc84a9091212e426c28180a72132100c84940c181c6014c11290952126029c011846b212d0286056802281371a6c01140619cfa008a00cc0190496016405080190b6e026c12580590f9e115c06785d501ca0ee41d793010ade161c1ec82b916220d4c04d824b003216dc22b8485019e018407283b90f9e17541d793011f1e008c2b785690ac6062c92080590b0e0f6415c896303d20fa4b9580c104c60c1465d40e58136033c36280190b6e092c92087cf00c24bdc1f192eb03a2131c24940cf80c2092c00c85b70136090c2b687cf019e4bdc97584c6819f1f3c12580590032026c2db824302e6516c149856d27e251b412386a12b86115c03083d907220ae410d83e9023214944c24061803216dc107809b0f9e092c35e86eb0d4e1a8c94480e908ae49040728061019e0942074c01904960164050c36328b5018604d86bd0f9e006437586a30b6e083c3539289027e092c22b86550de2039435480cf0ac61d74050946d00465ccc02c858700c20c843708d191d71018617483d92a6100660ee801d0136092c02c87cf020e0744101820b01d2131c23b866d0cce1b8c00c83630e6a0f64199815112a61d6409085c11cd201849208ed080c3125423081c9054d006607481dd020e082c26386670cda11dc00e809b049601643e781db02e23bb499582450e52006403041db8cce19b412580591dda49041db95b481d3041c10581dd0136092c02c87cf03b603a44ff8ac083b7041c10581dd0136092c02c87cf06c615b40ed410783ba026c12580590f9e4afc083856d0bd2076e99580e913fe3202083c7cf25864afc1f181dd003a026c125805928da0ee40bd8107096a182c35e866d02a21d642e08e6904960a940ed8ed0820f1f3c96183e307720ebca3692bf03ba026c26385e5020e05443648078820f092c0828b8700b21d7c2d38567130a022c297810683bb026c12580590196) (ReplayFast.packedGroup 6 0x4fc0968e8100320d8ca19857917b231d459341238f6e1a6c53d40f3826e04fc3db812d1d020484a71800328d201641bf8397075e2d1464c8cbf01e6325c50682af024632e209fd4e328d200646064137a9c6000c6cd81370006330209bc12d1d02000c1b1837f075e345c5bf8d7120ce33da098c21d04bd04b609094e300062bf457f8af315f64bdca18942915a20e5c553838115be1d246fc892f10c2046c1b18ad8824351a402c85d9040e2b3208dc1772845046617d89b08217092c02c95ea8207013c1bc40f188c202ba06fc08b15d2002a05dc73f0eea1dbc0ca86310ef65aa470283fc80cb095c39482eb2396565a00bc013249a006c82481a50496005c00580fd01760c6c0328132817b271c26340bb9f06462a058cf831f7e45f41f3841680cb002c0b38f831f7d005e00d81a50ce20194325801b0492005c27981a50ce6002c009840d2dce046c1c780b103a2316a058d4671a1d019600b84f300360694339800b002617fc391840d2dce046c1c7947b098e164428b40178036192c1249049019213cc00980b1109603d408b81c1092e0e5c54b84f300165b9c289811b0af20e3c5749297133d003603280170c96091c19c81cf03be1c7c0789389001a1ed400f8b32802f19cc38f800d03be073ca33801701e2321a00bc0bd0ce2005c032926103be073c1198c5b0e46281405d40bd839e519c33886730e3e498400b800d00ca077c10780f1190e08cc62d860d0e4602f4384897f0e56171ca3d970d000e27fc12740bd8e46073c0329261017745140f0402f803e19d200bc065002e4e2400f926100ca042c00b802f0c965b8408182a5010f008c03dd1952e0653640a9842104c63bf202dc631054900be9c480471c0a491a00bc01729c209dc085806524c200bc02d815f0a56092c7e496b3206217848c7402f84960034930864b1776462c4808698802f016c032810b02be49840eb81cf04ee12bca70807b001a092c017864b002e2eec48080870dee0f0a043c6992305005e93082771c2a073c0ef80f10ce6092c006864b02a61a4c06780170d0e519c4b18727056a13849cd84d928f6553c65e8591193232945258cbe80f709dc93081df039e075c02d84af1c0a495a02dc33904661ed4057402f8d964092006c00d04ee019493081df039e075c325802f0672016c95382f505e212bc0af8703051e05cc0ad402fa4c2003413b8075067a192c017838f049601ec8c782250c360f9c2c28211234101ee085824b177636542b291a10d9220040b58047169100be930800d04ee0cf4216802f00ea0e3c316830709a220bc4418225225e55d45a486330422011c03d85330a5a159203dd261001a10b413b81cf03ae12bc7028307071e042c91c824b03be05ac92b8047053e2d2437e913480eb0cf4b5980e307910036325805900ea0194123833924c2077c0e79239071e0cf4acc80870116098c03d804703262d241f3800d0a225acc151903080eb192c0328247067205549c4926109e60e3c03a8b49008e381411d40758c96040c0328247067249842d4833c801b01949c492610116318c00f8f3e801306ac0d88134800f01d400686e70dbe19cc00480070c66492c0098011001e52ec204801f077a4e241528eed20561ecc05e9101071e0b0203ac00d0dce00241f282230dbe001c319924b001e4b0c0e88e6b0ce613ac00f830d27120ebc15282ed0929003603a800d0f9a18cc004924b002a52ec0f3860d01be02ec08c82092b0a2ac418441198c66492c00a8009001a1f3433581e70c1a037c05d800f0982451439e81130f660c349a087870491037e319924b002a08fc5e740bb801215d203ac0090c6600349258015170e31f2006c0090c66492c00a8011098e088c18b800d13ba2e1c3a5848d251201d422440918f86436a03ac405297651446f0400d898e088c06583170012001c31984052496005400794bb0cd651a4abd95972b0a0a94006807501223f544ad8e992c4a1f0430c400d898e0a9408b94bb2b2e088c065957b28d210149258015001e14647659145084e12349a086910e461c2c161826c8013001c319924b00220aa4152800902a208fc36f8645084613041b3833e80131e94815801f0846252a003c007024205ea003c6332496005408c800d001218cc204800701761014371806b2496005408c924f09e600b400994bb1f3a4cec125895b28f61ca417a8a370622085483f95411f1102ee31984050dc61024004806b2496005408c924f001e52ec4ee86491d324c24244824b0c3225e439381730d0608740a381510f9a001c26395970652045cabd80df0a7209240d78e69063e3e54188885d0101002600480bb024318cc92580150232493c37180110f861cd40a8832b028e07bc3a987510c921cbc23095308177002408c863324960054006d47d0c8e397a004c0090c66492c00a8119249e101437184f3002652ec2048f9d02f64ceca428f8f0496078ca47882d10be02eca3d872905ea2b44090915902d20032090c1691f5902ee20494bb03c6092c9258015001e101426382232b2e56149bb83290a7a21fc1248e690b820c7c7e1816906bd0026319924b002a046492784050dc613cc00794bb0812098c0908f9d2e1a05ec99d94851f1e1a0c13d811301b2565cac2937710fe0924394947b044614f473485c102ce02ec25c81330c5a)))) (q (q (ReplayFast.packedGroup 6 0x2ac351814900c2034c3cc8d43015d0186006836300590046006802d008e00441548137036e0d8c15282a90316018409b83bf053a0f1c3b9877904190036021800d00ea0f9403d945b01ba03d404c970127e61aea04cc04300f6516c03a8e2f18c60034494809881bb125c021807b28b601d47178c63001a02641d78e6b027d02661f28c0080f701d4006802d001e4afc0e7818d0f521e743d296e3068a282404c4075808601d407a800d0632264c03d407580ea01ec05e802d1e362b8c057407b801a010c00785bd0c16056a03ac00d005a010c03a86310dc61d2c4c5812d03be0f7203ac02d087a00b43948163017a010ca2d802d0e52125c0068ebb04b50186348809e801b00b40218283001a033c3398061031a38bcb4f40659b362a2c1658c6e80c309ec11980ae801b010c1418673017a0a941548043050609ec325802d002a19c4006868b052e07140ca83be801b010c141802d04f608cc00882a50ce600541f9829d1e3e019412b808b190e0394006402d80c200b403a961b008e01ec05580b1803e02ba03dc04300ea01ec01687cd2c36003c152835b094a02f404580af15c65c64ac9407b80c200b403a8047002a19cc338866b0e6a02ac05e808b00f656cc0a3407b8116018402380750ce6303c24780ab0e6a00b4b0d80151c7609b43e08dfd16aa1c2c28d84dd01b9018601687cd00ea586c1258043008e00540098011001e09ec141864b0ce619c412480bd0ab6022c0d484f315c6079c149868309e2044c058402d805a01ec03a804700220d9c07b867304ea02ac0578189283a131403040f7805a01d402380f7181e041c0b9822323d503de03a802d06ce02bc03a800f00860d6c13f802d008e0a3c11b80f7020602ac2478637035e38ea081c0150022179ca4a86a72e221f2c111973504a2219a07bc4c3017901ee03a8043081d00b603a8043050619cc007827b0c9609241258047005a4d649f8828f27c20a9408f8135098a48d427989b51d4500b60218075050619cc007827b0c960924016849701ea48d42c8817300f626a2016c01305e201d402182830ce602f4007827b0c960924155824b008e00b400880f7050a0a940b98191023e13140a98ab302be038c81e904b0c5e040a0afcfd11c3a209c41c892720023f6a0a9c4c50d2619640a98fb51ef63f0417d8a0314ba297c50f8a5508620fc20a9c153207a412c317967482a7054c316862f23b5054e10c8153104e400441c89272391054eae7967508b240048f740f7808601d41418673001e09ec32582490496011c07b82a502e6064408f84c5224640647d491250c5e038cb3a411f81ea0c5c1c340f780ea010c1418671001e09ec3258249035e19cca43807b80860a0c338801505264a2413d81af0ce602f41df87cf0e7901d602180470026003c08f815301ee318c1f2815f1c5e06cc15482a5072e0ebc14282f1034a5cc4b808b1910ca06e403d8075143901ee14281c1029a070c03d8a3501262faa0e1cbef012628e203dc28510d24b2c03d8a2b01c616d20e0cbdf17c221a45eb41b990ca2c64512834f17c22f5c4348b22834b16f40d28241141235d20d9c00f02a603dc021815f1c5e0f94631914b28ba0ebc14f81d1073a16f4b808c0081ef011c07b80ab01a6054c02380f701561a8c3e98149002a37da07bc2a902a6101c00c83af072e03dc1a4811f17b228bc5f28b271572053404941ab81c608920afcab528b5054e1b481530086003c2de81a5098609020a9c319001e02bc064815303ca0e7415b415386d244040218047001e057c0d2924128b6054a0afc0c90086011c0078eed030a054a05ec043008e03bc0d5815f017906ae02380ef036606e40d540ef81de318a0dcc36500860a0c13d82330e52318c00a8011001e04e4522808f008e0a34509854514921f341b841b3811e010c02381172b2e18041d9828d0156210c12b41ab80860c640afc601015d02f618c80150022003c09c8047017a057c0db8135026d057e0478043008e0aa4150848f050102f6047815f017a0aa415086871e2902f600a8011001e04e402381b7026a0a342d58b5b02be003c0238015002204e409a828d054a06c40d580bc82bf0054008800f0272010c0238283091e56646e994750366057c50a8545150d06ce0d98d3882bf0b4c57e85451b2d04d602380ab053e06e205ec2b1026a09d4009800f017a057a0dcc043050619c40d481b92d3e1f34150800f00860a0c13d864b049219c40d480150026495c2bb81d915d60fbc1df41b9801e010c141827b0c9609240b982a10ce206a402384c52d3e56642dd80228353023c0d4808a835f0a4c15a41ad89820f1a0d4c4f3001e010c141827b0c9609241258047002a19c42e39309098202c64da80b11d4506563948671028d06363e789ef0f6a1ecc1be837a83170a3c057417b8f9a14fa0b8c87d2176143c8f6416b81ca2702020c041007240f20b4d41d015d0096116802481ff03fca92415b803e09120aacc8b27390506271805e827f4bdc1bf84c6826f113c011412dab2e262a091c57928e904863e18ff3032d03e65e28c0b157230345938be52b7607b409140f3840e03cc0908367092e000c07c80cb2db904860798497040e092c07c80cb0bd2031a079ce81024204b4079946906c60dfc1d781370032538c5d0899a826f03cc1bf83af28d2) (q (ReplayFast.packedGroup 6 0x14348ed850f21650046152801105520ed46b2808f0046028c00d950d0fc6021407a80b5087e001c28a401b8146008c39a82a9054a5994148801b015a4ad40038943062e0c72056cd650631006e01090570c96006c0a340aba296025e00782a8810f590c093812b169d01de69d84a314dd016e7e881652165006e00b80ab077202ba00bc05b002e006c19b80ab05660c7433680ab002e0ee43198631039601dc045800d027a136c191407784ea20fc2948f3e803702ac00b827507720da200bc0170c620a9413b8633015a021a00bc01701560ee405840178f8618c400b93450e79005e03b80ab00360aac3e180ad0c6617fc3b980bd0172060418b80c90b620c743d981a106a21c9c00b8096817b490432787b2817302ac1dc831880ef02ac00d80ad0c6618c42ff82c9049a271c42580770b6602e4274959903c609a45e840b981560ee400d824d10962cca056cf1b01560ee43389100815718c41544089876a0e2a00dc5ff0c961f0c33893892656194400d82f70ea60ed42bd4077a68a51ea014c17706b207c41d2814d05c220341eb87890f1600a408d402d805a02248c091db21663f44287826700ed02262868841192500c6007873e802b5114057400f802a1a8c00786730061005600a80c306ce003a00ac00f0172103a009c175103d003e00a80ad017a003c383812c801f02b43e68015011202f400e814901564cec07f94771f3a097c7c781312d3e1024a42802324961a0c7d88727001e004c06184df041650cca3882d70aee18fc0ec8aeb18e6317407c40ff860602f608480ad802a02b42f580ab020a0524925800f1386030c05e82a1295e521205eca3b07b604c2056c5eb002a131c05685eb017102b62f5813b020a488c00a80ff011e008c0a480ab147610242338b21017a28a40568f7a81ff17ac09d80150156097c31a924b0812030c34086870026062415083db01fe2eaa082c0d32dc605440cc8ee9002a030c1b1810503320bcc4e88015018602ac11c96e30c6228ec3fb840906022eaa09dc0c7002a27fc24b86bd0a9500560a480030156492c00a817b027606040018223000e5634246840b267504ee0a28149000602ac9258015001e4e1c0bd80f303ca0d240c889dd2b6a279ca578161092e04ec2db8994828b052400180ab24960054007817b00b20b5c25e958d070e102c7c794c7048a051421395971d9505164b1848d028a259a0bdc2092e5603cc00184bd0789051606382be825f14a441f81a0823b129c0019700822b1f0c272912681ef04547f140a7828a029a051c0a3005a009ca61871f023a50740138089055206f41f28bb9003a0384643817b0c1a3edc07b411d898202ee0b18022814700b40c582790c62009c00e80a30d4a1f1c0f340a3805a062c13c83e504ee27440c480ae805b008c09794c300b209dc338866b005a47f422782a501460bb49a08609023a3b7c0c2402d80b219ac338812f031a09e413b8023004e0074a61802d0f9e452c1f09467032a1dec14f85c1039a0744a638e5906da13b415b884115ae2bbc508402d805a016413c8277015e062405d89d0805b0164338812f04f2008c013801d298600b417287c30d0a079a0cace2f0059062ea6180ab031500de80f803722cd063601389fe83172e1c4c489d0827708040bf80592b0a55ec0dd813b24890616391870a82c7272c15240edab4e0e1a02ec79b0f461ea4399838700b9039e00693fc81c32ee4a1385350f0501f66f88ca116a2297c67189ad2791011602294c300fa011401391ed1f065b2c0b891e10a0a183c93b92252ad21834445407d808a092c1264045a0d6489c13290c51056211c02280d900fa4874b50807480fb1cfc022805920d6489c86288271066099413980f3222a01f48fb81bf016d01f602280f300b209cc076807d030a02ba022d06b008a487437696a101ce2a22022d06b244e4314417888302c618f431d911523ee03849048621008a47b20b1d06b244e099401c94f6816b000c05a8975024a1ffa0b0c0031cb23e3c31a933b24960674af641238efe02ec3c040f7871e0c4407b40e982c2023c0b08163024603a20b1c163181a16546044163a8ee0586593813f0b42303209fc57902c62c9c2ce813f165a30840c58bf902c228d40c682d3185906363548090831704fc2bc8b2d0ea20ee446a41618ea2267404886ab0d4a4a2402c95852c620a2209fc231164e16746018b270af2162c603801d0ea2024446a813f02c213743928e5e82c7165c5934161858e0caa0afc2230a7a17120adc1731a99054e379848a827f16cc72885210a4a001caed85da82370e7c08d413587560582097c027098d04b63548302823f03ccb984113a5ea31fa081c6ab07f904062bb833b020103de035807105fa0e3a072c5951fe10376350800d025d02f67bc8bc481331f54079959080f72ebc1b3899280eb0b7416c82ab00a101865288043893e29ba002c00511e100b622794c705c90046345868f02a1003603080af003e0184006802d008e02ac05e807500860d940084043805a1ca4a578ae2802301d4008941d008e00340558c0f005a010c00981050e523edc1a381ac802302f40308047001a02ac03a8ae3181e123c008802d002a004c19b823314120c742d580e100f617fc986836f06463cfa03dc23d05260b0a03ac061015d0046023800d0022) (ReplayFast.packedGroup 6 0x49cc602927b048100e60078384806b02f40514021801e1cfc01a866b0cb200841c3800f017a58d4b988693000e002424b80030206565cac28223159a057c065853d03d60d4402f812f107e361435988eb189900860078020806b003cb9881e5001202f411180cb02e60d44abd8357016a002a019c6c9273900c61008009159900be1008009017a2b32016c94101490096004822280430c5cad34007804203cc00783490012088c00380bd081e5634b8c83690fea1ca401785b7004a0cd42eb80310872035c38c802d099900c693691190282296a017c0bd0012088c065957b0012008407980bd081e000c1a48582805b002424b80030d36036c6cb402584ca5182010c0070e7d00260048099015d002610480bd2d9100060008017012e0082000c0170036000401092b9008e1e7c086802500123a2401681b102fe0ae44b1896706ce02e474f80ae805b011caed80210f3e4ae4004802d1d120434107843f071a148c017971912ce0d9c71d80af051e0e52017ce8904ea259a016d345249a52ba004c04700424ae40128009008e10fc1d440098caa01a40238021257200943cf820f036205fc1c492a900124984ac69246804b083c04595210286311c0168157004a195464e92d3071100b60db95608003006c00b94e10e7e000488892b9221213e495c91090dee003c88794e1221a1e7c885928f0da2247a010d4e10e7d0006010802d2572576c31194e1008e15fc017879f0182000436880310426039c93981930a6a04e482e808d0072431441787fb086e0382018c295060e459a000c63d0cba00d447f8907000200e4419883119aa085c18f83070576407a017c6ed04fe3f94605402dabb6538403f4021a9c200c4a70921b2432416c01c95d7105a23ec95c920d09f21bdc51b928f22ca484c28f80e68037005c00d810b29863204010810b0e6e092c95c92610c96083c319800f008e00b44b484be805b043c1979273240a16040a940219542530c560401b8036092c00b81d51582003c00c82631f263fa418d89170a1e20b412988fb1fc2007c7f48f3f0a3203dc2f7401b84960164131824b2bd62b046408f9326563fa418f832f122e03ec7da4017807a00b404e8fd100820aac010864903220344147802f0c3617fc31891db23b200cc13184fb104e20b441988fb0e4e005c6ca842500c643fc025806704560c7c17c91470b8628dc8ea84f30776006a00bc02d007a02747e880210c92010401782630086302c31891d900da15b4a0e8259002e026c1e64043803e0102016c021005a460413a8041007a1924a0e8063057a0644147842500ce43fc0218fd1009a0aac125800f25b613ec413883304560c7c41688fb23b64764b6794c9228e170c8ea804f070640f2027c1672166146c1dd402d807a00841a480a70082014c0b98291092200f401080431fa20d2402780c309f6209c45b852b23b600b461f80fd00aa043c088914723a61be426a854f04a901561a4804f0082014c0b98291007a00b461f80fd0042476c1888043049642cc02d801b026500b601e80210082014c0b9829323b60a442488349008619cc00690b300b64c148e995691d1200b2029c03d06923654027c03d0042010413d8043833e562a020c041009e01b45288041069200f40368043013a56d42de8baa808700843398bec808301040839180808300f404e95b5188a3f440368a2f01c640f2010c70123ae00f402082ab207a008461a800f23020644137829f235a02cc1ea830b25a220b4415886b108e0b54021876101420eb2021c28f06160f5468c80ef1949008602091d700a6003c04f8043049640f415590c51056211c16c80e31fa209cc0104053808200f48eb903d01a2010c15591810f42068c1e988b8808700f404e8c0b04e23f42020c043008201b404f82a52a1a3b7c2238c868087010415282a90d1a027a020c00f008200f413e94e5032e010c007918100da321c027c31123b5010e19283af2c4101068eb803d013a56d47e890ff0b6e302c61a800f230202cc0198072807b00f4027804123ae1c0461a8bcc808300f4020806d00a601e40214053808202bc027803d00da007449085e90d721af400c896705fe35da027c04f01a6013c007803d008201b43f18e2f1f39013e0079181007a010403691d70e0209bc021d063145d00f6020803d00f602ba01ec03d008202ba01ec03d06ce460201ec3490086092c02091c7007a475c31d8325075e11045fd951b0232451a01ec349008601048e3817d21fe190c02a914b018605f487f834907ca318c717824b00da0ebc01e80e1216500f6187803d00fa35ec16582ad02b1010e02191d9238e3f4431481ab2079010e8e38fd10496003c8c080332a820202020d4450082003c05d4041a302098402091c701f24604021918104c2010481e82ab07a6318c9f88e2f07ca013c0618219104e20ac4198847016e0b5487f80e304ee3f42027c26100b221940b68fd080870104130903d00da010c517831901c6014c7e8404384c20aac03680c30432209c41980b721fe09dc1198fd104c2013c0718043253503e68e3853b23ad01b607a80270e7e03d4020802723ae003c57a8c3500da43fa061c62d23b5020604091da817b0164013873f0006563457a894b0bf102e64b1836503d102b65bf8a2105a62d9a051c00f050502161478dec8037))) (q (ReplayFast.packedGroup 6 0x1441558173128e35f467b80bf06960b840138b7f011e366c3a494a5294221cc43a886f2632215c45388610f2a4abcb0180092cfe20dc23f847d093a2262009c2d307a6343c18c8051051e004c4a3802f074e366a017c02b076a1d4c9e281228053023c014401387a60c6416981fb00a20a3c0c8894719ee004c6c9818f010a4edc68792a705be366c1a587bb07ae21cc42b941b12c63632009c3d3002602b40bc82d3005e0ed46878d9b0b1a46c4004402fa7c20142009c2d300a24d646be83b307265594066875b0896364c01184c1002646da016ca8b011e2882015c08f000a003c00a80af2d820d24014c0ad004f0084004402588fa11fc24d88988043005c00d8011029a320c674401b9a0e0b4c68b401794ca29bc0148a6a802b00140578015001e0daa00ac005129202ba002c00506ce19cc1cd40058042005c00a80052c360f845438cf500362df40a6834f00223452010c0052c3632fa00bc00528260d841f2801680374fc400b4015800a586c57d4011824a0e7c049400580362b441b3914b28ce07ac1f080150bb248d40088d61075e32dc5288c99168a504c66180bf02ee323c00293c680370d9c8a583e11ac20ebc00d8afd142a2b7c5538c1d15fd006e008941306ce452c1d78d6107c200542ec9235098a006c5ab8b7f16ea2d745c0834f0d621ef417087490f2e44c43b38b7880370044a09836722960ebc6b080150bb248d4262801b19f22054672401b824a0d9c1f0834f001603740b5401580222c1c9ac80152c3631646b08a87197e2bec2288cf51a2a2df45b0814d069e024a00ac01102e60a149ac85d9003600540628adf18b2358455383a315fd006e2ec859118b235845514015802205cc142941d043e4d64583801514ca29ac0a6834f05c20c9c62c8d6110aa28845458863277d00560088b0726b2005406a8c5906ce358400d88e910ae008467c8b57183a3392010c7cf029a0d3c196873c8037176497686e10045005667b8d1718b235841898b7e802300446b0806480230044b0d801680230d9c3dc8a7703f230a46318015024a16648a583af002229cc40a961f1d260b7c36987b519ed005e6cb8c6b150d00565108b7f05962cda008cd1714d60b2c627400995ca2bf41698a148003008c00180110036000400b83cf0012530ca0094bb09e6186c00a8519043220b441488fb11120094013921329de434c90b802100ad009e239905f12ba1402012c0030036000400b83cf2976186cb799401002a146410c882d11f612b430184f320ba011486b9215063603a40cd85ef025213343b08140802b000c00b96f3297617f4089861b0bf6500427994c300020f3c00d8219105a23ec00a90d721aa01ac07590d108061bdc51b90c10e2200dcabe8761276209b200ac829111220b447d8003002a483c906921106361c5c010c5ef0d3617d200ac00304a601fa008c00900460fdc00180590022003c079827302d2058a008c00303aa009c1fb8021002200940b18b1d0029009601380030d0a1d544cb80ed015d004601381d500b211040108117000658ac1fb8d95032e5bc4b4493b10022416c231846f00ba0cac88c92128023009c0ea80212de20044013800303aa00841fb80d9054a04dc70e86091056211c7c180750da24782008c011070e02ba010c00307ee28fc1ae8ab706224b9a008c003132e2c743aa860500c5002607a8003817a00c40014007877e26441134003823e02bc0108003023e2b8a001c00306923c6c001811f06921f0c1b680090a6d000e08f8021000e002405e849700220094001808f011600ac1cb802f05c61ca4016972d0ea2155c94b802315d2438c85b8471201100b608f831d0d9202ba015c08f00060084004815c800700840378021011200b4008811f092e000c01a8b671a5e341c69d8b530e5a165c0154035805a047c652402d804a00d4010802d00060e5c3c285ad0f86022408a836d172a07fa016c021023e02f4001840f011200b201ac011000e125c94b85790a5215f4006813c805f037c94b8579158900b61fd970a80571ef47234011802200246b740118022023c00484508023004408f808f0042001c015800b087e465423685ad088a1204078402b8042004405e811f0122103c0478009000622a401583b502a900ae08f8009000622a464f803500562bb46868b6d1abe05dc2c5942d10262184467939127520a140ad402b805e2e9c69485411baa4d3c4098861119e4e449d4828502e636ea008c08f023e00840038009017a000c016808b0056103c3e189d7076a00fc0b88011006b32bc0178cde80230024047802b011601ac08f803f0e1e008405e802d0f86275c1da8397081e000c01a8bf900220fa201ac11f0012000c45482ab0ec2125c0178b1b174e34a42ce852703a605dc3c4878d102621844508377050a19ec0b9869d1b76242441c828b124e025423d402f8f7e0b3c597813f16dd00b6045800b0057021c1734021807251a401c800f017a58d401a8631062e00840f280070012000c19881170cd656140178103077e531c6fe8395005a2f4c06e8101009228143cd802b2aaa0bd201cc035062e0e1c08f80032dc202f400785872dbd00d601a8039001e289a01cc1e5017a00f448c8038807b0084279800f000e02f406c80a8807300d40078009005e00e455c8c092b7a002c2a1800d0d42) (q (ReplayFast.packedGroup 5 0x34683802519d229bc004814d001602b468789b50021002e0028013011e34f400b8d3928ee374c0128007001a341c011859b040a1f340048ce91a1e1ad44da81a705c204ac14d9133036e002a00bc00500260034683808f1a7a1d24537800903ea005c255802329460392006c005015e0a3c18c8007046a08dc01280130036003c4da801d0296002c0069427027a043c0678186803b0a3c1d98183278612ec0da401b800a00740574007800a02bc00d800f000e007614782a4800f005c0028013063200940038d0f003600ac69e87b70012003c1a480af283a34c4358807719d2341c01082e10e922d9c3cb8d350ece0074a3b84c5281e459a00ec025000a0c64057941d0026006c1a48d07002e343c0158d3d0f6e33a469886b10e921e5c69a876705c2374c38680708037001418c827d000f00140578189003a0c645aa8671002650740128ce91a1e001c006825d1a0e5084170801b136a00140098d3100ee1304898401b802600140128ce905c2005c69886b106320d2401580711a7a1c343db87491ba61e5c3958d34800f001468780af0312007418c8b55002e004ca0e8d310d6200946748027069200ac0048d3d0f6e001c396812b0036374c683872b0e921e5c69a4007800a004c69e8d0f015e5074035870d1ba61cac69a85431a7251dca38800703a20a3c15b4027804a00140098027136a052c0054027800a02bc0c4801d06322d54009941d002e023c00d8d3d1a0e1edc3a480051a1e005c0098d310d6200946748009136a002c3cb812b1a6a1cac6e94025800a0c64057801d0466062401a401b851e24cc1c94005802e001400c8a2f05962ec400d93f118b20d8c5e283e51c5e5c045fe401b800a006400b8a2f05962ec49f88be517b231645938ab9178a0d340a68010802f004c69d80050032302a009c3d300120f4c687801300360c640288017051e251c030802f1516529443a881910e6215c532802505be05bc04280ad026a2a12012c191283659fc541821f00760ada00bc01300362a241e98d0f0632092c02882ab14d60e6400b8173128e29fc53280610d620b84b43802710e621d44378857114e2184b2392af00120534b3f880d106e071c012401b87a607dc004401780260f4c68782850036005c004402787a6343c170839900262a240189687151621bc04788611da602b200bca6514d60f4c0fb8017006200b200dc05107a60a4c18c801d006d004e1e98d0f0632014400e81fb05a6004c00d8027050a0a4c0148037846600d61b294090a7e020a014c3d319ee0d2c01880291b3500c6170834b07320ffca52402787a6343c009801b07320b4c0fd83190496) (ReplayFast.packedGroup 3 0x5022e00140018007015e00040048af501e900060648003283a2e3c0004009800a001c057800301922e3c0028007015e000c9c68009077e0004a22858902425072000c0c70001002600080c90066031c0018b8e800f047c002c009000a005400385e3001639ac1f28e2f075e107c00c811d17f9002e00380ab000e0ebc1cb83490032001400a8009000e178c5178be52b7a2c9c55c8093029a053c5ec95c11809002600f8004800f02c4002c013000a00946748319000e087c0068d0700160d240078d0f00120b84015967f1a7a1ad442a88630962580a005c0050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36293 : (runProg 6 (evenMask 217) (s36293,get4 s36293 0) p36293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h44 h70 h76 h82 h86 h88 h90 h100 h102 h108 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3403,(R Z6892 u70 70),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4682,Z7806,(R u79 Z786 79)⟩,⟨Z1737,(R (R Z5269 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2528 113),Z6003,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3637,Z7099,(R Z188 u76 76)⟩,⟨(R Z1021 u88 88),(R (R Z4861 u36 36) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2004,Z5490,Z2004,Z2004⟩,⟨(R u113 Z2727 113),Z6156,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3794,Z7356,(R u1 Z415 1)⟩,⟨Z1294,(R (R Z5021 u76 76) u102 102),Z1294,Z1294⟩,⟨Z2145,(R Z5622 u102 102),Z2145,Z2145⟩,⟨(R u113 Z2952 113),Z6539,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4118 u76 76),Z7645,(R u79 Z646 79)⟩,⟨Z1482,(R (R Z5156 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2352,(R (R Z5769 u36 36) u100 100),Z2352,Z2352⟩,⟨(R Z3226 u122 122),(R Z6729 u70 70),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,(R Z6967 u70 70),(R u65 Z28 65)⟩,⟨Z922,(R (R Z4758 u36 36) u100 100),(R Z7841 u122 122),Z922⟩,⟨(R Z1812 u100 100),Z5294,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2544 49),(R Z6050 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3680,(R Z7117 u122 122),(R u65 Z238 65)⟩,⟨(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),Z4902,(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88)⟩,⟨Z2039,(R Z5529 u90 90),Z2039,Z2039⟩,⟨(R Z2778 u22 22),(R Z6291 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z462,Z3847,Z7437,Z462⟩,⟨Z1343,(R Z5059 u90 90),Z1343,Z1343⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5677 u102 102),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3037 63),Z6579,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z692,Z4250,(R Z7677 u122 122),Z692⟩,⟨Z1507,Z5183,Z1507,Z1507⟩,⟨Z2368,(R Z5798 u102 102),Z2368,Z2368⟩,⟨(R u127 Z3252 127),Z6772,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3525,(R Z6997 u70 70),(R u18 (R u1 Z45 1) 18)⟩,⟨Z964,(R (R Z4803 u36 36) u100 100),Z964,Z964⟩,⟨Z1913,(R Z5428 u90 90),Z1913,Z1913⟩,⟨(R u49 Z2608 49),(R Z6078 u70 70),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3706,Z7138,(R u15 Z317 15)⟩,⟨(R u24 Z1187 24),(R Z4933 u76 76),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5548 u36 36) u90 90) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),Z6412,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3882,(R Z7587 u122 122),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R Z5103 u90 90),Z1389,Z1389⟩,⟨(R u44 Z2246 44),(R Z5718 u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6631,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4520 u102 102),Z7727,(R Z723 u70 70)⟩,⟨Z1553,(R Z5223 u90 90),Z1553,Z1553⟩,⟨(R Z2398 u102 102),Z5846,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3274 63),Z6822,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R (R Z7026 u70 70) u122 122),(R u65 Z126 65)⟩,⟨(R u24 (R u18 Z981 18) 24),(R Z4825 u90 90),(R u24 (R u18 Z981 18) 24),(R u24 (R u18 Z981 18) 24)⟩,⟨Z1935,Z5460,Z1935,Z1935⟩,⟨(R (R Z2671 u36 36) u60 60),Z6119,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨Z364,Z3749,Z7167,Z364⟩,⟨Z1236,(R (R Z4993 u76 76) u102 102),Z1236,Z1236⟩,⟨Z2121,(R Z5583 u90 90),Z2121,Z2121⟩,⟨Z2896,Z6487,Z2896,Z2896⟩⟩,⟨⟨Z568,Z4022,Z7612,Z568⟩,⟨Z1425,Z5134,Z1425,Z1425⟩,⟨Z2328,Z5747,Z2328,Z2328⟩,⟨Z3177,(R Z6699 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4576 u36 36) u100 100),Z7757,(R u79 Z752 79)⟩,⟨Z1655,Z5246,Z1655,Z1655⟩,⟨(R Z2501 u108 108),(R Z5954 u70 70),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3324,Z6863,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R Z6897 u70 70),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z4718,(R Z7817 u122 122),(R u79 Z793 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5273 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2532 113),Z6016,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3644,Z7104,(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z4865 u36 36) u100 100),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2010,Z5503,Z2010,Z2010⟩,⟨(R u113 Z2738 113),(R Z6167 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z429,Z3810,Z7377,Z429⟩,⟨Z1298,(R (R Z5025 u76 76) u102 102),Z1298,Z1298⟩,⟨(R u44 Z2149 44),(R Z5654 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2958 113),Z6547,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4150 u36 36) u100 100),Z7650,(R u79 Z657 79)⟩,⟨Z1492,(R Z5161 u102 102),Z1492,Z1492⟩,⟨Z2356,(R (R Z5774 u36 36) u100 100),Z2356,Z2356⟩,⟨(R u63 Z3232 63),Z6735,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R Z6974 u70 70),(R u65 Z32 65)⟩,⟨Z936,(R Z4770 u90 90),Z936,Z936⟩,⟨Z1817,Z5302,Z1817,Z1817⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6056 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨Z251,Z3688,Z7122,Z251⟩,⟨(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R (R Z4912 u76 76) u102 102),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88)⟩,⟨Z2046,(R Z5534 u90 90),Z2046,Z2046⟩,⟨(R u86 Z2794 86),Z6311,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z473,Z3861,(R Z7488 u122 122),Z473⟩,⟨Z1363,(R Z5064 u102 102),Z1363,Z1363⟩,⟨(R (R Z2188 u108 108) u122 122),Z5702,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6599 u122 122),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z697,(R (R (R Z4382 u36 36) u90 90) u100 100),(R Z7687 u122 122),Z697⟩,⟨Z1516,Z5189,Z1516,Z1516⟩,⟨Z2377,(R Z5803 u102 102),Z2377,Z2377⟩,⟨(R u127 Z3257 127),Z6786,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3550,(R Z7001 u70 70),(R (R Z87 u70 70) u82 82)⟩,⟨Z969,Z4809,Z969,Z969⟩,⟨(R Z1922 u102 102),(R Z5434 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2623 113),(R Z6091 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3729,Z7148,(R u79 Z334 79)⟩,⟨(R u24 Z1191 24),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2083,(R (R Z5554 u90 90) u102 102),Z2083,Z2083⟩,⟨(R u127 Z2852 127),Z6436,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z512,Z3931,Z7591,Z512⟩,⟨Z1394,(R Z5107 u90 90),Z1394,Z1394⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5724 u102 102),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3128 63),Z6647,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4542,Z7741,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5227 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5853,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3294 127),(R Z6828 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R (R Z7035 u70 70) u122 122),(R u65 Z130 65)⟩,⟨(R u18 Z985 18),Z4835,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1939,(R (R Z5468 u36 36) u100 100),Z1939,Z1939⟩,⟨Z2680,Z6128,Z2680,Z2680⟩⟩,⟨⟨(R u24 Z372 24),Z3760,(R Z7171 u122 122),(R u24 Z372 24)⟩,⟨(R Z1259 u17 17),(R Z5005 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2130,(R (R Z5598 u36 36) u100 100),Z2130,Z2130⟩,⟨Z2906,Z6494,Z2906,Z2906⟩⟩,⟨⟨(R u44 Z581 44),Z4034,(R Z7617 u122 122),(R u44 Z581 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5139 u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2338,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2338,Z2338⟩,⟨Z3200,(R Z6711 u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4588 u36 36) u100 100),Z7766,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5251,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2505 u108 108),Z5960,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3343,(R Z6868 u122 122),Z3343,Z3343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,(R Z6919 u70 70),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4737 u76 76) u90 90),(R Z7822 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1785,(R Z5278 u102 102),Z1785,Z1785⟩,⟨(R u113 Z2536 113),(R Z6026 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3651,Z7108,(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),(R Z4873 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2027,(R (R Z5512 u90 90) u102 102),Z2027,Z2027⟩,⟨(R u113 Z2745 113),Z6252,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R Z7382 u122 122),(R u65 Z441 65)⟩,⟨(R u18 Z1303 18),(R Z5033 u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2153,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2153,Z2153⟩,⟨(R Z2986 u60 60),Z6558,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z669,Z4194,Z7660,Z669⟩,⟨Z1496,Z5173,Z1496,Z1496⟩,⟨Z2360,(R (R Z5779 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u63 Z3237 63),Z6740,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R (R Z6981 u70 70) u122 122),(R u1 Z37 1)⟩,⟨(R Z941 u17 17),(R Z4775 u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1879,Z5311,Z1879,Z1879⟩,⟨(R u113 Z2568 113),(R Z6063 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3692,Z7129,(R Z268 u22 22)⟩,⟨Z1167,(R Z4922 u76 76),Z1167,Z1167⟩,⟨(R Z2053 u36 36),(R Z5539 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6348 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z482,Z3874,Z7571,Z482⟩,⟨Z1370,Z5070,Z1370,Z1370⟩,⟨Z2230,(R (R Z5709 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6607,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z709,Z4426,Z7694,Z709⟩,⟨Z1530,(R (R Z5212 u36 36) u100 100),Z1530,Z1530⟩,⟨Z2384,(R Z5810 u102 102),Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z6808,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R Z7012 u70 70),(R u1 Z100 1)⟩,⟨(R u18 Z973 18),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1927,(R Z5445 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2634 113),(R (R Z6098 u70 70) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3735,Z7152,(R u79 Z343 79)⟩,⟨(R u24 Z1201 24),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2107,(R Z5560 u90 90),Z2107,Z2107⟩,⟨(R u24 Z2872 24),Z6452,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z525 15),(R Z3994 u90 90),Z7599,(R u15 Z525 15)⟩,⟨Z1399,(R Z5112 u90 90),Z1399,Z1399⟩,⟨Z2300,Z5733,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6663,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4560 u36 36) u100 100),(R Z7747 u122 122),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5231 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5859,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),Z6841,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z162,Z3615,Z7066,Z162⟩,⟨(R u24 Z989 24),(R Z4850 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1943,(R Z5474 u102 102),Z1943,Z1943⟩,⟨(R u124 Z2688 124),Z6134,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3764,Z7330,(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1282 u90 90),(R Z5011 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,(R (R Z5610 u36 36) u100 100),Z2135,Z2135⟩,⟨(R Z2910 u88 88),Z6504,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z618,(R Z4078 u76 76),Z7627,Z618⟩,⟨Z1468,Z5147,Z1468,Z1468⟩,⟨Z2343,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2343,Z2343⟩,⟨Z3212,(R Z6719 u70 70),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z761 15),(R Z4598 u102 102),Z7774,(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5258 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2512 49),Z5980,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3355,Z6881,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z6939 u70 70),(R u65 Z24 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4744 u76 76),Z7830,(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1789 u36 36),(R Z5282 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2540 113),(R Z6031 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3668,Z7112,(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),Z4889,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2032,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2032,Z2032⟩,⟨Z2761,Z6270,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z450 65),Z3830,Z7413,(R u65 Z450 65)⟩,⟨Z1307,(R Z5048 u76 76),Z1307,Z1307⟩,⟨Z2167,(R (R Z5671 u36 36) u100 100),Z2167,Z2167⟩,⟨Z2990,Z6564,Z2990,Z2990⟩⟩,⟨⟨Z688,Z4210,Z7667,Z688⟩,⟨Z1501,Z5178,Z1501,Z1501⟩,⟨Z2364,(R (R Z5785 u36 36) u100 100),Z2364,Z2364⟩,⟨(R u127 Z3248 127),Z6746,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3517,(R (R Z6991 u70 70) u122 122),(R u18 (R u1 Z41 1) 18)⟩,⟨Z951,Z4783,Z951,Z951⟩,⟨Z1896,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1896,Z1896⟩,⟨Z2594,(R Z6071 u70 70),Z2594,Z2594⟩⟩,⟨⟨(R Z273 u22 22),Z3699,Z7134,(R Z273 u22 22)⟩,⟨(R Z1177 u88 88),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2066,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2066,Z2066⟩,⟨(R u127 Z2834 127),Z6408,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z492,Z3878,Z7578,Z492⟩,⟨Z1381,(R Z5093 u102 102),Z1381,Z1381⟩,⟨(R Z2238 u108 108),(R (R Z5713 u36 36) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R (R Z3118 u108 108) u122 122) 124),Z6623,(R u124 (R (R Z3118 u108 108) u122 122) 124),(R u124 (R (R Z3118 u108 108) u122 122) 124)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4474 u36 36) u100 100),Z7708,(R Z718 u70 70)⟩,⟨(R u86 Z1541 86),Z5218,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2393,Z5823,Z2393,Z2393⟩,⟨(R u63 Z3267 63),Z6814,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R Z7018 u70 70),(R u65 Z115 65)⟩,⟨(R u24 Z977 24),(R Z4820 u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1931,(R Z5455 u102 102),Z1931,Z1931⟩,⟨Z2647,Z6108,Z2647,Z2647⟩⟩,⟨⟨Z353,Z3742,(R Z7157 u122 122),Z353⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2112,(R Z5573 u90 90),Z2112,Z2112⟩,⟨Z2880,Z6462,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4010 u36 36) u100 100),Z7606,(R u79 Z555 79)⟩,⟨Z1406,(R Z5118 u102 102),Z1406,Z1406⟩,⟨Z2318,Z5739,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z6672 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4568 u36 36) u100 100),Z7752,(R u79 Z748 79)⟩,⟨Z1644,(R (R Z5237 u36 36) u100 100),Z1644,Z1644⟩,⟨Z2454,Z5870,Z2454,Z2454⟩,⟨Z3318,(R Z6855 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3620,Z7095,(R Z166 u36 36)⟩,⟨Z1016,Z4856,Z1016,Z1016⟩,⟨Z1978,(R Z5478 u102 102),Z1978,Z1978⟩,⟨(R u49 Z2706 49),Z6143,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3771,Z7340,(R Z404 u88 88)⟩,⟨Z1287,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1287,Z1287⟩,⟨(R u44 Z2139 44),(R (R Z5616 u36 36) u100 100),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2921 49),(R Z6532 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4088 u76 76) u102 102),(R Z7632 u122 122),(R u15 Z622 15)⟩,⟨Z1478,(R (R Z5151 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2348,(R (R Z5763 u36 36) u100 100),Z2348,Z2348⟩,⟨Z3219,(R Z6723 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z765 15),Z4638,Z7799,(R u15 Z765 15)⟩,⟨(R Z1733 u36 36),Z5264,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5990,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3375,(R Z6888 u70 70),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R Z6893 u70 70),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4690,(R Z7807 u122 122),(R u79 Z787 79)⟩,⟨Z1758,(R (R Z5270 u36 36) u100 100),Z1758,Z1758⟩,⟨(R u113 Z2529 113),Z6007,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3639,Z7100,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4862 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2006,Z5491,Z2006,Z2006⟩,⟨(R u113 Z2731 113),Z6159,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3797,Z7359,(R u1 Z421 1)⟩,⟨Z1295,(R (R Z5022 u76 76) u102 102),Z1295,Z1295⟩,⟨Z2146,(R Z5624 u102 102),Z2146,Z2146⟩,⟨(R u113 Z2953 113),Z6542,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4122,Z7646,(R u79 Z647 79)⟩,⟨Z1483,(R Z5158 u102 102),Z1483,Z1483⟩,⟨Z2353,(R (R Z5770 u36 36) u100 100),Z2353,Z2353⟩,⟨Z3227,(R (R Z6730 u70 70) u122 122),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R (R Z6970 u70 70) u122 122),(R u65 Z29 65)⟩,⟨Z927,(R Z4759 u102 102),(R Z7842 u122 122),Z927⟩,⟨(R Z1813 u100 100),Z5295,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6052 u70 70),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,Z7118,(R u65 Z239 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4904 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2040,(R Z5531 u90 90),Z2040,Z2040⟩,⟨(R u86 Z2783 86),(R Z6292 u122 122),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z465,Z3848,Z7446,Z465⟩,⟨Z1355,Z5060,Z1355,Z1355⟩,⟨(R Z2184 u108 108),(R Z5679 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6587,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z694,(R (R Z4330 u36 36) u100 100),Z7683,Z694⟩,⟨Z1510,Z5184,Z1510,Z1510⟩,⟨Z2369,(R Z5799 u102 102),Z2369,Z2369⟩,⟨(R u127 Z3253 127),Z6775,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R Z6998 u70 70),(R u65 Z63 65)⟩,⟨Z965,(R Z4804 u102 102),Z965,Z965⟩,⟨(R Z1918 u102 102),(R Z5430 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2610 49),(R Z6079 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3725,Z7142,(R u15 Z320 15)⟩,⟨(R u24 Z1188 24),(R Z4934 u76 76),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2080 u102 102),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2847 127),Z6416,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3885,Z7588,(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R Z5104 u90 90),Z1390,Z1390⟩,⟨(R u44 Z2249 44),(R Z5720 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 (R (R Z3123 u108 108) u122 122) 124),Z6639,(R u124 (R (R Z3123 u108 108) u122 122) 124),(R u124 (R (R Z3123 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u15 Z726 15),Z4522,(R Z7729 u122 122),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5224 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2399 u102 102),Z5847,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6825,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7032 u70 70),(R u65 Z127 65)⟩,⟨(R u24 (R u18 Z982 18) 24),Z4827,(R u24 (R u18 Z982 18) 24),(R u24 (R u18 Z982 18) 24)⟩,⟨Z1936,Z5461,Z1936,Z1936⟩,⟨(R (R Z2672 u36 36) u60 60),Z6120,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨(R u24 Z365 24),Z3756,Z7168,(R u24 Z365 24)⟩,⟨Z1241,(R Z4999 u76 76),Z1241,Z1241⟩,⟨Z2122,(R Z5585 u90 90),Z2122,Z2122⟩,⟨Z2897,Z6488,Z2897,Z2897⟩⟩,⟨⟨(R u44 Z569 44),Z4024,Z7614,(R u44 Z569 44)⟩,⟨(R u124 Z1427 124),Z5135,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2329,Z5749,Z2329,Z2329⟩,⟨Z3194,(R Z6700 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4578 u36 36) u100 100),(R Z7758 u122 122),(R u79 Z753 79)⟩,⟨(R Z1656 u88 88),Z5247,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2502 u108 108),(R Z5955 u70 70),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3325,Z6865,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,(R Z6898 u70 70),(R u1 Z12 1)⟩,⟨(R u79 Z794 79),Z4726,Z7819,(R u79 Z794 79)⟩,⟨(R Z1762 u100 100),(R (R Z5274 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2533 113),Z6019,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3645,Z7105,(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4867 u36 36) u100 100),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2015,Z5505,Z2015,Z2015⟩,⟨(R u113 Z2739 113),(R Z6168 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3811,Z7379,(R u65 Z434 65)⟩,⟨(R u18 Z1299 18),(R (R Z5026 u76 76) u102 102),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u44 Z2150 44),Z5656,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2961 u122 122),Z6548,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4152 u36 36) u100 100),(R Z7651 u122 122),(R u79 Z658 79)⟩,⟨Z1493,(R Z5162 u102 102),Z1493,Z1493⟩,⟨Z2357,(R (R Z5775 u36 36) u100 100),Z2357,Z2357⟩,⟨(R u63 Z3233 63),Z6736,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R Z6975 u70 70),(R u65 Z34 65)⟩,⟨(R Z938 u17 17),Z4772,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1871,Z5303,Z1871,Z1871⟩,⟨(R u49 Z2549 49),(R Z6059 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z256,Z3689,Z7124,Z256⟩,⟨Z1129,(R Z4917 u76 76),Z1129,Z1129⟩,⟨Z2050,(R Z5535 u90 90),Z2050,Z2050⟩,⟨(R u86 Z2797 86),Z6323,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z475,Z3866,Z7567,Z475⟩,⟨Z1364,Z5066,Z1364,Z1364⟩,⟨Z2189,Z5704,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6600 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z703,(R Z4410 u90 90),Z7689,Z703⟩,⟨Z1519,(R Z5208 u90 90),Z1519,Z1519⟩,⟨Z2378,(R Z5806 u102 102),Z2378,Z2378⟩,⟨(R u127 Z3258 127),(R Z6792 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3553,(R Z7002 u70 70),Z88⟩,⟨Z970,Z4810,Z970,Z970⟩,⟨Z1923,Z5436,Z1923,Z1923⟩,⟨(R u113 Z2624 113),(R Z6094 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3730,Z7149,(R u79 Z335 79)⟩,⟨(R u24 Z1192 24),(R (R Z4957 u76 76) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2096,(R (R Z5555 u90 90) u102 102),Z2096,Z2096⟩,⟨Z2855,Z6439,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z517 15),(R Z3974 u76 76),Z7593,(R u15 Z517 15)⟩,⟨Z1395,(R Z5108 u90 90),Z1395,Z1395⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z5725,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u63 Z3140 63),(R Z6651 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4550,Z7744,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5228 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5854,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6832,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3602,(R (R Z7036 u70 70) u122 122),Z139⟩,⟨(R u18 Z986 18),(R (R Z4839 u36 36) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1940,(R (R Z5469 u36 36) u100 100),Z1940,Z1940⟩,⟨(R u124 Z2682 124),Z6130,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z375,Z3761,(R Z7172 u122 122),Z375⟩,⟨Z1273,(R Z5006 u76 76),Z1273,Z1273⟩,⟨Z2131,(R Z5599 u102 102),Z2131,Z2131⟩,⟨(R Z2907 u88 88),Z6495,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u44 Z583 44),Z4038,Z7619,(R u44 Z583 44)⟩,⟨Z1447,Z5141,Z1447,Z1447⟩,⟨Z2339,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2339,Z2339⟩,⟨Z3201,(R Z6712 u122 122),Z3201,Z3201⟩⟩,⟨⟨Z758,(R Z4590 u102 102),(R Z7767 u122 122),Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5254,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),Z5966,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R Z6873 u122 122),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z6920 u70 70),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4740 u76 76),Z7827,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1786 u36 36),(R Z5279 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2537 113),(R Z6027 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3661,Z7109,(R u1 Z201 1)⟩,⟨(R u86 Z1053 86),(R Z4875 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2028,(R Z5514 u90 90),Z2028,Z2028⟩,⟨Z2753,Z6254,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z446 65),Z3817,(R Z7387 u122 122),(R u65 Z446 65)⟩,⟨Z1304,(R Z5038 u76 76),Z1304,Z1304⟩,⟨Z2154,(R (R Z5665 u36 36) u100 100),Z2154,Z2154⟩,⟨(R Z2987 u60 60),Z6559,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z671,(R Z4198 u90 90),Z7663,Z671⟩,⟨Z1497,Z5174,Z1497,Z1497⟩,⟨Z2361,(R (R Z5780 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u63 Z3239 63),Z6741,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3498,(R Z6982 u70 70),(R u18 (R u1 Z38 1) 18)⟩,⟨Z948,Z4776,Z948,Z948⟩,⟨Z1892,(R Z5418 u90 90),Z1892,Z1892⟩,⟨(R u113 Z2570 113),(R Z6064 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3694,Z7130,(R Z270 u22 22)⟩,⟨Z1168,(R (R Z4923 u76 76) u90 90),Z1168,Z1168⟩,⟨(R Z2055 u36 36),(R Z5541 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2815 63),Z6403,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z483,Z3875,Z7574,Z483⟩,⟨Z1371,Z5072,Z1371,Z1371⟩,⟨Z2235,(R (R Z5710 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u127 Z3063 127),Z6615,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z710,(R (R Z4430 u36 36) u100 100),(R Z7696 u122 122),Z710⟩,⟨(R u86 Z1534 86),(R Z5213 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2386,(R Z5811 u102 102),Z2386,Z2386⟩,⟨(R u127 Z3263 127),Z6810,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R Z7013 u70 70),(R u1 Z102 1)⟩,⟨(R u18 Z974 18),(R (R Z4817 u90 90) u102 102),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1928,Z5447,Z1928,Z1928⟩,⟨(R u113 Z2635 113),(R (R Z6099 u70 70) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3738,Z7154,(R u79 Z344 79)⟩,⟨(R u24 Z1202 24),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2108,(R Z5568 u90 90),Z2108,Z2108⟩,⟨(R u24 Z2875 24),Z6454,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z531 15),Z3998,Z7601,(R u15 Z531 15)⟩,⟨Z1400,(R Z5114 u90 90),Z1400,Z1400⟩,⟨Z2303,Z5734,Z2303,Z2303⟩,⟨(R u127 Z3154 127),Z6667,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4562 u36 36) u100 100),Z7748,(R u79 Z745 79)⟩,⟨Z1606,(R Z5232 u90 90),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5861,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3299 127),(R Z6847 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3616,(R Z7067 u122 122),(R Z163 u36 36)⟩,⟨Z1004,Z4852,Z1004,Z1004⟩,⟨Z1944,(R Z5475 u102 102),Z1944,Z1944⟩,⟨(R u124 Z2691 124),Z6136,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R Z401 u70 70),Z3765,(R Z7331 u122 122),(R Z401 u70 70)⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2136,(R (R Z5611 u36 36) u100 100),Z2136,Z2136⟩,⟨(R Z2911 u88 88),Z6507,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7628,(R u15 Z619 15)⟩,⟨Z1469,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1469,Z1469⟩,⟨Z2344,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2344,Z2344⟩,⟨Z3213,(R Z6720 u70 70),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z762 15),(R Z4606 u102 102),(R Z7781 u122 122),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),Z5982,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R Z6882 u122 122),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z6959 u70 70),(R u65 Z25 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4748 u76 76),(R Z7831 u122 122),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1791,(R Z5284 u102 102),Z1791,Z1791⟩,⟨Z2541,(R Z6039 u70 70),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z232 65),Z3670,Z7114,(R u65 Z232 65)⟩,⟨Z1063,Z4890,Z1063,Z1063⟩,⟨Z2033,(R (R Z5523 u90 90) u102 102),Z2033,Z2033⟩,⟨Z2767,Z6272,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z452 65),Z3831,(R Z7422 u122 122),(R u65 Z452 65)⟩,⟨(R u18 Z1308 18),(R Z5051 u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2169,(R Z5673 u102 102),Z2169,Z2169⟩,⟨(R Z2991 u60 60),(R Z6566 u122 122),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z689,(R (R Z4214 u36 36) u100 100),Z7670,Z689⟩,⟨Z1503,Z5179,Z1503,Z1503⟩,⟨Z2365,(R (R Z5787 u36 36) u100 100),Z2365,Z2365⟩,⟨(R u127 Z3249 127),(R Z6747 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R Z6993 u70 70),(R u1 Z42 1)⟩,⟨Z960,(R Z4799 u90 90),Z960,Z960⟩,⟨Z1897,(R (R Z5422 u90 90) u102 102),Z1897,Z1897⟩,⟨(R u49 Z2597 49),(R Z6072 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z300,Z3701,Z7135,Z300⟩,⟨(R Z1179 u88 88),(R (R Z4928 u76 76) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2076,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2076,Z2076⟩,⟨(R u127 Z2837 127),Z6409,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z503,Z3879,Z7580,Z503⟩,⟨Z1382,Z5095,Z1382,Z1382⟩,⟨(R Z2240 u108 108),(R (R Z5714 u36 36) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3119 u122 122) 124),Z6624,(R u124 (R Z3119 u122 122) 124),(R u124 (R Z3119 u122 122) 124)⟩⟩,⟨⟨(R Z719 u70 70),Z4502,(R Z7711 u122 122),(R Z719 u70 70)⟩,⟨Z1542,Z5219,Z1542,Z1542⟩,⟨(R Z2395 u102 102),Z5832,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3268 63),Z6816,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R Z7019 u70 70),(R u65 Z116 65)⟩,⟨Z978,(R Z4821 u90 90),Z978,Z978⟩,⟨Z1932,Z5456,Z1932,Z1932⟩,⟨(R (R Z2668 u36 36) u60 60),Z6111,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨Z354,Z3745,Z7159,Z354⟩,⟨(R u24 (R Z1206 u22 22) 24),(R (R Z4982 u76 76) u102 102),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2113,(R Z5574 u90 90),Z2113,Z2113⟩,⟨Z2886,Z6463,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4012 u36 36) u100 100),Z7608,(R u79 Z556 79)⟩,⟨Z1408,Z5127,Z1408,Z1408⟩,⟨Z2319,Z5740,Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6691,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4570 u36 36) u100 100),(R Z7753 u122 122),(R u79 Z749 79)⟩,⟨Z1645,(R Z5238 u102 102),Z1645,Z1645⟩,⟨Z2478,Z5890,Z2478,Z2478⟩,⟨Z3319,Z6856,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3632,Z7096,(R Z167 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4858,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2001,(R Z5480 u102 102),Z2001,Z2001⟩,⟨(R u49 Z2707 49),Z6147,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3773,(R Z7342 u122 122),(R (R Z405 u70 70) u88 88)⟩,⟨(R u18 Z1290 18),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 Z2140 44),(R Z5618 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2926 49),Z6534,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4098 u76 76),(R Z7642 u122 122),(R u15 Z630 15)⟩,⟨Z1479,(R (R Z5152 u36 36) u100 100),Z1479,Z1479⟩,⟨Z2349,(R (R Z5764 u36 36) u100 100),Z2349,Z2349⟩,⟨Z3223,(R Z6724 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z766 15),Z4652,Z7800,(R u15 Z766 15)⟩,⟨(R Z1734 u36 36),Z5265,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2525 113),Z5992,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R Z6889 u70 70),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R Z6894 u70 70),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4698,Z7813,(R u79 Z788 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5271 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),Z6008,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3641,Z7101,(R Z190 u100 100)⟩,⟨Z1023,(R (R Z4863 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2007,Z5493,Z2007,Z2007⟩,⟨(R u113 Z2732 113),Z6163,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3799,(R Z7361 u122 122),(R u1 Z424 1)⟩,⟨(R u18 Z1296 18),(R (R Z5023 u76 76) u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 Z2147 44),Z5640,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2955 113),Z6543,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4142,Z7648,(R u79 Z648 79)⟩,⟨Z1490,(R Z5159 u102 102),Z1490,Z1490⟩,⟨Z2354,(R (R Z5771 u36 36) u100 100),Z2354,Z2354⟩,⟨(R Z3228 u122 122),Z6732,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R Z6972 u70 70),(R u65 Z30 65)⟩,⟨Z934,Z4761,(R Z7851 u122 122),Z934⟩,⟨(R Z1814 u100 100),Z5297,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2546 49),(R Z6054 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3684,Z7120,(R Z244 u70 70)⟩,⟨(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R Z4910 u76 76),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88)⟩,⟨Z2044,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2044,Z2044⟩,⟨(R u86 Z2788 86),Z6302,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z471,Z3849,Z7454,Z471⟩,⟨Z1356,Z5062,Z1356,Z1356⟩,⟨(R (R Z2185 u108 108) u122 122),Z5695,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6588,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z695,(R (R Z4332 u36 36) u100 100),(R Z7684 u122 122),Z695⟩,⟨Z1512,Z5186,Z1512,Z1512⟩,⟨Z2370,(R Z5801 u102 102),Z2370,Z2370⟩,⟨(R u127 Z3254 127),Z6776,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R Z6999 u70 70),(R u65 Z65 65)⟩,⟨Z966,Z4806,Z966,Z966⟩,⟨(R Z1919 u102 102),Z5432,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2621 113),(R Z6087 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3726,Z7143,(R u79 Z328 79)⟩,⟨(R u24 Z1189 24),(R Z4936 u76 76),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2081 u100 100),(R (R Z5552 u90 90) u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2849 127),Z6423,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z510 u90 90),Z3886,Z7589,(R Z510 u90 90)⟩,⟨Z1392,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1392,Z1392⟩,⟨(R u44 Z2255 44),(R Z5721 u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3124,Z6640,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z731 15),Z4534,(R Z7732 u122 122),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2400 u102 102),Z5849,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3292 127),Z6826,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R (R Z7033 u70 70) u122 122),(R u65 Z128 65)⟩,⟨(R u24 (R u18 Z983 18) 24),(R (R Z4828 u36 36) u100 100),(R u24 (R u18 Z983 18) 24),(R u24 (R u18 Z983 18) 24)⟩,⟨Z1937,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1937,Z1937⟩,⟨(R (R Z2673 u36 36) u60 60),Z6123,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨Z366,Z3758,(R Z7169 u122 122),Z366⟩,⟨Z1247,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1247,Z1247⟩,⟨Z2125,(R (R Z5588 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2899,(R Z6491 u122 122),Z2899,Z2899⟩⟩,⟨⟨Z579,Z4026,Z7615,Z579⟩,⟨(R u124 Z1429 124),Z5137,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2330,Z5751,Z2330,Z2330⟩,⟨Z3195,Z6703,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4580 u36 36) u100 100),Z7764,(R u79 Z754 79)⟩,⟨(R Z1657 u88 88),(R (R Z5248 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2503 u108 108),Z5958,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3326,Z6866,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3433,(R Z6899 u70 70),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z810 u76 76),(R Z4733 u76 76),Z7820,(R Z810 u76 76)⟩,⟨(R Z1763 u102 102),(R (R Z5276 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2534 113),Z6023,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z194,Z3647,(R Z7106 u122 122),Z194⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4869 u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2024,(R Z5510 u90 90),Z2024,Z2024⟩,⟨(R u113 Z2743 113),Z6242,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3813,Z7380,(R u65 Z437 65)⟩,⟨Z1301,(R (R Z5028 u76 76) u102 102),Z1301,Z1301⟩,⟨(R u44 Z2151 44),Z5659,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2984,Z6555,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z659 79),Z4168,Z7658,(R u79 Z659 79)⟩,⟨Z1494,(R Z5164 u102 102),Z1494,Z1494⟩,⟨Z2358,(R (R Z5776 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u63 Z3234 63),Z6737,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R Z6978 u70 70),Z35⟩,⟨(R Z939 u17 17),Z4773,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1873,Z5307,Z1873,Z1873⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6060 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨Z262,Z3690,Z7125,Z262⟩,⟨(R u24 Z1130 24),(R Z4918 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2051 u36 36),(R Z5537 u90 90),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z2800 u102 102),Z6336,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z478,Z3868,Z7568,Z478⟩,⟨Z1366,Z5068,Z1366,Z1366⟩,⟨(R u44 Z2191 44),Z5706,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3057 127),Z6603,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z704,(R Z4411 u90 90),Z7690,Z704⟩,⟨(R Z1526 u22 22),Z5210,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2380,(R Z5807 u102 102),Z2380,Z2380⟩,⟨(R u127 Z3259 127),Z6806,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R Z7009 u70 70),(R u1 Z91 1)⟩,⟨(R u24 (R u18 Z971 18) 24),(R Z4814 u90 90),(R u24 (R u18 Z971 18) 24),(R u24 (R u18 Z971 18) 24)⟩,⟨Z1925,Z5440,Z1925,Z1925⟩,⟨(R u113 Z2632 113),(R Z6095 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3732,Z7150,(R u79 Z340 79)⟩,⟨(R u24 Z1199 24),(R Z4963 u76 76),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2104,(R (R Z5556 u90 90) u102 102),Z2104,Z2104⟩,⟨Z2859,(R Z6446 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z518 15),Z3978,Z7594,(R u15 Z518 15)⟩,⟨Z1396,(R Z5110 u90 90),Z1396,Z1396⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),Z5728,(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,⟨(R u127 Z3151 127),Z6659,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4554 u36 36) u100 100) u102 102),Z7745,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5229 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5856,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6835,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7058,Z141⟩,⟨(R u24 Z987 24),(R Z4840 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1941,(R (R Z5470 u36 36) u100 100),Z1941,Z1941⟩,⟨(R u124 Z2684 124),Z6131,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z386,Z3762,Z7320,Z386⟩,⟨Z1274,(R Z5008 u76 76),Z1274,Z1274⟩,⟨Z2133,Z5605,Z2133,Z2133⟩,⟨(R Z2908 u88 88),Z6496,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u44 Z585 44),Z4046,Z7620,(R u44 Z585 44)⟩,⟨Z1464,Z5144,Z1464,Z1464⟩,⟨Z2340,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2340,Z2340⟩,⟨Z3203,(R Z6713 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z759 15),(R Z4594 u102 102),(R Z7768 u122 122),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5255,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),Z5968,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,Z6878,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z6929 u70 70),(R u65 Z22 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R (R Z4741 u36 36) u76 76) u100 100),Z7828,(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R Z1787 u36 36),(R Z5280 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2538 113),(R Z6028 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3665,Z7110,(R u1 Z206 1)⟩,⟨(R u86 Z1057 86),Z4883,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2029,(R Z5518 u90 90),Z2029,Z2029⟩,⟨Z2755,Z6256,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R Z7397 u122 122),(R u65 Z447 65)⟩,⟨(R u18 Z1305 18),(R Z5039 u76 76),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2155,(R (R Z5668 u36 36) u100 100),Z2155,Z2155⟩,⟨(R Z2988 u60 60),Z6562,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z676,Z4202,Z7665,Z676⟩,⟨Z1499,Z5175,Z1499,Z1499⟩,⟨Z2362,(R (R Z5782 u36 36) u100 100),Z2362,Z2362⟩,⟨(R u63 Z3241 63),Z6744,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R Z6985 u70 70),(R u1 Z39 1)⟩,⟨Z949,Z4780,Z949,Z949⟩,⟨Z1893,(R Z5419 u90 90),Z1893,Z1893⟩,⟨(R u113 Z2573 113),(R Z6067 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3696,Z7131,(R Z271 u22 22)⟩,⟨Z1174,(R Z4925 u76 76),Z1174,Z1174⟩,⟨Z2064,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z2064,Z2064⟩,⟨(R u63 Z2824 63),Z6404,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z484,Z3876,Z7576,Z484⟩,⟨Z1375,Z5091,Z1375,Z1375⟩,⟨(R Z2236 u108 108),(R (R Z5711 u36 36) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3106 124),Z6616,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z713,Z4458,Z7701,Z713⟩,⟨(R u86 Z1535 86),Z5214,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2387,(R Z5813 u102 102),Z2387,Z2387⟩,⟨Z3264,Z6811,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,(R Z7014 u70 70),(R u1 Z104 1)⟩,⟨(R u24 Z975 24),(R Z4818 u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1929,Z5451,Z1929,Z1929⟩,⟨(R u113 Z2636 113),(R (R Z6100 u70 70) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3739,Z7155,(R u79 Z346 79)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z4975 u76 76) u90 90),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2109,(R Z5569 u90 90),Z2109,Z2109⟩,⟨(R u24 Z2877 24),Z6455,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u79 Z550 79),Z4002,(R Z7604 u122 122),(R u79 Z550 79)⟩,⟨Z1402,Z5116,Z1402,Z1402⟩,⟨Z2304,Z5735,Z2304,Z2304⟩,⟨(R u127 Z3162 127),(R Z6670 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4564 u36 36) u100 100),Z7750,(R u79 Z746 79)⟩,⟨(R u24 Z1617 24),(R Z5234 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5863,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3300 127),Z6853,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3618,Z7069,(R Z164 u36 36)⟩,⟨Z1005,Z4853,Z1005,Z1005⟩,⟨Z1945,(R Z5476 u102 102),Z1945,Z1945⟩,⟨(R Z2696 u100 100),Z6139,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3767,Z7333,(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1285 u90 90),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2137 44),(R (R Z5613 u36 36) u100 100),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2912,Z6512,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7629 u122 122),(R u15 Z620 15)⟩,⟨Z1470,(R (R Z5149 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2345,(R (R Z5761 u36 36) u100 100),Z2345,Z2345⟩,⟨Z3217,(R Z6721 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z763 15),(R Z4610 u102 102),(R Z7795 u122 122),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5261,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),Z5984,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R Z6883 u122 122),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R Z6960 u70 70),(R u65 Z26 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z4751,(R Z7832 u122 122),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1808,Z5288,Z1808,Z1808⟩,⟨(R u49 Z2542 49),(R Z6042 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,Z7115,(R u65 Z233 65)⟩,⟨Z1075,Z4891,Z1075,Z1075⟩,⟨Z2034,(R Z5525 u90 90),Z2034,Z2034⟩,⟨(R Z2775 u22 22),Z6280,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z455,Z3842,Z7424,Z455⟩,⟨Z1311,(R Z5055 u76 76),Z1311,Z1311⟩,⟨Z2171,(R Z5675 u102 102),Z2171,Z2171⟩,⟨Z3018,(R Z6567 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z690,Z4238,Z7671,Z690⟩,⟨Z1504,Z5180,Z1504,Z1504⟩,⟨Z2366,(R Z5792 u102 102),Z2366,Z2366⟩,⟨(R u127 Z3250 127),Z6766,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3521,(R Z6994 u70 70),(R u18 (R u1 Z43 1) 18)⟩,⟨Z961,Z4800,Z961,Z961⟩,⟨Z1911,(R Z5424 u90 90),Z1911,Z1911⟩,⟨(R u49 Z2598 49),(R Z6075 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3703,(R Z7136 u122 122),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z4930 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R (R Z5546 u36 36) u90 90) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2840 127),Z6410,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3880,Z7581,(R (R Z506 u76 76) u90 90)⟩,⟨Z1387,Z5098,Z1387,Z1387⟩,⟨Z2241,(R (R Z5716 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u124 (R (R Z3120 u108 108) u122 122) 124),(R Z6627 u122 122),(R u124 (R (R Z3120 u108 108) u122 122) 124),(R u124 (R (R Z3120 u108 108) u122 122) 124)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4514 u36 36) u100 100),Z7714,(R Z721 u70 70)⟩,⟨(R u86 Z1546 86),Z5221,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2396 u102 102),Z5840,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3272 63),(R Z6817 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,(R Z7020 u70 70),(R u65 Z117 65)⟩,⟨Z979,(R Z4822 u90 90),Z979,Z979⟩,⟨Z1933,Z5457,Z1933,Z1933⟩,⟨(R Z2669 u60 60),Z6117,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨(R u24 Z356 24),Z3746,Z7160,(R u24 Z356 24)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z4988 u76 76),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2115,(R Z5577 u90 90),Z2115,Z2115⟩,⟨Z2888,Z6464,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z557 79),(R Z4014 u102 102),Z7609,(R u79 Z557 79)⟩,⟨Z1411,(R (R Z5128 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2326,Z5742,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6695,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4572 u36 36) u100 100),Z7755,(R u79 Z750 79)⟩,⟨(R Z1653 u88 88),Z5240,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2494,Z5902,Z2494,Z2494⟩,⟨Z3320,Z6860,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z173,Z3633,Z7097,Z173⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z4859 u36 36) u100 100) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2002,Z5485,Z2002,Z2002⟩,⟨(R u49 Z2713 49),Z6148,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z406,Z3774,Z7346,Z406⟩,⟨Z1291,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1291,Z1291⟩,⟨Z2142,(R Z5619 u102 102),Z2142,Z2142⟩,⟨(R u49 Z2929 49),Z6536,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4100 u76 76),Z7643,(R u15 Z634 15)⟩,⟨Z1480,(R (R Z5153 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2350,(R (R Z5765 u36 36) u100 100),Z2350,Z2350⟩,⟨(R Z3224 u122 122),(R Z6727 u70 70),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z767 15),Z4678,Z7801,(R u15 Z767 15)⟩,⟨(R Z1735 u36 36),Z5267,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2526 113),Z5996,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R Z6890 u70 70),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R Z6895 u70 70),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),Z4710,(R Z7816 u122 122),(R u79 Z792 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5272 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),Z6015,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3642,Z7103,(R (R Z191 u76 76) u100 100)⟩,⟨Z1037,(R (R Z4864 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2009,Z5496,Z2009,Z2009⟩,⟨(R u113 Z2733 113),(R Z6166 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3800,Z7374,(R u1 Z426 1)⟩,⟨(R u18 Z1297 18),(R (R Z5024 u76 76) u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 Z2148 44),(R (R Z5653 u36 36) u100 100),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2956 113),Z6546,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4146,Z7649,(R u79 Z656 79)⟩,⟨Z1491,(R Z5160 u102 102),Z1491,Z1491⟩,⟨Z2355,(R (R Z5773 u36 36) u100 100),Z2355,Z2355⟩,⟨(R Z3229 u122 122),Z6733,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R Z6973 u70 70),(R u65 Z31 65)⟩,⟨Z935,Z4769,(R Z7852 u122 122),Z935⟩,⟨(R Z1815 u100 100),Z5299,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2547 49),(R Z6055 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z249,Z3686,Z7121,Z249⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R (R Z4911 u36 36) u76 76) u100 100),(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,⟨Z2045,(R (R Z5533 u90 90) u102 102),Z2045,Z2045⟩,⟨(R u86 Z2792 86),Z6310,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z472,Z3854,(R Z7487 u122 122),Z472⟩,⟨Z1362,(R (R Z5063 u36 36) u100 100),Z1362,Z1362⟩,⟨(R (R Z2186 u108 108) u122 122),Z5699,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6595,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z696,(R Z4378 u90 90),(R Z7686 u122 122),Z696⟩,⟨Z1513,Z5187,Z1513,Z1513⟩,⟨Z2375,(R Z5802 u102 102),Z2375,Z2375⟩,⟨(R u127 Z3255 127),(R Z6778 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R (R Z7000 u70 70) u122 122),(R u65 Z70 65)⟩,⟨Z967,Z4807,Z967,Z967⟩,⟨(R Z1920 u102 102),(R (R Z5433 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2622 113),(R Z6088 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3727,(R Z7144 u122 122),(R u79 Z331 79)⟩,⟨(R u24 Z1190 24),(R Z4955 u76 76),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5553 u90 90) u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2850 127),Z6428,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z3919 u90 90),Z7590,(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R (R Z5106 u90 90) u102 102),Z1393,Z1393⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R Z5722 u102 102),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u63 Z3127 63),Z6643,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4538,Z7734,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5226 u90 90) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,Z5851,Z2401,Z2401⟩,⟨(R u127 Z3293 127),Z6827,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R Z7034 u70 70),(R u65 Z129 65)⟩,⟨(R u18 Z984 18),(R Z4829 u102 102),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1938,(R (R Z5466 u36 36) u100 100),Z1938,Z1938⟩,⟨(R u124 Z2678 124),Z6124,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u24 Z369 24),Z3759,Z7170,(R u24 Z369 24)⟩,⟨Z1248,(R (R Z5003 u76 76) u102 102),Z1248,Z1248⟩,⟨Z2128,(R Z5589 u102 102),Z2128,Z2128⟩,⟨Z2902,(R Z6492 u122 122),Z2902,Z2902⟩⟩,⟨⟨(R u44 Z580 44),Z4030,Z7616,(R u44 Z580 44)⟩,⟨(R u124 Z1438 124),(R (R Z5138 u36 36) u100 100),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2331,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2331,Z2331⟩,⟨Z3199,(R Z6707 u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4586 u36 36) u100 100),(R Z7765 u122 122),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5249 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2504,Z5959,Z2504,Z2504⟩,⟨Z3327,Z6867,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R (R Z6900 u70 70) u122 122),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4736 u76 76),Z7821,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R Z5277 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2535 113),(R Z6025 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3649,Z7107,(R u1 Z199 1)⟩,⟨(R u86 Z1051 86),(R Z4872 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2025,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2025,Z2025⟩,⟨(R u113 Z2744 113),Z6246,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3814,Z7381,(R u65 Z440 65)⟩,⟨(R u18 Z1302 18),(R Z5032 u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u44 Z2152 44),Z5660,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2985,Z6556,Z2985,Z2985⟩⟩,⟨⟨(R u79 Z660 79),Z4178,(R Z7659 u122 122),(R u79 Z660 79)⟩,⟨Z1495,Z5172,Z1495,Z1495⟩,⟨Z2359,(R (R Z5778 u36 36) u100 100),Z2359,Z2359⟩,⟨(R u63 Z3235 63),Z6739,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R Z6980 u70 70),(R u1 Z36 1)⟩,⟨(R Z940 u17 17),(R (R Z4774 u36 36) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1874,Z5309,Z1874,Z1874⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6062 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨Z265,Z3691,(R Z7127 u122 122),Z265⟩,⟨(R u24 Z1133 24),(R Z4920 u76 76),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R Z2052 u36 36),(R Z5538 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2806,(R Z6347 u122 122),Z2806,Z2806⟩⟩,⟨⟨Z481,Z3873,Z7569,Z481⟩,⟨Z1369,Z5069,Z1369,Z1369⟩,⟨Z2229,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z6604,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z707,(R Z4418 u90 90),Z7693,Z707⟩,⟨(R u86 Z1528 86),Z5211,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2381,(R Z5808 u102 102),Z2381,Z2381⟩,⟨(R u127 Z3260 127),Z6807,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R Z7010 u70 70),(R u1 Z92 1)⟩,⟨(R u18 Z972 18),(R Z4815 u90 90),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1926,(R (R Z5444 u36 36) u100 100),Z1926,Z1926⟩,⟨(R u113 Z2633 113),(R Z6096 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3733,(R Z7151 u122 122),(R u79 Z341 79)⟩,⟨(R u24 Z1200 24),(R (R Z4968 u76 76) u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2105,(R (R Z5558 u90 90) u102 102),Z2105,Z2105⟩,⟨Z2871,(R Z6448 u122 122),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z519 15),Z3982,(R Z7596 u122 122),(R u15 Z519 15)⟩,⟨Z1397,(R Z5111 u90 90),Z1397,Z1397⟩,⟨Z2295,Z5732,Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z6660,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4556 u36 36) u100 100) u102 102),Z7746,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5230 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5857,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6838 u122 122),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨Z158,Z3614,Z7062,Z158⟩,⟨(R u24 Z988 24),(R (R Z4849 u36 36) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1942,(R (R Z5472 u36 36) u100 100),Z1942,Z1942⟩,⟨Z2686,Z6132,Z2686,Z2686⟩⟩,⟨⟨Z397,Z3763,Z7322,Z397⟩,⟨Z1280,(R Z5009 u76 76),Z1280,Z1280⟩,⟨Z2134,(R (R (R Z5608 u36 36) u100 100) u102 102),Z2134,Z2134⟩,⟨(R Z2909 u88 88),Z6500,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z586,(R Z4070 u76 76),(R Z7622 u122 122),Z586⟩,⟨Z1465,Z5145,Z1465,Z1465⟩,⟨Z2341,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2341,Z2341⟩,⟨Z3211,(R Z6718 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z760 15),(R Z4596 u102 102),Z7769,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5257,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),Z5978,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3353,(R Z6880 u122 122),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R (R Z6931 u70 70) u122 122),(R u65 Z23 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z4742 u76 76) u102 102),(R Z7829 u122 122),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R Z1788 u36 36),(R Z5281 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2539 113),(R Z6030 u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3666,Z7111,(R u1 Z211 1)⟩,⟨(R u86 Z1058 86),Z4886,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2030,(R Z5521 u90 90),Z2030,Z2030⟩,⟨Z2756,Z6260,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z449 65),Z3829,Z7411,(R u65 Z449 65)⟩,⟨(R u18 Z1306 18),(R Z5044 u76 76),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2156,(R (R Z5669 u36 36) u100 100),Z2156,Z2156⟩,⟨(R Z2989 u60 60),Z6563,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z682,Z4206,(R Z7666 u122 122),Z682⟩,⟨Z1500,Z5177,Z1500,Z1500⟩,⟨Z2363,(R (R Z5783 u36 36) u100 100),Z2363,Z2363⟩,⟨(R u63 Z3247 63),Z6745,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R Z6988 u70 70),(R u1 Z40 1)⟩,⟨Z950,Z4781,Z950,Z950⟩,⟨Z1894,(R Z5420 u90 90),Z1894,Z1894⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6070 u70 70),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩⟩,⟨⟨(R Z272 u22 22),Z3697,Z7133,(R Z272 u22 22)⟩,⟨(R Z1176 u88 88),(R Z4926 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2065,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2065,Z2065⟩,⟨(R u63 Z2826 63),Z6407,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z485,Z3877,(R Z7577 u122 122),Z485⟩,⟨Z1376,(R (R Z5092 u36 36) u100 100),Z1376,Z1376⟩,⟨(R Z2237 u108 108),(R (R Z5712 u36 36) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3115 124),Z6622,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z716,Z4470,Z7705,Z716⟩,⟨(R u86 Z1540 86),Z5215,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2390,(R Z5815 u102 102),Z2390,Z2390⟩,⟨(R u63 Z3266 63),Z6812,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z113,Z3575,(R (R Z7015 u70 70) u122 122),Z113⟩,⟨(R u24 Z976 24),(R Z4819 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1930,(R (R Z5454 u36 36) u100 100),Z1930,Z1930⟩,⟨Z2645,Z6106,Z2645,Z2645⟩⟩,⟨⟨Z349,Z3741,Z7156,Z349⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z4976 u76 76) u90 90),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2110,(R Z5571 u90 90),Z2110,Z2110⟩,⟨(R u24 Z2878 24),Z6458,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z551 79),Z4006,Z7605,(R u79 Z551 79)⟩,⟨Z1405,(R (R Z5117 u36 36) u100 100),Z1405,Z1405⟩,⟨Z2312,Z5737,Z2312,Z2312⟩,⟨(R u127 Z3163 127),(R Z6671 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4566 u36 36) u100 100),Z7751,(R u79 Z747 79)⟩,⟨Z1629,Z5235,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5865,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z6854,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3619,(R Z7081 u122 122),(R Z165 u36 36)⟩,⟨Z1006,Z4855,Z1006,Z1006⟩,⟨Z1977,(R Z5477 u102 102),Z1977,Z1977⟩,⟨Z2700,Z6140,Z2700,Z2700⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3769,Z7336,(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1286 u90 90),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2138 44),(R (R Z5614 u36 36) u100 100),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2920 49),(R Z6531 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4086 u76 76) u102 102),(R Z7631 u122 122),(R u15 Z621 15)⟩,⟨Z1471,(R (R Z5150 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2347,(R (R Z5762 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3218,(R Z6722 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z764 15),Z4634,(R Z7796 u122 122),(R u15 Z764 15)⟩,⟨Z1712,Z5262,Z1712,Z1712⟩,⟨(R u49 Z2518 49),Z5988,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R Z6886 u70 70),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R Z6964 u70 70),(R u65 Z27 65)⟩,⟨Z917,(R Z4754 u90 90),(R Z7839 u122 122),Z917⟩,⟨Z1809,Z5292,Z1809,Z1809⟩,⟨(R u49 Z2543 49),(R Z6043 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3675,Z7116,(R u65 Z237 65)⟩,⟨(R u86 Z1111 86),Z4898,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2038,(R Z5528 u90 90),Z2038,Z2038⟩,⟨(R Z2776 u22 22),(R Z6290 u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z459,Z3843,(R Z7433 u122 122),Z459⟩,⟨Z1341,Z5058,Z1341,Z1341⟩,⟨Z2180,(R Z5676 u102 102),Z2180,Z2180⟩,⟨(R u63 Z3036 63),(R Z6568 u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z691,Z4242,(R Z7672 u122 122),Z691⟩,⟨Z1506,Z5182,Z1506,Z1506⟩,⟨Z2367,(R Z5797 u102 102),Z2367,Z2367⟩,⟨(R u127 Z3251 127),Z6767,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R Z6995 u70 70),(R u1 Z44 1)⟩,⟨Z963,Z4802,Z963,Z963⟩,⟨Z1912,(R Z5427 u90 90),Z1912,Z1912⟩,⟨(R u49 Z2606 49),(R Z6076 u70 70),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3704,Z7137,(R u15 Z309 15)⟩,⟨Z1181,(R Z4931 u76 76),Z1181,Z1181⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5547 u36 36) u90 90) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2841 127),Z6411,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z507 u76 76),Z3881,Z7585,(R Z507 u76 76)⟩,⟨Z1388,Z5099,Z1388,Z1388⟩,⟨(R u44 Z2243 44),(R Z5717 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),(R Z6628 u122 122),(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4518 u102 102),(R Z7717 u122 122),(R Z722 u70 70)⟩,⟨(R Z1549 u90 90),(R Z5222 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2397,Z5843,Z2397,Z2397⟩,⟨(R u63 Z3273 63),Z6819,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3585,(R (R Z7021 u70 70) u122 122),(R u65 Z118 65)⟩,⟨Z980,(R Z4823 u90 90),Z980,Z980⟩,⟨Z1934,Z5458,Z1934,Z1934⟩,⟨(R Z2670 u36 36),Z6118,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u24 Z359 24),Z3747,(R Z7162 u122 122),(R u24 Z359 24)⟩,⟨Z1235,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1235,Z1235⟩,⟨Z2116,(R Z5581 u90 90),Z2116,Z2116⟩,⟨Z2891,Z6486,Z2891,Z2891⟩⟩,⟨⟨(R Z562 u76 76),Z4018,(R Z7611 u122 122),(R Z562 u76 76)⟩,⟨(R Z1418 u60 60),(R Z5129 u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2327,Z5743,Z2327,Z2327⟩,⟨Z3175,Z6696,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4574 u36 36) u100 100),Z7756,(R u79 Z751 79)⟩,⟨(R Z1654 u88 88),Z5243,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2495,Z5915,Z2495,Z2495⟩,⟨Z3323,(R Z6862 u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z179,Z3635,Z7098,Z179⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4860 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2003,Z5488,Z2003,Z2003⟩,⟨(R u49 Z2719 49),Z6155,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3793,Z7355,(R u1 Z414 1)⟩,⟨(R u18 Z1293 18),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2144,(R Z5621 u102 102),Z2144,Z2144⟩,⟨(R u49 Z2932 49),Z6538,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4110 u76 76),Z7644,(R u79 Z645 79)⟩,⟨Z1481,(R (R Z5154 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2351,(R (R Z5768 u36 36) u100 100),Z2351,Z2351⟩,⟨(R Z3225 u122 122),(R Z6728 u70 70),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z768 15),Z4680,(R Z7802 u122 122),(R u15 Z768 15)⟩,⟨(R Z1736 u36 36),(R (R (R Z5268 u36 36) u100 100) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2527 113),Z5999,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z6891 u70 70),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36293 ok36293)
