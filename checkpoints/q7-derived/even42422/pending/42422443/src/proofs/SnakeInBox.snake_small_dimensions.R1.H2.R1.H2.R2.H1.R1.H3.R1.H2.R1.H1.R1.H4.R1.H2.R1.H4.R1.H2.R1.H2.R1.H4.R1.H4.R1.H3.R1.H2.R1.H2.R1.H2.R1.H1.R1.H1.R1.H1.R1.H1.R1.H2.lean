import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37797 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408145) (lf 91268592222216) (lf 90117)) (node (lf 1466531) (lf 107212853674012) (lf 134156257230956) (lf 1466531)) (node (lf 15772278987) (lf 105561169854488) (lf 15772278987) (lf 15772278987)) (node (lf 128108541542568) (lf 1008906380142968886) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1138699) (lf 3408193) (lf 129749620293644) (lf 1138699)) (node (lf 33538124898341) (lf 12215148598) (lf 1098987168514932806) (lf 33538124898341)) (node (lf 64327135158341) (lf 8264979100320919928860) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946281) (lf 131955757547606) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981046451145187346) (lf 3309923) (lf 1062942977795899428) (lf 10182981046451145187346)) (node (lf 65424633159703) (lf 963886881576763476) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865689) (lf 8265006128515753967656) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577650871) (lf 1098983321566609416) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569869) (lf 878301992559493136) (lf 118758665027626) (lf 51131384569869)) (node (lf 106115557073053) (lf 116557896908816) (lf 106115557073053) (lf 106115557073053)) (node (lf 942183) (lf 954857687056285740) (lf 942183) (lf 942183)) (node (lf 1056891) (lf 13556768842) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597579) (lf 3490077) (lf 74772965163016) (lf 1597579)) (node (lf 100617059360903) (lf 92369916461096) (lf 945863679390810168) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 1080980466318344216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250155) (lf 8265069188806141919290) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652990688889487364) (lf 3293511) (lf 846758097832935444) (lf 9887652990688889487364)) (node (lf 129754989961386) (lf 954865386523361338) (lf 9003074085033454960744) (lf 129754989961386)) (node (lf 134704738771155) (lf 131951865233436) (lf 134704738771155) (lf 134704738771155)) (node (lf 8255348851) (lf 9298113889528636407886) (lf 8255348851) (lf 8255348851))) (node (node (lf 5838675991) (lf 3506545) (lf 97862709297188) (lf 5838675991)) (node (lf 35737953443865) (lf 1135026963804553306) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 9298140890235679752232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955257345633878072) (lf 81370236092436) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270359) (lf 1080971122617221136) (lf 12616958008) (lf 270359)) (node (lf 1581121) (lf 10469212184) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 837765196256067630) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 103360469106748) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 81370034634764) (lf 13221568645)) (node (lf 57728185999397) (lf 927848737165393964) (lf 1098997064119550008) (lf 57728185999397)) (node (lf 1728595) (lf 92369446043676) (lf 1728595) (lf 1728595)) (node (lf 139104127639725) (lf 138551351017536) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892968591) (lf 3293523) (lf 118757188632596) (lf 13892968591)) (node (lf 1071961176664227982) (lf 981890282822516800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587207) (lf 8855446047466539712540) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 9298239993616737894484) (lf 16309182643) (lf 16309182643))) (node (node (lf 48929945329673) (lf 3187075) (lf 1062957271447273508) (lf 48929945329673)) (node (lf 102816351084699) (lf 1008885487810838544) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 100067101294636) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 1044916484390510612) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269903) (lf 113260637044760) (lf 129754989428796) (lf 1269903)) (node (lf 1614019) (lf 864785690750451736) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 927837188803641390) (lf 15638241477) (lf 15638241477)) (node (lf 8658034753) (lf 115455097012306) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13356032135) (lf 3326259) (lf 13153894412) (lf 13356032135)) (node (lf 102816082665643) (lf 13087653934) (lf 9003056046445689634876) (lf 102816082665643)) (node (lf 120410819158163) (lf 7084333436405832597532) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584210991) (lf 1135012667536113728) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 3244381) (lf 846758099980615700) (lf 5570453523)) (node (lf 16443220147) (lf 1335416) (lf 16443220147) (lf 16443220147)) (node (lf 135804116164759) (lf 9297942731852075089960) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549845) (lf 860268901815189512) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537361547) (lf 94568939282476) (lf 1099008059235991588) (lf 10537361547)) (node (lf 68723839311901) (lf 94567664025616) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 8265006130714777223212) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 12818546724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830161) (lf 878301993364799516) (lf 129755928952906) (lf 6509830161)) (node (lf 12027664488512300269574) (lf 1135002771930857496) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 7822284278442500816950) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 74772964802568) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 93467615510536) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 837761900606865448) (lf 8560172053591711318066) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 14362001432) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976939) (lf 105565599039546) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 3522881) (lf 945864778902454284) (lf 2885804043)) (node (lf 59927477723179) (lf 954870335600754742) (lf 8707836091368343273546) (lf 59927477723179)) (node (lf 64327672078421) (lf 105563585773596) (lf 64327672078421) (lf 64327672078421)) (node (lf 1657395039200723052) (lf 131956025983066) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10537312403) (lf 3309929) (lf 13153894436) (lf 10537312403)) (node (lf 135801968418983) (lf 116561319755860) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687700) (lf 116559507521576) (lf 123159866687700) (lf 123159866687700)) (node (lf 66528440295513) (lf 778252) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 85837127663781805736280076) (lf 10939924496) (lf 134151828045866) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 9664659472) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 981879284820557868) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 778332) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3473695) (lf 909801897694150664) (lf 1089541)) (node (lf 8486322024707362447522) (lf 783720897659125804) (lf 1098986069003108408) (lf 8486322024707362447522)) (node (lf 13893197967) (lf 1008926169741606936) (lf 13893197967) (lf 13893197967)) (node (lf 68727060930667) (lf 1008908579166224442) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973575) (lf 3244363) (lf 81370034765844) (lf 1140973575)) (node (lf 61026049810471) (lf 981891933633462330) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470319253) (lf 8265069172313467502620) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255332435) (lf 8265123242996786741326) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429642899) (lf 3195253) (lf 115454224302116) (lf 14429642899)) (node (lf 11511056563710617518104) (lf 123158389522528) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 138003407790235) (lf 9298239969427482083368) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 801722103908155412) (lf 8389615707) (lf 8389615707))) (node (node (lf 221199) (lf 107212852920344) (lf 14093533240) (lf 221199)) (node (lf 11806492703664705601568) (lf 1080949679992307736) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 8043645202929371578414) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 972885278027612228) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 107756703219724) (lf 2617319431)) (node (lf 11342758024) (lf 981891932693938220) (lf 1062977062656868408) (lf 11342758024)) (node (lf 63228026200147) (lf 756690507358601244) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980517101) (lf 8265069192104676802624) (lf 16980517101) (lf 16980517101))) (node (node (lf 10035172900632860393480) (lf 3359063) (lf 134150351650836) (lf 10035172900632860393480)) (node (lf 11289920813158002606098) (lf 1135012670153392192) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 65426781003847) (lf 9298239962830412316700) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867109) (lf 8855446079352376918102) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 84628054144109948558278664) (lf 3416479) (lf 115454895603748) (lf 84628054144109948558278664)) (node (lf 9224227824150620029082) (lf 6420169578360718196752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 819749698234925100) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732084845) (lf 778276) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564823) (lf 117660831105048) (lf 115461874925636) (lf 1564823)) (node (lf 1613893) (lf 1008900880973791256) (lf 1613893) (lf 1613893)) (node (lf 1099008067021611204) (lf 963865985822670894) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050865) (lf 127550328922204) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13745036271621) (lf 3522871) (lf 14496235532) (lf 13745036271621)) (node (lf 129205167038635) (lf 981891932828155950) (lf 9002956971651933814852) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 8043564128240474112028) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449731119) (lf 123159127523406) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 3318163) (lf 8560172037099036901396) (lf 14161191059)) (node (lf 16376103090) (lf 16912449603) (lf 16376103090) (lf 16376103090)) (node (lf 9076798002144061571222) (lf 8264961092519480180776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147507) (lf 860285394489851912) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698111123) (lf 119859854393379) (lf 107763280150566) (lf 14698111123)) (node (lf 106115557187757) (lf 8043555114444149587984) (lf 106115557187757) (lf 106115557187757)) (node (lf 106390194929471084095537184) (lf 113261241024556) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067245757) (lf 909818390569893926) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15100813469) (lf 10940022812) (lf 127557442535506) (lf 15100813469)) (node (lf 127008023109831) (lf 1008906378532012056) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 116560447045686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 6936642379230459625480) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 107761266884616) (lf 1335429)) (node (lf 56628540137479) (lf 11275624488) (lf 1098976173398655026) (lf 56628540137479)) (node (lf 1663173) (lf 983064) (lf 1663173) (lf 1663173)) (node (lf 7181262891) (lf 8855301948771138011194) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3227973) (lf 1062964968028782604) (lf 11476885643)) (node (lf 59926403915789) (lf 1080963977066709046) (lf 9002984000946279481426) (lf 59926403915789)) (node (lf 64327403610133) (lf 8855301932278463594524) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194349) (lf 15033368672) (lf 16175194349) (lf 16175194349))) (node (node (lf 117108525670533) (lf 3309933) (lf 14496235556) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 1080981569252753494) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15034163414) (lf 131952670539816) (lf 15034163414) (lf 15034163414)) (node (lf 66528306077753) (lf 111057050353676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914654638229) (lf 954852740864573456) (lf 9002956957358282653738) (lf 103914654638229)) (node (lf 532543) (lf 8265105194513416765456) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 9298167914032467279916) (lf 1876131) (lf 1876131)) (node (lf 974943) (lf 15838576735) (lf 974943) (lf 974943)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 8707836055084459556872) (lf 4630585349)) (node (lf 1384489) (lf 837764099630121004) (lf 1044946171204288568) (lf 1384489)) (node (lf 1843407) (lf 1135030259721961496) (lf 1843407) (lf 1843407)) (node (lf 13429734148749317144620) (lf 1135009369001230394) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956875) (lf 3359055) (lf 6936741465019331723284) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 1080971125435793466) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704470204565) (lf 8265096193911231774748) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 9298167932724164952142) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 3342709) (lf 129749620293668) (lf 963870385950048390)) (node (lf 67623924949035) (lf 131954482544752) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967331803290) (lf 7084333445201925619756) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8255135803) (lf 882810540257738772) (lf 8255135803) (lf 8255135803))) (node (node (lf 778263) (lf 107213926793240) (lf 15838576696) (lf 778263)) (node (lf 140750441922748) (lf 864783491727163416) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 113261375242286) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 909835982755938374) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9597689991) (lf 3408175) (lf 91263223513100) (lf 9597689991)) (node (lf 127554691580040) (lf 1080971124496269356) (lf 7969903270327254335548) (lf 127554691580040)) (node (lf 63228026183699) (lf 7600833263271384809500) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104127590573) (lf 954868682172563520) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1224996691971768328) (lf 3490135) (lf 9002812830075578630164) (lf 1224996691971768328)) (node (lf 16308953267) (lf 14362894422) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215052822) (lf 7084324435803647606824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681428) (lf 1008926171352268890) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1269787) (lf 3539325) (lf 1044953867785797668) (lf 1269787)) (node (lf 35738222026797) (lf 6346436645261274316816) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441811996) (lf 7600896322462261133356) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889558109) (lf 107764957872164) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 2214830105) (lf 131954482479128) (lf 129755526299716) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 819750793317302296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 1080959576134516782) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 74769206706184) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 92918464454791) (lf 3440955) (lf 16375513100) (lf 92918464454791)) (node (lf 129204361715851) (lf 1080971124630487086) (lf 1044942872669552708) (lf 129204361715851)) (node (lf 1744981) (lf 7084369465202851627036) (lf 1744981) (lf 1744981)) (node (lf 16175194287) (lf 117661971955796) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 3473761) (lf 972858889547218964) (lf 14161240211)) (node (lf 16376103060) (lf 963883583041880142) (lf 16376103060) (lf 16376103060)) (node (lf 53332287348821) (lf 7822257249148155150376) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986896983) (lf 882780300131205128) (lf 7986896983) (lf 7986896983))) (node (node (lf 8043618171440365453450) (lf 107212047581200) (lf 91265639579686) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 95667175669776) (lf 12685107357) (lf 12685107357)) (node (lf 15101272225) (lf 123156845821996) (lf 15101272225) (lf 15101272225)) (node (lf 141304224653501) (lf 882798991828877354) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1008911880453062800) (lf 954870333855924252) (lf 127557845188696) (lf 1008911880453062800)) (node (lf 1035945575395639430) (lf 1008908577555300376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 138550679928886) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293449) (lf 9127100424) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 127552476479496) (lf 1335431)) (node (lf 96218610196615) (lf 963862690173468712) (lf 972880879511109688) (lf 96218610196615)) (node (lf 15839346884) (lf 981897974504865816) (lf 15839346884) (lf 15839346884)) (node (lf 15906726059) (lf 123157785346106) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3162439) (lf 1098997064119549964) (lf 15944059559947)) (node (lf 12617883818) (lf 12483584058) (lf 1098997064119582808) (lf 12617883818)) (node (lf 64327135043605) (lf 116558702215196) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952557) (lf 16912449656) (lf 17248952557) (lf 17248952557))) (node (node (lf 1237015) (lf 3408241) (lf 16375513124) (lf 1237015)) (node (lf 66524816023607) (lf 1008926174237950042) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626206978123) (lf 8855392010868080934952) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943288) (lf 118753631862796) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103364831715482) (lf 981874338628845584) (lf 11945836594) (lf 103364831715482)) (node (lf 1581247) (lf 783712100156669976) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 819750797746552878) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 107758515421240) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 81367618715660) (lf 2483200005)) (node (lf 31338833174537) (lf 11544059948) (lf 1062964968028782648) (lf 31338833174537)) (node (lf 1843345) (lf 6346436651858344083484) (lf 1843345) (lf 1843345)) (node (lf 139104396091627) (lf 119859653066816) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3539279) (lf 107762072190996) (lf 11745222795)) (node (lf 131403384938639) (lf 1135014320964337722) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 8265105201110486532124) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880275) (lf 8855446078252865290324) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 3449251) (lf 945863679390810148) (lf 31337759301641)) (node (lf 103916399648939) (lf 774698303697911824) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 783720901215895596) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 945837291984273428) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319063) (lf 107214866432024) (lf 115461338054716) (lf 1319063)) (node (lf 565315) (lf 1134999473395925016) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 123156980039726) (lf 7852564517) (lf 7852564517)) (node (lf 8658067553) (lf 972888576562495562) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 1062942977795899404) (lf 11208351879)) (node (lf 32438747488267) (lf 878301994572759086) (lf 8560262131081817030716) (lf 32438747488267)) (node (lf 102158438020455122562727954) (lf 8855211860285916020764) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1957999) (lf 8855446067257749012544) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 3359067) (lf 7305757411287486660628) (lf 1543675923)) (node (lf 133602945163411) (lf 16107044899) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415303) (lf 8264916056523206393896) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576213) (lf 9298240000213807661152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959644179) (lf 3506559) (lf 129749620588580) (lf 3959644179)) (node (lf 68723570860077) (lf 8855193839290336739344) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 9297996777246626889772) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 111057050353700) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214797329) (lf 756694358065217564) (lf 129755660517446) (lf 2214797329)) (node (lf 15369543813) (lf 954858784151683096) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 102266795671606) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 846751500762972168) (lf 3187075) (lf 3187075)))) (node (node (node (lf 756683911430455428) (lf 3178813) (lf 115454224302092) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 1135014320159031342) (lf 9003074065242245660740) (lf 8633859947400709554314)) (node (lf 48933972369429) (lf 7084387479601361141788) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911023) (lf 14228062292) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496403) (lf 3162467) (lf 11408850980) (lf 15944596496403)) (node (lf 65424767508503) (lf 1080977173353726030) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348761) (lf 9297996775047603634216) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880279) (lf 972882532000006152) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237069837) (lf 774708755769425936) (lf 11408965674) (lf 51129237069837)) (node (lf 139100906021021) (lf 105562780467216) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 7822347323339725979692) (lf 876645) (lf 876645)) (node (lf 1153060609606975676) (lf 13153894463) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 352291) (lf 1008895937198424092) (lf 15838576732) (lf 352291)) (node (lf 12175328513094792527882) (lf 12885426200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132506789388457) (lf 927841586850152502) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260685) (lf 972852292208590856) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3440913) (lf 6936723444023752441864) (lf 155653)) (node (lf 10773096719422698307588) (lf 1134996726765027356) (lf 846774590507515954) (lf 10773096719422698307588)) (node (lf 13893197963) (lf 1135012667535654936) (lf 13893197963) (lf 13893197963)) (node (lf 131957033582760) (lf 9298167919530025418806) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1812045835) (lf 3440961) (lf 972880879511109644) (lf 1812045835)) (node (lf 24741897609229) (lf 13087719478) (lf 945866978596896842) (lf 24741897609229)) (node (lf 46734814781461) (lf 8855274910680699322396) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926084186217) (lf 14362280022) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10182981044251920580612) (lf 3342691) (lf 11945787428) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 981901280086278228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769369) (lf 8855301938875533361192) (lf 66526963769369) (lf 66526963769369)) (node (lf 1112522164304265398) (lf 6375637004) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85835946946058649289785356) (lf 837759150552727568) (lf 11409260586) (lf 85835946946058649289785356)) (node (lf 139101174472877) (lf 119856431841296) (lf 139101174472877) (lf 139101174472877)) (node (lf 942187) (lf 9298113870836938735660) (lf 942187) (lf 942187)) (node (lf 1056887) (lf 14497079384) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335443) (lf 3522845) (lf 1062924286098341896) (lf 1335443)) (node (lf 127005875364007) (lf 107213658980392) (lf 972885277557686328) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 1008923970718318616) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15772246187) (lf 9298086856935755857978) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997285959254020) (lf 3342663) (lf 882786895388770324) (lf 9887652997285959254020)) (node (lf 15839232173) (lf 963872585778118714) (lf 15839232173) (lf 15839232173)) (node (lf 119311307530389) (lf 10469965852) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852679251) (lf 8043744299713359953998) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691175955) (lf 3539313) (lf 1044932977064558628) (lf 3691175955)) (node (lf 66524816023593) (lf 1135026965952036954) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855819) (lf 1008898683561574440) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 747678908379611156) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 107212048367632) (lf 13153894456) (lf 270351)) (node (lf 11806208975238779568160) (lf 927827290380009496) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 105564793733166) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 891820484734795844) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 294924) (lf 13221666949)) (node (lf 57727112224777) (lf 963864889196724268) (lf 127550328897592) (lf 57727112224777)) (node (lf 50033618231379) (lf 7822176177757792567324) (lf 50033618231379) (lf 50033618231379)) (node (lf 15906726061) (lf 7822347334334842257472) (lf 15906726061) (lf 15906726061))) (node (node (lf 7600842263877932630150) (lf 3342675) (lf 9932865556) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 1008911880586788928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587159) (lf 1008892086491807772) (lf 48934106587159) (lf 48934106587159)) (node (lf 9224480056519836713138) (lf 1135023662652391508) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48932092846101) (lf 3219847) (lf 1098986069003108388) (lf 48932092846101)) (node (lf 138001260109995) (lf 79172890460176) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767837) (lf 7600878308063751618604) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 1062930883168428052) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564827) (lf 113262784528408) (lf 134153036005436) (lf 1564827)) (node (lf 1630403) (lf 11543085080) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 9298086850338686091310) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 1062964968028889170) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 13288128524) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 927848737299611694) (lf 7969885260326791331908) (lf 96218878664843)) (node (lf 133605361377491) (lf 95667980976156) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449960527) (lf 116562057658446) (lf 7449960527) (lf 7449960527))) (node (node (lf 10134659219) (lf 3277149) (lf 7748515297854340235284) (lf 10134659219)) (node (lf 16443138197) (lf 1597560) (lf 16443138197) (lf 16443138197)) (node (lf 135804116066455) (lf 6863008542915004121128) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547861) (lf 666607518017028104) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550643867) (lf 107214061027363) (lf 93469628776486) (lf 12550643867)) (node (lf 68723570745373) (lf 7600833256674315042832) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 8855301941074556616748) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 6376095780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092321) (lf 837759151358033948) (lf 134153975529546) (lf 6510092321)) (node (lf 12027736546106338197510) (lf 837769590141796376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 8265006136212335362102) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 1062924286097981448) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 6936741458422261956616) (lf 1106053)) (node (lf 10773348923200854310916) (lf 864783498371137576) (lf 9002893911361545863218) (lf 10773348923200854310916)) (node (lf 120410416439435) (lf 14630469656) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255283307) (lf 7600923351756606799930) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885902347) (lf 3547567) (lf 972886377069330444) (lf 2885902347)) (node (lf 59926403964941) (lf 981884785264377910) (lf 1044946171204436042) (lf 59926403964941)) (node (lf 51133264076821) (lf 7600923335263932383260) (lf 51133264076821) (lf 51133264076821)) (node (lf 1657395039200723048) (lf 14630715482) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 117108525670547) (lf 3178861) (lf 13288128548) (lf 117108525670547)) (node (lf 855784546461073558) (lf 1135023667417153620) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123159866687700) (lf 117659019165736) (lf 123159866687700) (lf 123159866687700)) (node (lf 66528440295481) (lf 97862910623756) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663780156267462668) (lf 13087408144) (lf 972870983906426922) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 138548129792016) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 9298140892434703007788) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 15570821224) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3490079) (lf 8707809033486695284744) (lf 872488965)) (node (lf 8486285992611741450374) (lf 878297596391964716) (lf 108857825738808) (lf 8486285992611741450374)) (node (lf 16040714439) (lf 1135026961187029016) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930661) (lf 9298167921729048674362) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154255887) (lf 3260747) (lf 1098959680723779604) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 1008908582051905594) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134704738771141) (lf 8855364982673246896156) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255332403) (lf 8855419053356566134862) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159239) (lf 3228021) (lf 118753161838628) (lf 12282159239)) (node (lf 1531963) (lf 1135030262339436640) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868874) (lf 1134999473396580392) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389615675) (lf 105013293023252) (lf 8389615675) (lf 8389615675))) (node (node (lf 778267) (lf 92369915805720) (lf 14496235576) (lf 778267)) (node (lf 11806492703664705568800) (lf 85769960259608) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 8855301942174068244526) (lf 7852597349) (lf 7852597349)) (node (lf 2023615) (lf 107758515617860) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 118753161674764) (lf 4764803079)) (node (lf 15570641062) (lf 1008900885470511148) (lf 1099008059235991608) (lf 15570641062)) (node (lf 63228026216531) (lf 9297915703657241051164) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104396091565) (lf 927847084408291392) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1224988445433233416) (lf 3408215) (lf 7231925398996240449556) (lf 1224988445433233416)) (node (lf 11289920815357025861650) (lf 13825761358) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 47834326425623) (lf 1134992876326813724) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867093) (lf 1008923972329013334) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107210772) (lf 3441021) (lf 1044950569250865188) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 7084252365015470014480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839366271999406669852) (lf 9297978762848117375020) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727732084829) (lf 105015306240036) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1564815) (lf 119859854393368) (lf 118760409858116) (lf 1564815)) (node (lf 1459221260487139394) (lf 1080958476085461016) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1892455) (lf 981880384332185646) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 129749620613212) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 22541666230281) (lf 3277113) (lf 753676) (lf 22541666230281)) (node (lf 129204227498123) (lf 1008913530592428078) (lf 972885277826285636) (lf 129204227498123)) (node (lf 8929188018558074372242) (lf 8855220867485170778140) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 131955220676686) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 3375457) (lf 7969903248337021779988) (lf 12013723795)) (node (lf 134153036513428) (lf 16913031292) (lf 134153036513428) (lf 134153036513428)) (node (lf 9076798002144061472918) (lf 9297978760649094119464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 105012487716872) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 131954482479139) (lf 118758396592166) (lf 12550627467)) (node (lf 106115557187741) (lf 8264916043329066860560) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976450695200) (lf 116559775957036) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180221) (lf 91265841201190) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12953329809) (lf 13087506460) (lf 129756465823826) (lf 12953329809)) (node (lf 1035945575865442498) (lf 1135007169977434136) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908841) (lf 123157516910646) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 7231790284410349322248) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 115457848393736) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 11274838056) (lf 882808885621522488) (lf 88859811084653856798556166)) (node (lf 1941707) (lf 16912449560) (lf 1941707) (lf 1941707)) (node (lf 16040960235) (lf 864793391090106426) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3260741) (lf 1098993765584617484) (lf 13624369291)) (node (lf 59927477723149) (lf 107214598504502) (lf 1098993765584699474) (lf 59927477723149)) (node (lf 64327672045637) (lf 864776898415689756) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175194345) (lf 138553498501216) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295474325) (lf 3342701) (lf 753700) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 1080981571400237142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034163412) (lf 11275272232) (lf 15034163412) (lf 15034163412)) (node (lf 66528305946681) (lf 115454224359436) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 846764701413228692) (lf 954870333050617872) (lf 972870984175124522) (lf 846764701413228692)) (node (lf 516155) (lf 8265123208911926280208) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1135001672419835948) (lf 1925351) (lf 1925351)) (node (lf 909407) (lf 16376127604) (lf 909407) (lf 909407)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1062924286098636808) (lf 1409392645)) (node (lf 31338833174565) (lf 878304193461829676) (lf 1062960569982206008) (lf 31338833174565)) (node (lf 1974479) (lf 131949449314328) (lf 1974479) (lf 1974479)) (node (lf 13429788193594314407980) (lf 113262583201856) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731956871) (lf 3408207) (lf 9002776801278559600660) (lf 9731956871)) (node (lf 96218744414351) (lf 102265521111098) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098997070630109380) (lf 8855392004271011168284) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846332147) (lf 9298239990318203011150) (lf 16846332147) (lf 16846332147))) (node (node (lf 13745439023113) (lf 3252619) (lf 134148203675684) (lf 13745439023113)) (node (lf 94902964506261946789871642) (lf 1135039060579942512) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956382669815962) (lf 95669054717996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 882786897200971796) (lf 16980599027) (lf 16980599027))) (node (node (lf 778255) (lf 107214061027352) (lf 16375513144) (lf 778255)) (node (lf 1153027620231151776) (lf 11274616856) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315693637) (lf 116559910174766) (lf 7315693637) (lf 7315693637)) (node (lf 2105473) (lf 108858027245638) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 945847186716147724) (lf 10134560903)) (node (lf 15570641032) (lf 94568939716652) (lf 909830484996472892) (lf 15570641032)) (node (lf 102158438020456222141603906) (lf 7822194192156302082076) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 15906676909) (lf 9298113881832055013440) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956873) (lf 3539287) (lf 846758097833099284) (lf 9731956873)) (node (lf 12550824083) (lf 14631329882) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 94569274638376) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724918087124272316500) (lf 9298167939321234718810) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1946378259) (lf 3359103) (lf 1062968266563715108) (lf 1946378259)) (node (lf 35738222026781) (lf 92368640737296) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 8264979109117012951084) (lf 794719) (lf 794719)) (node (lf 70926889492573) (lf 107758515421220) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214830097) (lf 13087211544) (lf 134153572876356) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 837765192095219736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 9298239972726016966702) (lf 7986798663) (lf 7986798663)) (node (lf 17248821441) (lf 765686706262343688) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 92918464454789) (lf 3473723) (lf 882803388063301644) (lf 92918464454789)) (node (lf 129205167022219) (lf 95665565057059) (lf 1062957271447470148) (lf 129205167022219)) (node (lf 51133264076883) (lf 100066027552796) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040943823) (lf 119860995244116) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 3490145) (lf 11140382756) (lf 14161436819)) (node (lf 1499191) (lf 981897981551394894) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 8043618178033072422952) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986896951) (lf 909832137216704520) (lf 7986896951) (lf 7986896951))) (node (node (lf 1286173) (lf 734172510832263184) (lf 1062940778772758566) (lf 1286173)) (node (lf 16980091067) (lf 7084369458605781860368) (lf 16980091067) (lf 16980091067)) (node (lf 141302345441441) (lf 131952938975276) (lf 141302345441441) (lf 141302345441441)) (node (lf 139104664527037) (lf 909820589593149482) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1335331) (lf 963877533110681628) (lf 129756868477016) (lf 1335331)) (node (lf 1663051) (lf 1080966172666970136) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 7822347328837284118582) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326217) (lf 74770549080072) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 129751499767816) (lf 1597575)) (node (lf 127005338443943) (lf 981877088682983464) (lf 103360267518008) (lf 127005338443943)) (node (lf 1695823) (lf 1008919572671741976) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 131953878499386) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559941) (lf 3211591) (lf 134148203970572) (lf 15944059559941)) (node (lf 129754989961386) (lf 13087752250) (lf 8707908156658962727000) (lf 129754989961386)) (node (lf 102762974726248130400632852) (lf 117658213859356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952553) (lf 7896161339924160348238) (lf 17248952553) (lf 17248952553))) (node (node (lf 1677910035) (lf 3441009) (lf 97860293378084) (lf 1677910035)) (node (lf 31339772715033) (lf 1008926176385433690) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398212635) (lf 954855488033030184) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445950812216) (lf 6376095756) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103364630364308) (lf 981891930814890000) (lf 103366038880306) (lf 103364630364308)) (node (lf 1564859) (lf 819740897712504856) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 7084387489496965791790) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 111057050353720) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 882786895388639244) (lf 4630683653)) (node (lf 57728185999399) (lf 11543273516) (lf 1098993765584617528) (lf 57728185999399)) (node (lf 1974417) (lf 6715371533333206204444) (lf 1974417) (lf 1974417)) (node (lf 16175177963) (lf 123158187999296) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706443) (lf 3162451) (lf 108861583835156) (lf 13892706443)) (node (lf 855780147877691534) (lf 12886237248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098995421161226388) (lf 8265123215508996046876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 1008922872817385556) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945346057) (lf 3473785) (lf 972885277557686308) (lf 48929945346057)) (node (lf 103916399648923) (lf 819734300642705424) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605909) (lf 9297942734051098345516) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 972882532805312532) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319055) (lf 107215269134360) (lf 118759872987196) (lf 1319055)) (node (lf 581699) (lf 783720896249823256) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 131953073193006) (lf 6778560549) (lf 6778560549)) (node (lf 8658067521) (lf 111057050501194) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355835527) (lf 3195187) (lf 11945787404) (lf 13355835527)) (node (lf 58827831894059) (lf 878304193596047406) (lf 8707836083671761879100) (lf 58827831894059)) (node (lf 120410953392339) (lf 774704905868115996) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211051) (lf 1008911877701107776) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422724115) (lf 3391835) (lf 7453331363877431509012) (lf 3422724115)) (node (lf 133603213598867) (lf 16107462768) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441649815) (lf 774711502937882664) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549875) (lf 1135030259722158176) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107127827) (lf 3539327) (lf 134148203970596) (lf 6107127827)) (node (lf 68723570860061) (lf 6715389541134645952528) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 105564659515436) (lf 1843423) (lf 1843423)) (node (lf 68726792364093) (lf 115461539381284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4362346521) (lf 774708756574732316) (lf 118760812511306) (lf 4362346521)) (node (lf 1026937276495052932) (lf 1008901980485435416) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 837769594302578742) (lf 15638257863) (lf 15638257863)) (node (lf 3195139) (lf 882780298318807048) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92368171745412) (lf 3277117) (lf 118753161838604) (lf 92368171745412)) (node (lf 8633913990596238000266) (lf 837769597188259894) (lf 9002956972751445442630) (lf 8633913990596238000266)) (node (lf 51132995625029) (lf 102265050841116) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040714415) (lf 138552693194836) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944596496389) (lf 3195235) (lf 846770192460890148) (lf 15944596496389)) (node (lf 30239992635415) (lf 113262784872526) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882073) (lf 105564391079976) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577880247) (lf 105012488011784) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 878296495001272336) (lf 103365502009386) (lf 33537050976269)) (node (lf 12953559213) (lf 7822284257551779889168) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 8043708252224643252268) (lf 942181) (lf 942181)) (node (lf 1153060609606910140) (lf 13154902084) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 417827) (lf 1008913529384468508) (lf 16375513180) (lf 417827)) (node (lf 12175328519691862294538) (lf 927847081589604376) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131957033582820) (lf 954863184614424630) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293453) (lf 74772964999176) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3457297) (lf 7969741112153366380552) (lf 155655)) (node (lf 10773348923201055662114) (lf 1135014318951071772) (lf 7969840214434912895026) (lf 10773348923201055662114)) (node (lf 15772377291) (lf 13825064984) (lf 15772377291) (lf 15772377291)) (node (lf 131957033566376) (lf 9298239977124063477814) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 2885787659) (lf 3473729) (lf 945863679390810124) (lf 2885787659)) (node (lf 59926403964965) (lf 927841589735833654) (lf 9002956974950468698186) (lf 59926403964965)) (node (lf 64327135158293) (lf 837755300651417628) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323242088) (lf 138552827412566) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182981046450943836164) (lf 3178857) (lf 458788) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 1008922877850550356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449987498068) (lf 9298023796645367906344) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528440393833) (lf 93464864047116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127537679366701088780) (lf 878304191582781456) (lf 127554758180906) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 123154966773776) (lf 139101174472861) (lf 139101174472861)) (node (lf 942115) (lf 8265105209906579554348) (lf 942115) (lf 942115)) (node (lf 1056879) (lf 14967046232) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597587) (lf 3359007) (lf 846751502910849032) (lf 1597587)) (node (lf 127005875298439) (lf 1134999476013858856) (lf 107758314094648) (lf 127005875298439)) (node (lf 13893198023) (lf 1080981565829988376) (lf 13893198023) (lf 13893198023)) (node (lf 9224444023324234301610) (lf 9298113878533520130106) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997286160605188) (lf 3162443) (lf 945837291111481364) (lf 9887652997286160605188)) (node (lf 1433647) (lf 963877535123947578) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 138548935098396) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679219) (lf 8265105228598277226574) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838921751) (lf 3391859) (lf 103358120001572) (lf 5838921751)) (node (lf 66524816023577) (lf 1080987068958376032) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 9298167911833444024360) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 12819005460) (lf 8389615731) (lf 8389615731))) (node (node (lf 778273) (lf 1134996725959720976) (lf 13288128568) (lf 778273)) (node (lf 11806492703664705601592) (lf 981870486713761816) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 7822284274044454305838) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056431) (lf 909834883244310596) (lf 2056431) (lf 2056431)))) (node (node (node (lf 107762072748165) (lf 3162411) (lf 3758391308) (lf 107762072748165)) (node (lf 57728185999369) (lf 963877534184423468) (lf 129749620588600) (lf 57728185999369)) (node (lf 63227757764691) (lf 8043537106642709839900) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175177957) (lf 7896134310629814681664) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 3391829) (lf 127553281785876) (lf 1187857)) (node (lf 1466419) (lf 105564055994432) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 9298167905236374257692) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 8265123247394833252438) (lf 2007157) (lf 2007157))) (node (node (lf 31338296188937) (lf 3375485) (lf 972888576092618788) (lf 31338296188937)) (node (lf 7010609527555859234970) (lf 6198808649475800924176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 7822239236948668891180) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 1098983322371915796) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826971) (lf 116561319460888) (lf 108864805060676) (lf 1826971)) (node (lf 1663171) (lf 927836086473162776) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 954858786567913518) (lf 15906676933) (lf 15906676933)) (node (lf 8657969217) (lf 1098993770618060882) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122313) (lf 3424567) (lf 13556596748) (lf 1122313)) (node (lf 129204361732267) (lf 954870335063883822) (lf 7969939303522319876164) (lf 129204361732267)) (node (lf 120410953375891) (lf 7600842270470639566876) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449927759) (lf 117661569302606) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 3293533) (lf 7969876226739257507860) (lf 10403094675)) (node (lf 16443220117) (lf 16912449571) (lf 16443220117) (lf 16443220117)) (node (lf 9076798002144061571270) (lf 100066832859176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980628) (lf 105012487553032) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14698127515) (lf 116561319460899) (lf 11140530214) (lf 14698127515)) (node (lf 11658900734477227884572) (lf 7822194185559232315408) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 12987084341976450695256) (lf 864785694508711980) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 114852675792886373586534460) (lf 12819152934) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805813393) (lf 878304192388087836) (lf 118761349382226) (lf 10805813393)) (node (lf 12027736550504384708614) (lf 12214255640) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 9298023804341949300790) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 666607514057605128) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 9127264264) (lf 1138821)) (node (lf 1368103) (lf 878307491728326696) (lf 9002956961756329164850) (lf 1368103)) (node (lf 129207314768011) (lf 15033171992) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742795) (lf 7822284280641524072506) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3178821) (lf 972888576092618764) (lf 5033517067)) (node (lf 33538124849165) (lf 981891933365026870) (lf 1098989367538188362) (lf 33538124849165)) (node (lf 64327403610181) (lf 7822284264148849655836) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657395039200706664) (lf 138553095848026) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14295408787) (lf 3244397) (lf 13556596772) (lf 14295408787)) (node (lf 1107989974220161190) (lf 981902379597906006) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123159866687700) (lf 119858042454056) (lf 123159866687700) (lf 123159866687700)) (node (lf 70926621122617) (lf 103360468844556) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85837127663781805736230924) (lf 927831143100301328) (lf 9002893906963499352106) (lf 85837127663781805736230924)) (node (lf 139100905906333) (lf 8265069165716397735952) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990885) (lf 8855446056262632734764) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 15838576703) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 972852292477452296) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 819749701120606252) (lf 972888576092618808) (lf 8486322021408760414342)) (node (lf 13893165199) (lf 1080987063388209176) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930605) (lf 1080966173204283450) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301739535) (lf 3293515) (lf 91269397528596) (lf 5301739535)) (node (lf 11142328850567594852390) (lf 1008913531397734458) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311307415701) (lf 9298086840443081441308) (lf 119311307415701) (lf 119311307415701)) (node (lf 7718199347) (lf 8855446074954330406990) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642887) (lf 3277173) (lf 6174474276) (lf 14429642887)) (node (lf 33539064487979) (lf 1135030264486920288) (lf 33539064487979) (lf 33539064487979)) (node (lf 999919527894007962) (lf 6715398563727063498796) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8255332411) (lf 846758098034458644) (lf 8255332411) (lf 8255332411))) (node (node (lf 188431) (lf 107213658325016) (lf 753720) (lf 188431)) (node (lf 141300197728417) (lf 1134992876326060056) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047258181) (lf 864786794020339758) (lf 7047258181) (lf 7047258181)) (node (lf 1958111) (lf 1044942872669577284) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 6174310412) (lf 2617368583)) (node (lf 127554691580040) (lf 1008913530458210348) (lf 882808887232200764) (lf 127554691580040)) (node (lf 50033618214931) (lf 6715389547731715719196) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175177901) (lf 9298086860234290741312) (lf 16175177901) (lf 16175177901))) (node (node (lf 1224996691971784716) (lf 3424599) (lf 7748434233061047418900) (lf 1224996691971784716)) (node (lf 12550856883) (lf 13826023502) (lf 12550856883) (lf 12550856883)) (node (lf 103366625961301253300994070) (lf 6715389554328785485864) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 112434676557187077582389332) (lf 9298167937122211463254) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 84628054252200188107210760) (lf 3473789) (lf 1098993765584617508) (lf 84628054252200188107210760)) (node (lf 9224227823600260169882) (lf 85771570872336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492374438441861148) (lf 7084387488397454164012) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732019293) (lf 12818251812) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140627507527822) (lf 123156241842200) (lf 13154091076) (lf 8191210140627507527822)) (node (lf 1459212463387459588) (lf 94566053412888) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7986815079) (lf 8855446057362144362542) (lf 7986815079) (lf 7986815079)) (node (lf 17249050817) (lf 134148203970623) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740061023700435124228) (lf 3359035) (lf 15570108428) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 1080959575597105187) (lf 8560262135479863541828) (lf 102816082649227)) (node (lf 8929206032956583854226) (lf 783712105122873372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194343) (lf 13825409102) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 3408225) (lf 7969939277134040809492) (lf 14161207443)) (node (lf 16376021140) (lf 954876383787122766) (lf 16376021140) (lf 16376021140)) (node (lf 9076798001593970114710) (lf 7084387486198430908456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 846751503112175624) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 13087211555) (lf 127554489745446) (lf 14698111115)) (node (lf 139101174472891) (lf 774698308798349328) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450662432) (lf 117659287601196) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304224719085) (lf 12819185706) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15100813457) (lf 927831143905607708) (lf 134154512400466) (lf 15100813457)) (node (lf 963883583311200390) (lf 864793387331960856) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642343) (lf 131953610063926) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211529) (lf 666607517815701512) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 118756383326216) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 13087604776) (lf 909830483788398648) (lf 88859811120682653817520134)) (node (lf 15906463941) (lf 954876376337989656) (lf 15906463941) (lf 15906463941)) (node (lf 16846266603) (lf 9298023806540972556346) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3293509) (lf 118753430536204) (lf 13624500363)) (node (lf 11068532865973856059404) (lf 1135014320695902262) (lf 1044953867785830488) (lf 11068532865973856059404)) (node (lf 51132995510293) (lf 9298023790048298139676) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419347177) (lf 16107110512) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295408773) (lf 3285391) (lf 15570108452) (lf 14295408773)) (node (lf 35737953558569) (lf 117660831383638) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 138549740404776) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 115455096930316) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87971467575444) (lf 963859940119330832) (lf 1062942977796309034) (lf 87971467575444)) (node (lf 516151) (lf 756690501989793816) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 7084369475098456277038) (lf 1990887) (lf 1990887)) (node (lf 909375) (lf 16375513183) (lf 909375) (lf 909375)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 81366276538380) (lf 2483134469)) (node (lf 22542605918217) (lf 864785697394393132) (lf 1098989367538040888) (lf 22542605918217)) (node (lf 1695889) (lf 1135039055815114776) (lf 1695889) (lf 1695889)) (node (lf 13429788191944845590572) (lf 116561118134336) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745239183) (lf 3457359) (lf 9932570644) (lf 11745239183)) (node (lf 131403384971431) (lf 107214866939962) (lf 131403384971431) (lf 131403384971431)) (node (lf 972894631594852500) (lf 954848890963263516) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443662547) (lf 8265123246295321624660) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 3375481) (lf 972880879511109668) (lf 31337759301653)) (node (lf 94905178124558541550665754) (lf 138551552344184) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 7822203208151649861676) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 891794096455729172) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614215221262) (lf 107214597963800) (lf 107764756545596) (lf 86441664369572614215221262)) (node (lf 140750441922720) (lf 1008898681950502936) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315693605) (lf 117659421818926) (lf 7315693605) (lf 7315693605)) (node (lf 8658067577) (lf 1062958370959122502) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 11408850956) (lf 11208302727)) (node (lf 1400875) (lf 107213927415852) (lf 945859282015502396) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 8043555121041219354652) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980484269) (lf 8265105220901695832128) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805715081) (lf 3211609) (lf 81370034929684) (lf 10805715081)) (node (lf 16308986035) (lf 15033720928) (lf 16308986035) (lf 16308986035)) (node (lf 135804250415315) (lf 7822194198753371848744) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936101522781798484) (lf 1135026961187274842) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3959660571) (lf 3383707) (lf 1098997064119549988) (lf 3959660571)) (node (lf 68723839311931) (lf 7822176171160722800656) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 8855274919476792344620) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 108864469516324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362346525) (lf 138549404860440) (lf 118760544075846) (lf 4362346525)) (node (lf 15369674949) (lf 864786790262095896) (lf 15369674949) (lf 15369674949)) (node (lf 6912794663) (lf 1135002771931463726) (lf 6912794663) (lf 6912794663)) (node (lf 1157563658807279808) (lf 9126903816) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 756683911430455428) (lf 3506491) (lf 103358120001548) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 95665565229102) (lf 1098986069003305028) (lf 6862972516324592599178)) (node (lf 48933972369477) (lf 8264961085922410414108) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040943791) (lf 123159530176596) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 972868784883023908) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1008919577168183374) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603545) (lf 8264979106917989695528) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 909801897895477256) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537051025429) (lf 878287698908119056) (lf 8560262118987189125158) (lf 33537051025429)) (node (lf 103916399599773) (lf 819734305072136208) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564909216) (lf 11543707692) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1153060609606975724) (lf 1564728) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 303139) (lf 981874339434151964) (lf 134154915053656) (lf 303139)) (node (lf 12175328519692063694914) (lf 102262634922008) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282196222757368004648) (lf 8043708257722201391158) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178765) (lf 846751500763168776) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 134149546344456) (lf 1204363)) (node (lf 100616656707719) (lf 1008898686447255592) (lf 1044938474622779448) (lf 100616656707719)) (node (lf 61028197556295) (lf 113257751363608) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 12483231802) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 3227975) (lf 9932406804) (lf 24740957921293)) (node (lf 15839109290) (lf 927843788759089210) (lf 9003074076237361938520) (lf 15839109290)) (node (lf 102762974726248130400518164) (lf 119857237147676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837160) (lf 8043735292514105196622) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677910023) (lf 3457393) (lf 846774590507466788) (lf 1677910023)) (node (lf 66524279136297) (lf 119857707155546) (lf 66524279136297) (lf 66524279136297)) (node (lf 50033349713947) (lf 9298113868637915480104) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643491687329514818043960) (lf 127550328922124) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103364831715476) (lf 1008895936393117712) (lf 107764085456946) (lf 103364831715476)) (node (lf 1564855) (lf 837755296490422296) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 102266258800686) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 882808887433527356) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 945837291111350284) (lf 4630814725)) (node (lf 57727112241161) (lf 13087637548) (lf 118753430536248) (lf 57727112241161)) (node (lf 16175079569) (lf 6862945485923151052828) (lf 16175079569) (lf 16175079569)) (node (lf 132507057873069) (lf 131954281152576) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222791) (lf 3227987) (lf 111060607123476) (lf 11745222791)) (node (lf 1071961176664260774) (lf 13087801408) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098997070629994644) (lf 981870488727535644) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16846315731) (lf 9298167936022699835476) (lf 16846315731) (lf 16846315731))) (node (node (lf 31338296188949) (lf 3506553) (lf 107758314094628) (lf 31338296188949)) (node (lf 103916399583387) (lf 864770297587499024) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 6863008545114027376684) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 972858889748545556) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564833) (lf 1335320) (lf 12617220156) (lf 1564833)) (node (lf 614467) (lf 819749693805658136) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 11677925422) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 1044946171204460618) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 458764) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 864786790262095907) (lf 9002983988851651575868) (lf 90068884478223274941366282)) (node (lf 133605092925651) (lf 9297933718055750565916) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211047) (lf 9298167925027583557696) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570207763) (lf 3490139) (lf 7748479269057321205780) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 16107044931) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415255) (lf 9297933724652820332584) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662549) (lf 1135039055815180400) (lf 16443662549) (lf 16443662549))) (node (node (lf 6107389979) (lf 107212852977692) (lf 1062977062656868388) (lf 6107389979)) (node (lf 35738221912093) (lf 6862963493724590800912) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827035) (lf 7600923344060025405484) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 115455096930340) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509830169) (lf 878296495806578716) (lf 13556744266) (lf 6509830169)) (node (lf 1630279) (lf 1080959575597105176) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 105565330604086) (lf 15638257831) (lf 15638257831)) (node (lf 3219847) (lf 945830694041518088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92368641532038) (lf 3350935) (lf 6174474252) (lf 92368641532038)) (node (lf 8633913991695749628042) (lf 878304194132918326) (lf 972886377337913414) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 7600896313666168111132) (lf 64327672045651) (lf 64327672045651)) (node (lf 8855513644349823500462) (lf 119861129461846) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190542357) (lf 3228003) (lf 972870983906312228) (lf 46731190542357)) (node (lf 65424633258023) (lf 1135020366734786638) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526963769429) (lf 7600923341861002149928) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 74773166784520) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237020685) (lf 878297594512916496) (lf 107763548586026) (lf 51129237020685)) (node (lf 12953559197) (lf 8265006115321614434320) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 8265069181109560524844) (lf 827459) (lf 827459)) (node (lf 1139548161054703804) (lf 13154115652) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1368227) (lf 1080953531236483100) (lf 129757942218856) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 1008911876090232856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461608) (lf 8265123229802647207990) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326221) (lf 1062924286098178056) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155659) (lf 3490065) (lf 8707610875103090622472) (lf 155659)) (node (lf 88255274378863047984037892) (lf 774711505823563816) (lf 882803389674061874) (lf 88255274378863047984037892)) (node (lf 14698504331) (lf 14227767320) (lf 14698504331) (lf 14698504331)) (node (lf 1925227) (lf 1135007169977974838) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3506497) (lf 1044942872669356044) (lf 5033271307)) (node (lf 33538124898317) (lf 927848737836482614) (lf 972888576361168970) (lf 33538124898317)) (node (lf 51133264076869) (lf 9297996768450533867548) (lf 51133264076869) (lf 51133264076869)) (node (lf 1657386792662171752) (lf 123159932829786) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182981046451145187332) (lf 3211625) (lf 12616957988) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 1080980471888609364) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 113260972589096) (lf 123709622509781) (lf 123709622509781)) (node (lf 66528440393785) (lf 1564684) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736280084) (lf 864780748316999696) (lf 129753781469226) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 131951059927056) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 8265123224305089069100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056863) (lf 1564764) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 7969903241739952013320) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 783720896249823267) (lf 1044942872669356088) (lf 6715398561535624495238)) (node (lf 16040714443) (lf 117655797940248) (lf 16040714443) (lf 16040714443)) (node (lf 1941613) (lf 8265105217603160948794) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3195211) (lf 972858889278357524) (lf 1171471)) (node (lf 25841409253391) (lf 981886984287633466) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 7896134290838605381660) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896979) (lf 9298122896727891165262) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282159251) (lf 3178869) (lf 111055640920100) (lf 12282159251)) (node (lf 66524279021593) (lf 123156242038880) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407855771) (lf 1080956277599633448) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615723) (lf 9932890132) (lf 8389615723) (lf 8389615723))) (node (node (lf 221207) (lf 1135014318145765392) (lf 13556596792) (lf 221207)) (node (lf 96718788228421268288241696) (lf 1008892084880637976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 7896071250339426730030) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 945863680263340100) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1105927) (lf 3244331) (lf 103358119837708) (lf 1105927)) (node (lf 128104447402121) (lf 981879287706239020) (lf 134148203970616) (lf 128104447402121)) (node (lf 47834460741651) (lf 8264898035527627112476) (lf 47834460741651) (lf 47834460741651)) (node (lf 132507057823917) (lf 8043708263219759530048) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9346855575561) (lf 3424597) (lf 129752305074196) (lf 9346855575561)) (node (lf 11289920815357227327522) (lf 107215269593152) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 48934106488855) (lf 1080949680529866780) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727597867123) (lf 981902374564741206) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 48932092846089) (lf 3391869) (lf 972892974139195428) (lf 48932092846089)) (node (lf 9224227824150620029098) (lf 6346382602065745772560) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 8264961094718503436332) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 1564708) (lf 2072701) (lf 2072701))) (node (node (lf 1237135) (lf 117658683621400) (lf 111063828348996) (lf 1237135)) (node (lf 1728707) (lf 954857684640038936) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 8265105211006091182126) (lf 16443547845) (lf 16443547845)) (node (lf 8657838145) (lf 118753631895640) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13745036271623) (lf 3506487) (lf 14093533196) (lf 13745036271623)) (node (lf 102815948431499) (lf 963877534318641198) (lf 945863680062013508) (lf 102815948431499)) (node (lf 8929206034056162730178) (lf 7895990175650529263644) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7449927727) (lf 119860592590926) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 3342685) (lf 882786896999645204) (lf 12013707411)) (node (lf 12617924756) (lf 16912769148) (lf 12617924756) (lf 12617924756)) (node (lf 8191327264458147414166) (lf 7822239234749645635624) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 12818907144) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 117660831105059) (lf 103365233573926) (lf 12550627475)) (node (lf 12953559227) (lf 7895981161854204739600) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738600517664) (lf 9298023798844391161900) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139105067245805) (lf 882796792805621798) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12953329821) (lf 864780749122306076) (lf 14093615186) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 927841584031383576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 113261912113206) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 81372987424776) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 103363220307976) (lf 1204357)) (node (lf 30239724216359) (lf 11274616867) (lf 972875382221635634) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 16107044888) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 8265006138411358617658) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3195205) (lf 115454895603724) (lf 11476787339)) (node (lf 59927477723173) (lf 1008913531129298998) (lf 972892974407680082) (lf 59927477723173)) (node (lf 48933972254741) (lf 8265006121918684200988) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 131956428636256) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312389) (lf 3260781) (lf 14093533220) (lf 10537312389)) (node (lf 1107989974220161174) (lf 1008923977362178134) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564376788) (lf 123156577386536) (lf 14564376788) (lf 14564376788)) (node (lf 66528306077785) (lf 107758515421196) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 103914386186389) (lf 927848735286345744) (lf 909820589391822890) (lf 103914386186389)) (node (lf 9298023808194401632412) (lf 9298113855443775946768) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876163) (lf 1008900882584829996) (lf 1876163) (lf 1876163)) (node (lf 974959) (lf 15839256684) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 8560262102494514708488) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 878301994438541356) (lf 111056849027128) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 123153356161048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408036) (lf 9298239979323086733370) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3342667) (lf 93468420816916) (lf 5301985295)) (node (lf 11142328850567594852366) (lf 1080966176089964602) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134704738771093) (lf 8043735265026314502172) (lf 134704738771093) (lf 134704738771093)) (node (lf 111830139851395719213236274) (lf 1008919574282502222) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429905047) (lf 3309941) (lf 127550328602660) (lf 14429905047)) (node (lf 32439015923739) (lf 131952335061104) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331868826) (lf 6862972516317008347180) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8255266875) (lf 846758100181942292) (lf 8255266875) (lf 8255266875))) (node (node (lf 516119) (lf 94568939094040) (lf 15570108472) (lf 516119)) (node (lf 106115624304800) (lf 774711497837576216) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258149) (lf 9298023799943902789678) (lf 7047258149) (lf 7047258149)) (node (lf 1958079) (lf 1062957271447494724) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 11140382732) (lf 4765048839)) (node (lf 127554691580040) (lf 1080958479508570156) (lf 891816086486958140) (lf 127554691580040)) (node (lf 63227757748243) (lf 94568469331996) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980484325) (lf 8855392024062220468288) (lf 16980484325) (lf 16980484325))) (node (node (lf 1224996691971784712) (lf 3473751) (lf 801722103706828820) (lf 1224996691971784712)) (node (lf 12282388627) (lf 14228676692) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 6862963506918730334248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936103172250681444) (lf 8855446081551400173658) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 84628054252200188107194376) (lf 3506557) (lf 118753430536228) (lf 84628054252200188107194376)) (node (lf 1548349) (lf 8264843985735028801552) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 102266124582956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732019261) (lf 103360468844580) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1318945) (lf 123158389325848) (lf 127556503011396) (lf 1318945)) (node (lf 1459221259480481796) (lf 1135001672419213336) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 1008901982096457774) (lf 7047274567) (lf 7047274567)) (node (lf 17248952545) (lf 666607512983797768) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9740061028098481635332) (lf 3391803) (lf 15838576652) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 1080959575597277230) (lf 9002983993249698086980) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 9297942725255005323292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194319) (lf 138552290541646) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 3440993) (lf 945837291782946836) (lf 12013756563)) (node (lf 134153036513428) (lf 963883580894396494) (lf 134153036513428) (lf 134153036513428)) (node (lf 1777753) (lf 102265856147496) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 882810539452432392) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 89619861536784) (lf 129753513033766) (lf 14698373275)) (node (lf 12685107373) (lf 9297933711458680799248) (lf 12685107373) (lf 12685107373)) (node (lf 17248821465) (lf 119858310889516) (lf 17248821465) (lf 17248821465)) (node (lf 141304224719037) (lf 11409285162) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15101075617) (lf 927848736091652124) (lf 14496268376) (lf 15101075617)) (node (lf 1035941177349128326) (lf 12482723864) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 12214796342) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260681) (lf 8707529810309797806088) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 9127559176) (lf 1204359)) (node (lf 100617059377319) (lf 954870334661230632) (lf 945859281344233528) (lf 100617059377319)) (node (lf 1941701) (lf 963883575726948376) (lf 1941701) (lf 1941701)) (node (lf 15906726091) (lf 116560715481146) (lf 15906726091) (lf 15906726091))) (node (node (lf 909820593553129611) (lf 3342661) (lf 1062968266563715084) (lf 909820593553129611)) (node (lf 130304812884139) (lf 864793393975787578) (lf 1062968266563747928) (lf 130304812884139)) (node (lf 64327672045589) (lf 113260167282716) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175177961) (lf 138554572243056) (lf 16175177961) (lf 16175177961))) (node (node (lf 954848892909928580) (lf 3375473) (lf 15838576676) (lf 954848892909928580)) (node (lf 35737953558553) (lf 1135024766928781398) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 8265096200508301541416) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943320) (lf 118753161895948) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 846764701413228692) (lf 963877532305375248) (lf 1098971775352143914) (lf 846764701413228692)) (node (lf 516143) (lf 774704900767711256) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 100067235512366) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 103360468844600) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 9932275724) (lf 4630618117)) (node (lf 57727112241189) (lf 11543085091) (lf 115454895603768) (lf 57727112241189)) (node (lf 1974497) (lf 138546787581976) (lf 1974497) (lf 1974497)) (node (lf 13429788193594314358828) (lf 117660629778496) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892722831) (lf 3490127) (lf 103364025614356) (lf 13892722831)) (node (lf 131403384971407) (lf 1135009371618508858) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098997070630109332) (lf 9298113862040845713436) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443662515) (lf 9298140914424935563348) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945346069) (lf 3424633) (lf 103360267517988) (lf 48929945346069)) (node (lf 94905178124558541550600218) (lf 702640708586242064) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 8043564137036567134252) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 909808494965243924) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319067) (lf 102265520603160) (lf 108864268189756) (lf 1319067)) (node (lf 1597507) (lf 1080956277062172696) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 119858445107246) (lf 7852564549) (lf 7852564549)) (node (lf 8658067569) (lf 945866978798223434) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355786375) (lf 3522863) (lf 846770192460890124) (lf 13355786375)) (node (lf 32438747504683) (lf 1135001675037114412) (lf 972880879779774524) (lf 32438747504683)) (node (lf 102158438002440724053245970) (lf 8264916049926136627228) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298240007368016167084) (lf 8265123235300205346880) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87970662170760) (lf 3277145) (lf 1044916484390191124) (lf 87970662170760)) (node (lf 16308920467) (lf 15033983072) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748119) (lf 8043555127638289121320) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936103172250566740) (lf 1080987063925211232) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6107144219) (lf 3408255) (lf 127550328897572) (lf 6107144219)) (node (lf 33539064438813) (lf 8264898028930557345808) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 837764096744439852) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 108858027065380) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509830173) (lf 138551552344088) (lf 13288308806) (lf 6509830173)) (node (lf 14295801989) (lf 11677319192) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 7084387493895012302902) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 74770548883464) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79174032212100) (lf 3522875) (lf 107756703383564) (lf 79174032212100)) (node (lf 8633913991695816810658) (lf 107214061633582) (lf 8707908145663846449220) (lf 8633913991695816810658)) (node (lf 64327403610195) (lf 819740902141902876) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040911055) (lf 131955623329876) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 3539297) (lf 1062940778772611108) (lf 1220629)) (node (lf 65424767508519) (lf 1008919579315667022) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526963769431) (lf 837761897721184296) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 945860934235734024) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129237069845) (lf 756694357259911184) (lf 97867943788586) (lf 51129237069845)) (node (lf 139100906021037) (lf 102264245534736) (lf 139100906021037) (lf 139100906021037)) (node (lf 843877) (lf 138550008840236) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 12617244732) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 319523) (lf 981891931620196380) (lf 15570108508) (lf 319523)) (node (lf 12175256455500754599946) (lf 1135009369000722456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132506789404841) (lf 8265069186607118663734) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244301) (lf 882780298319003656) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335435) (lf 3473693) (lf 846751500763332616) (lf 1335435)) (node (lf 127005875314855) (lf 1080956280485314600) (lf 1098981670956531768) (lf 127005875314855)) (node (lf 43435743043599) (lf 1135020364117164056) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250187) (lf 138550948364346) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887580933094851559428) (lf 3260743) (lf 81367618846740) (lf 9887580933094851559428)) (node (lf 129754989961386) (lf 927848738104918074) (lf 1099005860212703324) (lf 129754989961386)) (node (lf 119311307530437) (lf 123155772080156) (lf 119311307530437) (lf 119311307530437)) (node (lf 1990771) (lf 8265096221399022469198) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 3482023) (lf 882803388063301668) (lf 3691192343)) (node (lf 66524279136281) (lf 119859854639194) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 8265123222106065813544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445145505848) (lf 105013292859412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270363) (lf 1008913528579162128) (lf 118759201898546) (lf 270363)) (node (lf 1564847) (lf 864776894657298456) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 8855274920576303972398) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 909830485197799484) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 972858889278226444) (lf 10000343173)) (node (lf 31338833158153) (lf 927836092177694764) (lf 1062968266563715128) (lf 31338833158153)) (node (lf 131956429406352) (lf 7084306414808068325404) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980484331) (lf 12885884992) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706439) (lf 3277139) (lf 115458653700116) (lf 13892706439)) (node (lf 1071961176664260750) (lf 927847087293972544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 9298140883638609985564) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 1080980466855444564) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 3539321) (lf 1044942872669356068) (lf 31337759285257)) (node (lf 138001394393259) (lf 9663873040) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 7084369473998944649260) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 81370236551188) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269911) (lf 1597464) (lf 127555966140476) (lf 1269911)) (node (lf 680003) (lf 837764092583575576) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 138550143057966) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 1062960569982378058) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355901063) (lf 3309875) (lf 12616957964) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 11678277678) (lf 1098981670956793916) (lf 90068884532266470469812234)) (node (lf 118211795902611) (lf 6715398554930970476572) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584211023) (lf 9298239982621621616704) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570256915) (lf 3178845) (lf 7969840197942238478356) (lf 5570256915)) (node (lf 12685041813) (lf 16107724912) (lf 12685041813) (lf 12685041813)) (node (lf 135804116164807) (lf 95668786282536) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549861) (lf 105012487356424) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537361555) (lf 92369916026920) (lf 1099005860212703268) (lf 10537361555)) (node (lf 68723839311917) (lf 7084324422609508073488) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827031) (lf 7822284272944942678060) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419772) (lf 118753631862820) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362346513) (lf 878297595318222876) (lf 127556905664586) (lf 4362346513)) (node (lf 12027736550504854511682) (lf 95665565057048) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 7600923349557583544374) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 972852292208394248) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92368641532036) (lf 3375425) (lf 127550328602636) (lf 92368641532036)) (node (lf 1417261) (lf 878307492667850806) (lf 8707836089169320017990) (lf 1417261)) (node (lf 51132995624981) (lf 7822257242551085383708) (lf 51132995624981) (lf 51132995624981)) (node (lf 1974385) (lf 123159664394326) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 3260771) (lf 93464662720548) (lf 83418980732527781374738436)) (node (lf 65424633258007) (lf 1135020368882270286) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332377) (lf 7822284270745919422504) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781943) (lf 1062954524547579912) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569877) (lf 819744752043212816) (lf 111062083518506) (lf 51131384569877)) (node (lf 16980123837) (lf 864770301345923088) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 8265096202707324796972) (lf 876647) (lf 876647)) (node (lf 1153060609204256956) (lf 13557555274) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1400995) (lf 1080971123422527516) (lf 134155988795496) (lf 1400995)) (node (lf 14698537163) (lf 1080969471201902616) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 8855446061760190873654) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375377) (lf 1098953083654012936) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p37797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce439982dca7b302f405c802687a30ee41e853d78b2e006c11553d58aa61f1c2b453d3a18646f40bd906aa7a31f1c27f854301fa28349a493c6a79b4f3423b8491091a438a9e5c35327954f369e68485090243929e6d0ed093249929c7d3cd271e2ecc18b8ce4a71f0c849c753cf8e6e1de29e6cbf91bba0c6c67d446b878e11aa9e5c54327554f261cf80b50c6d4f1e0ea8353278b05540c348cb82da02c40e641a18f7e155c9de844311b2236c4aa894911d6232c37981a1099d4f0e2de8600a7831efc27e8543141a4efe0eb88f7030e208e4458822a757078c9d553bd82ba1cc4221851ea7771ce41a35393a72644e4851847f227915b62a9856c87b701041ed53b98bba1802611c50109fa13cc61153b78cda19ac2d24fed91de24de49c8936941b154c0eb85430ad126b67f689ad064a28327f6c327064626ea7f4cfe91fda05fc0c08fce9fdb3fb40bd8fe0a04b17742fe4fe99fd23f640be9024a76b1e6c3d18774a7670ee401d810325860f42235c6c108d54e6e9cd8c93190a0d4462d53b1a3a6432424191ec88d703cc23553af982201ac5c453ad8a7a150c7684a2394462b1c19089d2a757154c3e3856926720ea29d4c3c50c4616929cdd39b1aca0d4c6ab434987360d229d3c0e908d94e969ce93a0a2774e9423d847322754e968a3848722714e8e16e802704da05ac1a553a180aa08b29cfc55d0abe119a9cec5e50bc21ec2164c1fb05914e6e1ab835d1c254e661499042a72f0f1c074846aa72b1ce41a45393a726429423d90a8a72712542419148a7230f1c235538f97ca0c545fc47f191d21fc29c6c03f00f54e2e188812b00f54e261e185db07dd4ba60fe85dd0451213e974884ea70f02ac158538583ca0de49c0434b87360d2a9c1c39b0e720d2a9c0c16303314dfe311809504f50b061cf82c0a6fb0e640f383aea6f716b42fa5379857a4dde33c86750b490f361dc83cca6eb13ec27c8e90a6e74dcc0a3814120714dce83d813f207d0ed63e983b4a6e3109c207536fa16a40340a091aaa6d71edc3b052dd877a184496e936aa6db00dc1e9536b83f2023412f43d38b660f4a44ac8e91129204e4748812a587225c40ac87d1029211e2c985950e8920fe2f392c2900b16f42ee93448de713f42b4412383c21f0c2a98661072e02ac19588eb11e2255448f8825109e254c402891d26ce0ac406680cf0d121a2c12a85d100920214015860f0b52097c424884711d224cc3f188fd107e00242c3821502461bcc0da879702a21c8c1a553698fa607bc1d953678cc20e5c05582ae9233251c4a48918a6cb0e149b1c7cd07654d86330862d0d114d7e3dd83a6a6bb154c3e1856aa6b707ac1d95359877216cc1e752e58b624b929abc85910154d56046825c90b3250442c5279a6aa16e42da9278a6ab45042d89142a6a703cc2374303872a0c0a3f6c7ed111d4cde1c89336a6a300c41e742d9804e4b1c16c830ea69f21fc9a6c955109d4d2e2a9856b030a4d26476881d929220729a3c68b25d222c29a2c7350e661692115c1fd04554b0e0fe92c2a6870e641da53418e6e1dea99fc1570a414cf6330868aa677154c0f193370ad64ce644388f391ea23ca99bc1e307554cd6398815d06694cce1cd87410cd61ec22bac55b0ae94cc60f783b4a65f02d40cec1eb01ad066e0cd81b703394c5e2c393170c694cb62d78208a657175402783e4a65302442cc85970b2609f40b38026a64f01b4992c8310fdb250c3f653238f921dd2990c90d10654c7e12192aca63b1d5431a531b8fb2223298cc58f0b120fba98bc90b128223e2986c1f5006a4c32408c17302091f8644987e11022041298ac33d03994c4e1e7863526232244486c93312194c3e3f0892d0da94c36148820aa6171c04097830e914b22944a0888ca61322944a0882e840f00dc0fc82830b76081a983c5b7007612641e95305890a037408253038b72082a980c701025e13a297fc1d7036a15a4412895511d54bf608292fb906a4be648a8810a5ef22944a087f4814b05f405252f5903223d449e52f3837606e416087a9062118de33882c080ff1cdc297407d80fe002c03e46338c6e15e431952f18c1a18d2977c0e501c6073287fc39f057d210e2b0867b085d1dfe14490fe8efb1df43cc877e8fd31fa442152ed9082228647488a0a5d71e5c345895325d3255448b4899928222923ecc7d911314b9e44c8941120921164a08844a5cb1d5c31a48bf8fc222fa971c5cf07c5241e2fa87dd8fba241a970c5f50b021b3242ec7e110b9226e3ee889aa5bf1c3c838483d907a250c42d52dd87f21f9442452db8c6a4b66452894112154b5e3db868a915b250c41e42bb873e0aea3f2c7e511594b563de871aa5a712b4968483b928220ea968c3c107b54b3e47892cd923e2012965c1e503294b26094812d004d4b1e0958127004d0ece1cc83b2a58b02ac06752c380c208b2960c86d12aa25121d4c39107514afe0388073004d4af604e80c8a57741541489186a573410c88b828b21f14ade0fe82b304e94ad61489070984f13fc27e84f1184d4ace0dc81bf03314ac63cf879d07860f1421752af837607040cc52ad83ea081a955c05900ba0732954c475090e43ba953c3b9091e0f3281ad2a7255200ac0179034a5534a9c7f280351f9d4a9e016803300723f42952c289051e43e2951c1e3074d) (ReplayFast.packedGroup 6 0xcda064c235019151a6a0880cca8cf0574290546584fa0a72a31c2550539518602a822aa8bf4c6c1f1545da81615aaa2dc5dd04555166090814ca8af059429854558cbe1082a29c1570a7e1ca4290545187fe14c2a27c5b505224c34a26d3210c6950f60eb943ca8431cac511866104ae245c9a6886d28420abaa25c3ff289305bc3a185308d1b03f40c346878d1a1e14343544783aa51163e283a8a887201c4435441816a43faa1fc7c7075150f69fd943ba6920622a1cc8f310a950de3e383a9286b4ce42b55433815a1082a18c5bf0c0150be48e868aa85b05540c4542b8f020ea2a14c3a9284f2224491542586420e8aa11d41d0ad9206640c8886a84306a419b541f8ad650764798920a83722c43ff54198cf643faa0bc669056150562e085db0c014f369e693b0a8274054808848d2039202606788090d155046966881ea81f22fc449540d8e52147a48cc9190ec5502e3b19409924a23b2a03d3fb280b4b3c0675403847a4452a00c9250ec54ffe1cc83b4a7cb225441553df91fe23aa9eec7e711d54ef60f39342a74b014402981cca7471f8c41553998b7a17f29c5c1b512014e1e06686891013202449153798b6e4f929b8c72912714d8605680cea6bf44242db9118a6ab1ee49a8c5450ad14d2e24090b8a67f2474344533b8ce20af2998c337265b21dc47b531d8ec216c43b141238736048a989c20127454c0e1cf93dca5ff0f149b842d9873a0b62979c55325fd4b8e1dc9312a5c316ac97042bf83fa0afa0d0c6ed03414b761ce938aa58b0e7c9bc52bd83fa4e92953c1d726954a8e0fe93de8de71efc3794a238f6e4d82052c033014926b62d8931c92b70e4499d48cb83a64af22aec55d119525662aa93bc92af023496e4955935a288a4a9c28f273125261cb9386900b07f4402494787224d7a1e9c3b907a5250e1dc9350928318449aa49398aaa4cfa499c1bd25e51f3e3e79330925b0eec971491f80724c0a47ac1f52659080e0fa820287570e441d542af872e0aba12fc1f904bd09760fc825c87fb0ef41fe48e983be4b122b5c5530ad50f7e1dd83de87cb0eec1f24305872a0c1210ac1f70429084e0fb821285630e5c15842ab872e0aaa1fcc3bd07f10ab61cb82ac841307d4104420583ea0812105c1f504150b2e0fd82ca858f07ec16348dd87224a8a1d3c391074d0e961c883a487470e441d143cf87720f3a445c03b254d0f2e1dc83ca88af0efc22b43e187760f821f1c3bb07c50f9e1dd83e688a70efc2294455877e1152290c5550a4110862ac8420904f222c41348899116222243bc88b10ed21a6445886890af222c42b4809911620220dac8f50369208647a8820916f23d445b487d91ea2372403c8f5100d206647a8818801321f4004483990fa20e23fec87d0ff91fce43e87f290c321f443047e391d21f8a472c8e911c91fee47487fa918323a4460491d923e247245ac91f1169214e48f8852909b247c42648c79272231a466c93911991abe4a486ae924b25244a348db9292236a462c949118921be4a4886e91ff255447f47e792aa1f9a46cc95511b123264aa88c891632554458486d92aa21b2431c95510c5245648a892c91c7245447148d7922a235a43dc91510f521ae48a886a91c324cc47048a9926622a23fbc9330fed23564a188d491f3250447c47d792821f5a45dc94111751e5e4ad87969207255c3cb490192b21e5a47fc9530f2d1abe49286ae8b0f23fc2c348fd91fa161a47dc8fb0b0d23e647c8586905b240c2c3482b9202161a0dac82b036920a641481b4904f20b40da4825904e06d23f3c825036900263f380088fc71f8c00447df8fbe00223edc7db00111f5e3eb8008a7fb1094207433387260cca19ac39306690cde1c983368a3f155428f44cf8aae133a266c557099913462ab84d08847156421143f7877a0fda1fdc3bd07f50fd61de83f488b30efc22c45698aa615a22b2c5530ac9159e2a98566a553123c95453d583c64f529ddc39b27750f6e1e083da80ff157403f43b583de0ed29d0c1fd27414ea60ff93a8a72b0e6c9ca53a7878e4e9a9fdc1e126b94cde3e39336a6a71b049a9530787724c1a986c5b526194fe60f48574a633015c98c533587264cd2995c3bb265518de1cf8636a7ef170496942bd873e0af2161c39f058510be2b0842e84eb07fc13a427983fe09e213bc1ff04ed14ae2ae852a881f0f14207430d873a0c32188c39d06210c4e1ce831288cf0f1c233434d87360d321a3c39b068d0d161cd8344845b07f4116422983fa08a2117c1fd045d09ee0ff827aa56f023c95b446f878e11ba234c3c708d1089e0fe822687e30f0c1f844ed8abe13b2275c55f09d513a62af84e886170e74185430f873a0c3a16ec20105b909f60ff827c87df0f0c1f743eb87860faa1f6c3c307d911b61e3846c89cb157c27244e78abe139a1d8c39907610ebe1cc83ae8a671574299452f8aba14ba296c55d0a5914c62ae8530a73f0f1c9cf537f83fe4dfa9b2c1e726c94c062af9300a6170e7498553f581b60b249ab8104a7e7052c9f8c8ef102f24e440b53ef84ae43e215fc227045a178415f53eda2321d5488953eb80760f42961c10525860f42468c8f511a1219649c8864a7d319c434e53e780d640329f2c6d307a24f8e44a892ea7c3204c49753df80b24f6411553dd8f620ae40e653db8402)) (q (ReplayFast.packedGroup 6 0x3b5c76d8cc316521caca57862d10da25143b1853f0a8e3b4475d95bf2a72527a626cc4d17ea2eac6198c370e56075c2a295bc989b095474c8ca303ba52dc475886d295e38725cbc255172e363c5e68d931aae316c0ee94b70e5605549984b97816a09540328c4d0c322e5a626c0b526fe09540329597172f09ec04881cd023235c45cb850318992e5e5df8b97179e05540eb94b70e564cc2626c1dd292e15b418f88eb1a7a31346a5886d295d565e05a82c1043601cc03881ff00ca167413892bf01e2565c28892c909da10d41f75597ab2e10bc1f892c909d1565e1f784e52b2e56a45e155c3863e570608f86ef060956a6ad4831f1a8156ee836829122294a8682e82912209492e92592490e264a82925c70f0e2a492aacbc5112b2e4dd660693751cfd565eadc8d70a07f565c6084d8b82fe060481f4c5da65e565405a81eb2b75315662a8d8b0a72317262ac5370a8a3152adfd37f03fe14cc048816904f6167401355bd8c5a5172addc79d05820154ac795a100f600341d7836706f64dfc13d8619083156e688891f3052241a2adbd111048247c2adac12f09d9525e0ee9496ab6714dc5d655b18e525172ad7c1dd02994ad688c92b5240156b6ad68e830a063022ad6c4f709f23042ad5c6ed0e3556a66ba8bc31a82569e08f9590ab4b0df49be55a382be064a078c0f101da0732ad0c04100f5567e22d84e4ab3b044c0c9559b83324e040b0827aab3313fc73c559789fa301aacac1eb2685564e006801500f556463df81dd0a06525aac7d0ff0f3a4d0aac6c1eb2b171f449a1558986fe53baac3c53f07f556160b183710325560e1cd8163039956060b284050a61553ea4a954f004d55fe3e1862d0e5214dc3b1543f83c621fca1f557d85063d1aabdd10720be0a0c8bd557986a255de12b946aaaeb06449775573866e519c1d4557184ae0d44398815d287e55be19b946790de22029a7d34f055d21360f1943e90971cc4a33429584ae0d4414a884b109a4d3444282af0f0a0ea2ab6d34d10fe0eaaab5c09d208553a6a9c816f28de0d2a302c8ff29d1180e30185890c0955a605681d32acf52dcab2d2cf0199558e05e8221058153aea7580cc826f07842a980cf0ffe4b343f388f1026e15b2ab0c45b09d14f762a984f902424f742b6555f80920852aa0c67b2a815576310827aaab71ca43b1552faa5e061aaacc03f00ed555e093830aaaab1084aa9c8b511e155461ba9380aa9f057c0858194aa9715040ee954aaa9b04bc275554b89fe50262b494090ec1552623784baa8bb1ee4a2e5547a7b20b02a9dd53b08b61e8c2975545878e0f1429655438f4a0b02aa0c0c1058154fe12b93672a5a0cdaa9ec1ad019d54ee22d852d09d2101c9645539880e54de0b68530aa6b1edc0e9862d013a4e1a45cc827117154ce9a195318f361e74a92552f904221d2a96c86f10a154aea368760aa53098c87f55278fba23eaa91c217057a0aec3d495228fcb108c21085cf0fca0feaa92c2170582548e0e38310aa43116c980551f8bce01841f8547386d251caa0cc0c1283154763fe8896aa37097c02488498fc62122a8cc7dd111d545e0329515841a17ac1285481a9020eaaa89c03f274a009aa88d4090ad1543e40b8883075554362f183f0a8a31cdca28550ba69a0ab2a84c4b125a1541e0f19436a8df09e413a862328dd133627c81210ada1334a82c8cd11dd540e07e8184aa03236c47654ff87520624a7ec821110d53ee05680cca9f3522c1e854b3815a4e1aa39d47304c20ecc0db81bb296553de46488eb0ad953d63e8935a90bb057c0b092be8fbf047408d82c910ba1f7aa56c155295953ce0af8161004d52b61ad94aca9e3047c0a654ef83d64d8aa76c165033153ae9668828a9d3245c344414f8ada4fc40a754d18cc202ac47588f1269a4b3448e936729a20332a73c79b0f461deaa72c63529c71ff448954e18f961ce43bd54df84ae45eaa6ec6f90f61536e3348420a9b31aec3d854d783ce53563e883b2a9a719a415754d185161a22a67c5f5299b1f7441854cb910e5326479856c8fcb1f9441554c780ae01daa62c62104f9530e3a0834aa983116c29787a309d152fe0558661270d52f61b087bb075152ee0e994b70ccf0d6c33354b981560332a5bc5450f7215aaa39c2610f321e741a581c128e552d6478891d259a23ac9a680ab0cc24cf44a4823d019d52cea3994b18f4a0d2aa57c155295b1cac19b54ab8c3209daa54c5c725a1529e3dd83a90ec652964928880a947085c18881c70c6d528612b8336a93f1184013549d8e6e526e0b29450a847508c34454998c4e1062a4bc56d27e20532a4ac1110329502e3e1940b27f5521e04e9486a8e31f14a38549385760b0433a827aa92316eca47c03d07965236104948b9072225aa44d2cf0ad9521e0558257019a4d9ca42d34d0ffd520e1d3948190320532a3fd2c7062151f605784228def151437b543d8e8614ca485c0fd02951bde0eb809d27f650f447881a9259a0332323c6470b49199e3958155072615143dc81d70aa623ac476886d103a249419b8335030e06243b18761263a021430786a501b618c4485884510b223e412e82c90dee199c47f54338cbe50caa3dc0ab28f30ea4a2180cca8ef1984a385475816a51ce13090fea8e3511ca138688a8df05bc298546d90462542a35c15d0e62) (q (ReplayFast.packedGroup 6 0x57ac7734edf9dbe3d1a772cf47006a3c1a770c14302051fbe2e785f28f430154aac457d9f163d941ce839f25d217741238231045e002c0238f930afa3b947a68f1f299204fc7a5806f0fde4be408187a11eaa3d423d0c4712c0d15f67c98f65073a0e7c2ee822f008e002c9748231048e3bdc3d085bb0b723b7c10188370afa1fc47988ee11e563d1479296371e753b7e7b2827f2c7a3db41418f068afb3d947c9839d073e4ba43d085b91eea16d42dd857d048e3bdc0fa85dd045e005c0238231105e20dc77c8ee91dde3bfc3eb84151dbe021c7794ef98fe259623d0c39d1eca0e7c97482471f263bdc11887a104113bde01c94c91dc11e863d08f931eca0e741cf85dd045e005c00592e9048e590c0e487ab106e204c44a8efb1dd63b847808039079e3bbc7748f2509d63be40a1810308e211e477b8f5b8d6a4e42792c5bf09564b42774c0db01ba3d6c7744efb9eca3e4c7ba839d073e177411780472cba3c923d0cf93073a3d941cf92e904621e84a6482090f4220dc44a89431eea3bec3d08f931eca0e741cf85dd045e011cb2e8f309df71704362839d1eca0e7c7c985dd045e002c77d82ed2c4212dc9684efb8b820e747b2839f03921774117800b2c861eac968849f09da144421b85fa8f433e4c7b2839d073e1774117800b25d208c41238ee1007208244178837106a22ec4098895122a4c1c77785c10f424b44238849f1dee3bec35180dd260a1b5429f84589f270e747b2839f25d208c41238f931e8e16e49fb96791dde59d4a4656799e8e00bc9fb8f930b723d941ce839f25d208c41048837112a250c7bd53f79f263d1c2dc8f65073a0e7c2ee822f008e002c974823127ee1e840178209106e1fc40378f75028e3e0a3d0c39d1eca0e7c97482471df23bac38987a10d8a1e9c20b8efb0eea3bfc3aa8e98acef1d54b1d4f93873a3d941cf85dd045e002cb3b85c12a123e4ab3bcf7b1e8e16ec1ce8f65073e4ba4123967504625236a4683ceaceb00f40188ee49f8b377418f8e3e9ec3166c13e4f5b87360e74b1082dd0d6e3f127aac39d073e4ba412382312c863d547728f1f006204fcb2f87ef25f23d2c08184951ec13d2e06d80dd1e9658847ad56738fda0f42b38c03107a21fb4036566f85460a6430c827cac5358a4956566d908a097ab35c31f064a34fab1ec39b073a0e7c13b963d04e9233e3f8965e904b219441248b5916a233ab34c2f105d20e6c1ce966781ce0b72b32c1212b56598e97a814a9bf70c546fd5661845e01541295601807a5804104565f809601bab2ec039027e08fcae8560190621f74b00565b8096596609f806eacaf021405056558b2608bab29c897107223d2b28c39b073e593e311809504f9593601788f4aa4f549c2fa564ba99a17caa67c5af0482533ab24c61107f15326017802d1e3d219ea648866913f22fc44f54cfa99e23d2b23d32500dd59162ac80af03691f6e44d87da96772cec18c8b3cac870e741cf96418bce0184117563f827e574ab1ec593002a08bab1dc5b504164c849785587810e561c051562b8b7600f4b155639a9fa061ab1bc14700dd58d60439626a9f353e410556338b9e0f7ab18c05707e158be046861107f558b604380a2ac57082cb14c837112a0f3ab13c8370ff6028a367c835122a1b3ab12cd95063e2f52b11c6b50dc958861cd839d2c3f03cc36082dcac3b010c9fb561b840658663fb80a0ac2f4c34419890d0b6a18c2b0ac8570f2d584e6b283171a9158461cd839f2955583e35280db2c1e0b2442f88591026249c08183250da5583e18c83172c1b040c9f086d2ac17538c0515609810a028a3fbc7f7106557de02195f6ac0f170496856058b9e580e02583e4a5f700e408192fb041158062e7937aabff134c9cb55fd89a6176c1f855fb8d5a038422b55f98b8e12ac1ed55f78b8e5422afac915106957ce02192d0abe3171c1ed55ef8b820f6aaf6c6b5274d57ae1ce839f2bd3015411355a789f6569aaf3c3930e5623fa431c86310fd57963e2947983be51e2af1c8890f2d578601e83cb29164ab2aefc1ff03fa0af2a6cc6bf29b10b5e395876281eb0b5c07a86b505d954a601393d92a51577601c8202abb743fc160826504361692aecc80b0205536e05794daabaf1e6c3d4869caaab078405695550ad957560f28198aba700bc11f85b92ba301bcae7d325041157360b787430a5d50263dc9408ab9702c40598026a887510c1d555c982aa1cac19a55c78f9619541bb877aab8b1ee429b856aab7f0e041d955bd83c253eaa57c36304ae52baad4c5450311569e09086ed099d565e0f583aeab1f10e474942ef858a1b141774d1d8a8a3472a4fc23f222934f669e8c72a87716ec1e853319a7a46c275ec1eb1bb30d9c1d74d3da22e09048fe4c73a01a46bc121910490d321a447b4c5da58e009c167830e989b1bbc18f8718972f14fc29e8ebc8f3f075c0ab8539287615a21dad589016a07ac1cc932f00ca563c62e953326860ed41d787b30f361e643ce879f0fa20d3c1be836706f60b041238b97189a31cc7498c131d7637c2639cd3d193e01945d08ebb18e534f60328d3d1c3237645f78ebb863e569a69ec2550e5652bc43689451d76151469e4ebb8ec61d8495087112b7534f629f8e8726fe01cc03881ff2b7e14c41e380f101224afa626c07300e209540ff8c4d1c52) (ReplayFast.packedGroup 6 0x1e74b21482d877e20b2772c5b51dc9230601a88c0a73f4e7cb49566589f65992a94d5df2a51576e9bb95da829f07740a753dd83ba4f7297fc61b25fd0b662d082d8a5c716cc9714ef78b563bda278c53509e15b8e2d896e2ae8716b4a475741806e0f3a379c7b50de556c629b95b0abc316ecaf056018b5a5802addd5bb23f956a60eb95a8aa971ee4aa554e98e8653a2a3bc7c528ed50861ac9420a8f7077ca3d41a189ee068295ed5eb25795c762469730984f175cb8e49c983ae2722611cc23184d5bf629c96fca9ef13dca7b4ef3806a3bcab9fc03904114fae2d693eaad1f07d4b47573d806e0f42b22c3972c892e5e29c8b96ab33140cacc46f786c61bdaa1bc1e1286d50960ec942484bb0a2c12e572d848e5cb2b8bc12b2e2d56d638095b4ae770d74a23531f805e4c7aaafc23d2abd5a562e396949fb700f47ed55c986b65722affc4a32bfd571e39c95c6a97b0754a5e573983d253b2a5bc1d7296d4db61dc936c928307e44a047cf87321f3a48fc1f5123d23763e388dcabdb12a4af6573782c60d32b9ac5ad12855cce2dd849525f10976042860f04b95cc62db83d0ae5f524c13a554d8e025532b96c5bf27715cae2eb85d90f61502e2a2940aab7f079cadf46f389fa1bcab94c6ef06055c9e130969aae4b116cb91c1650a5d5c8602f83ecae3f06fc0dc8194ae3b184c2de85a4ae37177c1f7571980b60732b8bc21d0621527e122949eae2b3a4c73d84ff182515860f280b3039902de2b080b703995c4e0ed814aab6b56d409784a109d5272629c8568938f271c4e485a4966f07540ef81db166d56ae27b95aa9d97238445e4c27984e30bc61384f51d955c461c194ee8ce719cc2d2495b8f8e256ab87c62d0f6e1a22b86c0ad0cbe108ab85c1ef0fa615d2b84c6b70dc95c1eb3d860d08365b5c31857058f3a1e943ba57038e720b341b98349037e0c2ab7ec1572df913c627889592a02159ab80c1d7030d5bfe0f095c4adfb075c0c456fb86320c5c61755ab8f7e56aab7cc6a5059153de3df81dd29ee569ab7bc8bb08ad5bd602a8076a5fb05f4658c03925fa0822657ccaf196123264648934ad1b145cb468ee8ade759f4b78c8a1106d596e016965aa73f12849cf56e784825b9a770c0dd08f23b82b77c4850da55bb6afa8208add700e4081564d84865932b74c7f311455b9e2d7948d807a5232b72c7d9265520b607086ad10595466a8c937aadc71d5436656e189823a0ab6fc8992cf54c7e2d7931eadbb16bc95656db8c3209eab6cc1e30f8e0eac99c93d488a31f5c22888f8adaf19fc21f56d5994614e474856d3801e4b4245cc8b90841522605681e12912033ab68c6190cad5b3e2d7803504155b3612088f4ad97145c7c947e18fc20f32b64c28b2c1254741e956c78ab6157c28856c5809e17541f156c38d4a1b52b60c12103ba13e43dc93f30ad15afe45283d2ad7b183445e88bf1152224c1fd800107a55aee28b87551d195ae6306851707e95ade2e384ab2be5573eae7965ead6b4c3c4494eef893e0f6a265c28b1ddd132604a8623081d107e26584c9083e10749c556b3a94a1d7a618d3e10da930ae187831105a230a610f85a4974b2e946188c290a8a30aa618c5390a7e30c2a69c0af29a55ac6324843e9cab4d0c72a56afad4a15aab56c6490d39235646a888ea69f02bc334934ea747037435193a2ad5721bc19b56a98f8a197c0ef942fa85e0eaab53c7c327f65a96a0e868aad471f141d2542fa85e2212b50d4a50ec15a7e02a807aa73f1ad49cf5353878e4d4ab4ec05707d91d963dc8764a7f31f2c9fc4caf996e14dc657569b8e8605bc1a5569986c20d6c5f64eff8b663bfa355c6ab0e560b2ab4bc1fd04951bce2a985410d961bcc7f6871aab670dcc9ca4ba5974a56cc5d35695894a0f6a9abc0db0d4a040c9ab82ca8be754642f9569381e212849c85691809e084ab47c291123d5a362c18458ad171aa4356833491834bf4986485f9f26230442f568990724c32b43c7370a555a161b9827aad070e341515681853a0a8c1b7827cacff021c0504083877e037c04187d6acf7021cb3d567d8b9e012c1f1567b8c1a0fe2b3cc7390eed557e2e8955eaceb173c2fa5621ac424ab2b2cc7a30f36590e36f8776ac7b1c04ada52db810e183496d83f89fb700d40178fdaac6f099c0b58344a81f503c1e85621915a20c2a1dc03d287557463e083a72b0f3d4438d54ffa97a1f9c43f54f983aa53fa7c9c0e11f2553262dd803d04154fde2dd92f9807a53e27c9c6ad08b13e1eb2289009eff05040374f658b7600f41e74f558c1e18d27a8c889127d2426484889507953d3648a890e905b0b2c430882c9e97076c1d54f458f821c6c49f888907553cee3e083aa9ab30d846ac40898c4e0a6a026c1f7011201340044f3190b20b22795c58b1e3f166c3724f019076084a77fc3d1262218c277dc049046a574277cc07704912f4618c832517a13bae2be8233046a3baa77bc7110da53bce14892ac9ddf183c4d64ee9810e145c1fd4ee78b2a08ba772c2051dbf4c84318457d9dbe15f47a38f650462090c7734edf8afa3b7c7728f470b5e4ab44178837106622643fd890d1dde3b7c7748ee51e8e15f42d78f0708223dfc7c392f10c1a561a777cf8f082e3ba676f8ee51e8e15f42d7820b1dca3d1c2be85af106e22541e78f7a9dcf)))) (q (q (ReplayFast.packedGroup 6 0x30242798c10b13b187413e589b8a72150c7395899aa9a4dd2c4bc5bf306562562e09832b127177c1f5589183da15d2bb7c1b92edd623e72f8c9106b63842c46c0612e35622e096812f2ef162263d484ed2eb20f1c3395887981a0c9474855ad864a39b29bad5ad26e90b66b8b82d88f0759ac3c1588597fa07446475883a07e4dd2c40c1ff053961fe3e087c51d2961f627b8db4b0eb16f4c19585f8f5e1e943d6879d2e5660cc2c5867cb093165cc2457798f5e1e943d6879d30e90ade3d787ad056a0adcbbc53158f5e1eb4c2f9819262961ee005800d0185016e02d83eeb0f3187413c587781220732c3ad39d045d049627b812530c161ce1629334b0e30b34ad9986f837e0c3aaccd5991d2161b600e8116b0d71c4494c586983fe08045609797152d552e39583592a952086192850110415ffe27f85432ffd619e1bf9368b0cb0464189586382ae06d2a96d52d0665618629c815725e55fc61e395cd164556a62a297f12b51617e30e8276b09b23444435759aeb213b253fc38b3099219e18f8866937726ec18f8a7eb0bb28f451c85a4b0b722dc44358598bbe5e1ac2bc01907dd61560fe8248b0a707842b658518b2a166c33e57b186fa4da2410c0fd03b60d842a389471106221c40b88212f61613e08f86ef2cc56136aea816102be4afcba9584b861e0c34095822ab043110446695a6ad270d1cb498348b00705ac13c5759aeb213aa433c1dd30063fb428187bf10cd5f2e3248774a8db151ca3647218e422f34be58d8e8e431c84c108d7eb093167433e482d83f620b2c23c3ef2c79611622095a6b087077437958418c26195ac1fc16306e260f61668348b07707f4100830cb0731e943ce8778af635ec40a55837abce1cac1ad89450ec160d62eb85fcb067175c2fd46778f3a5652339c6770ce560c616a8348b05f1ed4365871ab05b150c07e856727e205226a5c3171a9560ae6ba8bc30a0235aac14c1632b65609610b9824948b1e943d4845d0dba1b0a517c3c707862914b1e8a2eb04f1fd4051582585a20c32bb1c4e909ca04b41f7566b878e0f0c2725613acd6584aa99c201078e1b042d25517aa6624ce10b893290cf219c75d95172ec5608e1bf83b0b0431c84be58bc6936326bc4d885a494ab294c52a85a4949b292c52685a4b03f0b4418753f389fe077407e93f314196076398815d0a3d5d6622e85129b5f07fc0fe97588f074b2427547218a0213f45e4471d8e421e0c38e4da59b4a36bac0dc6cb0ec160660478278b02f06fc27658158e52055ca36c76128da061a6d2cdad0d963692c09c12129056046106824ab01f0d7c1928946aa23544416b5771864a5dc2c03c511300e144ac06c279011e035aa4bc7b9292d602e24f84ecb0130d8462b580788b658f20c5c0fd0315598eb31871ab00b0ce413b58038a0660063df856cafff4fcc2b357fd859a4c2abfdc12f06255fe6277954cafef0df4a6b476583a21ed42a285032a221d92bfacd8f063e351abf9c06504994efe9df856a96af07740ec8b56afe34d242b4406dadd201b2bf7c3672fdb0b7417657eb8f7215042b457e9836e14babf3ce950a0239da05bc1e5016d5f962a283612ed95f8e07b84baafc3085c12557df823e525abeec2cd2b655ca608f9728a85b075c1ab942ca86b1f1ca1a88dcafb71efc43344d18dda1342433c1dd10cd5f663e1856cafaf047c0a557d58f861592433d5c30a06219abbcd77903995f4e17682d3071d5f469778130af9f140c71f57cd8dde0c7c38f57cb89fe140c6c057c98dc617223a4c74911fd5f1e289845b0a215f162ea83e6af8705bc0b3846cac435884b4857c1805e4c7c0259326af7f1fc403657bd825e0c42bddc03d04113c06780882eaf73005c03b5629807a58a2b48c5d52d215ede1b38276af6b0754bd9c361128d236e46d8880a61300d4b2b87f78fee4ab20c6d30907f5062e0c5819f03195ec60d38186af5f0fbc05e82baae9b5e54030974caf5b0d9c13d490992124dea109c5d5009e228410957ab86720e3abd4ce3d1bda0c5c60757a782ce4afabd2c33905d95e8e3e09482af430174116548383b6520abcfc4391c755e760208076af37014c276579983ba56c2619c4391d1d30866108c331d7e13fc76b579782de0d32bcac06104555e4e60797919d2a140c74748638f82076c431578f874e3d4438f4c21af1e30b427e8c20af1f140c2808eb8aef30704bbc82baa07f566481f578d88b612cabc5c6ef023e4e2abc4c7bf03ba140c2b652e380624b8aa2cc4fb28b15dae0f1976aaf0f10ac03083eeaeab0034baa5785809659c2bc1c2df26155e066ba83251ab5218eae18863074d5dfe6c083251abd5df618c8bbcaef700b47fb48a1908222849955779867a0244a495777867a09eabb8c1db2ee15dd618f832719995dce9f9856caee3140cbb5576f838e035abb6d3d526722372bb5c7c729962372bb4c15525e54a76388929caecf03c423757658ff659fabb1c6ef0e3d5d7e018975eaec3015c9c4575f80da1fb63f68942aebb3fb42b6575b816a5d1abacc0b505755d5e15a867caeab005403b5753836e070406b419383ca064aba8c05707dd5d3e35280db05955d3633d971a8be717cc1e7574b88565c6aba4c105000e028aba3c1e501ad5d1606d96f8926b24d438d5693812209e25a3cb4716ba0d6c5b756438f4a) (q (ReplayFast.packedGroup 6 0x47d424c90c0b263474c8e58491217164b6a019019325a3fc2a01d931280643cac98c243046a45b2639cc73293f527c80c82411fe15e168859785221164be9d8848509324722c96c243046e4002c95c6a30da964a69d58abcb24f45948068235220964968008ff104664032c91c5f11d2150a6c7f94291c756486747976b1c7950a63e28ac72852643ac8fccfb1a2251c4620591d8bae4e62c8dd63d0a2164368e793f72229590e36f990c8eef1e943ce87772c86643636d93b6ad5f1f0cb5758eb9a26343c27b8d0a8d0b38ec7488e8f0d0a327aa11cd1319f6344468787c103c6508a342c1d50be21a12c59cd131a1e140c5d954939a26342427e8d0e948b03141188a4508726214c759493322e6434123991b056a187421d98b2b21b29143d2879d08761dd4c4b824aa927291421d949297cf0c645f3590b8b5216cc9365901856a61e2c7bc60d22fd429e853813f22554c9e0179327041163ae52284392fdb6214289544d85225132360c6c12fd9586e04282832c353fae01c8feab1cb16d410454e58c1e0a2c04294e50141636e01c963ab16316cc93c4e0f9c1e323ac42c7a50f3a1b843ba5875ab72644ab1fd01523aa47d488891ab2182012cb1f5851b0a26122a49c7a50f3a524c3ba580bb01632246ad83571c11614695291870502445aa49d89704a52e9e5d39492b09345ec8e08285220d584eb098bc0b03f1f0cb525553aaa6536a707ce0f06ae3582c05d80b06ba0d4c6a7580b989e0d4463d4ddf863e377abbed6132efa2f32bc0c37306955d66289980b0a2149269248291225d5bee18f984e97372e6cc7556018f860774a11559990e6214ca695493b1426212738c7c131b60eaa6aacd5518b20d446414b9b864a2e6a604c25729a513d66048e711cf213d4741548183c6076c6064be9adf663941928be8a07f5e045e14ac783b607545d04a458f3a565421c8655309219e433d8daf016a104cc2880732ea229143d283c70a5600843ce87a90f062af456387790dc2144cc584ac780420dcc1c59493174e085cc858a7f93762b1a522c7a50f3a193cc248daf26ee1b6c3bc86550c9229fc3d498250cf619e4c28975101aa019420984170872565411880c530ea5d640df8531207e38fcc809909148a144a81fc7a50f3a1b6c3bc834f0c92189c32c87a92c0213bc9ba976308ba520481f959931ee30bab00c64930ea1e943ce86db0ef2607c522990923aa58048f84a458a22135c52282df0975607e5d3864930ea1e943ce8779069e189c32c8513303e64248ea9601a396580488857598cf619e4ba882310f520adcbac5481974e0e8c442891d321e520481f976ab0a3612405a84131b5e192421c80c52ea65dbcc3a9850b11b055c29c9700b03f1a14c0f8eb9321a3304767853d235961463d285310cf6193c11887a904a20ad4c46809730a24ddc1e3801309da1e0c28898b1a3b647bc8f2851715a561463d2879d0db61de41b986550cf6184c3d4827b29266234bacd75926ea1444c8d58498c921e7430987af0f4a1eb421a9851309262bc33e8c27273a092a570cae1316226f2c8dd06923e244448c099198b5e4c22c8bd03f2b323032c8ac7c50755644e8e58b73222164462759374b18341b438890709377630419289bab21f1f14344534ba69642fabead7d5283b5074343590d9bfe0c5c616590b95ae1f1ca65d4cb266d64268d591f10e2247d2c83c0e7022d520676b8dff185a629408f97912901641612b82acb20707f41275901b1fa2fe2c7fc7c3284563f62818e3aaa070744a8158fb83c6607e3e3856d26722132640d81f19020d4462b46858f8a1a14c7cd427288935561ae83531aa9607e1ae83531aa530aec1d8c2a985360ec09797bd303e30a2984c283261163de192831917c9600e9dd9803272963d664f8503174163ce6b88503178563c65e180fd1ad563be131829c974f62840ed81d5174d38ae715835506c23202715ce2b06a63312c76c51308be1442c75cc77062e2eaac74c26106de0a6a996d4b7265a52b2c73c88911b96396b7d8e009bb72fd418b8dda8f0713bc3c14ac7958e274abc7d78f05e1638e61b8e07862e381a299c5331c7163860d38334b1bf1b2c27e8541281163761c482a2b1b73d4438e58d98c9a6202c6bc1ff053163560278214b1a7044c0cd468d8a8e1a329a8c7b50a064d42c68c1b90ae962fe3e098be8f071e0c9ba4b4b83b607445a558cf86de0d2ac66c2e705d21b7408b58cb83c615b2c64c6510b49631e492875cb0df19543bd57ed81e611b2be2c37b07615e3e1b797ecac530b34c37834896ff1bbc18c978e96eb03dc1784b738b7658a25a1c04f2f892cee5a18b3b064a0c7c5b94b4396fe2d0c18b8b74b18b1a3cc3a5599a07e56642808e749b9313e46e458c38a0613ec6e34bed81d212ca5cdcb9f06322e6a5f1cbed06322f8ac60c9bb063226d2c5fc7b51cb92b1e5638317152554462a29510ac6f0dbc1669636b17b1b6c16882e8b16710d4c5958bb870e0a8ac5cc267012d5e9e0b597a6b16f1f141d358b58a2646aac59d85f0cfa178412558b18a062b52c57c5990b3e19f2c56c7c1074d62ae6478e0f06b63972711c3531c4562a60748116b14f0d5463d58a58f7e1f0472c578f8f825e3ac51ce3d1d2a0c9460758a183c6075c0ee8b9eb13f5c5c62e4e718a0213ec7384c09980e) (ReplayFast.packedGroup 6 0x168c07a80269e3f170c78f8656b3030924cbfc5dd0bf564ce2ca85fab263198447f592fb25e64ccc9858578b32615a51cca39147a009acbec59500b565ee25e84b50dba11ba342c685239a47ec24c90c2b2f312548e459779cc639e45c08e771c6a34242f896a8b2eb0bc417386b705b965ce2c485930cad65868d79961220947a68f491cf09064312cb8d1cd23ce120c861596f8caa1df2cb6c6150cad6386441887f10ca21b4c708302b2d71e943cc869cb2d30dfccb3c6e10ef9657e1c4877caae703dc9e3419f86a2095c3e28661033e0abc0d181a92ae5067e428934d10de21fc19b819f28896576a6994db116e2152083c5f70bf24d12080c10700060402ca5d58b037618da61ec355187964760be8181216d64661bd9368b2170f0ccae58bf9916382c1ad8e4cb16330fc682835b19d962ae1aa8cc89c5738acc55563f856a58fac52c7c30f72397ac42cd250a7e311ac12d06d05064612c11c5b32e8155c60f19570834314d40d057578c3a5d5a8aec5bb22b9607e31398b0afdb1efcc5f57818e725e025a5c1d916955ef63de98a4af371cdc29857958f9a608aba6c6fb30495ca618f9728a8fb19a4a3e571d80625c72779c5b51de5560639b9456aa771c04bde54238bce5e5282bc73f2b0111461df8450883f156420f48b98ab222e23efd5452a751eb608f87de887b10f41c487a50f3a1eb43bd4a4580ae5e6a3d6c655087b291421e85d72fda508a21ed0572b1210f452287a92b2664643d6804100f6015402b92dd271e10e43c191aa8f5b291421e959320ae1eb4ac48747018a1ea421c9885322e47cc8d591cb20d2642c9c7803729ca61c4ba69180a0af10e482b57ed8dbe1802ba6c61d04f556dec0f97d8a8471e943ce87ad0ee945b68b682332229415e3d697ec92ab1784ba647ad88722554522843d2b121a4406a991d0c26189c3d495930f5a415c9c797bd30e24b74188937504f600fc0df995f222246040ca90230502652a82bd38f0cb21784ba6954d26ea56dca1147ad8f4a1eb43ce91ab220a46bc9ba98b3046e459495e85e12e9a55324aac439148a647482b843d2b122552cb2c2e70ee60bb24aac6130f5264649c789550a225ef498582d10bc2193c2d2591d8d1e6472cb1ce8f1d1214e46505057887a29143d490570b8a01041ed807b0872127c02b805332b713b42885057948a10f4ac99105235e41748d185af006a656c82b8897320220e48bc82830415658611b9164b2bf657c120823b21e9657e8a8823322e965762ef85a4a91746c48d1905d220a16cccad948b2619656e1e78f65006e4112cacc7bf0ad1415e8d7910522ca415c8d15953b2121c4c38a91fea577003c00b807aa5734ae4b0092bb050641bac9ac05700f564bec98848d091e4322521c5a51362293427c8a42a0af08dc9a54e0fa54a383c823828520ad383e1488e0eb233004400c807aa32764648c956e5829a20641d1563f80aa64d2a7ac1bf0a5d52362a4889191c222429d8d6e511194d2e2dd948c813f05f40828007013d3806c97934b276119b633691be8d0b1a14864849321711a1624b849523a519b6883823722cd10f652287a90d0a1a443498e01087a53d4bb7866d06224e3c8d591af201a459411e98b28cdb1ea4338866d03fa5d34c8f93d70eee5534c25964326ea0b7cb1f54f586fe53d2700c685087a1a1434897ec985f0c8c6174ce78632339a6f1cde3062a0c8c700591f8bc208a2a0fc261319d45ce3e1941f0d111a168b983890f4a1e74342877aa64f33ec9938d12b21f643cc8a57ff859a4eeababc5e12ead5e1e80691af047a45928b9c43922e629143018c72a2e729146698a452b121a1432c8cfb1a22344c68781e322e64a84993c325176545ce88b906f051a655282cc28d20b143de2d7804b264d40be6688cdb06323332811ccd1175e0c9466d5007a00e44c48178ffca00f408c8178233200d408e811823522e540be11f823921ed40168179005046e3fe2b00d2b9050a4aeaa14cccd19b22ebc75d8cdaa1f7075c07e97fe9c1f0a2c14990fa8d0b10e43428e0f32b2645a707ca45323a50a4313865923e240548d582451c1d1a161c5834f2b122914c8e86270cb2647c342992d0f3a50a4c4887a90bc25e1cbb799108d0b1e74a1498912b122914c8e86270d0a654a707cd0f1a222eccc599600990332047075423b166508acacc6e13071655e67d8cd306ba3102a14c43928516556c879444a8532914c8e9589285213bc31399529bc7396c18e8de2b29719645db8ba73295349e6808ce90632348a5dbcd271a060c945db59538cb264b4a11594f89260f42a14c4ef329e1a1652285e12ede5d4cac486130c4e1e943d6879d0cb21ea41a7838b323e10e421a867d2606073c342942932a338f41918e94b29f1e943ce84390ef264863708512a8531964a1499208d0b1964c7f8684b21f509cc875649811a5922ca6cd551ac53f4e1408fd2b297652cc7f8c46b29763fca388d00b293410c84e994782fa444aca2c49327ed650e8a490a9090a456aca0c1ff05354c9699282029a7f0c8c18e8d3eb27f08fc800593da7ee4042c9dc2f1320e0ba2c9cc5b9240164de11c90f2a2bb16cc2d6915ca4ef16bc2da85bb24ed64d62f0822aa6bf128cc54523bb1520bb2914d35f0b7216ec8e95221a4421264241923aa44348a42429220b267))) (q (ReplayFast.packedGroup 6 0x140c08f831f2b5d3b0632986430b493ae69bb85a50c3243fa727c387033532ce6598e4f1d725f94760588f8c261864a204675b11e19d464183611c5d19d61a998aa84e309c433a9440b4ef099414d5277891e52428aec6b508d9450693b915d228216a489f5a7587024df2d39d1510e22455294ed29d253559e63e69678b4e309e413a8621069169a630c9a68b4bf166cd2f5709ae120b9ad37c03b079d69b601b9a6b8b5a17442f95133a25e1c3c8994ce99a020c646745a69adb609dc04782c0b4cf02d41605a6583ae14e42b5580183c2600245ac6ed09f6048432f80ad084222d4267495392a6445c146906eb4c7334c5b0806b17855fee38097faaa335464b9a5a61a40241c41459188b4bf0994962444f828e597a1dfc04b077e1f643eb844f2c09697621299ceadd35ba4b2f5a5b8b2a16342fd5a5991761162467c8cf106d618e20d967ca5b302b40ea83910ab26454b54888730c6221448e8887116e201c3e281df335a197c05685a908420334306809d013218d496c83fa904b047c4129728b4af0d4ca235a55862e643ad29c15506b60622a32c00d28c953c618b94f0af83090cbe05a5189265cf2108c85903ee1a9406d88f90fae0844b7c54dd8abe5372d27c5950b1a1802d26d4d905b9692e0aa83329f3b079c7ce560d8d460374b06416982d211842965199a2f2466419691a0b3bf091cc6282c0ae4f0dbcb9340d1807e677a065c0cb03460342cd0c7bd1106221449b891d33421c7ad24c395023e209a462c6c90c561d7224ec569093a231447655018f76055c29f94f88a4315aca808520aadf0d4ca2381552add04963df8124b48f08e411e871eb0631f441d8473d8e7a60c21c1c38333a56916cb99398ace316b4b38541da83a4feac3bc275011e61dad21c233046a4032c9fd93f22c9690633096a58f865a94cd254d18f865344cd2548783a6521aa87c1db2a1d0b2607082c8b47f16bc10257d1afa20732bbec5990b2217eab09d77d2c2517f62cc85910bf968f62c9858b0bf568eeaa694232a7568e6167830ab46f4edc34e5a35884a5d82d19c5b51dbe3bcabb2d765106d5df61d0977c9683076c0ef8b40b2570c541079164b23b647481b817f20bd5bb625d850aa7c71204b9e93e3325548362dc96ed325543463518458a19b483486884812199483624c8483241953362d78243263e5334b3a4f019e024ab2d18c7d10d3968bea1180c1339d68b62a281d7281168aecd293393229256629d8958b45306e49a15a2785c24c2ad12c5db07d5688e35a84a50dc91be60b686f89f3b0e04a6a4f2f9f423e7424a8f2eaec76854bb18530a94b1d84a5298ac881368542d284090a615c8e35986b52e4568860b787430691687e4a89a1d91120ea2d00c3610d193d462ed96308e333d4438c552b88e2144a346c5472a561a32bb1c3c50b86680237cc169004d118ed0a8463080a1692231c4630df25d8a202c4050a5553f6a7e83a6b43700fcc545a19838e13b2d0bc5db09d950f60b7943cb42b1cec39f85a4af971f24be55a1390723bcad08c5550aa63a1ad07c66f30653a762ac85550aa63aa42838e9cb41b00440118116b0db0034c365a0b8bb21be42d25a098086129c9685a0789263f1ad02c17d1156680e471854ab403185c2d259ff806e67ac45283ce87fb15642aa808d0c220ff2cfec5570aa6389c6c283591d9967ee00b8116b3f35bc4b194e7d8aaa155c26999f907fe39f2cfcc5590aae3992cf5c5590aaa67aacfbc5550aa667c2cfac231269567ce2aa85570d46114a765c5550aae1a8c23e99f31d96114acf9c5550aa61d5423e8548b3e31d542a459ef8ab2155430683f4ac6715642ab9632b3db0904b9f59eb810e0fdacf4c17d33c6679e765854ab3cb05f42a559e38aaa155c06e8454b3c30fdc44c88deb3bf03a401359dd8fb25812cedc5530ab239a2cecc1b909cd675e02583e0b3ab11c49fb408b908a022c12f81590fad0b2635682c8b3a71f341d8543788f64fda1fdc60d07f550d62a28361286d191e0f194348c7b18f432359cf80c2673ace8c38b0ef94aae955822eb39f179c1f759cd8dfa13aaaaec33f2ab966fecdf82bcb397164c2c58600b39331040358ba0aa5f0554a9794acb38f005405c822d0c6d1ae635e86b90f61671637c87b10d7a13b2ce1c47d227167062409148b37f02e413d59bda712176c02d80610c6d66ee2ee822ca5831ed439594ad25821d82cdcc6b30d621ec2cdbc1d306c602740c459b58e5214ec3ae59b383be0d7c1d45417815e505acd8c361311966be334820f1291532e3e381e3299563262de85fa8c831904c6459ad8cbe1a22a21c1df288566ae37684fb0e3d66a60ef806b2887510c06759a782421bb43e083ab1106205c46689372e26569c242871a89a3048427d84d090332064c8a59a58f86614a205c40b085d668e3de985311de23c449b891d0e2e66863c7868ab33f0c9499b5961821e066a8b6d1f523f6121c8e9423bb2c245b4120823b21e566761f598933337178c3d85999ae5617eaccbd9810c0556fe2ee82488fa71f4cadf59958cbe19846d85993a35a46c43aa91b2b323547c160867b3125663eaef802727b20154160598d8022006403c598b83be6552cc4c3c507821062cc3c1df075166163308689109e0ac2b0ac559072e19a4b0a82b0b307510c06640f58b42) (q (ReplayFast.packedGroup 6 0x4d440b18aa904ae09e48584b29938a0f0c1e39665309e2c2e586963d15192c264e290e106fa64a242fd8c711d91aae1a7819a85970f0452485371616439a070c6c50ac611c41e382cb095e2c241a782e116523f6487790cf01c22cb4394885f0d552cb64e29a2d281207744d44b298f7227141e183c5078e551429581bf0f461c8c276830f345a27cc4f089a914020484376831f03ba598a584c7b90ac60f0c1e283c71612436c86c8f2d21ba43842a29aa91352551429581dd02a206fc0e087a30e461e94276842f13e6107c4f74b098ac62c247ec90c296174fdc8544b09878a0f1ca1e95450a5606dc3cc8b0b06aa2c22585c9e506c22c261d98abc938f0d8c1ac89e48597158c4e283c5078e573c1658b0b05c60b9490792050a8a6aa41ac943d13c927161e083c3078a0f1c27789c72c7a59ac273879b0f4606e42ba852b16122ca44e284b3096a2cb437082e51fb24394d6a921b244a0ecc89685bb157a0d7c97c50e59612275c2818b34965b0f1c27783c116122ca4bc589c496535eec584c4ef07860f1c4e384e7037259ac3cd85750782273c5948501161212cc87286e1165944969b28abca1cb0f1c1e084ef138e0f0c27381b92cd61e6c2ba89cf1652140458484b3096a0b8c07b86c5078a1e8c29581bf0e8e1ed4d598fd913f60b940e8834930292c5632f9954938f13bc2d0858f0b3a165cd7989c721ca6acc58a85011601439627793d735e62c3cb858abd0b3a165c2c785a1138e0f041e283c713e64aa423884b3096a2c5437082e505c60c9458b836124264854901921b224a439490b52a9b5e627cc2ce85970b1e16844e380250782004c1e38b01022e03f495490e708e6438ad79c9bf09f62b8ad78d10516e6468abddc4ff2f756bbe3ae9aed8e561ca45545aeb87220e5c4b58a6ab5d32c6ca1e8aacb5cf09e495c5ae585460a741b4827cb5c71f143455ae18cbe1984d6fcaf7251e29aa584cb0916096b5e0568992af7713f44e956cbb2322af2b36d369157958e69478a64938b2c244e254f9959a4a3c530540fac72661a9ebcad109f226fa89dc7290f761d82308c087006a16ec141861107a259b444650fda8ce5722876c09d29f143aeae786ada22246041419068838b07143d842cba7ae573c13f80210b3a0f041e283c721d645148a3914f01c21ab428b913b08b2230c45e886111520b2cb17832b04f643f2875d0eb078e47bc23d91e4a1d747bcd6b83c723ca439601e85bb281d2c2e1e083c5078e439425a90eb21da43c428b847b1615503ea0796ca915b16ecbdd485b85ea0b2442d88ad31a9583e019960eb5bb19342ff5adb914a59ead6cc16306896b5e1e291dab5ab0ecc53f4b0b878a0f1c58192992a8a6a6c2958b0b036e1e642ba9aa6b5a71ee4c3059dda96a048aae7d3d72c5644429ebc3c123953cc601785b51dbe4ab250ac96b14c1111ecee888c888b444480a83c10786285411891cb0062475402583c723ca16ec8d582492cba43049eb82f32c7a2b4422291f509025242222c3c1239616ec1e391e5292208241718445088e20bc798919ea7af006c2cb8a83045e25ac18b95ce942b28548d5823922d64f5c4b58321137d6b462d98942b59f16ec9565acd878a0f1c3cc87cd0a562c8a3f6c7ed00dd63562ea98d4b59758f458a5ac9952a58f458b56018c4e58027ecdaa91fb22812d63c43d288125ae4b583b5157920263de80ad0cbe17c44045ac5ab4a2782d61d5a515796b062ac89c2b57f272ca1e89b8b57b0f141e38a9b287a2b4ad5dd79515795046a0896fc951f2a3cb1e8b0e932f18b416b498192021bbc37689812c7a265ad5cc1b7076525ae4c58abd2b4a25aad5bdab716521f0c5985ab78f7a1efc5925ab5a57228e2d59c3c1078e5e2e08984b4aad30764bc5496b92d62af27eccfd916592cce4f0963d13e525ae4f59ab333124a3c4b593ff0c9a009400d802100262bac51c8acd15ae0274ab4496bb5666624313928f0b1e167432b947306f609fc0e99369356e25ac5998b2d155a6aa41ad91bc96676ad454f8aff15e60d6cad8496b876e2ccc4b58ab129762c92d5bc3c5078e551429581b70f320ecad5ac65f22e615147ecc53916453f4e7ec8fd31fa16ace1bf99890c924a3c9b4843eb563197cc7f5aaf8cce52dad56d7950cad6aae8bb905b0506440ac0acb1b155a0d6cc0a5aa9b55214fc2a28b1ab55327ec29b89f6b54f6a9c2a3854516096a9e4f8854113f56a9608984bab5470b341745aa18dc212cad4fc35b05ad4a661e283c72d0d4a3e33d83c3078a03042175195a51e49ac24092988eff46543bf9158a32b0a041479194b53b095cd4c5a9b82ca5512d4cd5bd290a534aad9d5b30e720b8c3bc4b098a062c22d4bc3c3078e047c0909a949087030442153e38b6e4f8ad4aca892c7a2c02d49d46726691af635e846691931bb419295a711921c6a9a8c1e706fa065a434c1dd26a221a4b945a9186f660c2bd2d7a505e15f3ebe78bf8b51f68bc87f5a8d864e0c8c6015a8b86aa637ad44ccf51a02349462394ad350f519cbda571baa825c6c1605a858f62148cd4152278b863ae2897d12f27ee489ad41c6b908d961ee216987ab17305acc5c5a81a572334ad3fc1d70a724efad3ec389053d51762a281d728b95d46cb984352ea169ee310833f04f969e61b782a28c27184c30a87b0b157) (ReplayFast.packedGroup 6 0x6a8c546444b86b64f120c2c9c50a8a1ee40eb856911da20741e083c5078e12ecaa2852b01ee05440db87991612061a0bac9c50a8a1ee40eb856911da20741e083c5078e5f941928b1f287a2ad4ab984ba829327142a287b903ae15a447b8889029252f455e414982ae27142a287b903ae15a4476881d074225ac0a4834f06ce0dec0ba99b70efd05d62a287b9138a075c2b4872902ae0e844b588f30aa6112c0c2897b02ea10ec528444b8a8a1ee44e281d70ad223b449287290ec6055cad488eb10da55fc14594ad130a10ec558414996ea0522165c3c3078e2a1cb1e8af0830b0e844b58a77072e061405780ab15f610d44d14185938a075c2b488f70aa60f0c1e392f334920484d658a92829327142a287b903ae15a4476881d0b42163c2ce83b70b2e66c4c46896b157a0d3c1b1835b029225b453b8a55156a565c4d199dd35222cc20a4c9c50a8a1ee40eb856911de205c0a48a83023e0c7c0a541498f7215140ab89c503ae15a4476881d336225acc4683630e522af41a782cb0efe061404d88eb11b24dc4043835b0a3e249447788cd102e0edc1e183c705e658f4d48893d02421344225844d0292019c06392f3072e1e544b18a712d4e45cc3f188c50b9e1834415493d876e259c5528b1333ba29623bfc9c503ae15a447b855314560e5c05592f33492048451742cb8596565cc1889a0859727143dc856911e6154c1e183c72b2e25f41cb8661130105d651583970cc2240437686ef145d04d607083c1078e04d4d5289a8826b03841e083c7026a6a945004135826a205c4779788826b03841e083c3078e04d4b1e8175354a0b2a3b2c15b28190b2e2b189c513e60484ad780650a2211120bac3c3078e58f40ee8aeb0b1e00842ce8325064e25ac55e95a513be05d44ba95950fa2565c4ff836706f6279413e89dd0cae095c316918682eb277c5948563138a00842ce817506ce09f428890ea82eb25743dc8553138a0edcc1889ff0cc25344cd2812311d6579c4f24135826a0c7cd628a7e826b07741e083c70976271407b81130296047c4f040e18d8a03844eb8b35026a5e24477893702ea0c94d61413581c22cd44eb86c5140a1efc0ee8553138a0f0c1e3813512d62af453c8397059624f40ba831f152a58f458b81212f1223ac3b29861014e02ac05789a715fe4ac4aca4765872e2c8cd6695452b2a05444d380ab0fcd0b2e479978882eb1efc4e283c3078e05d209ac7bf03ba27141e183c7064a04d40bac71b2b561bbcd644135938a24f449f88f3111227241d397f106a62ae2070c6c5138a1ee416580e112d604d40ba89a916520c9438d893d11e6632a0bac9c5078a0f1c1b097e50a8a2cb419287230e5214ac4e54135878a0f1c50083610a8a2cb439187290a562c7a070c0e105961ee43628563138a0f141e389ef0a563f6409a8abd31424f5447788ed11ee24dc492888902ea280458f8361227505d64e2817513522ca4192871a82eb0d84bd9913b064a272a09ac3c7078a14ac23887b90d8a154c4e28765069e1dfc3cd87d1026a274c4e589a91366274439489c906b60e5c33088eb11fe1bb43778a9f136904d63e8834f078e0f1429583c10f72154c4e281dd0ad223ac476892514660d6c0ba8135163e1ca4a4c875c826b27140ee856911de24dc3cd81352b561c6c3778a83153f0f0c1e3963d2c522a9252cc3c3078e2964b1e8a66826b1e6c18f8135153e296cb148a58953f1e6c4e2839725e6029c05792b1153e58a45434a339402277c4fb89ff16520e5c39499308eff1dfc51997c513b928ce3bf86c50eca0d3c010859d06b65f141d98279146606dc1a549ef8f721b142b189c50e461e644f795451fb22cb41a78b33139626a44d989c903ae0d840bd88f1157a4b349ad94b912e12cce3628723165a0d3c3cc87b90aa627140ee856911de23ac4768937124a1d743138b3306c20ec455e4b338f4a1c8c4e28a0113be0e5c594871b11fe1c5c19286610bd62af4d1889fe96530f0c1e386ed0dde2cca4f7c7a50e461e8c3dc855307860f141e38151037e0704276842f165215144d48a0113be27cc4f781dd072e048437689c696530f0c3d183c7037e13b40db87990e461b144e28b2d16122af49ea836111de26a450089f3126e0c94ad54b09869e0eca3bfc6c50efe1ee42b18553138a0f0c1e283c70a8a6aa44d48a01287a551429581dd13ca05440df81c10f461c8c3d28393085e13b44f789f302421bb44e389df12d6603c1929586938f19a47c3477f84fe1ee44e280210b3a0f141e38b0912d62af413c876506c61dfc4e389a90c4e50f40ee89f70ad21ca442f476587820f141e38b2d0e461cac39487250a562aa458f89f713960d9c3b280f9249a494c92a96bd08b12c264e283c5078e078c1af93d5281223b447b87230e522494444852b1e5a272a165c0e10d8a03dcd4d82cb0a6e2ca458f89cb21520d7cbb842cb81ee27141658a3d16124f54854cabd06fa066a584da9b0f7223b447b892511122c240ee8f2d157a0df49a8816335de18b4d76876106b2535c5584f2d86be603c89d8b1e96136a6c4e587290ec20d641af89b9157a1aae0b19350859703dc72740e188e20384d4d81130d562c2459490e1070e0b2a594da9b0a6e393c5244b09b5361ee436280210b3a09fc5848537163e272c0ee8b29064a25ac55e8a6906fa))))) (q (q (q (ReplayFast.packedGroup 6 0x637c3b081e3128a25ac43694a114b1084607089c50a12573a0d0cae30342062457186cb01c2271428689cb2a96573a0d8c439133506261658aea830b0b2c57580e1030a151c567418592d203840c281d703a62c1421c8992830b06140d89ac112d20384576852115c61ed41088a6512d6062432f86630cca1b24070896912d625941ad8ae30f6a1cac0aa89c5076e23dc4a885690ec24c74d4f8b050d8e23f421c890d132643b431846c986b668720c4c35b0f6a1cac0aa83930f2e60dc411888910ee1b240c4844b2f6a583cae442118e560e4c1e083c50cd2240c4929499353d06c60c289690a420d6c57187b50e5605541c980e1076e4a3c21a843314ca264c58381d3015619844d081b10f2e60dc411885710ee1b240c4844b26ce0ac4ae480850066036412d82112bb106164b4852106b62b8c3da872b02aa0e4c07081d1352e0614532899f15da268421a80ab132526864e292f308622c124cfc559138d06160709a9703a22b8c4e2928f12d62bb4192976d030a15645828887036a10e4d6b496982e616842c780e105961b9401283c100260f1c08b8e0085974a64165843912d2266e07089c50036004c287844492d30b2c1c98ad30e6225a421b815d0aaa2b8c1e183c72c7a26fc56f898b15061ef432f80ad2ad1263e2188acc92d32b3421882ca92cf0c94397c1db3229148657180e107860f1c290472d81c2144a224c8f1259a52e2165c449059513c60708ace88931924cc442cb95be6adc3a3839315c603844e283b705962c0c4b48b1b1302154c2248af3251e10d4534899b0cc20784cd2895d348223acc7f85ed0bde23fc396872f262d11262a98981072627141e183c70cbe112447f872d0e5e13c44fb81d702aa283447b896712d629a405789cb27ba69245854967938a4f2a375c65531b913c632f89690e8e44944e298cb11ee2224478891d03c60edc1d498ff0d160d442f685ef262d11264e288eb141a632c89289f685972b5cd5b8ae301c22714224898b086a13c432f866115da298c0d0853512d60b2c18c96d889e303842788ace8a431bb43779a9489e36adc398855507262b8c4e283c3078e068429a856511d623fc3778a832c7a2b42224c15d0e6215541c98ae301c227140f099a511d6112437684f10a4111264e299a511d6155457180e107860f1c2248b012c7a2a24377852191fe197c330963915d911264e299a511d623640f085550e8e14d4290851f0892263c4b386eb0dde23fc32f866115e24a3c53346eb938a6694478891d11d607841db89a111fe1a24b5386eb0c1a17bc3859317345625744b58a58931f2714cd288f711d607841e183c7131e268447f86e709da046441380ab015a267a4d0c65f0cc2267e165928f14b1263e4e299a511d6078437788ff0cc229844b583193455261618c933693030f0c1e386ed0dde2c2a4bad2e72ce905d621e9a6681c32b8c0ba8ad701c226fcbc488ef126e0f0c1e3963d0f7e27141e08a83023e0c7c4ba80f70dde1c6c36284ba92f70dfc3bc497583ba5dca070c17501c20f041e38511354105d60ba80e10f962b441e183c70a0e67642ba417582ea26fa2cbc7bf139105d6070817525322b4a0bac98112f603842cb8817110605d44c789850f823d2a0bac97502ea1f0419283aa82eb04842ab81748b2f2604070812112f6155c4d189a102eb25ac55e837f26d20dfc3e689750b42163c010859d0b2e27ecd75899f14d6055c0ba882910a65f149b1983104f229340db8b252f024d9c12b8aac93431b844e283c1078e0c944d049a3938a0384370812107820f1c4c7898513435f8cb894985930a03824c0c0e10dc212fc2b185111301263e1928985ab122af24c0c3c1078e12ca4bed3f132b1111603b844492f703841e083c70dc26a924bac1d103b225d24b6c36b35b1258e8bc9105050a46c24aec1e129a124f61e283c711fe579c3949ae8905745e4882828320b91aae0f09404889b1ee4cd9933930a510861b782cd05cd05261e183c70dda1bbc54740e181c2052456b4259841a505a0a4c439029227ac4e2801b002601dc222850715d610dc22683c1078e6a6c0898259097610844df81d90862263a226c7b70f6a2cc2210da9b04b20f0c1e2882b084207042268659085e2b32226da9b04b211344c580ab29f11136d4d882b0d5623442268ae30dda2b42210c6c503d2065c210834f070e2204492875f08622be43168a408d570e441c9839712d62af43558a5a91a3155c2aa8b0c90571ca4569444db53609640f488ff10fe10840a8938b0862270c0908af088434d440cb8abd069e0ea212cc559137e2b8c56f8ad113162b4c09087b50dda197c05681d90e520964480938b11a222dcad3851d084109661c883971429052657580e102922b5a0c2c3252f6905d605680ab35bd05261e083c50292106421884370c4e5b2c0ea8361159a2c5456f41498b1e1674cc484370cad04d61e283c7357d03864df8aeb026a03840a4817512d62af44e285450f72075c2b488eb10da05cc2a983b7030a2c7c4b48a69072e113407b80fb10566bb4554835b2b9252b40aa94af165a1a9412c8a490f5a0dec3f395970156266a415c36710562a3443488c5858a0baa415c3670eff0b34175444d938a15143dc81d70ad223b440e88ef102e0f0c1e3844b155211340a596c1023e2c2a226c367063e) (q (ReplayFast.packedGroup 6 0x53b450d495f8e5607fc1ad80892815048e4af898f040207cc0ff896d024652dc4ec4345a6d2271c4c785910b3e07fc1a2865730a2281c52b8979149e1ee40f094b5296e4df44ed4345868a2624508806b13790d165738011003201e410081ff1316272c4e68fd3139e0d140db94d4939f278c04e8982939b08040ff896d0022006403c8a991397263c0ff835904ae402a4e3cb2b13962734525896b138d273610081ff06c60d644e649c7943a006400880750bfb17f44e349cd955625b44fc49cb933a00640fe8011139a272c03a9002939726744e680190022272c03a8ff4939b287403589cc9397287400c8011046608d403a901e939317c434549c783fa64b24e2c4c51329270e32b92b8937f0c2c51642fd86620bec17e938a937713f4bf549b98dce0c4a4dac0ad288526ce4c3898306a625ca4d4c5452a0d269e10081ff2e6d268e4d189db06a628c24d1c35106ba278a4d0ca3515920d6454b499f864617c41e1499b83be2c524cbc355330d264e19099a8931f297c4c2c1fd03fe36bc99d801903fa004403b89850b2207f42cc82490bfd262e2d185910b3e1664c2e4985b25a0934508498183fe55ea4b8c627310125ae326994092d30e1cc6b4965840207fc1bb93ba92b314fc89d494f871207fc4a5c65505352516186830b0f3668a249ec6e126ca683247dc7b7132d110e0b7844291bb08040ff837327751cb62f8872c91a307a40ca48778f461e6c1b39ab90691208e1c382f090331bbc08f881710ca24dc0a597290e361fb607b82ee8ec7177412393a08ebb134ca8f472d83c61c9e32f83c28d9308f412190f48ccb1a4434c99b88b433a4c64f853f1d0d167624a8483246d165e2dd85ad2229163e02080788ad31eecb5083a48a43123423b92668a1b1224243847324d113c629e85470a863b4a267d91d27a511160eb81d503a62df2221c20103fe1d0c1a6441d83aa074c4c343c78a8a1d8a1e2c13f028640521e1c7c5285d0f060ed88192e250e9e0f094be865b22141d142cb848e17fa0d8c42f087d04d633081348343027412b905482bb690cc9f4135841a0ac2070c39102ae53fa012c37103ca4e02010c7b90ad1006e01887ec8027006c00989eb004210ec56f4021938a2b8c0108ad702ba6af42cb88f7111204d407083c3078e0094ae78a3d0a125c44b1e8abd130a2a0a012c9c515c6008456b815d357a165c47b8889026a5cecd5d401b802604d40ae93851535004e01080e1138a006c0098513088900864df8439026a05745718025003600841e08013078a262c54d84372b8e263c0ec814915be28e432f80ad13d61ef420c809d0c4e4e1a0a4c7390f960de4c1481e902c61de41718196826b2bac09a84f10a760b2a09ac32d074e16842c780e10dca13c457186cb026a3f340d084cf029210743da855907860f1c3b0894511fe1bbc0d8963d150505261e19280826b13c457186cb0f6a04d4267855902ba27141e283c7155a6bac0a4943d16361ca43b0894b128a24dc49e982f0cd229ac4b58325139d0cb609a8ad7069e59b419684f115c61b2c2d0858f01c21b941d089bb248d0cb62788ae30d960f0c1e3963d09e216842c780e10dca05741e3832d252504d65758135074f1ca4165c15d357904d657189c515d613c42a082cb0f7e0e9c1e183c7026a58f447689250ac616842c780e10dca1d843ae850908850846393872511f504d657184f115d6057409a8a7d042226e209ac9c515c613c45758541059623bc49b88f30f7e133c2ac815d0a1a0e543778211305e0c644b5852112021ca409a45218cd226ca286c3c7078a50f454685a10b1e038437283a715c61efc57584f1138a150416588ed124a66d439487610886158c28943a795c60e9c27844cf89e22b8c1d3898f15ae13c40ae8ae3138a1efc5758541099e0b2c4768925336a6af2267c15d357a271457184f10a820b2c47689250f7e263c2d0858f01c21b9439487610e5a110e4e295cf051e45521dbc443099e069ca0642118dde08421d3c6cb15d50cb6568844335790b2e3df856483430f1494641898dde0c6438d41858f461de20aec0e1159e05740c2843907860f1c0d8963d35362b8c0c481a127fe2af20d0c72b07420d544dd81a103be076c4b841a18d961ed44e283a7294a220c29d8937130260ba0c2c18513d505760ae818515c606244fd80e113e206844b580210656167413e86cb0b42163c16586e5004a0f0400983c7065a46448c68483022e42ca196c18515c606244fd80e113e206844b589df0d966a9c39585a10b1e0b2c372832b138a00941e0801307860f1c12b95cf022e1434596963d065a0b74866920a82bb2b5c0708acf35362b8c0c487b50e5616842c780e105961b9419589c5004a00842ce86cb0a8206840ae896b05ba09f49089197065a1d841db894e84230c7cc2141a18e56078cd45415d95c606243da872b072603844e283c3078e58f446881a10a422c14581815d04222bb41db8875110e24043348a6512d60d5446e8323066e285c12a9522876f23cc2b24211938a4a3c21a843314ca264c58399a50cc24f7a0d0c3c3078e58f44688ae303121ed439585a10b1e038416586e507260f1436581a1161e052458d8959088621f4942927b12021074d708af708662c920d0c18915c61b2c1e183c72c7a0bcc3da872b03422c340ae821106b2) (ReplayFast.packedGroup 6 0x576a52ac01318b9294e009954e94a3004c9bb4a4d8026544a524c0132545290e00993b69483004c9894a3d80264b12402c013100928ce0099344945f004c9634a2b80264b2250fc013257d009e00980268b4b004c2d247f98eaa18ca052c0a50eaa1fe43fe891512261b5450dc5831359285e0448965071a278a50ac08906f6261a502c37f14ad275604489b1071227524d8c5a30b22167c2cc89b09403076cb7241c5838607124dec1d713791eb627f87ac932f1eec4cb495986c2256247dc35911f51cb6191872c8a43122429049ff8cc26b8a4fec037079927ee1b0950093ef1cdc3ba49af83c668aa15bc2b7135d0b662d182d8934711744d149f3807a6b3a4f8c7c7319527be7758f4693d716dcd2849e58b5e67b24f0c1e31681277e0ef9914824f049cd1c49dd8f8e62924ebc3732ffd271e00982a5131e4f6204fc033013d26fe0eb93be937b1ee4a8847ad83a260b20fdc1fb0f5926e601a961a93670e845cd49af8c3a4c5216cc6fb05b1268e2ca984693130c94bd149818d6a4e7a49ec24321ed218e18b886284730574879910504723fc2427c11303291e161be8a348bfb004c10081fd2ff6168c2c8859f0b32290a198c64925710bf62d9862e852b43e48b1823500f24022044c089052a1f243249341003e167c17e8433081d0bf614a80890c921e1214ac9e50bfa0a544c783970b4616442cf859905fa0cc4c6b884f127a28d45278a2d0cc21f144c08a4b0aa6213443f95d502ca291c39888ff0dde29524c0c43905f9213e10081fd052a4acc1854331938e0bf614a808926ca07fc42782fc865f46e423d91b485fb17f44de893d13ca263c1cb820103fa07fc4bc8a4f146a02ac33081df0f8a51148bd91671eee21fc19783310fce0bf447f8119137228b249ec9e50bfa263c0ff94de8bfb635c2fe898a8f0b0a54044819b0b2200443be9509083117f64f2898f04ae07fc2fe828d20a917f60ff90f8850341541409042874f1f0c1d342fb83fa08ea153c5032f120c7c40c88ee852b0a9c14a98d71302276a153c20103fe02249dd8295127a268c4f34295b1ae0a5410081ff01124eec49e82a712f226cc4c042a788720a9a14ac2a726d2262410081ff01124eecc6b878531ae0bec4eb8989052a055c2aa81d3040207fc04493bb0bfa08040fe8119137e047c4d742fb85f6275c4c482a731ae02244ee8295148e19244ec429583a6263c05581ff013a383c14a49dd811208040ff93bb0f0b260451845fd931e02ac1cb87e7036a21fc42a99870f0a1f041578ab304ae294a17dc98f13ae26240e980ab01120a9c10081ff27760e5c0fe82fb2ff6277c2fe8aaf162205542ab89dd0fce21fc4f049dd840207f408c830a8bfb08044c781d3015602240ff93bb072e19843e2944510fe3ddc9a693670bfa1f9c0aa89dd154d17f64c78661040207f41cb811906261b9c47f85fd13cb08040ff808927762a624efc20103fa0bec4c789d71312074c055808903fe4eec1cb855502ae277c33087c5288a221c43f81b502320c4c37388ff0e622a624efc9df13c3661c3e08b2e93bf08040ff808927762abc4c7887f10da55e4c6b8a4e85f7263c4eb898903a602ac10081ff01124eec1cb81fd13be15540ab89e1155e2a4459787310f820c643779987110e63840da82fb22cd27860ab8555131e074c055820103fe02249dd8397288a221c0da89e114f6047c4db49e1931e1984a22887f269a25249b3886d0f8a15540558397266a0bf454049df93ae262456d8f77131e074c4c4944510fe4d349b387c50cc2022415387cb040207fc9dd839713be2c745538a8b0dde095c47f8a470e4661ba4efc989131e198404482a713bb2764313947093b31f2c9a049d7b1ae08040ff808927762a5c4ec8a34931324f44eb835306ae26224ebc20103fe02249dd893d152e268ec6b89a2927b4da4153484f8536195404445fd866226f2154ca9702aa279a153c2a701121954ca082a7909e08040ff80892776263c0fe89dd1462276c525815503ae24f44de916706620aa415389d7145a25dc2fe8a3493af263c15382a90aa60e5c17e87c713ad24f610081ff01124eec4d18a3501120804174893d05cd25de2a9898f072e08040fe87c7109a221c43f81b512ee23fa4eec84f13020a04143904293af5e5451a484f909e635c4ed81ff22f641540c09182909f08040ff80892776213c4ee89d7152d277610081ff01124eec4e389cf20a9213e0ff884f06ae45ea4e3d4ef0111213e4278089138e0d44ac489e6909f07fc044898f1c1e27644fc8973109e27f44ee864903fe416488049dd811207fc3249848909f19843e19367109e1a224ecc3571301275e13f820103fe02249dd89a322f5274e12b8a98938f07fc8bd49a1938e15144d049c793ea14dc4fc49a18a7e2c62044c0891302271a044cae7138e09fc044820103fe0d7c1b189a135b2279a4e8c7230e521cacc3449cd90fe4d3444383970156077c4a483010369272e3dd9987297a25ca4e3d8d7131526f6100919a9313635c51a49778dce61924b6d5650ad525ae0ea94a68113565c044895f803207f40088ef88bfb08040fe830d06161e6c1a2c1b9076502261a2998d011225ac2fe412383ce53b2044c34512d609fc9b489c7131e07fc4bb8a1f144a078433081231412257c4ec81e712da02248b9496d8a6e))) (q (ReplayFast.packedGroup 6 0x508412b89a532ba534c3e583f310a24d34437887f122e0cdcd2b87810e461cc44c3868913320e640f786270a561ec4b85877509aa26020f9c009011a07cc0e9898f01560cc406687ff269a4d9c4c789d313150cc60118019003e004404e8a3883e702241bd8abb011200241a7898f0cc225c4cc5415b823e0484450408d811a056c4b28ae682b7008c00c801f002228e4004808d02b6263c0558089069e0274af288dd06ce2b220adc089069e263c0ff89a506ee0db44bc89872c0251da046c443001202240ad836f0119056e4c780090cc202aca9a815b131502363db8089069e263c4cc89790e5214fc3168919144500260448aed15b6023400481f306620dbc555433181120cc41ba837b01120dbc54b437581120d3c4c79507109a151429c8543110e22dc1ba8a9d156e2a9c55094db0f92192c39b89f707e61064252852a86eb110c4b28b20866302241a789e3142e110c1b48a0313ce2684a8341f383e600240468aed06ea14644f481e101120d3c4c78331098a0274a5c92cd11e22214a5b884d15922a5c39c9868866302241a785390662541c51a4519931e02ac044834f149627e45618ad30f822c9a1bac1f3001202345768089131e0dd45258aab13f20274221836d03a652e458c8b2b1002055c4d084c7903a66da1bac08d03e60024044834f03fe07841ba89db13c6110c1b689f514065804ad8437583c202244c78375098a0274a5c92cd11e252dc263837f156d131e044844306da2c82262ca310886291a1bac08906620d9c518433183c202241a7898f013a5044a5c41f380120234576808912e626744c18443133214e41b38089069e541c4c3415b86de0222004c00931b22b6a0acc3a1142900260468adb15da263c198815b02b2002452589f904ae5664a574009931e07cc004825713b62584a5d4009931e4cb4a69800910a90cc60468aed01120d3c4c78973131a26744bc81d702aa095ccae94d307e6215442888f3116e5914437947d29421e0439187310ad615b44cc8543098e14ac4c8845b1329056e0468aed131e056c57a8a4b13f2095c0e9809d29a65214a5c415b931e02ac0468aed01120d3c0ad833113da2afc51f87c715a50cc6044834f131e0cc44ed8a350f8e63ec426950728f617f4443887f0a72026c5168807116e4d343f988e8866302241a7898f04ae6a64a69809d269a50fc4f3415b8112263c1bf815914062bc452b4159931e07fc4f681a1147d0236044837d02b500264c786690e561ee40f0855301560e5c4798807116e5bfcc2995bd26c2536ca3e802b009600240ac84c50f2e215c0464159a6560f942e9961480130ef40438089069e263c0f988a3113a1ff400488a901460564b1795992941056e56d8aed01120d3c4c7815b131a26744c385590cd21f1cc7d884d2a0e221c43f88b729b651f41f98331134a150429b899113320594221852d1306116c4e295e6866302244c78379071a56044c189792ae226620adc089131e0dd428d815b16562bd41bc838d1556292c12b995d29a60fcc428958110de55e458c415b811207fc0ad8afd071a0cc451f415b931e02241a787c728f62134443880711d200ac43f934d116e541cc7d81730cd2536ca3e94d3282e021c0ad8519011b1fcc046415b80960ef4044834f109a22243e381e10aa6263c055839703e61e5c262932b1146227400488a92c5e056c4bb89cd1501146e044834f131e2afc5648379071a2a5c51a825732ba534c1f988512b0221bcabb8ac086eb0dd456a8abb0f7205cc044834f131e08040fe98fb109a541ca3d888710fe14dc40388b7269a23a40468a852ff6270427c8aee811b00ac4c781fd03fe536ca3e94d3282e0234b1788af0fd21ff4c6a80a328061a5c95c437581120d3c4c7839713a22b0c57a87bb0ab219a4a3d9987110e21fc44088b7269a2494a6d94d3158a2aac1ba89a70886292c3918b19051623fcaad851b13992b16af386ef164d27464c78089069e1ee44e898fb109a541ca3d888710fe14dc40388b7269a23a40158acb0fe7536ca3e94d3282e66bcb1788af114e1fcc44d965f09f24caa4e8c1e101120d3c4c78abf13a22a5c1ba8443146a2b04ae295b111d623c49a692cd29a60a2cade49d1958a263c33489d10f72154c1cb80890dde1e5c1c38857181228d2578c09d35392bb621b8ada95d750844c14ae38b7a195a56fc05f2e312b5e0b7874306de60f2569c09d28f12b463e686e112f52b3e0f28acd94ee065255ec0950c4609e255cc0bf004d05360d6814c956b0d74a834ab186e6190413496590b492abe29b8d0c8eff0dc43bf4aadaf864e52554c1e1280d2a962dc82411dee57d41024a9f807a08fcb2388ac80c716642ee85db00c6009a54dcc71173e323c4338c929533141c2ba81b92ac1228645098d4952b1ad42529390859717741654a93805a3dfa548c5df3335004e0098eb8951f004c9134a8d80263b02320c0130c812a2e00995469513004cd2f40d180260342543c0132ec5118e00984628813004c2044a838026685253fc013341529f60099a368df3004c37c4a798026663a53bc01329e5041e009810694e3004ca3f463d802618f2535c0132c851dde009877694d3004c6154a67802630a2532c0132f4d2176009885c94c7004cc4f4673802619ca530c013184d297e009952894b7004cae54a598026) (q (ReplayFast.packedGroup 6 0x25564aa9a8f2845276e6f5831f1819275639c836d0ef1274e36e8a8e9217140448549d18a061efcbe692f53155273e04881cc939b1cac1ad9a2c939744644e2d1ff048640724e1c2b5313920162de880532d927064e089c3028e050484f49c39fe6050c7f249c1a14e3fe24dbc6e513621ac435986930d361ec24d8d9330dc9156e2da820484b7156c12d49a78ab62b7a4d2c55b152119962ad86648c27156c30949a18ab66a124cec55b350526662ad97d0932b156cc3b49918ab669324c6c55b3389262e2ad99988d73156c35c49898ab666e24c3c55b3339260e2ad92aa8ac3156c2b049818ab65caa4bfc55b29b125e62ad957492ef156cac140f18ab603c24bac55b149925ce2ad93a492e3156c981496f8ab64e724b5c55b257925a62ad933292cb156c97747b18ab61ec20e6c55b039925863da981a92bf07541a994fd278d255e2ad86b92ecd001e14896768007001c00180a0929f156c0fe87670eda18fc9ce85a490a316ac42886d292330c94a6548e9aa3a4c1a465c3610c8d228eb0c96ce913f4c3401a9618913b16542c685fe90ef20c43ee87ee90eb055cd3f4857805e3bea428c907125120061488b728bfb170c2fe47ff805e012411a806e8fe7226445d968c8ab75b1c2ad47e9850a3d523f0c14327651e16260863b113e57ea2afcc0b181a14dc609455b8ab6157c9ba8f84883b3a4c20e8c128f035b5474546af8a6e3112344c03b0fc118ee260932a8bfb18643b982970cad174e1fd800721a1146e2dc96c28a330a3c10288351066245448686d50b064b92262c511096d11b641c88ac8887168462085451a290cb61968ca4883b13e474243c7864637ea1d1c8992c5d0e16357890286f3044c9a8437783c665521bac4fd14190d1623686b50e661de2198c1db10c62dfc08f820d0bd65fcc4c4432db14e3222189d699173a0d545cf42fb94a22a2a155c8772c520c3c3cc8344855318ec32285a4852b0a545ec85031b890a5627e84ff17bd096e1cc87d10d710686125807c819358141228974813704fcb0640758b6e124c3aa96b507a50066449888f122a1f7497040098626263c12d80c9011207f400c800906f60dbc55b8a970f76026c044834f040207f4bfd8aa3136e2acc09084fb00d60c84a41400980ea032400485910b3e07fc95c84330cad026ec958a7a80eb00644c7825b01560324004841b01120d3c10081ff12c2295c51884c506e20d9c2aa89db070a28d44fd853f02ae1eec4e580e10132026ca078887110221f44929453281a25644ab84850d4645dc0fd935680330c4c4c7825b03fe0a5415481a1003201ac4d8401986260044118801903fa01d4c9242a9852a0c4c4c781fd03fe0aa4155825722c643e4119917885570dd44ed42a98626096c14a82a9131e07fc032806b055608d49f789b0855707f4c9f90f285530c4c118801903fa0044154807520010aa6189823100320044155831304b6077c044834f04660e8c28c8886852b0c4c11885910b326204d6e82fa84b70324044834f134a096c50a836f070e1eec4e5898312e6220449289710661096e12d80c9134a02241a7898f03fe25e412b898308860dc41b3899912e6261c394853f2c0225aa12dc313046200640fe81ff00220a52064c94f01920c4c1188089131e00640fe81ff002223741c589db04b6278a064c31301120d3c0fe817307120dfc46e841d0192055415489831462273c1e3956b209e4b34119832c81930c4c1188089131e00640fe81ff00220e2446e80c912f2260c12dc257052903263a3808907120dfc46e8379100e00441898231131e00640fe81ff01560f1c0d080c904b626c403582ab80ea3fc212dc08907121d1c1bb887f269a263c05581fd0a320aac4a4825b0cc2513c527864922dd14664c780ab100e08d406740c9a086032482743c7931e02ac0b9831303fa28c44e7956b119608d48274379862602241a7898f03fa221c1e380ab06ee55ac04e8379209e2a5c11983a286ef02241a78377284a27521e3c88710ea02241a7898f12f2261c4c1942b29410e160ef81d313cd0de64c7825701120d3c42a8875055e1e2ca5043778112281451a437581120e1c3c2808886631cac0048089069e0f1c218899c8627257c5084301813a559a0f9c7f52c11056627d9812803f07840664009803e00242b196d6811b116c273401f83e6007c4c78159001202343308089069e0c044f38a033316189c316988113b50c060448387003e002433f85910b3e07fc32b92b9131507ce00f8009011a07cc044836b0702002400c801100ee19fc4c785910b320c042ff82fb144a281ca108a08860316440fe85990bf609320f9c08906f619fc2c8859f03fe270c4ed401f811a022400f838513d1007e0ac808d13d21d1c4c780090cc202241a780230032007c0ff8011071a146ccc586273569056604680090112263c4b9898d02b226941c28379071a146c4c1897904ae067ccae87230e620fcca2b899882b30564044898f07020dac575897882b3263c3308089069e261c4b489790c5a65540ed896e811b263c15280090cfe62bc330801f0032030c04681f3131a26744c1833112f20dd44d287b702b205544c780af0ab202241a7820103fa10744c383a9110e21fcb22934d2bce046415886e706020c4c4bf4375929e25e2198c1550ab6263c3308089069e) (ReplayFast.packedGroup 6 0x412c8a38a17229d04f695c95dd070a20dc09e88130ff626e404f8a9d231d2b169ff843e9587024c0e64a898df214ba4fcd3ff0f32565421f47538ed626023a6c097004d18c6228807d0baa2acc02089f90bb24b749c745d5ab1a180a2e9ca830a55107e2e9961e82ef00cc40987fb2e9104f601c8203106e204c06e96eb027a0414770882f117622648329095212e422c78b963b0a2e5ae40bb87530e9a107c22a43858072080c419890d105e20ec0fa8a8920ca4244847908920a63c4c78a83bd2c7616d430685d52d2263543a9874d0c6223e433082f505ee0e12544c039040620dc3fd88132e9205f48f3454f81ba3b8426096f710150cce5798ac50cfe105c151837b06de62ecc40834f053a095413f8ab3000e03dcaf784712ec21704020843b14961a6c21b8693046217dc54486372f3a0054029968134f62e9c0f8860715ee5a5424f8aef05da0e74a9d82c512ae07349ba851502a22b0c57888e715f605f42a5854f0f7215b4475886d066631ea57dd14f34664a5a578c033102a1ff441c974904062bc257bc053002e0054295817112e61eac27687830a223e0a544c1c1038e014404780f501862a242d24af3958a105c151836f053a2acc020964f0c6e4f24573c05100ed2b162088ae7018a105c151836f310209fc559800701ee57bc2e0804115e65a5424f8aef05da54ec5628a2f149610e49a98081046214549ba8ac3006602843fa87fb113220dc101914507f6454a561d099211a425484b8ac320952bce573841705460dec1b798dd31020a74559800701ee57bcbb085c10082292c069843900e22bdc17684b715e62be6a9d851095ef170479286dd0bf607dc3ea8a591f06262c994852d108d2bd641b820295e717ec28885950bb213b409482dc95e305f48a74ae7808217045598aeb082e001c07b8077002e0a8c1b78ae705da64cc16e4ae78082170420b807d00ee014400495ef0dba29645734aefad2a2bb6b0f82ec95d72b14029807695cf17042fd85932eaa5a0254dd627040526ce4d98a9a95bf26cc6444acb9c960c5c6fc4ac986f6565a562c3110bb217ea561c75531b51e9e3d3853095834dd48d5445188a208c45254abfa46e05f483c4abba35a05f482e4451882211440039105234e105c01c91ad23621d54950963a956f16e4b9f4451956610442284ab380aa091cad04451800e57bc23897612366129420b91a7220a417422887f3a54246c2228c0870072114491c924501ba05f43f9982688a3021c01c81f50b6a1834779882f106e22643fd83fb014605f49159171246e013c2ea8450949f09fc95c8a4f26fd2aae99087f8954f5734b2747f7806a1fdc54e4aa39456139a550c6232d022af254ec0352cfd2a5e18c8bf894f712fc288489f91ae1412003ca4b000e031412382312ec257bc20b8411087210ec44f84b1213a40dc86390bd006a0a44bb28ef2913f227c84e9037218e42f4518c2911429227e23885c1095a129c0fb8a7a8b0f0a4444f41f78bf64dd42ec84e4800f07dc21b800683ef57bcbb08a4b0462104420b8247087e19fc2c384ad096207da2c3d09d206e431c50890bc83ef11c40fb858721e642742538a0d0baa442a2c3c47100822a5c51687131462129c2c34a318b72430c81b90c7052228c20fbc471216a129c0fb4a97a3c641c49008a1185221834d19458780ee4dd402984e6800f292c12395ef08e25d8400384ab2c3a127c85690bb213a430c8648417082217548638a112179001e020807700a65d5454895ef048e17040038575082e06f42c383110f46262a2c3c41127fe2a5a0fbd1a522ca46c40fb85d50b0d2a5e23885c10bf6164c2e588fd216a45948d884b1094e07dc2c348fd953a5a04d734007808201dc029975515224ffcaf782470b821e6c3cc971709d617ec2c985cb08e2105c2088a97000e129c29588fd141a07d455091eb240247648f091b123f2130438985171d8d2a862c38a9d2d0209e4b004587a366161c8d64a9dad02584a003d09d218640dc86390bd219200d40034a97896242d484e9037218e5a041489612831b18340c64a91808201dcbaa8017312a29e2542c32518092a065f48e3a94f747548b585d511f9295e2a291ee949f5734264484f909e0e3a526c5290a4f187c20741c58a4e0712525ca2500f9291e5418530947f066c51cc4cf189d28d639b817094631d543fc8f4d0dad28b68f995b920d2476c8f7911123ea00d4b3b4587a34e161c8d44a258876180a50bc0dd02fa00cc3f9880b020923f68f991e523b645ac8f788fd23e92856043889e942307d43aa85870c1a513c8334a0da232443488b90f32226443c47ec1f70b0d174ea2493528b0f16c430683bd0a2e1a8c47e8587115222fc2e94a0994b6009c2378a058df2101c04b4a03a08a44b40be909e9273101c29648618a8a14dc64e466f82d6059c01340798b8219bc0208411086a10bc05f80788cdf19bcc1a44e389c6543219bd553296d0cd6330990485935e2499c999e85570b341b382aa809b1cc40eb850332b223ac46c8939077a055c28f88ed103a21b4477886507261efcb7e9701066e0cd4b45808701f603e40fd95fb25e6230c02688612b860b22202c45b080927ee136816b296243fa4fcc5c10c0127d63e5857493db271c161405d80ba01640e649e9806605f498249e7868207324f1c4992921)))) (q (q (ReplayFast.packedGroup 6 0x1b92877c041326943ae21c85109e9b1bf42f4412982523d32873d07122320a0c8c450e5a0c24424141917c997f312461d8319187d0d3616f834c8a6b14d465f44b992ca03c425c509fad3e427a870c5890b2a1b9286ec0930df2103a04dc02d0135436e19383211925436619383211c7d427eac98a709c2b43640034c958c4209da63cce15213e31e41ac8c94a1b3505403c4c2f985e2ff2868d59304f1433e67d98fb1a1d433667d94cb1a1d28065008bf91c76525c7204a019402532c6064f8f9a4a63ec6824f079e0e3e3c1488f46a1674dd462e99cf2ff5279e1ce89e6a1633fe41488fde93cf04bc4f3930a9a5733ac68283191a5542b68df900f047a459a854d05d23620a4c8d050a78a2246ea84fc35106be321a7e2c313175938561ae836306ae38525f2cbe51c820d647044be586be0d4470f428fa3e60a3c8884a97a3420a1e7e28c11152e2f92140d57b05020a3414390f8896f12dc84e46bf8d7e0ba284cc2d3143d3db613f96111ed9424606a808910ba5672846d1a120ba0a34882495392a6441c82f82912381422e25d8512a11344449a591caa0f344149a591a2a0b3645c28986ac9f8b3f1418b83251bdd4156ce6822e9edb3db4abe8f06a0a754ec62e85110d59412e2d685a923a1407e52d9746a01700ec84e500381b64bf2800cbfd31fa396a7fad5ad18093fce2da99389fb30dccb6d4fd3965a0c3a5a0d75504912cc65a08b308c2b18543a24fcd81225dda7c3c01d04e93e1631285a49eff3c541244f77812209ea7a6c45f09cd1d4e3a99a449d7316f475c47538ea64e625edcbdb3186373a7a5c7bd0e3d3cb63df87b51db116ee2db85bb303e458278bc5bf0ed2262a78ac5dd13053c4e2de98c932e61dc43b5898a9df70b341c74ef9856a0922529c0b114a53bde2ed99cc9dd7189453f4ee1821a009a1cdc7ab0736072427684a32c3e12841764ec78f925ab2760c7ab039264447c14eb98c26195a6fdc6211bf53a2eb0f84ba9cc31d0cbcb4e4b8c9e18fc596459f8b3e164432b4131802a04c2707d30b2a3d37ee19f82769bf31ae49c84de5837a072c06b4ddd92de260a6d7cb2d0f612bfe00a8afe9b33010c9694c9d841a218a62ec4ef313130c64b7822c898b16ec2624c2baa0a569a614c96512e92bfe0058afe984f537437e85a48eef1ddc7304be99bba38fcae08bf897b3077459e44e189c207324ccc5710a0e266226ec50f0ae213740e646778cee51025cdd37f08312dd6925929c96834dcc7e781431fbd2cd635c8b3381e24e42598d3731fad2cbe4d283ee965b1bfc37d85a495072a0c595c6f90a612ca62cd82dc8c3f187c3d84b2787ae009a592c7bd0f7e3a3a15eda6905792c8e30c85a496435e647454131803a04c2576c0d115d926660e6850f133204c407884ba867b0a944c7839f04f628ac19e4b1f81225b6a19ec33d03992c763b587710f612c6e26c87b096334c2c2884b17820e1dea271c43d3081017e02f84e28187023c0614b15943e296c04b4b1399220d5c7084b0996122c4c930871324b12c4e388871524b92c466cc831717bd2c3e6188104961b63b4cad4b0b9cea626c64c4b09a43e48743879218960f1de43d18b058bd228ca3bbcde5063e300a34ec0890f921ddc34e4b03841a15f44bf83090c261692580c20d0afa0734517898295ff005c53c48fd95fe23f46444aff86be0d746524afd95fa0d7c1ae8cb695fb394c1b18c8c95f732841ae8e3c95ef015cce7971a95e700fc1784af18b7a65fa577c13103992b9e21999ce95671b7417842db85b6169254ec76d13110066387848d00325c724b4c5cf0be523f61b18e408be716b42f9478388660faa318d8310bf5131624a948e88a3368c5eb83251b790cce169802685b3039c01341f78eaa1d6c8e1413d94661dd2092ca830a4d001e0fb8333156610ec47e98312b165d540dd800706ce5cba003c0410b8257bc00380f7156611441998631082e07dc2fb843b001223f4ca587d1098a290c3e780772eaa104416c85a5002e562c0f381b9073208c4bb092b90c4a1e8c39f87410f0626441768aef1e4a2a7409e8bc312d20e5c0558d6d1ae2313c6a08d75024a35ba4b4cd2d063e34e2262c1f711fa562c0dc800701ee1f44af787cf07325d84349825b1312263426248fd956607dc21d804111fa2b9c31b48fd800e03dc5598451066618c420b81f7087600242fb97612bde170402084110d361a4cbaa807700a60b64b0988fd2572166c13a89690e065e9454ecf25094a139a16cc0532e2e0c2c16c87a30b4a1894166827493f30bc44d9d7ab05d907de2e085fb0b32010400380f70c6227e40388acf312a2accd3381f70bb2164c20b833308a21044069843913660c341888a71037e025c1668276936717042fd85932c2626cc95c8277099e2a461cd8373067e1f544c049f983ee17042fd8593082e1144559804115d65d5454888fc896f4434889910f142e410a1c2d1f923c241bc50b91ea83ef4ffc0fb9597087d07de2e085fb08a24ffc2ec85990b26625420b863104620ccc559800701ee5d84af7804113f22b140389a670822034c0fb84ab093e144427681bf1456025cc0282ec83ef17042fd95ef00820e644c083ad27fe164cbdb80c50b8217ec1c281f702790e162cc859501e2009c5048097037e673209ec0f708e212dc362813d228a) (q (ReplayFast.packedGroup 6 0x441401a86030a2646bc23888a327ee021c9a091a28ea7417488291790c0608ec4dc433381b2195433c80d906660a649998a0115f10cce06c867915f20e241b782972666255497040d980fa10e406c42bf8c0617c48d740d981b201f4062867926661d4c9c788f50c7e10f4062905d220a0afcd33860321a208ec4d542bfa0ba441401a8f75211a022406280550ec60afc9d091af0b2a3164451894f007e020417483332db523d69c7933311ea41723a9c67914162be406c98bd073a01544a78752941719e457c933332e6036403e805528c2623c32b85c30ea74e3417840d980fa10e403e80c50cf24ccc06c938f1eea417488288f5087a0dcc3b587710ea625ac11d9a69135726e48bc48f5a20a00d4d229973235e4e842d7823b137223d48bc88372da222542e291a32a560f4206cc07d26660e7406c87710c9e18fc99a8753241e2cb4380823b1356282c50e8a2125ea286206cc07d0cf203641c797fd21d5036699999730b3e0d3c03e867909de189c032817306e2105c06985112ea2564c28998070e0254ecd1396db08e2044c84f9461245243fc014865901b20b6c61790e5050663ec1e88897102a04040ee98ff1c794b8632181fd0faa144428998072c7a11743a2896f1519280602a938d05e21f54288851325c2508cada4689a20e58ac8da40d98d0a48a47468a0121ca0a0c1e780d9111a1a2442c817325ce16848fd5357a0c242e48848033114531660cd84cf18b2316c2f88c3882b31f040ac4679a666180c20b867893a724e43a242bfabd60154af480b5057d19e603e89d3271e46ac33c9355847610e4c595145a696441233cd3332bd657a49d0867928821654b4f8439007e645c25e85fd129e4514a3a9972a68b4d2c88849d393a64d148d55351844616929a2d1cb23e25b9c88849d380fa274c11d953b087263aa4e9c07d03fa015403d803f08723174c8b9345345e179ca1189d305e14d169ba9917344e12f29a0c415234d285e8d4905d234e46b450b90b4a6772cb45385339a34658ac88252e18b8602241ce963f25c243d2725ce4b266b10f458e5333887601f2235c47108d54ca645d8f92868f0b341a340a3ac12028c8bfc08722fd253e327894e95a70d74569409b890a026a0acc32502b103860ea80e0802726140094a8f930a2a3a0fcc1db03f14c0e0ed9302a41f1e6c90744e38876138a3f4c5b50fd106263e0818891931f044644a8babbe2a2a98ec0372d91299e3808a6694b3261452c4a3d930a28f2951d2a31ee93cb63de8f2ca62b075c9aa44058e7e101203cc079000d24e60b6893893f702e44fd49d58f9a27521bac7bf06e90aa6154843b001125be106896ea627074ca07468d83a21a32412c7bb340103862aa80e08b0b0e5441243bf8b0a0efa0fcc66134a9022e0fc808aa60713cccd350ed86ba43b2464c4fb11914bf61b995b2a5f30a44d1952f589f62462960c35b25814bce1ad952e94ab60ec52a52ef8942588a973c28105e60e3c166974535550a0e84e90af050640da970c2f10566088c4e952dd85a20b9a969d30b044654ca147c28f2375461e88491d105224182811d09d218e0a4481b4de1a22258ac8e542dba30e408a0b3c16705b50f1e1e38de1063a3942691d92f232d30be6178d229fa73f4c0fe830aa5930c9461f4e5b853a0ce41514c2f985e0c841938e5a9a473404691832517694b1e2888513231e56d42e449a38a22268c28952c586160c441008b2c94e360ec5384aa58d462a9295fce9918260c9472052bd864a2fae18c8beaa57744b4a4892249a3713bcc884ce79a36339c67f52b184d60a7216dc08905b60d2a955c0ef03994986190831324c14aa68bd8d0f0c8e33ea649c299192659ba951c57d04663d1a67ccc411a2a0d8467d4c9386860b9a638cc93063a31c267bd593257601ec2888973148a5f1c0b84c3d99f230f2671cced19c60c6467b5145a742165495d969f007e4512930c32124c22fda67cd8b106c20d4c67c4c3d989630f461f529d9d26327c71d9a8725394a865329280928f1eecb598946a53b327ca568e188693627400a977885b709a416d8348a5331ae42e9528f945613a2946c3531c3d4a160398a1f145603c42765281812209f293dc4b501e265ea934c0f1133949861a98fc490bf1ee442f856aa46f2f0c91b8d70a4a72f246c783251ac148de6ba88671a81013629c804ca457035406981cc984f309c3d849bd86b626f2913cbc31a825f7c6b85005a00a358290ecd712996356a90bc671323d4856c9b8ff0a4230bb41b982dca41f07f43d18b2d12d5482e02e822aa40b11c48cb5203a20e4fdc8da5197a3964fdc88851758a22144c251963ca2a30d6c6a64d5986a63562485c1d112154016c048d908d9304240878026846b40143649175046a45428c8cd7706c2313a1d2c7c107493bae3d18eea9a7f34fc6b283151a91463e28887012eb1463601a88a2a30f461c6b283211799461e191832717814366c798d7492df15f44b74e8d9ab65dac6b84861a1b22fe41918c108b4316844308ca50a723a328bdcd151a1e151462051778df214b23d3c1c30f4d285e23f8a169a3b34746215171837e025c51751639a2a0d7c67d446b88d64f328b0c5c30dc9451e09881cca28b0b7417351258a8a3262529c56114a544064b2811695df25cc57750f78a86150462550f59312) (ReplayFast.packedGroup 6 0x1aba18ec249271a13bc326831ca71b13bc12484e0a6df027459f5211a4220bc2270c4e126dd4e2e19991aaa6df48548d59235b5220cca270c43709c24e326a4cd492345342e6898bb309f6342a270c43709c13b7e2da8edf0415119e35c84669ec309a4c6749ef85d2599c17844e1a42a6a4419991ab316627bc9ba9917242a6a44d2799cb087608e49dc85dd04524e2c2df867131d2116c22f8f610566098c34d923507120e1c3a281f102e213843d8523585e20ba408a82dd0e0219c4ab18a55003a297a7e2c6711515300e2e095f2955716d455592ac86270c4c7e28c0306a62fda918d2310e1e48d290ad215280631cc66952158c064e7421d93ff2806698c16d900c878b4dbc90a83c4a8075054a0194110c4e4e749ff834f086e10e42188c73284b2d4c67d8d0713363442a0ad4110d2e180aa08d39d27fe0ccc3f9540f96a60274620540d8c421d12a05cd110c5a3452a03cd09176614046895249a49241faa01d39d26d2500a2f1d9cf0bc5500e199908ca7e312c420c53efa52e453c1489094a7bf655c86753d98bb610ba0aec31d02b9199e333931482bb057421d9a6320294e7618e815d22da334a1e2d1ab078a43028b6d39d23552f368b681cc977b698c806431d82ba436218dc31b179a0c745de5345930216920aed345082e0574adc53d7965a0c422f1d53b07d65c842f18310a7a7174c0b853cd8cf64f329a2c15d239646ac9ce934480bf0c3402f830aa7974f2c5d953cd81820b0a9e5cce5063e344a9e4c113097905760ae938ca78f52447f852e986ce60c2573d355234505769ba93c9278e62ccce5815d0bba4ba49e1895325724f2c5738c5ca7974e3cce397ac9ec343fca0c81c700b2016c7b053c9a78e1a5c3f953c78c064e329e2cb9d28422e629dfcb2d061948560a381431fcd05760ae9214a76f170481253b3a0363fc41488fd4a74b303c3168c12a743355416e539f864e3a42404c06b03b2202244fc8930e1e227a548c36715211b5e3168e928da31b5c2bd86d09dc3045477052e9b4764ba2936c71124d94e7680a823f22214e3663998b2a7174c0441f84e509ce1794bd04229b476089ca118229025a67329c3c66131fd49c605a9818a0035f3c8005157b22a0eacbde8ed68a6b13c42a085349403166c5004e259c7e17c471e4e0da4e24fdc8ab4a219c4a2884729835b1c194e160be8176914313044504e2594420d841a98e24a6ef55b4a69537384ca2cb29b1c38926c5388e71198be960b5c145824e2386c2388a632c6610cbe31929b8d46728d52bf657e8d831abe0d8462953638caa659a9adc76913014d5e1ce8d552aad3526af0910486375dd418d8d48a58700ec96152ab804e355607592aa96273554589994ca6ab524488253518702066a9a0ccd31aea17c46b953358b86184c3b38656a6671cdc97ac5270831463e85c847b217d45b60e29268a1e31dccce950ef8bba699a868c48f2169187e55e83692c9d186e30d861ea13f09fc84f40a5892e02924aac955007600dc81b503b8b266b92817d2d32c793d8668d8c5d0f361e8c6184f01870a431a6b6cd6d178613ec6ba4daf807a40ea69fc78b294d33de0dd842e98470e746d7474d94ee1d32474cc2327ed1d4ed3c964e81b3532481d820280f742540bd90f080f301e43a993ff01b243bc020807b00fa014caca879b2eb103663a9807d2b2a1e6c1cc81eb00f256949ff959706ce33dc06c83b506f6564c13a92b9007e144c23885110baa031403288e9344e57a411d942886830d047b082dc98b34cb46764bb784ca4d42550d41926fe210a50acd3f205d1d8e01e87628ea701e406c933300fa564c0628a1521de0104ad0969f008e014c3a9938f0872463a3a9c603236241748d791a522ca16a42e791050fe6316411d80351e021d4c1528aa0942b01f406293330c06522c9c7843508721444289953b08e20154ce7938d300e56d48b690d08b0f65445db40798b0e036403e80c500f241a48f995b92222285420891da80f301f42c3804121de01e4b4f93548b0f4bd49ff80d900fa564c0629597076a0dec1b38275266a41a48f99181010a161c8885335a5724362993cd1519de343c4e68c40a5eb0364199948aa5cf4e3c8d552e186f60a8a77dc2f11df60bb2948c5451911483e2a18541194940ee01a80392075464602b974aa31b0dc40f8516d89921062875d31b2d89434695c88e8a13f2af495c5059838243fa829c47b252132de8d990b50932468a474d90d11d241848be808526ad32362e283da91d34fdc821911921f2427401b88e92cad31fe1b08e088b3b468c2ce90b498b341748d7910518b2469a61cd16d1872472c24991ee98b3021c8c64c3b83fe03ccb0f8267004d30e624684892399288663f8cb706aa323250ecf6d163a0a02500c58d0cad26e68c88d5a81b3189c999806501b20e6403e83b52b1207acacb93ff2b2a0dec1b3837d0f366914cb994ab28c208ec20b97513166280482986ad21ca41644dc8cf708e200fca4882831433651c82149b9988e26e46244a01940230e2505d953321246bc38791b29403336466e89bd199d26e661d8ebb172926ae52882c092ab418401990b891eb41b488a828d237d1d8e01b90428cf306048d640d981b210e403e433390c24c9a06cc67900fa031406c827f06664e3c3b148a3894629123b1d33320ba))) (q (ReplayFast.packedGroup 6 0x14fc62b4ed1a9562754b684a9b810e2a6a146c28d2211330ea2487372a725b6a65eced11986332c29b8cbcaab741449eb4ddf864a377a588cb111b59555e6c789bd1aad50e60df81c72871426e5969552a11f60e4c205039a0ea06040bf9038a083410484d8485211d4e5616082bd03824e5290dc4cf15bd2a6e01a8a9a851b46d414690609fff3fec7ff84931fed434ecb98a0100253b5653b81989da33b442a285391da941d6869921b02fa41d2aa9d051061d554630c980329554eee9dd861930054f3e3e593ceaa9f085ca9d55498b2a1becc254a71aac608843d48a70a73b1e6c9ce554798e6409411c5545965a29a2a6bc26329ad54d6186830b2a5f1e6cc68529985ba27ec1175231a46248b2923d247247a1c3c92147a78b2a1e9c94c44f9993e326c27c8ba08b1f01542c74227907e210c1135529a3ce430c24291faa5bf4b7c83654cda99a47daa8ed01d202e11f48094edb84323b6a24ec5410939544e10c8a5ea99b405c88994cd23ad544652f822eaa1b128cc8d49738322063c4b955098ade1f52926c00f2f712f3626b84d5179944de9269491226d24262d68908aa0b444caf091ccaa030dbc3a254ff8d9e0812361c6c32c81456e28897c722b553f62499490a9f342749fb90b888df12cc5f6846e8d87506436154f3b32202f406083ec8d871b0cce785892f5d06f63e589f50e6e06f44c0526f8a0e55226e4cef731912f6e5ed8dc930fa2f7a6e4cbdb318637228aad15516e649baa76c1b909d9537e3b3876d13152fb65f684bca9bb070421754d98f1645ca87bd0f71a393b6e15a8a5e9da33b4476d54d78432009aa6ac6a520b553460f49550a70306649c09280a97f1b7454654b9a392474c23e91cca96b65c423f9978a8af00c401d8fe48327515c720410baea6042c0c954b18096173c25f83e4a95f58ac8e952ab841a15f40ff82b30432098c95554a5a3965784888547b899e51eaa2bce3b28ae3222a50cb732389526688c8b7323a51b0ea0c99cf147a65f415d46418c8228cc3615497a0865784830548f98fe4992a42c20d0af9407ec96824d284911ce23991c882235dac71a410b8216044480f5265a2262dcc8e64c7fa22647dc1219016901334545c58c131cde202474b432d865a499463f832b06b60cb2a41ce3d1d2e0d846504227a846089cc8f8059085d51fe3308900a8f7532c6488c6531fd3cb679687b90f863b7233ec67d0f612ae605d8ab8a8cf35544c841858f360612a30c96f0c8119f64b7867ca8af26f47045439812e28aa9d8c5b90d9e082a2b4c3550ad14bb651987788d7b1cdc35e528db3421cba8add8170a59450e8ad92ed228539ce73d8c990a7e39ca290d84d09a114362868520a287670c8a15265a51a39028add15b338244f2829d1372c564932286c50d20a6124c93250538a1a414c9374d1d9a3a345a949cc071a1201ac5c052758f364ec28cad30131050d169e783448a434654290927508ea4a4aa07c5f10d0d4cf62f8933c998b05942964cbb998a14ec65d41b1882606c2a06c00b33f54ec63d187a9184d4bb6249847b2299452697698d4a24344847c99148a73b1e8c3d487ab184d499623e9264a14326942d25047a26e42840be9046a6b750e4a0b52a986462eaa1a3c741068d28d600b8a3499cf0d5c1b18e1e997f343c6778d15265a310218ac315197d0f1e1e38ce698ef151c6234c7199f24aa218acc7106460c5463b5005a00a4d6c72e8363191d4d6e1af835d19890c060f08300a647503c669444d99f634546878b53089a334a206c40d004d48de3df975d0f7e1c5a8b1d1b123464414400905c9b074d6ca184d81a2d263548e24d459bf64ae258bc7c9162d34d66a28d810632357a629c5432db1273e04789ce8ab718cc990855a866f34d46bf8c531af20cdc6c1409b8e2216ac04d4dd7863e375a4dcd16319a523f647e89b8a383124c3aa8448a2e33504c058d7516fe356a58bc43b00122c5a8b2c1072645268626a89a09d1b02ac569415d886e05726a5cbcf1a96359a5dec34328192c6e627835b1a9d1afe55e84188c6f470c8e08755237900860f080208be71afc4f7431d8c1e3b7a0aec31d02ba0924199415db522057218dc31b19a511269ce83d282bb0c74224825102ba1444a9d992d2795112634b844889c34d2c821444984920c7427085112a7608e49e542a783ba0a9a18ec4490d2e0c72224d7870cfe515c2f9431d8c6e0944bc3831d0892433231bc63704fe4ce231bc449063a18dc1a78e8d0c6e1a4c34d831d2356468c7ba9165236241742898511163611c425f9541337a4db49d891a48c6f42a431b831d23561444a9d92368c6f10ec5de4449a2e25e1c12887d1268606ec31b831d0cfe1124a2bd1a322ca69b48d74449887611228b8da91063a46ac288953b0d261f449a181bb0c6e60c41cc8b1b246e10ecc939170963712fc4b18dfb1636468c8069165236246949d89ad0a87f621c71d542f97120c9459f542b813a2b7aa14ce79180e0c9471a45f38be641faa0ac0371dfd0c6e118831a88932ecc6878b531a26337c5ab8449300145c6d319428a0a3071c8b84fd796be2db41928b388be73f5c83b803120a2174483f85f320ed2f1ebbf8bc6a823128c25082f0a8073344c7d8cd8a73b4c4417e4ed18a7e3b42092c623012a0494613538da44a4d2c89646af8a8a) (q (ReplayFast.packedGroup 6 0x2c360e4895308724364acb903f23551d8e11882a51356169c8e5916b222247543b19620873748fc895922320f616cca2693090c1a462c55e922c839310d400380d3087668f421c8079048e08c403285bd3192677c2ec839b15c656240e482772c221ce4789898b0f662c3459991ab21b2645c146847126a92cceb148286961b562427785130a2211c4a9d8287244e4d5414641c980f210ecd1e839b15c65624c6485d9082663142de84352ec25df421c824700e6556c0e48a1d1e264364b0991ab0a261444a1c941109d90e6e21d841300f2034ccef85bd086a5d8406a977d34b668f421c80730caa0e6c28991611d822ccc5868299159210ecd2d9a3d0faa54044c54b3381aa034c03c807100e61be4296922b166650e4586c297270264ea1cdc43b31921764209807901a610d4bb0800701aa5df421c807100e62c3414c81c91852561c564839aab0f5df4d2d924128723722614ca0502d2009a586c4710caa09fc21d98c90bb201e406999df318a16f421a9761000e0354bbe9a5b347a10e414b92a12b2e1f541cd8ec113162c34acf9375232d2c365de874505ce561c614439b8caa10e421d87d53192176420985bd086a5d8406a80d32efa696cd1e80790a22456c1cd898b250a62e43a241c9838607247608b0d162957d637089f6abd7468c88291ad2366124caf049b18b7e26c2af4da3d15c5490693d82e508dd48f68e995e12231347691e92410eb2486263bcc771a39579696780caabbf01f490a55db88762d4a54cc45b153215d43d197e8abb30a741c755cf806a4ab2ae5cb89013a328a51cc281147157161f484eaab8339dc71a8e6313362e02ad9cd0f1766344c67282a78f7e0a9aad8d0431faa090c83655adb4c64d0480c52ed8f96193c97649998ae201744cc4c59aede035c05a8994987f30fc62c8d04815f39a40578db899b763d46514ccd999a336c5d782a719b156ae88991f923ba28c48354b1396263204d58835094a75dbcba981e514a65d1a9ddc8fd2776602aa3dc4ad0831437e31082789b17133ca3d8c8f198231941e1407ba1be362c03d50dfa1be420c0be9256a6e34dc4c5b55a99c760d7464f55698ee21dacab45571803a0b4cb6d53c78a0e1b0249ed571278e5e14a48893d238956866ba8d411ab6218c5e14c9b9946326c27d8ba0a50f13bcce68d6c98a34a5c8a7909514624a1a1a8cc512b4231f41a88c8aab430d5c1ae8e0aab3b5e6ccb98a4692af135c4ab559989ae2cca0fbc75903ee48028a8d1f90eae47ea5dec97f177a1ec26b3d1511acd2c163ba93b51609149e2938418842b174410a452793ee149c3ba558d88d60bb2a26c5b5289a3bcaac3c36f04ce0a6258fc953163e0a027f6c7cb31210fc64d283f09e973fb47a555838caa1064b279a7caaff021c1fd4f7f9882328c2f88ca08223044473a4ea59efe094a69acd351d4949e671a8de9063239e26aed7ef05e116ee2dd92788e5b38d473a8e791cee1cb47314d519c7a63ec7474c519aba31441a98d509c2f35ac6d98e171cee508473d4d7f9afe63ec6af557b993e63ec6445579a73a13b29e6d00f22ce01248da900f2ce246fa99ac0312ce535beb3782d305cd339e13382dc98f75544b684b1b9636339c652835918f52c6e58d8d7697b3101c20c4b2597b2343a43acc4f1aea35c46b78b2510e90b0ea8f82c3279a624a921d57b2199435e3d18799266941fe92190d702fa41fa701c71530d531d67018c750a7e37f2594c33916526012994c5ab2af1452e7f991170b524452891d1232652452aabec7b30ae91cfeae6937f04f61cfc295557b97b2532c71240a58b6202922a8c17d0aa155e638786ccaaef07346aa8340aaeb105c14e556398aa558a5fec5a123dd2f66c918e8e8e931a043a449e193c22f625bec9e117fa07645be4d91a3a2354ea48911699bb33742a28cd884d309a414d4bfd93c22f645fe4c578f7215b2406cc571b220d6c6a9429f91362032135c26b053d165e2cb91090b5e473aab9d8252229117e00e845f251d55c688a9491239d55b68e99491223155ae2d683caaad318fc61344e189c241825ecc1e117b1559e1af94a6aacb55948e653c7a78e4042ab2d491222551868f191fb0a2e47b2850c61321414c0e249847b23d92d8e05580af16c543de35699129d4b357cbb58d7e97f7170c87a4b37966e2e7a5f3cbe717f519f6309867c9a4b154c2ab85591d49184682e910522f2469c30891a298ef43dc63b8d24a36f25bc1175147a2ce1e148db4167803a059c13e4ee79dce27ba047c27d2502023c8a352d38e8a25ba240d1e7090247ea061c2b301853db6b8482f09ec3104c2964f2da872139a037c7f1000a01ba3a6c19b255e04243a64f178db21d9c3b694609bbf1adc5464acb9bbe2b2a28cc7570a310d0604883409e0f1f2c3bc49ab930a26aa775c3252605378e2b18f2c8e831d047b0436d86da59e2693cf6d1e0d29360498a4c85b3080416c4b2383fe2c8a56dc00908762b6a65dc7c333b9137626e851290330c7c40c4be9850e2fa219ec33d04f12c560398b1496071ea47754b018ede3c5a1cdc39d0735153e0fe8b0088f311e42a74ab184022c0a4dbc5bf136d1f8624787e08a3316c428c48dd91ba2ac2543c5c3150d20960ed8824995f4b4ca9d465d9bc6349a29accaf0a6a32ea32dc65b0cba23e2ab1cd911b0e) (ReplayFast.packedGroup 6 0x1ea822d27509c9402e21d95de93db0074006826d13d93e164fc85dd04713e0e09786c29df7176c760c5bf0bf53afe11f92769ca3128c9cb4dc58c064ee40ae4daf806a090433e8583289d22d6b3a87ef2cfa581445a965e9a8700fc9af4ced848e01e243bc5af048621dc98f4cbd984e0fc265ac619301931d6395835b28b92c7e67694cb19e92bce4fc9af095372bcc03b4a4d94663e12520c027043a0b72517c6612b6d210e32a96828e8b10ec9dc807d02b91b3ec8b98b485870b0c42146458716066a240c6e10a1d028e1c580a2868b28bc1e840a38336028c2098344871b10c4264434581464fe42b887cb071606643bd843114990586a5c93030901057e12580788147028c1c693f90d9e195405141498bc658f2051d58127f215c41c5819902be028c3e593f9094657b41a240a3a7f20e2c36781490ae206640b096db0c9e18fc20b8645014610e400487cb021e044c9de8d6b22860b8c84d9613220919161c593f9029215c458f819889db00d4b1a95ce838700d40178fd481474fe42b880a303862902051c439001256049fc87cb014612bcb5b95ed08321dcc31f864f25661d143d4864509da143a051ca9b01460e2cc1c4c559ad2356c5b0899b1ae52a6e20b99d0814710e40a4958127f215c43e584190c7e028c520c38b033127e611889f380f231ca051c1730382063c58f8f7713f211c493494b9007a290411889f3106e1fec051906b08f6419a520c07934c654724fcc9f9046201e4d31993c93f357848308a9b238d1d162578767184e143a367c77d2d6e106233ec5b90d9e0822322c6db32151846b0494e31ea912e63e893e8804b16f461487450496015419b95590c9e16f43a286270b86171432280250cfa4ffc25e82f1069e12e4bf082ed071e104c19594492f4a1b0428692790c2119f63a28025066e19142e185bd0b1a162421f864f1852092c02a89f90cfa08bca0c95591aba55c4176467d8b1216f42e189f91852092c02a82312fc216f461485c30b8a189c1558077295600fc25e991723561ab4627867d18a927e6614824b00aa27e4aac8efa93f330a402a822f283255644fc42d393de0ba4169834314811d1690a833700f919f6d39915516e649b22aecba5197a140c18f8c748a9f44cc38a871322bd12e661c8a0b1b8a394475f947719690cde2de8c29066e01e403880730462034c06a80250b8a170c2de85910b1a1624125864f082610d421c931909725f84aa68c5d0a9e0e3ca55959520a21ab43cd8799061e2cac16f846b08de35aa2a7c07314ca0aaca24854f1df611bcc3644b9845e0ed41c78287289216849c6433780f201c403980d301aa009432285c50b8616f42c6858b0b1264ec1d7824b066e0ba4b3484b925325f841668307061215743278745086a10e43ea867c804b350c6d785bd0b861714209843903ca16442c593c9004a645c7c191ab1852034c6bf8079039a01cc14397e104ee41426d7cd4303ca16446d7837d033136beba98d7f90ba01e26a1c5c50b8616f46148a0b187239e425e8c5b807e01e4b7a824a98ab555c6c94c2984a6485203dc19b00f6313a31cc7c90b7e1d9c31c868f153a4d12083c5bf0f62041c87a4bc5aa8266f2599c2472a8106be0d681a7035e04da587c6a501b62c3a586c1db09f61bb41928f449523104c2954a7f80f248524bec32525190e7628181dd12fa052a1ccc399073a4e3a517cdaf2015282687e94bc940b63e44ff484d93fe509c42649d1852e5b424a2c43b1c7921d62dc94fe8acb41dc5b99044867b10ec747433781120bc417480e7143d072614e872081d75df4d1e85bd319229fcd0b40e3864a46aa049c43b2efa68f403c824700e201cc06a84350392024c14e833d21ba025426496512456009c5158a2f01d603b407183372b9a023a19ec1c9086a001c20c43378876699cc4b82ec8127072421a9761000e0354069843b2efa68f421c8079048e01cc2f583370a22024c95c8953067a025420c40938a2254ec289847109de10d406a80d300f201cc032839b0732565cac493430f661e6c3ce928534ce2f64049922706ce0df413b943907e61d8c62a856511d622c446c8875128a27445dd94db178925166a194db1a5921d66c48d9328a6316a3b1d7f51791024e915809308310e6e11896131a910cde0e484352ec2001c069843b34b610e403c8247066e699c3ce9595073643643b1439b8fe656e462e8286866f10d40e48007066e427c20c4337961a10d4bb084390392001c21d977d34b668f403c824721b20e6c2df91ab066e09dc1b3903e866f43641a7903f2b12465c1b3837d066e54ec4a282df2b190e6e21c90d9087610d4586834f2ec23b040e4800701aa034cbbe9a5b00f2091c03880730462031443a87472b122c041cd84192c262af4a9d9357141212cc2868d7e90eb10e4586843b0bf668f443a8a9104ed21d606a807900e601c41238439086a001c0e497611d822c34599843b21b20d3c069977d34b668f4502836706fa0cdc90289b6866f3b0420c843501aa034c03c807100e60fcc86e833708e21434b0f923a866f10ec19b84b3097a12e450480f70fbe21d2502c43b2efa696cd1e953b26ae4cec5048a05248226c42868d6a9667436421d977d347a08c406287d5131637ec5999613277e0b7c1708acd1df52cce91f912b244641ec8c585b32611)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac0738013242a03b4b68861903fe059ca55955105aa1694adf8c2882cf07fc30c80e70026485493880d7037255140f281b701da5b44a77810b02ea086c591873d086a673cc0581851a360a1c90c40ed81ce58440ff80eb2da2138c3b587711c960dccb6d9a69002a274c61840eb81ce004c2de8c2881cf042c30c825503fe0a5c32a865301ce5d4cbb795d501d64f5caa29aa3204a2a72075c29701ce565cba995d5082e5dbc32a8013021607fc31382e901d603b413082d5151a3e140fc938f31663472076c2e913de587c44e86bb09d212cc28689f931d60f1a075c0e7052e042c17495972ea6575420984170ca61954009861903fe08c412982490bba2a3452395330e7a12cc2868a211ce644da073c6530caa0a5c085809300f201cc21a815f2b2e5d5c3ea80e7052e01e410f8ab105d1039e02a81ff05e20ba413380e729ae3b9a009c43901d602d41cf810b0c3207fc0f685c500f201cc03880d504da0ad410d80130ca2297c955841501e21902009c16703da171403c826d2b122e9c07582b5082e1d1c05a839f09de042c30c81ff0c4e10d457b864f082a004c2888b1d01da135c58991b920be46d49f191c28b8b274c2e240138c3207fc10d99cf0026144c288845d2af117160f686550b8919d692191ae8b8b09b4075932f02ce2bc427789f927bd09b60f6817501d507b60b381ed052e105cacb8ba7021603ac130827f016a13bc313826d0b8a01e433a8c3d1f0a4e644fc4675a36a441cca291c28b8b03ac1318297021607fc17882e901ce287c12982490b7a086c2fd426da45246f48d691cd222638ac33a94c9077207d48b997d5105e196432d824105821a7c61e821713dd07b630c8ae32da217140f691f7239a444c7b2803d112e20e4b6691ac83db104c30c81ed28923ddcbe38f6083db059c2d040ed81aa02d41cf81ff04da299450f9285245603b44b296ec81d7059c30c81ed04f2042c07594ab2f4a61b4238801532e65b442e2843507de10e42d38ae3018a27e449e83ef02be543411748f58cc2542a0f6c8f50c0607b447a8417052e042c57941f999d62ee46828d2903f23382579daa32b2e4e3c13f8af283db03ac47a861904fa01e4bb78de5139e07b412a81670c062a764fc8cbe91eb0a5c08582e911ea099c4e9ca9d04a523d614b861903fe09f4940801511ea5dbc12982490b7a551477348f585d2024c0af923f060e3b9a133c1ff04ce4262075c65501d50a36cc0825281d752ac1b980eb0c9e186413c9593021652ac39c87790f6610e4288851313aa08c403284ef14ce0bc42568287244e451414646b3a07241d483e817b21a903aea5583730216059cb088abd0c326064a5589d50d66274c65a81b901d61ce427787790f6627e41298ccd271e490c47a40eb8a22144c5d384ef0c4e17ac2de8f1301d64154251921b1b15274e0f68cb48d6752ac30c827901225f7220ad39d0a21059e30c8167052e3f3496584390226144a0b3c16703ca1864acd80b5073e07940ff974704c601e450f89652b45059e0b3829706e252aa0b3c1e50c324e02085c10b0bfa01e403980712792170cb688619271a059c106857d0d662c8c10f81ff04364a844e98414987707fcae6964f22ed274e2e186b30dca1acc2578c9305ce007467344158f4a1e643d1861917f6105435981ff18763b84254826713a530ee61d84b4882b1054afb96950a5a2ef417341678b864f240b38b2312de17f4acb84390fa930ee61d82e682cf17f4acb820d0afa4f240b38439056a1f544c441678d6e16542fe810b00f2170c9e486192da201cc0ff816725425754c6653c98b8618640ff93c90db616929e4c76d0ece25bc9c6c10b20a7024c0af410b821633e63018a9dab7e6322085c5c302165b4421c84e30eda1d9cb0885c30c3207fc54e8c27129e1444681410b8caa042c4fc82530bfa565cba9827f082e10e4aea8c7719f2414a085c2530bfa565c0ff810b0caa10e44fc8c71866631c29afc2552add4d5e3278a33184d4d56ce7815ea68b02d452c533b846201e2560c51115814c2698487bf0f8238ea984ce910f8e38fa2e8c1a104a108f617697a52c3d006e02480310b665cd411e85d1111a69acbaf801b2a3220ec34181d92df6557a0c6c0871de60634306829109da14fca2653038866001a3edc04b0fb6581251cc19b14714b260e081bb03294a369858ab12a7549d635a9598a2cf28acabc51518e221e0282ad83327b217ea31bd64120a907de31b81f722a12426095830a8c4b117c3d187a90c4a4e72239c90908e6472a484c47b090e479223ad1a1237246ec8da9167237e11d42e88715121131269648c48878f28841e38110a4db024c1245269acaa09f291fc093247e48aa920d11320d60a448fc523fa90a057a911d223095a48ee21c8512a45b1d546d75223807e01dc02a961d02bd481602a815e8c73170c31c94de9d73625c2df86b514851ebe3d7879d0f521a3c75c518b88764e945e1515faea657528aad155092a123c8f75155a182121c8615143810e582a681c24f242933f621d8cfd1761340630c89cf04f52fb65f684b32a666332561c1fd1aaa0c1c56180268cdf19bc9c143778cbe0dda67ecd031a0233f4899c1dd356144ae09889cea1fb1a8cb7750f5afc24376c19952486331f141c883190dde578c4ef507b841a54ea833c28121b2) (ReplayFast.packedGroup 6 0x1cdc4ab89811d810b5eab0845b29e9065e29a8b9709e23adc2a28eb4824765c4ab24119964a378c68a8d111a2637943f68b5303c20b5c0f3812319de0dac0cb935d11de23c44348865123a502cb8799ad14461e3c3c58d0710be0aac06086c50d961c4467289771a12046408988c50605065e1b5816303ce15040cb81131a11048e16b8b250fda2d4c0f08de51a2a048cc598c568247344459288ed124a69d49a088fb06fa14dc0918d0c95d7044c9a842d78fda2d4c6f28d131a2234545928de30aa63dfc8bd86f7296e23ac476892510d233bc1c9872b06b60b5c3b087050e9121a66698a13141e51cc1b4889d19bd1fb66f28d131a2234545928de30aa662cc5d98aeb1efe4c5447788eb102e24dc1da8cdf0cc238541b382ab19ca4f2c43486ef25aa1fb468e4e159a2a33bc99387052bcd2bae6f28aeb19a60e04acb4aeb9a22502c21a8aea9bcb33ec6898b2505922eca6e4c54503ae52dc9a49a529b1712aca544d839ae6027465049abb37e26aa6acc4cf30a2313a4a7c1cb129d31e663c8d589acf076ca784d59989e35646b34d2994a25102693ce2519f534760e897d69a0342c481842efae520bbc0c44ceb864a62b2559c43b0cf65d5c77c8093049521ee475886d10f52a2e36d86df0b4928fe5598f6c928f544c54548cb8a8a232a43dd463295921e618b89468af3254c51f42938e1e5b8212fc29325c9000643c887b108a20d410282030af2000412f4ce787aa12ca670d6df105d2c4e9a08f7f013a4c8c58995ca999b0e5ca3f4cc3a03647f490091eb0136431a65fc5b50b5e47f260ec9e5106a245438884970eaa1b425f3c71121912cde41a891521f92b2eaf9858d2bfd15f6a87971280df16e4037439995962f9c60e416782ce2d2c59b41cb9eea330c7c58cbf0afa08340e5839903da0922661c5eb0afa08341258398997f4a8c6938f4716e63dea65dd24d022d32d635a95fe995b07f452186712a92485a64cc4d31eb531f6ba992ca987b4e749474bed82fa40ca5acd5db16b124460bb8910976f62fc656835518f92e0620c843309912df63aa817d19492cf685693cc962f67245a64b138be22e1a57bc1a711da2074a814af3af1223bc49b85030f7e5f6c3779a471d752bc60ee862d35612bae6838bb3316644cc6874a23a81e288c66f42b18cc20ac24e4c7bd1391111e80691a3234a46bc2239734953b4c2c1434a9984622a6484e823f21692a6603c8fe694bf427454c823114be38548624a99abf243248618eef217e2a6401a903695330f6c238920d0eaa105c8634a5f848242d250ec5a51466184c3bd406f80722adc97d806f106d27d684880788cdf0224337418d8b6a0632161c0c10585117e007845e93c3195466149a183fa3c5a4ccc697162d25ee86f946e92af1f2c4fb493d8082531a37ec6fd2b89102e2838a9886930ad41a443418176102a061cb7d0ac6278202cc059018503be0778340802710ec009489d83c232ea3d5c015253104960ff81248db34cdc8ab44dd8f56137235dc09315d51a7e11895468ca360ecaa94641934237e22e2c76f1b0514363b3933289d30e8493044e3943a4ae226dc0891da9133634b8dc8882b40bca9d43c783fe2eda1cfd1492d890cde0b28adb293a526c1ff843108663a5c3d28cc502d23a3c3dc84350882116c19b8b871d0210bc0f083dd099a303a19bc1bb292a2ae2169c36f1c1109b621d826d05450af621d98bb070e09b215bc5e32a9909b6009829884cf31d4996862728c507e62f5825283db17049818007082241520bac2670c9e028c07380130c4e141c0f68417086215c40ba8659211e0adc26b8161170239dc7318c991cf235ac0e9809d0f7a52ca0bac1ed0826330c07385710862105c28380eb0f96193cb0880130c3207fc613956926ae07e439c9369339e05d413b963d02c2086c9c7997683db584430c864f03fe4e743e587670f6217f4073850701464da436d894f14a209e4a558abd2aa253a4b81986d03da486c50b42678c9e039c0ff826704da294415e86d90a1d0af6133826d0cf60ad43d280eb0f96004c3138779069e407c3e5897a84db099c3d280eb0f96193c07380130c4e10c4bab84811da21de41a7901e84cf1f2c32780e72c2218640ff826704f252ac39c8c230ae244aa133c64f01ce58440ff82670ae209b415982bd0e7228ccb6d822322550af620b87cb0c9e039cb08861903fe1de43d88c231f9a266426e426d84ce53cc07587cb0c9e07fcd348373160d099e24080e683f31f2c32796110c3207fc61393571e9a1ce426d85711a0107b69e3935282eb584430c81ff2eae1ae42d2896f0e72340495b895682cf07440e981d5167904c68208131219211fc849413188fa125c81e410bb286042c855847f2299042e23e8497214903b69c78a1681d71f2cb08810b15e203b407587a5057903ae3e5813081cf039c0dd80eb0f9630a40858af12c22550c098c64f1315042eb0894ab01db1ce44c098c881d718645718c2881cf27d401296d0802710e407580e701da5b440098fd9087a1dc43b586191f9a58440ff9569184604c4915401381d601e4038807301ce03b4b6884131986042c847861901aa566c20b801302ce09dcd34821704360b4c5f6993a82cf01e4039818501aa566ca77809330e208c4c9d8471050e4aec505878081db004c073833681d7)) (q (ReplayFast.packedGroup 6 0x15542a999e4810315642aa85531e1e3c4424c93071e36223444988591132238c1fe83f707ea152c78280810c0e05fc13d8f0d06560ce4ba78f0a95672c145598f0f1e223c742de8697260e3c6c2a4c88d1126226447183fd0a923c143a396d095672c142aa855315663e9450ed3071f7628744494b0589322bf624b8faa956728cc2db888e946715542a999eb340a3eaa50ec17d3405241e24c888e914b15542a989eb09265232447d9eb114a5cf22c0c5b72e624de44478581120d235e2ab85530b6e00dc1e8888d1126226446b99eb1f363ee4389850493bf4c6cb19489f913e5cc2431c8631f29262e41c88e690c709fc7a484171f1265147be45498aaa154c2a4477b8ab2155cceb423784620632027c5cf0ab2155c11b804f255a5bc41f3472da4f246aa34ec37d2ba9192e042917e8ac308c403c976f2ea65d1c2b080b5293e516c11c46398eaa122428d461d93be616cb8645cd83be660a240c98b07d9060e0ec809d02aa0d5c065813f03050aee325838913321a72088c1111a1210ec2408439074210d43964111890236cc30e81110ef60aec1ed8de9087639dc603872f110624dc43287c50d8a39e4ae1951518990aee1ed95f101261dec118843b235e468c2d68d6b0c720aec882820d007a39dc6f48c0707a25a8c08f8863111e220c3ee886526f617341824639869e0d7c73d9ac7002642a2088c61d1b6612044c784390c720e843bd991702211dee1d083db24f118e615d834f043218e40f2877b001a136a3bdc6c905e118e61a783a115fa6b1c009877c8c3b18741a7826c857702d4d338ab30575187637584811b6610e415e83a1174e0f6c21d92790c3a62dc44388f3322e27c473a461d984232ca2c7c62d06be6552271c62710f513763169172890338d41da8db287b702d410b97e134ce0aec0498ef880db59f4025806c827b1dcc044863881db1bac21b80ec821744448f9906923de06348ed40ed827a137427180ed07b61dcc3b4834f021610e4c3387cb090225e4d138e25049e08342c795a089bb138c3bd83db827a042c37083da81db10e40768041086201dc03e8171800e015412540ed827a138c3b4810b30ce1f2c3bd84ab02e2137429a82e506e64dfc287897909aa54ec12780ec89bb138c3bd813d0c3a362c006968482e304f40b89901001a362a0b8c7cb027a1da4051853506e64adc2558d8b0a1e003400784d509ba1cfc0b8477b827a042c3e58769242a25e4129473584924852271c13d02161f2c27184170ef61cd439c827b001a1b8496844e38f96138c20b877a89c7138c09e810b087200240519867165e1ce439b8a3330a2313c5828079242a3e142558cd5199e334466b835314392c16125824913ef10c400344e3827a1f2c271877b0db6253a271c13d165e138c021857889c7042c21c80091466177427196f51851138e6c5813c8447584ca158b3a827b1f2c20b89f7086e088c4e5810b0872619c09e807d271e1fccad6424d843626aa09ec77d069e002409e9705276a1dd4126820d043637ec271424d8012093449e8b0489c7138cad04a99a24e44a428b912c93ef10dc111810b0f9625e4c19873913ee06e40e38575184e587417649f7882e042c11189cb0872619c3be85fb0bb617743e589790e721e8cc199a5b347a17ac0518167135637ec271928722e1088e4e5810b086e10c420884170efa1f2c3ba93b52e0a10e4004813d0446177400385e98492180a111c735021610e400487cb13ee06e409797210aea143c2f483d7044637ec82849f794d201f418895ad044635124e5c65532bd233e7f78bed1fc5075662781d503a62d7a2c7c28712c504c6b26802f119d042e32787cb0b8e1df41ea85c10b16028c21c84370712042c3ba873930da5034aac827b1c95042e32785c70efa0e242e084370f961dd439c970513ee0f540519867087204c43918c4302162a6411d858f1396125c63f410bb50255749bf801d130e042a621cea519aa34646788c4319fe4d7c95c4ea58476163c63941318c9e171c2e093b507b210e40048eb514c65d54129410baa523a940858131218e063485e4eb5887216342e38eb5249a484275ac5c104a53a96a94847f092e47b2739d0c90e224312725c2531c4b4ae4ad64a1d8a7a46f20e5c1cb143938560e593a09bf3072c93a40b7839602da6f2c1cb22012b0e0e58ac28c73072c31c4973839625ca4e7c1cb139d32f60e58cbc9bbb072c82241078396041a1f8c1cb07e131660e58c5894a7072c5294bbd83962ef26aac1cb1d4934760e590a099cb072c9054bfb83962fea618c1cb2aed023e0e5808e979b072c5e64c278396519a320c1cb0c81119e0e584668b8b072c2e24125839604925cbc1cb1bf12cd60e58d54965f072c86b461b8396186a58ec1cb24f52c060e58b1c95df072c6134a2383962bba4dbc1cb1601269e0e58f14934b072c789499d83962cba4cac1cb1bb926460e58c3080bb072c02e498d839626da4c5c1cb134d26260e589a48ccb072c33246138396184a4c3c1cb1339260e0e589949303072c4c8497f839626324bcc1cb13151ae60e586b892ef072c4c449758396261a4b2c1cb130515860e5856091f7072c4c048c5839625fa434c1cb12f103c60e580f08fdb072c4ba47b18396259229ac1cb0f6107360e581cc89e3072c59a436b894226c2181c1cb0ade) (q (ReplayFast.packedGroup 6 0xd462aa85530ab23aa40b28d2501ca013c1e480350d8a1e340d295811d6210640cd81950c4e0d3c60d81e7344e392443c8df6862f123c7dc40e58816013c1e48419006a039435a85a322c200d407286b50b464e5c1a883170816013c1e485590aa61cdc20c85c305ca1db431f808915de19cc73440e588160c5c1a885a3287a00d42a996870a5614b46628799036e03941728117076600fc715846c8b470d4418b840b006a1e4c2ab8553095212bca2496870a5614b466287a30f3206dc0df95611a4a32e47668e27086a10cc9f8835b17223b24313998b1ca90d46d088317886200d41a884af062e0b5c0d94317806a0d44257970b095215642aa855718323a8c72393010b460c5c6fa45a38ab2155401a84af2e16391c2058793034a4fc421b8627321e3aaa1a8c03505ca10c42ac85551cce102c02783c9083210e4218855928925ce4a06955926d211b41a885a30caa2eda236c04f1e123e7c7cb8f4f1dda67ac11f846d115d168e1a886551c45102e2348431082611a401a82e50b465ce420545a38ab215541c69851054235ea205c41308d200d417293690816227c2ac89d93442229498585a3182a390c5108df3062e3e5a2d1c89f006a0b94d10841308d227649b480f70d8a1e342ac81ab034a1e1c41285a319163934c5f946c904b00d4362878d0ab206ac0d287871746307c189946c8b4700d423482e5082627642ac8e6f006a1b143c681ab104a168a452c0350d8a1e342ac81ab0aae3a6c6538e45182e2094753440b806a15542a984a9095e229420588a9084a139427387a3037e14bc74348a9806a12a425788a533b6102e2ac8555114e109473382d788161e6c16b48a789ca54bc27348a5914a06ce2ac8557036522962aa85570aa634941ff8ec4913f0b8c01a42079e12013c01b82068dfb1bf47a148638aaa154c7dd8f3733d23eda37ecfcb07ea3efa16bc79905ad17fe23f99e287d3170c3b6863f0ece32f21efc5bf0d3623ec300404f8ab2155c2a9804f1cfe06ce2188e64816f0594468404f87be013c7998f09016e17fc7d540b7809e00d42ac85550aa602dc0d98e871cd22b54b918165084a0fa4543841883670f7c44f40b787be15642aa80b703d206540b28862816f013c7d183df2e3e3c2401a85590aaa06cc3c385531d0e39a456a972302ca02dc0ca8c0d170a079c71d89930dfa170c2df8faf1f5a3d4ccfc8ef28dfb10242c986fd2af21284289404f87be00d42ac85550aae154c2e3804f082222947438e691cfe2b54b918165081219cc0ca83e919ed2296027889f83d206540b2889b8ab21554431c4311ccd1e9e7958ddc87c367ac97b962c809f3c2402785a302fa3e22027c411082e156479f8f431e6e67ac45588e307c242dc2d187a70996151c79085b5009d1e9e01a8471094a3ce43d382e11e511e9e2aa8f93117a22a420899eb1e6d17fe0be85a38ab2154c64b8431193d0f862aa855303021d6c2a643df9efa57dc01a4081ad7e67ba01acf0907be00d47ca808107c1132e2ac85531cea10c47314081806e16c41e8889311c667dc44b8839261a3d8a01ac3df07c23e542d18081082200d407b85fe806b3e541f083df0b4602042088fbb33ee239449788e3121e1d542658f37094e300c01a8fbd1eb23ee41488a1b265117fe7ac8fbb1e6e67dc4c5968e8997168c1ef83e11f2a132c7db99f3117a2384cfb8fba89971044040cf9507c217fc2d18fa507be0f840408f950ab2155c7d5875533ee238c48784cb1ee21e9c1c6895707fe3a9c22d8ea08f4f68441ff87838ab2154c692845b1d3d17fe7d38ecb1f55168e1ef8f9507c21564b3d88ab11c667dc7b185592cf65a2445745918ab2155c5a143df87be3e222a4c7111b5d14160048d432eaa25cc06844698aaa154cced83fd87fe3a1a1efc4711f2a0f842d885590eaa124c23e849707be00d47d384111eba013c7db43df8912124c3aa85b10ab23ea42088f5f009e3ee201ac3e11f2a1d542d88559006a0ff42348f2108220f7a234c559082257cc2c695ff1eae013c7d843fd81023e8c73e8418806b1d542d88f7d0822156401a8f2107bf3cdc027c29125b500d60218c032be616342c88e5109ae3d242ac803505224b6c7de804f1ed20ff477a96f307bd0ff66a180550f4229dc91f43f5810e15642aa99e102fd0f860408f9087bf0a4498f420793be4d62040c41707fa3e54209820707ea3c3c0408f331f5667ac45788ab114e20e445f889b07be3e9c23e99f287bf14142348fa30ab2155cb1983e107be4cac7d6804b0b963d9c34b85ff048e3bc2282c5bd1f5a3d4c01a96cd1f3111a607484a32bfe134c2ca858d0b460fac234842b0f4e15bc28443fd840e3e542db99ff1e110fd6103841710c63e540128f7d0b6e0fd44478f191e360ff478e86970a9250ec78143fd8aae154c387850511aa55aa1fac48d340d081e04084170826218c7ca8f111f4a3cdc7dd85550aa627ac249888d11261f6445d88e333e6152c7db8173040e3ec43bd8ef51a86235a103c8a51eb2124c4f5888d117667cc7db889710721d1c01b83f5004a3ee41fe8fbd0d2e176c2ff96d10462081c7b943f5abfe134c2ca87831401020620b841310c63e542aa855301020fd47d2849914390ff62ab8553113d0fd67ca88630826105c0408ab30b56241c57e8ab30b5602044838a3282ff) (ReplayFast.packedGroup 6 0x14e45b28b6903571cdc56841a5b2b21bbc37993150a6e2d946278b6902ca0de20c0c6ef063e047c3df8503102e219449b95af060a5f34d238065041a17ac1288b5082ff1bbc18f811f0f7e140c0ee8b5f02fe06040d2881710ca24dc6b3814b2e520c140c497cd348e012401686a5092e16ac36a97bf125d06965af8883333d060618f811f0a065db49ea839d069e23bc07b818082ff1bbc18f850303ba1bccbf28b65189e044c0bf8b690a6e5db49ea834f11de0606432893705dd05fe18f85032fca313c0ee86ef0de62d940b281810a5e5c940bf844116ce30ac9ea41818e862d741aa977082ff140cbf28c4f02ca14bcb92844116ce2324ad3875931ce234a0bdc8fd087605ec7498b85193e38ec6b8809d0f7651e405684331cd105ee47e843b02f615146bb8b8b1c8202743e39479015a10cc737417b91fa322466d98fa820b04147498c9f0a8e39d2082d20f224a39ea072c4a11eb502062df89770b49013e1278d06806b383c361401b895262a2002c4370a25000e001800502f6060400d82d70995006e0d98002800b05ec0408f09009e15542a98f89000a006c0be854b11be238c45d88930bfe4db420980811f6a39f47e1401b800615bc277808101ca013c01a86c51e6a1094d2e9857082605fc7918f431dc6006c7a085bf0bb668942fd86010a0e13643498106800b3c24027808101ca00d40d280051e82104c7a1936d040e2232002cf09009e00dc2ac85550aae154c0be854b11be239c47187d9102a224cb9e857707ce0014082417f800615bc0408035084a015cba5969d263226744bb85071d3a1cdc372417b809e05fc0bd849509063f1c7e081ab1f660b0c0d28fc88587013c0bd849502fe3f1c2418fc103563ecc01a84711e1200dc4c6813d07660b0c3ec888d26b10b0e01a877b0b223bf4b968f6a82f705fc072804f006a3cfc79e847b1e7206ac79a81a51e8205ec46f82078fb21dec2c88ee32e5a3c8a0d5ce7d0101069602785ad1e1200dc4ef83ce82f700d4072804f1e7e3c2423883c90aaa154c4c68747027a15341d9817b1e5e17147908231100105fe07281a5009d0206072804f010205fc0d2c48f090e3cfa0bfcf0902fe67ac44c888d13fa013a0bfc08109de03940278f090aaa154c7dd8f37034a05f42a588e31126222a040c0e51e12013c01a85550aa602047dd8f371f7205f424a88630a96238c44993eb26da3ef47df8697027a0daa040c0e51e12013c01b80350aaa155ccf588ab113222fc471888d0356081c040888f28761bf42bd845302fe1a5c09e836b1eb905fe0278f09111e16b40728fc902fe3d02103cf0933d6226444680e5009e11c410382c31e8216b4cff42c3809e0f241618034840f11c402783c9006a12541038fc90587263409e8418840f013c2d69a6e835703940278f091f8e3cf424a817e834b039402783171e6d060644d80038aaa154c743804f0792000c2ac84330aa606946548f0908762e3404e8d7d0c9a11a420c4003809e0f2401a800304fe0604a2583ff086a106400485c3165e5674a9c852b03825b6c35a8673085e081c0d5845b1e3d06ae13f878d0356155c2a98e2733fa2e4476482c32a7e371a103c5c30eda18fc4c485a48303000c13f81a51e1215642a98ca918360604209840706a20a2c10387830e7e3dba0c0c5590aa6000c0d28ca9183605ec13f804f079200d4362878d03561e1c20c8181165e1dcc2958eb10d1a1e0a103c0e501fa3c9a001c207018a06940728f09009e00dc1e485590aa610d46548ead1afa306c0bd83e106a216cc0018eb129ca5c4472483f50f060e2479743f58ab2154c0d28ca90f1a5734ab78e20800715642a981a5195205ec0728f09009e00dc01a86c50f1a15540d587870aae1a343c1936d2b9a223444b8e2111761ff475780032cae4b0422a817d1e710f862ac8553034a10d4654817b183635f406280e51e12013c01b80350d8a1e340d587870826004c32a864b1d62028434687f50f062264cf58862840f069402783c9006a155c2a9843f07fe10641038c4f1b0a2cbc0bd852b03021ad422d877322c1081e21f83ff040e06942a9837b030205ec64f418181ca013c1e48f091f3e42dc79783f51f4105ee0728f0902f6060479f4207834a013c1e487930ab2154c1038d7d1b1a35845b5944b07fe320420c862733150d4607283511e11081e10383ff087d0d467a1817d1f95081e0d2804f079200d4362878d0f0e154c20c94490c4e1954715820706a23b6472c875f12a22224a5e43518f2651c401a86c50f261e343c385531cba1d7c99f894c840f1e4c2a98b4f1982662c64741a59e12013c01b803502e6069421a84330012081c2e1841306a20594ace827f07c23e021a8c035040e03940cd8773069e189c0d28433086a1b143c9878d0aaa1e1c2a98ecf17263b4ccc5875f1cae25349a8891d2e1e361a103c1a5009e0f242aa855307fa10620d2c5550aa6156475481651a4a039402783c9006a1b143c881a5033606541a78c1b03ce3924103845b096a13bc75783252ba1081e2a985590aaa3aa407283510336104c692804f006a3a7c1d9840b1e7e11ec2438f391e7a119464c8f350716081c4c68f408817154c2ac8e9f0aaa3aa4072819b1a4a013c01a8495091e120c7e08fc708ca32641c58fb3131a081c7e443b381ca013c7a184951f95)))) (q (q (ReplayFast.packedGroup 6 0x12541e88449112e1d1c40a92ef221e037408191048247181c88991f9115a20cc486812305fa1d1c97740758d2e0aec9208075076767d40e240758d2e0714092867f1fe2445c88c80312382160c03a42bb8cfe1a5c09281c505760ecc7f89117223200c43fc9311034d0ece88982bb84622dcc0e2c0050d2e47440029109024a404401785b5239a1a5c2fb82310876002433f91871e624ab434d86930c0e20cc04081c4839720d42c1930e838b24343fc91d282ef00bc7f54107a39252448874005800a0494118867f020e10440bb8ffb1fc2284481441778d2e4904118867f23ba18347989112820f1a5c00291f8820704fc0814005800a041c0bb86970876002436291650bf217dc34d8693082210dc21981c50ba6072c8d4813f0a222e940a4828fafee0a1a0e5c43714f6041c06e80050d4605dc21b843b001217dc2fc869b0d26071420885d30d2e125c362916508ae230c40a85a1005a20420e2c49f2da60712083c5f90bee10ec00483e10d2e10ec00480050d8a4594b0e85f90bee10442e990bf218e5aec85e4005ac3a13bc2fc86970bee10ec00485eb000a432425581cb0d26408c34d8411086e263408385d30a120004bca899905761b9c38081d5069e0a3c1d98d350a864eb429e8b7f1bf900160028177095610442fb85f90876002424f85d328c246cc09f8c0a82ef049434b901b0cfe04940bb8fd52c3a1a5c11893b3203a1fe423f891334263f9223fc67f024a3f540be86972766125c48887f882ef58740928697046219fc79281cb00524ecc0bb86fd1f9e3f747e8847f01ba16d4956855b1dbe32c441785830a7e696237ecfe702fa404c23f80dd11823fc20bbc8cf20563fbc7f18ffd08fe05dc57a43e1893e4b44007869b0d2607163208b97130e291c26a81c4839717e424f92d1001e17dc21d8009152a3ae4b1186b509aa1f241f081ca8bff12ac2894505a34644148d989e321690e6e07982ec824b1a4c34d93030bf21a5c2fb86fd08660e6c95c812508310e6e2fb86970bf2091c981869b0d26141437e843708665d842ff851308e254ec1cd45ff8a2611c421d97550462002433f97f73062562cca592e906fe06e413a897f2572169430384052ac617fc8ac904d282a44f2282da910d261a6c11182470bf21a5c2fb843b317607c428286fd886e1442282c2a306de62ec14e924d2eaa0024a9d86c305da014c28287ed27a668d44bf93a88d87396c4c046b1978635d46a097db1ae11a369a591c48c9712bc4c682e51331187e34b861f0c9656e43f9895309ea645cbc193ff050d192e30f8c030d2e08c48b1868d207e192c143468d887619fc3e797f730626a44974837f16c228dc51d8d710d62313a325c697054609fc30f8c0304625e0c27a99128c3f187c34686970462043408a86c30c960a8c1b78edb2c9e44148d8905d0de7469c0c691ac8d871a5c14e864b8c9646aa30fc68d0bf21a5c2fb843b0cfe044c30f829d16c228dc51d903f189e1f3cc1892e906fe35c4358cd4f297635da30fc6b11aea2f0c81f831f0f9e60c41bf8d4131e6187a358c115021a0a8c970836f1db60b7c17282872c9e4c2c516843726e9187eac581b730625fdc3e7843b0012085c30f8a4717f91a3634b87f32b72091c9d9814712a6304438982e52569192e21b90d88bff52447729272844757e434b84190bfe00141118697053a17dc2df86dd2751088e21b972d15f20014370843b000a128434b864b2bf25d5411197f72c264ae439f8b80844710ec00285ff0d2e5d54325972d2bf213bc118847108761b14111994b25d209d495c8c4f0ec635dc4e68d4e8447584c11191872922410a325c5ff0d2e08c400284712bf219163f98d488c0b44b49fb92248bff16fcafc87448b8b299c28745a3a33a47248b4885b23890a3e0008389189d069e2db994e826f07843df806b0a060c9cadb9591029e1e540d681a7026d01ee147807a8b230c241244585a4d62dcc8a741f18ae207c22abd0112bc23fc22aac30904950e2e277919486cb4b3ccd242ef88560faa161c2a5131e2942000c00105dd081ec9092148003081c00482c307161dcc2e1819b25661554171855710864d940b9810f00023f4c1858617043a1d32000c77304621d1cb09919922f24684882800106c91566125825300aa46da2aac2c307161dcc2aa819a8aaf0b0c1c5877303360a042aac2e307160b0c2e187730ece1db44218207001260a4aa885550a6a1b6c52845558c32170c3d486b1049a2c8a001c00319990c6600183188aa7000c3a4454d80061812297c0030b09132e00192ea891f000cd2444838006579a236c00329d511a60018828836b000c0da446580061f9a22ac003104d102e001879687fb000c48143f5800624021f3c00311fd0f863b787690a690e2e16186e107150ece6b092371ac90e7625f844687170e2ca7382c310864d94051819b2566254c171830f2c261c84c9091aa85870b0cce8838b030a4d9417780a30c7e193c959811314d2144cc8b841718721cb21b5c513325d014e029955886a3450c978431780ba08b2182c9cf04f50bbe4218645022601e40d2921485870e2c1784251a96a463ccb842078716079404492af033235fcba341b388324dfc95c41a58146144a0c0c5112bbd05fe3df8b390a06077408f831f02fe06044779959034a2dbc9b28c4f27e6) (q (ReplayFast.packedGroup 6 0x12ac24f857902d224e415d45799396211a18ec005349e672c2e093b90d261a6c2fb961d082e15e418e8dfb067e26aa18ed61d000a105c98190350b8213b42e593b90cfe10442fc8f2525a211c424f8a0d25723c0418e98f71dbd17e621b83d70a2517de47d84ec8bd31f043dd8edc8b670a8c2bc459b8d9206522adc017272114f64158d488a1716f412944ed8c0200142fd42db8126665a140c2db0501135e0029980892b4edc11c448ba2324fdc8e9446f8156033ca0d94da87bf16d414884ec86a30d448d996950822285a1a8c6c5082e1fcc2088417236642d41a89081246600cc922817d2c5a1fec41b891f22610d468d985b1216a41748d691a7006605f43aa835087171db429a434b9d820014a18428faea61a72018c037006200f47e84273ab2a2b120b5cc7902d61cf42d28273298508ae2cd81bf038e28ac70a827306950876a9d821f2519020610e98bb01010876326808081730e1c14c4081afee40fc05c8081051e08ac1ef97e10876087423795d705065c5cc60828b071609d4006807701720204129446f845611bc04080b9051e0f7cbf094ab21cd11be05c8081051e0f7cbf094ab043a1c44ab94283a4021c448fe421d81720204147822b07be5f84118843b0496094c10e955900ee5d54014804104ea0a0c872957321ce12642c0446da6ea429a1efc28f04560dc4d51438ba30a1c448c442db97c60c946eb42819bb6384a115c28f0172020421d822b05c6094c22495588457020411582e10502575cb8f830e850308ac1b880b901025f84a559a270496087cbfb843705521b7435a850f07161ab481f422b810202e417382cd2fc20004115827731a63caa115d7f7050240fa110d1b92336451c8dd412b8876002436e86e31485043e12587a104a502e6bfb833281030014040838708c6043c03c846d02ba177421d800925ba18f4c5d4081800a5fdc23182db01021e94338866b0d1e60fc13b92b881030014bfb82db08c601e4236815d0bba0204115801501720b3413a92b90b7a1a5455840b9800a01e4236815d0bba020411584630256043c18787a301710206002807908da05742318081021e1e8c18480b9800a0f7c1764081800a118c03c846d02ba0884087808121fe02e40228a54860b6a345dc83251a090206040869b0a6902060028079242a118c087846d02ba177421d800900021e6431080810efe4dfc1768bbd016e5f1c662410f800a01e4236815d339617749e1846308765fdc0898109021e2924c5d95df05b6144c28792b903d204bc4f3830488db001403c846308da48541c38697054511b62e0800508760024b0e99cb27724f5ca9d81bf11a21442231d5a5271d112610e890887c32c445e89624876718b4ab3434d8726055423641ef83de4d0a195c079203103d621a9354812f024c04b843b0bd1025e21e832b0f4a1e74049959508c611bc15a80972ea603d43d792b908920d341a540f588de19ec21d98c507c1025e21c846f0cf6289410c82b5016a118c3ce959501260ecc118843b087a0cacba9976f008a03d404b840708260f8495c868508ff558ca8240f585e207f401380f52fa629841f0446f886a10ecc2f4463812610ecbad843530bd11261c78c790d110f86bab829c876710ecc4b432b8876625217ec4d70a150b1eaf2980085773f14a6241c589661ae4237412da2aa42e424591ca824b014421740ff800a10ec2e8408db39e1742002c005086e023203dc2a300f5001607f800502590346151895321b1001607f843726ea11c42fc85f70d2e10ec004867f04621a6c34981250b4a181c20281c5000a5fdc1d88cdb05760b1c0689109208642744aa8eff02864dba163d2f9206e050c1bf8ba520d50aee863906f02fa47e2002c2310cfe1a5c2fc85f70876002407f869b000a10dc34981250b4a181c0e2843326ea0adc14341c5a0ba46c497c9104825b10dcc8b40ff800a430434b91f30cfe08c488880392b7204b433f8697000a47cc11895b9222241a47798833121a18cc3a3883721822634238938523dd0346981808d213a1a5c88b80050bf217dc7f8802d0282645c9ba80d101fe44648898755182503fe25f84710cfe1294889910f01ba07145d2817301fe202c40788bb121a57ec22b91030b0615ec170862f0eb6441a0e2c43b001210cc23140d1811a42740008a1919b5023604680d126ea001434b82310cfe47cc88895b9202a378401795f7025b47d455591ee81a30234002861f0bf21a5c2fb82310876002401f963126ea47cc8b591ab23aa04b42c186070c1a183c2d291db23025d5406880171f8a593c19582d5233e0bd4c6a883d058d034601f82d901a2467c42d91e4825b19fc8f991112b723b92046c0050bf21a5c118843b001219fc04691f3222256e477286070c1a183c9ce91db230202546f09a0900864a3a046c08d000a10cc15d408d800a187c046812d08765564124408d8876002434b8005038a139c27585f934122c0cc8b808d17010aee30f976104910716002861f0d2e07145e2909f21b21d4c14e41c5800a17e42fb843b001207149d486231bba1174c8b41c58d2e05fe95c829d21b10496462897705d9048ebf6871e82070ee41dd926280eb2db45ad817f16d5001603a81c5000a04942fc86970bee08c421d80090cfe1a6c349864b01022554303812307663fc488b909d0b66) (ReplayFast.packedGroup 6 0x140c0678b8b01c6060e5648d7723560c7c6f883b5055636fc70f82572302004cadc40cf9d26140c06789191c81033e749850303ba060c74b99a5026e23c447b8d1523564b34444831f1be2202c1559517194a387c6df839302aa02ac22a8139019d060e7498503101e5e2447688f1103a4b3440897f7235632941559a911c3e060c6bb48119d26219c6f8480f9d26140c68a806b018a01f480a40e39d26140c0718e409017259cad28e408fdb0a8c3f682f08ffb68fca6495dd21d11fb66ef82e68fcf0dbc13647dbaa4a4dcca91436b88e20daa3e7c077024a10fa3e4cabd30f204923c3c43921b1156e3c38d1287d70fac1f685950ab51ec62ed862e8f5f176431747ad9d2a0c9471e47ab8cc265523cbc43b2f250bee9ce8c3d0046117417d45698e5615a23cad53d2b211c663708f0686470c8c2f8899f07561e3c38c47939a1e342c16b8d0c8deb52f446d9452855f2524a8d82ae835b1eb40d68aa888af1bd422b46678a8a199c04e9a528f23338c58f478d85c23a2a3c5c66d2429109621284188f0f492c5ba91aa8f071454abf46bf887e550435f44cf8836133a3bfc973281918f63b6863c826f17c409b477b801629c23b7c7bd2679192e4c28d288bd31f142f445df893e2b2a177c4ab0c9505de2ef82ee807b00f40bb445f83b633aa07fc4a101fd008e011845e85af141c16b4475847611d23b3c0792b591d7ea5190f48ea70d3c9dd474db0722c1a312c01d1add003e00786248db349bc25e468387761f6a1a2c3c90689186614c8a38840308045204611851618422a9c6830aa515ce00e87aa89e30e8436c44ed81124bb217dc98505f50d0e5e684f081ff071c6fc40b981720b7c3a68079046203fc13f837b2ab211240c2c28735e103fe05c80792ab201540af8005134902e6aac805502be02e4257834b027a438205cc03f2ab2015403c815f000a16f435d975500a602e417485bd00f20014028861933be13b413e8c310bb20d0c4bc85730a26228c28840b985321e8407f80b91a8600fc0af9559249a32ec2de86bb2bd212bc0c282e9148a4f6c783851081ff1e8407f807881735564089851300aa01e400080b9086e57a4125474d895a32323a4c2cd06151806300911a8483173c120964b13c9190625086408dff630482e44c79a7e6552180c301296e06a426388ec8df761c44eb86ff0df623723a2c54321f62bdc2b3472d85e20034c9d471f870e634a26ec36303ae151431684dd0f16517237ed87305d51bce96f90688d3743448d545858c325a4c13b413581566904cd285eb026a23aa127c0ab03be1f14cc38a0510fe17ac09ad34d026a093a008ccc7064a2ea2006c03f0022092411884d70b0a003410b8043050e458a006c03f0022094c26b800d0d39161626b92e08023135c151837b09ae010c00888612915004626b82a306de6374970800b002200343648ee1053a095402180f722c62ecc6848c411a2a33bc3748b4b0d35135e37985bd007e135c379803f00861612379c6550016004400686c91dc2010c01f827f18e6094c6848c411a2a151ca4746e995920cca34ec58b2d011a6e2a392f28cdb001412945858b7a37122afc5430c8d138e28584ec899f122ca7c84cf222e4fdc8e844cf899e4fdc48f91c719c24182267d043221a4424d6d936c885f00c47ed8ff700564122200c401085d12c6902979c884f0d9c8c6423783be08da041c08311710a4e3e087bd1ac508de3dd9a1f227508d611a917b0b0905c6271931481a303446878aaf1a290346035855e800f1a6c00395f9095a0bc2003c69b084e12c411b80071612034402a81710cd9034611b80070d36109c25884a7082e5564149869d099e229c068469d88724dd2149c29324b105c611b8170899f08dcce79052884f066c11b8007099e328c34e91ba8527495c92d9083226a4974584922d235508de02082370822049421a8076846f1a6c3748427086210d421587a90dce12b42539a0f09ca08dc9ba9258846f1a6c25384ad2bee105c149937500fa496c8419251046e44d2149d25f249e495c14992548dd30f5434d46e7882e16ca34ed1a10e2a46fa34dd5f100821a6cc9d466d8cda344a34dc07900821a5403b80552bde092a34ac08910ba5752349cb37156d088e1118602824b015c0924403887e100c217468f84a61a2600286718b7e665a325c34b21c203b428945818e221602284c5db09d911a62348853055d11ce2388685274e0582233c6db08261db4218841700021d9c327863f001219cc577842f0382514437084670a12620c8f78473161518f64bb894e87171d9c1c5462f8b7a13b2222d8a1088a323a0fec1fd00aa01e4123862f00820f5403b84390d9d18be1a895f700f208c402091ab341210443f9917720ba18bcaac80d501a610e407a87b126ea287c9588ddc8c5f46ac31786f3249648cc92292390a2e3622317c54f1532362230fc6e90e4a1b1c3da83e712690e6e1cd8017337608c42ee861f15cd0e6e3178471001e581c85a839b244118ce2ee84ec8c5f17741a546219f06547a30fc5c109d918067c9912883230b0c87f418f831e06440e645fb807a515a2fcc03b00725dea2c5c5930b1613b22e5d0ef09d915e642388fa867f2f2c59c8bbb34822f2218ed15b108d0aee00285c1277213b434d85f7086e104420b831d0a260a8c14e833f07ae))) (q (ReplayFast.packedGroup 6 0x93661a8a0517c1088e01793250ffd069654184610819060e0ec94fa817b088c00283d3030610c41a585dd0b7e60cc18182ef027a15bc2fb80bd13da573497a40bd817a060c1a58223000a16fcc199a5b0b16093205ec5bf0446001416d830334b6060c52c834b0bba28f41308255017a029c13f81a507a615bc2fb87230862168c2b182ef027a08c4c5d82492ab20c4c173834f136e26c42bc841908e214541f9832f0c0a10a42a588df11ce22ec41c80d90c0110a685a8abf140605f4a1b9076865f5ea41cc8adf050251540aa96ab11650c4e92682dc834b16fc111800503060d2c2ec90dc83070d2c2ee8223000a0b6c004858b027a16fc0c189b1095e06949df82e10b6506961e98431044600142d182db034a17ac7368e9517120a1cb548e3e8307088c00285bf07a604f44db94e1014606942d1858b06060bbc37085c503064e6c19741a587a6088c00282db001216fc2c5834b06060bbc77d813d034a141cabc90e1037e26dc051807f062661b420c8183071a3562189c5bf07a60d2c28390e10f9610c42fb82ef0a1906961e981a508620c4a0d2c3d30696069405181e92b0a15bc05b85788627168c16d84ef0d8a17ac18981671c662a147384313862618842d18223000a0b6c27786c50bd6059c143871d1ce224ec71e891d085118861a585dd0b160b6c00485bf059a4efa189c5a30446001416d84ef0d8a17ac28781670c421ef4214891b124624dc44487170dda1b8471b944512fa0c4a310ce3d0f8239c431083250dda3092310c717127e22241d5865707510cbe8de91a1065e49e22d1d3ff07a510a632f862087a7088c00282db07a6106c21f4403815a198a1e9c2230a2612bc23882ef027a0f4c33385b306060bbc1118231000a0b6c1a58efb0a2611c409e843f0812106484f9505085216fcc198403095e17742c582e12d02168ca7c97330d7e05f488b931d21f10f4e1a58223000a3bec28984af08e21774177813d20de41844aa904f20c643ac1e9466784621912331c65f268e5152181c5bf25de128433383890446001477d813d05b660cc18186c10cc517e62fc90a28ccf1ad425085bf25de088c0028efb027a0b6c2c59833136e0c0c360915d2bda2ab400e819b04f63562181c303087e0ffca6e945084470bbc11185bf1b890b6e21d85bf05b5069625781a521c1198eaf682e68caf00441a98e2d064a2fca328c6610c431ef43454617847e4d2a2edd32104151426adc919689af13bcaef44cd902e233449b8211857e51640258210895307844b6440b86026aba0b8c171137908463dd83913356134458686ed0b561fbc2e786c7120a1f743ec88f9042224b4331840a88d763c4627431db39e0c741174409843655021f5c49f09a60faa0b6c73f02da3d821f8cda3299636e21d6c07100e635fc0698695159e21a458a433b97f228245f742a99a6635c45e18b611aee02ac0ee940518ad08d602b83f0833b4a548a79193212904962e0850880835e5411a819d08660aa411a862f2d2e12a426b84cd033a5c2c50098410cae5b4430b9419086a049402081bb04b655640d09631045e4a341d6906680830aa42548235033a133426b98410cae185c09284352da25064500862f2d2e5c2c1d793430f364934aac81a100ee08bc020833b0382071cc3d84091a360c3c27586ad05c211accbd8d6a867710d4b6894191402096c01a862105c2073425e992f0676385a2ebd423107e547c6579300846b08d4154ca7f0c9a01e4b85860318e6180cc59811923e1096e33981b0846b1334cb986970866105cac581b9095210ecbaa84cd04625c2c97496db0496673c2f28d1b21ed0676b85825b082e29fc13f864d34ea10fc1399399002619dc0f58079033a5d4cbb7879b19ca016c68d823484b7105c31785d70552176c348825b141630e42598e788baf104c31784d7099a12a4b8596d1087e09ccacb867700e601c42eb879b05c2092c328822e8bb7199415445d7ad2e135c26684a92b1201cc038843b32e6195c30b970b2b2e0d3c3138a8314163a647488b211821135e01284cd86f61934b859597075e0ec40dd879d099a1ec40d844cd89520ec43ce83af0376565c044864d2e16104c3e781b1007e06842f387ec895312a432689d289531e2c254850b355912a62c58c28825b455409691cc883f64641bd851129da0eba09ec13d000a18bccb9868904da438420984170bba09fc2eb85bf0462665c2ed841f096a135c35d87cf27fe061220fc13d000a199c31799730b7e665c344826d21c2105c20985db2eaa09fc2eb823109520b9c3af841f099a06e41d781848ebf1f6c210966e8bb704f431786890b7e438425784a1000a65cc1738299332e09b420985db0bb2175c2ca9755249a202c2b788fb177a5124649875f05b9202e2889a1903611a26002813d0cce18bccb9827f0b2616fc1708689048e4efc1bd841704620612333c0090126615231dd6e90c75151e5cf92a91729062e2a3809d031514860e993152692199a010c53700410c062a28300857f076c2908f3a830703b4ae3958281c74ffc0c1851101c610ec74b880b057e3452405c3b51592565c0c1851101c607ac1b3880b025e2042405cdbf1aee387c4c1825722f1038e21d8e97063e37c456495a5076a54ecbfe930b1aee32946df820d1c3e2c6c162833502aa095ca9640cf9d26) (q (ReplayFast.packedGroup 6 0x170431940f584a6344a078d4c50a6903561d28883126e0622069c7550a3502be383870d0e22132a049c08510920972039c00d05b101c659997608037001c02b9559003646ac049807300e212f41b58041285101c6039804100e6170c8c88057000e00241f4809300e21b945fd86650fa901c605780730b86464402b800700120fa404986dd00e102be03980070f62547c0d04073884a01ca04fc20d0d6101ce003805700e5024e00380570125006e00380570036024e2188073a712673c0d0401b800e5d5402b955926ea645c00d86e30dba1b84038817f096a106422d862327f901c600380572ab200243d8804102be12d4ce785e709be10cc2d287d50c25006ec8b800700ae556425e4007812601e400d800700e2027c03996970872104c321865326ea4e74a1c80f51a35027e00d829d00e3001c3c3800709de006c415843926ea10d415b92b909de01041434007800e10e400d807900e21bac15e826d06de0a741a786270ca6190c0c9809f181a2e8460989bd17dd027ec7d8e91287e0cc45608a671bd501c65648007803601c433b80792b1210d421c8007012610ec04f8a0b0a2202bc6dd8c0f1cd63a3cbc4886711d603546f640af8872001c049843500e2562404f8a0b0a2256543d9801b0cee034c6b88db9015e3a4c415862d13b641eccc240d3886a006c0388677332a10e4003809300f2562404f8a0b0a22034c5e18d331ad25e2443388eb1a8203569a682592a75034e003809300f25a5c00d882b01a6006c0038079012610ec0ee81d7274a2e8414184130759034ec7f95b70c4e1c44d30409f887635d474a8c111cda3a445788e9880e310d421c801b004e40fca1f809500e238fc736948131f64a94d5840718126006c21c8027086a0a1c2f180792d2e001c03880730462282c37f85110a2645d4bfe814908e239cc567980b093e55940be957a812b10ec74a8e3d011f0b2460740279056487200dc01b082210e400981ff000e01e411880d301aa024c07a802701e2287c4e7808f0216645c62e84a70479023e24f82fc804f024c00d84390026001c03c8231018a009c289914b082211c41ea947b06a2297c25b83852e7e20dc40987fb011e0a44518809f065e478a047d06b20e2307483640278126057c07a801b082210e400981ff000e01e403880730462042c9ba991719ce2a8c9ba8c5d1bba164c138822e8037001c03c807100e6034c06a8093086a004c0ff841900360254264873b0a461cfc61d85c92689006e21a8419012a132401380f11511001e00d8007003601e403980d301aa024c00086e10db61b7c21e979531ba37940478129358e05ac289850f0f964c2c0cec2e70ed215620b5c129000201e4370801b31ba5e541188093018a3fb4c8b91ab257206746278bc70a86494a094c01b0db61b7c21e80792f2a637406a800100e6034c3708de5011e52a400086e11bca0b9c1b98b9a811f000403c80932d2e01c403980d301aa0b8459a824b12a6287c627808f139e0c1cb0986b2811f19bc70a821f1586293200dc07900e201cc06980d50126004c00d843d0ee61db4337838b011e1554613408f81aa006c000807900e6034c3708de532c9006e00985c300f2024cb4b807100e6034c06a843b0496006c15e826d15920dbc1708035011e04a436e864b045e5de42f28439086a104c3ea85350c2a0c7437c81692b3e288a094c0130b8601e403880730462024c06290e12c4610e42098a830a261e9c9ba81970339023e03c801b04da0b8400985c301265a5c039808f1e56104c84d408f80f2006c049824b043e5a5ca5f401b812601e412580130b865a5c03880730462034c21d80c521a665b4cb98f1f0872104c07a8b2b045e0eb4ada8c5d0a221ab423040078036001c0478079087208c4c8b9088811f10e400d8512811340fc90e401b800e01e403980d301aa023c044826d13ea05ac094801b01e2287c20c80951ab105ae04784af0b6504a604789f504da1b8c23881290872565c47e846d0876565c3ea808900f201cc06a954d09ce13946ee8aa3037e1e8c138899504560882094c08f13ea09b4acb8007012610d4ce788fd08e9023e03c807100e6024c1729697159e024c0af80792d2e0b9417086dd0dc6001c038807301a60354047930b043e169421c8511096a069458e408f88720b94371809302be083403c9697000e01cc21a841901ea023c9778511149e04a4202840722cd04a6264829d0d61023e20c847100f208c406980d5096a03c450f8bd9012a4ae414e847e800f01e4038807301aa024cafb95f90b8e4b442089695082e10e421a83d3011e1b74b4b8acd22ee169400382e102be05ac9ba85a1216604a47969241045e3b6c86c416b818a1684628400780f201cc03880d501265a5c56683512b2e001c136921b02d631e4bf082cd068e2994d38408f87a601e42e384172d2a57e406985930b2a16646ee827714b2164c03c80d5012609b41b7829d02be087c0474277ad2a01e403985c7082201c42cc917701aa57dc56695f907a6164c6ee8439082e08c404980c526ea10341da8dd904ee56e4230d5630339103603c85c72bf210e4b4a859907a6164c6ee95f726ea105c04995b902be0d4410f961287a7024c07a433b8f26501a197d283245e2a949454313831a48c2181d1a10cf24172177c33b18250b6e0da88550561) (ReplayFast.packedGroup 6 0xe4c63a932d1b921cac0aa844b2b9202149b5803301b6035c05080a70fea1194422885904ba5be417f800281c72f3c0718d92828f064c036800703d637641da8c59004e073c0f181e5175a31bc64381dd028d07960f583b51bb2078c60981e51c62038e28180e283cb075c0f241478cc2095c0a341e5886a07340a382571b7d051e003900922f2051c0fc95b683c710ec76e8c351ba638bcbc488eb269a10d46048eb2839f10ec0cb81cf175207245f941cf8876073c6358c83198e5e24475934d086a302465541cf839e07260e48c74839f10ec70d41c9a96e23b440e8545285a0a2c996419789ba4f140cb843518c9065eb87892111e61374bc48ca2832701b40f58dd90872386403681eb076a37640038c592b2e013cac7882b02ff10e46dc8439000e10eca108257185a5e4476b900923020c7c09f85111bfe5e0c857406d8872044419e84350872009c088900500da05065d38e3b0872655432f8e68822301b40138439174e04440a08435032605fc627835f06ee325a0c9c8fd06ee39ba0bfc54506c2131a0a0cc891ab6137472041118876009c08840b1887635cc0588e968223251474b843b016235ca059c6d71ae1029621d8c3280db10e421d806d014a18b47478027087638f4058c35f2a0e151465040a5ab1e462c01388fd1c825dc474c406d9aee356c0138c4f087252f444388f3296e35c2013c0072e8e02cc058975303ca0af40138001014a01b42cd9855140d029615e81e5000e10ec2cf97472ea602c4059859a80db0af40f2800722be0dc462c92b8804f0af40138231000e48ec90a402780da08c400382bd242a13bc2b08439014a004c01340a580da08c400382bd242a13bc2b08439004e044c0f29585057a003c5cd406d800e0a3a011c4351cd1003e21c800f082e10440bf8022809f10e46b840238046003c21c85fe8047008c20b86e72572001c02780b52e8e001c027932f004609fc4d984172e0a001c997800f09de10d421c843b0a22144c1ea849f0b960524129938f0325013e011827f001e10d421c85110a26127c0a482ed2f4a3e1c5944023809e1b9c1a78023000e5d4c9658c4f000e10ec036823d0b82665a036c00f09de104420b8439018a500cad5958919b9013e003843b009d008e1369575000e10ec011804f846212544fc4023800e31f4ba98255001e104420b8439018a008c1c4804f06de01b4296849f18ee56aa036cd1f19e634849968c4480470e242088417018a008cad5404f847a042c93640238a2a001c63e84390876065c1ea828d0a2a621435785391895003e21a8439000e10ec12c91ab001e07ac13980d70f364dd4c8b8ae1016202cc0118b26801f09648d584350872003c2f18c5c801f09648d58417087209c402781c900da003c21c8c0d001e10e421d8e8f086a39a432f81db07aa001c748899f051a343a007c04f04e209648d58417087201b40078503039243640528e9911961c7c66d400f84e2003c052c259235610e4c8b936321b1003e036804f04e209648d58411082e10e400380a507ae0f540888ae1001e296c60988cb2e8e336a088c25908722b02052c41708721c84b8a82a1069e191c2a08c0680db09648d584392001013e12c91ab0872400413881cf04aa096421a81e30f8e013c0368c0526ee2f5a036c2592356105c21c8007054a02d4ba3806d0e420444151834f0abe2e82036c439000e5dbc0ff8259086a0f5c1ea829304ca098c560939d05f6673c275404f84e2073c0ff8259235601b421c8007018a13fc02782a502220f5c1ea829304ca098c0528c3d158102968d584a7094a46cc85a8b3102820294810404f84b246ac13881cf0a061f1c0f18255075621fc442934d123a36f421a80070876534c7358de7332a1a2c15685eb041a083c02741cf84aa096421a843904ee10e419e8e3b000e02d406b81cf2ea610e4ba3825504b210446b88c9f04c24a7470c979b06a64dc47434293a1b246aa13bc43b181a38ec6dc8e8f1cd24d3c3974271882e1fcc12cc259000e094c0038259087617041464259800e4854564938f086a105c003843b04b207ac139932f2ea65dbc06b879b01620c440858253185240ec6724259800e10ec12c85c12efa162c085976f27ad0966199823d800e094a115c439012a50fa036c417086a10e400380c5044208ac11e825904ee0a4c5d382710bc6317493f929b2062425c015943f00da6ac404a4271800e09c2149c277047a10d4003843b03d609ccacb932f2ede035c3cd80b3052613ac2f1863706f6340a149c0072ea6104421a843b04e61e64298958904ee096420b843926ea168494b4277847a088420884170872001c0bf8513093e12ac661427184a64e3a12cc411082e10e4003825902fe31f212cc259047a08ac20b800704e2156cc818a5284e3001cafb8c7c84b308f41158411082e10e40628513322e454c94d9289212e16bcadc87f6847b042c11e8007049108f62f58221087617549db823d2a764e3a11ec22b08763444343892111e610d421c98eb19fa27c4687422b882e001c21d823104564edc803422b8442105c00391fd048a406a110c4172361073632f86611b850696aa0968083431f141498d648327490c924418989de180c921912e82ff51ec289416b938e29dc0e641298c1a173c1dd85a911f2012c1dd88990fae0efc3b283fa8217))))) (q (q (q (ReplayFast.packedGroup 6 0x12642c04007a9b2217a001c003001e004421c8007040e000c00784393242000cac480110025003e0088003001e0e241bf8439000e10ec90a84ef0c06144401182df26164e3c33a402380060044003800f0712485421c843b0c0613bc1bf834f004e008c921907f2af5008e001801106fe0cca00cc7111a25004e1998439000646ac9b19916801f0bc413680030022001c90a84390a26659c2518013000610e428984710a225624008800f087610d40a4938f10560622008c0030dd610e4011879721b20044800802719b60d74a23888711e6000cc8b86e10f8a4dd42778ba7001e00649ae9a652f1a1e04bc48c0a803310e401190d9002240040138cdb06ba006412a8003087a3a44a1f80888047004401384390876008c0278afb1aa1013e02780230032095401384390022000c21e806d1d2256a471d8089811210d413b4089981a02d41ed82c1193a37aa036c04f00320954013843900222e9c001843d2fb2532c477886500da0fc405a83db058208345f4406dafb223ac9a694cb29a60282027c01104560064027937f04aa009c21c8011174e000c143943f30160f6cbec98fb04ea23ac704809110da51acbcd8e38809f006412a8027087200445d38003050e50fc1ed97032fb2114410688f511d50066036804f002208c40018747004e003c21c8007087643648008cdb322e0d7437091b3201a468c8d08019235e26944b1406d809e10e40368c5d086a178a036c011050d013e001843d2882009c21c8011174e08c40078007018a008c027806d01125f64a6588eb11e24d34458891d07e238fc6448bf9270e19442f584351c663024a3e94d3282e38240ad8289041a0dcc87d8b3c8113000c21e9441002210e471d843900220fc421d8439004e00445d384f1110a247443f934d110e22dc44188170462000c0078007018a27fc2f58e91181a327cad4843504ee39a412b947d282e38640ad820d06e6242c59e406d887210ec74780110129013e008822b000610f4a20801108a2008c013843900222e9c0018287287e275cbec980b11d663ec9a684351c1230247194023802210e40444011af2a000e001826d069e009c21c800306f6013c0118011012e0dbc03680a5000e02c413382530bd6213466d976b15be0f6c6369771173102c6689977104ce2e52027c06d069e025c011804f01622ee2027c06d069e00440118003000e094c2f5884d0166375461b83db1c0e013a059c003000e094c2f5806d004e10e41bd8ba7069e008c21d9771049a0f6c5f5804e814b0294718977117ed02c6bb88d12814b02944d48c84814b5dc44d48b9c80db000c1bd8e4100da009c001837b0046099c644406d80060dec16940118046000c0138ac9014a02c41a7836f087601b400880b304ce10ec5f997711c5902ce21d8c352ee23b72036c06d2ed65dc406b40b184da000a052c0230876000c56480271cbe32441338e110fce000a04bc097000602940118027000e5d4c05880b32a0e256c27494750f4a507a059c0b10006029400397532ede008c21d83b513ba009c21c8ba7020a1684b93832d31f60ea42778887298223cc27c94b7083902c605283b50046009c05892911c8102c60018435004610ec05283b513ba009c21c8ba70ad623c448e80b32d5e1a1c32c865f0c4e51d47268c8b0162382a059c0a5076a08c421d8d26816321ec00140a58046009c21c843b012e1f0c05880b3174e029427894cb12b6221448e80d705920c8ca07876f0eaa2f8206bc43919b6232c74c40b39592000a052c7c308722e9c059856b11de23c449b891d014a10e471f85030be2048c3c789c8816710e45d38231087610d48008c891a4e15140e695b6816308c43748002814b2f543b78c00814310d47194097804610ec1188003004e2b242c3806d012e38f446582c9198d025e72f82c91db901b621d8ba9186a232c5ff402380062b24bcf8027014a01b421c8c2f174e10ec0118b250785008e32f8439004501b6001806d0142001c12482530bba138c117843908761f5400780970b165a04a1f829d15824c2c3808bd917790286003824904a6177400a84e30d3901b621c800307b62a04027c0070492086412985dd07b6261421c84e331de025c367804f1dc20e6a027c00f000e251c0068044800710e4001843b1d1e000c03680270872001c05081eb076a565c1b38c59009e563c415817f19ea2fc41938e28814310e40598435087240140a040038006028408880b12b2e0ed40138367032d02c6088806d087634442ea89f88143009c05080b101ae3292058c43b0162397a06bc027014210e45d3800301ae051c60940d7887627742b688f711125cec72040a1800601b468a83b5004e10ec06b8cc9175a31bc66581dd0141035e60983b501c6035c0a3c5031d31038e1da843b1dba078c57982ab1c09035e0eb843b1bc615b4478891d01ae10d40e640d793923a62001c0031aed02862f88503145d000e0018027189e52dc47b8889297a3af46ad400380da009c62794b711ee2224a5e88f1123a23b4492881d11d621b42a281d7087635cc3e180a106b61cac22595c926d603dc16286c505d60e3c0f58002814310ec6b98ccf1a9a0ed46ab876f1a5d01b6013843b00da07acaca95971bb21ecc1a78193028e35cc62780e31a9e000ea5b88ed124a2074475886d11e615140eb8007018a) (q (ReplayFast.packedGroup 6 0x5e4470d802106b223aca04886d0d8a1bf2071caeb01c303840628e8f1c7a023c7448e970a6e038c0889793275504461a798d281c70314747808f1d123a5c29b8e3d2906541a070c00100062e1c0628e8f1c7a1f1c0478e891942658c0ab90ed0245035ebc880c581ae32840708e3d018a3a5cc3f8439170e10c473580ad15a6048a062c0e11c7a035c0478e89018a303a06bc0e31d2a038471e8c0f03b6047479d8887100e035c9b0811081af3a540708e3d181e04740ed8f3b110e07a4c3f8391026604ec2188e6b015a173408980d6826710c46078add15b23a540708e3d01463a5c08e81331d02141c0ed8f3b110e07a4c3f83911cd602b42e681a30afa047c15b8dec8267076c79d8883126e233440b888928b201ac10840e1af62023cc8c8e8919420504c338e96818b03840e68e6a811f04cc0478e9702b2520c062408f8316023c39b87188317023c16b8e81069e062c74b986701da303c0908e3d1d2a0474c3f84fb161a117c2be86c5110603dcc1084ba83170d3c062c0e30266056404782d7018a3a020acc08f019a303a099c0e3011e0b5c74080a302ca3a5cb9c834f06f2031674a87b5181e076456c8add1c7a0474cc381591106222403584cc811f038c062843f011e3a5c0718e8f15b22b7419b944b1942102c70d408f811e06ac71e408f9d1e023c74a4123a6c635ca071c003170d033665081d1323204cc73b81411d120b5c740843902422e1c6c18123019a200c46680e3069a386a099cca11ae60d8c0e8843908622e1c73580ad1b0651a40c540e19942074429f81570f760d84a5e8003110e2e1c40380ad26264d8409980e0839b076c3dd87470742520c1d48887194223cca5b84311d1d068e07b813301ad067e20982268337020421881b0832f1a9c35483e6816b2ebc5ca8bb1016a2ed20cac2ef1741064e687939f18190626a24897b192a54da0bfc78d0a2505ee04490cc800b05fc21d807d04620014258817a82ff10ec03e80050496015425880812bae65ac1189755086e002425c958b0fa268c40dc84330ab246443358d1b35ca09e495c991313464b1c53e417b810202248b1416f996e3d6c2ce415bb1664e2a0a8c54721b631220a3c4990b6e4cd4b2d40c9897e03220a0c14108722e1a0a0cd730a7e055c0b981d3336e360c40f92cd019a048e0568111886239aa071c2d71d02573460798451d29035e063819502a206d2059c095050e2184228903f023a19840598111257e000407180d702460c945638a0517de2e8438a948731f650bc21c943e82470bcc5fc8c8903a2382412b815502460b14d25887110e6233442982ad29a608341cf953b09a238da091c257261638dc09081230156049e0018b7882470e5c23440e382224afc0718095050e0b344eb837330e21614a734111823a025481f80b30f7a1144330839701c60a1c3a394210c5a044470497fd059a60fc71b8c8911fa1bb40918e390e5214fca0083fc824705bc7308abd0a61044608e862d012a02cc2289421050e0c941af947717de60fc5d040b388a204743308e3f1822076c059858f257d02ce6088e3f03b60224c3f811d050e000465180b32e76221c4798439287e5f6455a84ef26ea645ca90878081c7025414387a30e46114481f80e32ffa0b3439c830d257e083408e862d022238fc60881db06be1eaa08ec089314504463da862d02220d7ccc281a30f55044633083971c6e1bb42a640e388a20e5c81f872301120a1c07180d702221eb419286610f7a382412b9421257e1cdc71c946b10e621bc42983fd066a1bb4106953b1c6d044671f8e951b7a067c70e40e397f2303c0cf8bee81af602c0008be481672e246de8e8d1945025619982a5012250fc04a828707b6085c124877b2ab20a1c05982f12a6224ccbf080bd0ae902ce143808901665f84152898f0b161704c4a8b2d2a4902ce1438217024e0254ba6954f046202cc2c595311266548c27080d708e215d4ab280bd2ada5e9436c827b016e09fc1c4829729f22df46c840d78a1e13d484440b3afc20a1a04ac28707b6085c5a0409188a20a1c10b856301120f6c046d541087d02261438333012211440468089000a10ec21b8433287e4dd47fa85d113e208349ad4091800a5f82046c437287e4c2471f80891c6e1bb45fc84fb08762de41cb80ab08664f74a7b97891c66054422088eb0cd255541f383f30a3a1c8c29940898866022414383332a9e1144a9d820d056e13bc7fa941710aa23cc4f8808c81130ccc143954f08a210ec71f84330112023621b943e81132de4a9d820d1c660adca0b84ef10aa23ccc004081886602cc03c843b0166025434b824b00aa193420b808d0c9210dc0209559046219fc4aa8091010202240bd90c2812b02cc046843b0cfe01e41188005082e02e44aa8095012102d61ae98fa8167105c059869704a502ce34b8c73016610dc68740b38d2e31cc21d864d242a13bc34c85632d62113427093bd264502c6649896e811b10ccce7808d082e0572046c43300f210ecbb0808c814b066c359908d189d028629a84d90469025e06d93f50af64b0a04ac089217242ec4b490c4812346948d7896923450226044868d22150226044896923ee131488a40898b2e473c120910880db02f4176404f8b721a4a013c11b023a1f8a011c6ef07e9004e001970680231e6c26a8b96801f) (ReplayFast.packedGroup 6 0x4f41a598970b1610642ec843107e6103c0de89b108e20b5c28480a50582549405381bb2f520e64abe8662814b427cb408d6c81430014014800300fa08c48d5807f235a468c24391a3220a14f432295e10bfa423203fd5f706a101660be8c9a805300a403f80b100b202f4afc800300fa5d540af93ff021e16cc20c80a125fe0ad4ae680b72bb100a602c95f9083215bc02c80bd12ee01fc05895f900065d5403e80a115fe5564014825100062bfcaac856f0ae208c40af93ff2fc2086c07f85070e0614d406b85290e8602dc42780a481ff49e43224029800615bc02c80a115fe556414e838d0a2a0a8c92682e12eaa29e40148977016257e42b180ff2726047482490a3227a44e488f817d33ce3e4a08ed5f927260b8405e91410ac60d1444688931176238c08e854b22410476afc9393000602f403e815f27fe5f84501821b24f25f249d440ff800601f411895f9017a01648a080b104fe0a8c14e82e1071a145407f85632dba2dcc128883711ca20bc45d811d1f26432c83999e5240d047693390e333ca421207fd1e91c1a03fc89f90e9210e400c90440ff868a5784891888c814302c402c843101420a74553838c8143427c1f9800300ca34cc6b48b6117860764237407f8dc2143c00180bd00fa043c9ff80b100b215bcafc975531ba01fc05094e70239028600180bd31ba1b7c36d807d021e0004afc82e106e6689c3b4819d058602845508419149e584c6278429235901fe36f86db00fe276439f81c105c2689c0c8819c8163000c05e807d0496000c92684a122ba15c407280590ade57e403e87a10162190420c40b181fe135405e87a50b66689c2ac89710a4a106202cc56f017a000c92680090b86057c02c80e509aa4bbc309838b0bc22a2a02cc059016209fc00180bd02be4ffc2e195f900fa08c400484130ba6087c0c240b181022cbc5484059800602f49ff815f017215bc03e97550862104cce7811f00b202cc50b40598b860204004864302460a64bab805912ee296405885a4824726842e186dd06de4b4c2d2411fabf2000c05c85c30102189c287963d0246195408f8f6c8247020478f80010ee6029690d80a4823f0d3c12895c0823b106406bc61b0862103a06ac0032ab1032e02e8020818b0ee49f29822809b10dc026408f83d205941c38198809b031406a805d0006577c277804d19f62de471d80d717f200040358e410f725224047404d8fa24ef4062867f0006032c0268b61189e35c451d8a3708160aac6a7404d8196031402e80032bbe13bc0268c9f169a2c5c3dc94890866325a026c0cb000601345c281c905562dda026c05d0196013418081928223000c5a98c411a1e0c0466940cb80ba047406597951825032e02683272f2a3a62062c04d00ba48d2026c04d02223e7406a8bf901aa01340888f9d1c76000c5bc80c500ba33ec03580cb1c7d044602680d500ba000c0888cfb16f238ec5fc806b000239043dc84331c66135ca444111afee0132067ce99019e304a026c04d0006303402e8d0f170a01ac03e900c809b01740268ca300062d340f08b1701962e82026c0d735220132065d78911e24b343ca404d80ba035c3e880810196000c0888b3f17120aac56095df16ee12fc28981c906ae11c45c5804d2bea2e0a065c05d0006135c02e81110602027406b87d10102032c08f8c11300223c496695bd0866301208fc05d00d60476bca8d1481970c0404e81d7058e032c74c8c11259a1d144788e790ace57d43c0411180062d8486c8bc31aea698c3df9591035e053a06bc00301aa11145bc805d19f62fe403580d726c2023a06bc0d517f238ec96688f12f1238fa06ac0d50006035c06a805d000a10dc6878c0d01c70c849f340d7886e2e1206ac0d72996158c9ba843301a9035e1d0808881ab13bc15b40cd957a06242d040c583b22fe2047c4331c650176002866c80433a540478e3d0f82017465080211cee303c08e97e701fa3bac2be90b51d02047c6f697fd2616386cc8382df05c60d4c4af80432426124c90f408f981e023c9b4805d019a0dfc74b408f811e01746508e95004239dc747854303ae0dd4476881d181e03f418f8ded0556386c0aa844b27823a5c1ab87cd2f8a35ca047d3ff1d2a008473b8e8f09fa62d202ece95004239dc60780011d2e1b2c02e811d063e37b41be9a7505564da46b98e1b2a963a3a02ece95004239dc60797e700023a5c36591ab0a1e144c04793691c7a076c7a2805d0dde0d546f697fd1c35023e0108c0f2fce46ac289850f00023a5c74a834f00ba4ffc71e405d83d212fc0108e770d96303c56d83a503b639c47a280d510fe22042f587891bda4d344928961261604bca9d853b041a3a2482b81650862017473585e30292505c0798dbb082a05ac10b83d900f2111a010c0e301c2674c06b81111ae600846508e9706c6031474787b901c6023c0708e890f3e360cacb8b8681af035c6074111804232840918e1b02663a5c1ad811082675e54070412381c251cc6dd80e3055637b40918e97075e0e5c0478e89004232840628e8f01c207ac5c38c0f0156047c06b9ad282471b844ea411181c6023c062802132c646f2071c003170e023c01080c532c6038c6c1906a81c70dec07040218042000474b40218006038c6b980c51d1e303c0ee808f1d1214dc39480e103ce2e1c089837d2b0a))) (q (ReplayFast.packedGroup 6 0x1cc0409973004a10b402d4025806e002403980810142030402087d504960204c2c802521a60382060c00900e6105c0409973006e0284125875d2a3e280406080b92116170c54796d12c82689c30c40c184a6028601b800900e6020450099730312105c050808d283253cc33d90d3151e067c380930b025e030403c875d18e605b45de95090a2612ec05d818f26f9030600480248143002453f800900e600dca11823b082601e405080bb82223452050c23b03022be42698463198a40348d680d1026500de004807301022804cb980370312028405d81b103321e7401293bd09de01e463989b9219d02ee0e081bb017e02ec14440a18102062412580c30012317406080410141030604081890496030c01b80090462105c8ba85110a264b24ada81b10f3a4ef40964037882e02040c480c10836002420980cd23ee41ac8ee91d7239a021c2d68037079e22343ec88992cfa59241fc90172306181c0c88278819b002403984130102048c0c480c1020a168406684710a2a05fc03c8c7322f505fe118810f12aa43941e69491111a44341d190f8824700246278009010235cc03986271aee048c6b8818903c2151406091730cc234ca061c0c1001201cc0409973033501ce03980090102030c4d287b1318a04f40c481b1017e09940408cf9018504b60598504818702040c4812d018201cc125863f0c9e030c3b5877112de05fc0d881e3038206ec4b2417f818601cc1258771025a02040c4864f02fe01049a181b9033a14420bfc081031203043278009016605fcc458ac082ff02cc0ce8ac0818702040c4812d018201cc12580c30c7e193c0008009211e674c0d881c1303251449c1980b237e46848e191512379056e3a98a96825b18fc32780730496547c10380c3010206240968b0100c209941298072825b092c030951f14ce04b2061c64f001202043b9894f0c7a1adc0c4867b050a31ec01a40738102180c0048073235e5e54059407381020024209802100e606240008627164a17c413a80b120d60e9c3c08dbd13c25062039c0810c0600240008d1303f2417437f906d0e2a43c49ef40098012056c061817f0102180c11d80732b6505fe124824b017204f417840c382b601cc004836f018609241258417017204f40bf82ec81870dec1c3836f07120d3c0ad8073001213bc04086030476344c06187911f1e33a4133831482b701cc0ad8073001202043298655051a02e40d781cf0bca17842f3821b03ba0bc417392ef0c4a0a6416e95cd177a107c3ea41dd835e073c10d85e70bc20204329828d00aa1954039800906de0dec3ea91b70c2a06240d8834103823d8497781dc835f0204329828d00aa002405c865500e616541178a3f052e50640c44073801206bc039821f039e0b4458c4073835e0024040807916320b3c16881cf0bc208942f381890362105c05d820f00e601120d7caf90011066eb30819e81c3092c0cd964081870204301800909de19d205bd4130aad002607080c3010206243298041035e17acd2d862f0f5e1ec40048409038e3bdc68d8ac1016e2a04bd49a4107c106be04080410ca6038411880c304fe0a1c8d5991708e20a341548d4881c3030c040860300f201049c792e7235e4034c8b98b303ce17c4070415b8102067c0c4412d8cf65de2061c653025a02040c486430caa01043ea80c30856056c0cdc24b043a547a0adc5d70476056a061c0810082030c0c480210c4e317406091ab287e4e1c228412d8b7a18bc3d8858b318a177496281c7010206c205bc0b100820204301813d0c5e17742c587af0b7a06bc096824914ce5c5c192805101aa12f4ac680b6818319ec060819a84db1cf43a0815883db2f9c85a419982b20664200405184da01440f642b3872e02ac22a42ad982634540358140836709fc0d940758566296201ec5fb007a17e2001c00300e9066e001819a8553000c258408d8006023212dc00305510026001800904b502e600180b88527000c65d428f8006109a145c003067d0a26004859a850b000c233410f8006043a0f8c00303e106c600181b080a7000c02941d5800607520c0c003030109de001929284eb000c58941678006059a139c0090d9109c60018b5884db000cbce426580062a6a131c003127909860018c5484bb00243a6425980061d9a061c0030185095e0048d1c84a3000c5b1424d80062d1a120c0092ab508f600493be846b0024aa2422b801245da113c003249908460018808841f002455c420780124e720ffc0091dc107e6001932283d7000c7eb41e780064eba0f2c0032849078e0048c2283bb002457641d18012174a0e7c009151907360019a628393000ccbb41bd801229aa0d7c003167506ae0048a62833b0024c444199801219ca0c9c00316ad06460019754831700243ef4189800610fa03bc00300ed06160018b4482d7000c5b24159801216920a7c003169105060018b8a8267000c5a9412d80062cfa091c00316c1047e0018b82823b000c5b840ff80062d5206bc003171d02de0018b7a8163000c5c4400980060022053c2850bb61fa2052d1a3221208fc80840a1816646aa03ec0bd0e6901660018c5a805300a44fb80a4805300a4b8580a1000601f411884b102be0154aac812d086202cc143827f1c9e0adc8cb94972a0a0164a7c40a580525c2c050800500065d5403e85eb048e) (q (ReplayFast.packedGroup 6 0x513c0ab8187103622c446c81292e1900ae00c802b239a1d54808802f1ef241848c3930d289e20cc2c1860b0c1224349d887f9015e468a015c031003216c401583d127ee1064449827f052258044a9891526fe0ce4061402b89264904b15401980724804015901b003200b405e8058807300ac80d80790462445c01c91fd00a24744a48849323f100e62f5802b2036016400c402d8056406c8f9803923a200b413191d8805b00ac80d91f30072474402891fd005a4804387801923f2122401d91eb094e39e201dc3dd0056406c00c84410076014c273403ba3e61304015901b0072474402891fd005a48043878e82805b47cc01c802d23a100e601c848723f100e600291b10072480488b802b203600ec2df8d5304660b2c8b7403ba22e47f499897428073123488b802b20364ceca48402b807246c401580651a7a006414195f7009900e6032802b04a634f4689402dabee0062015d1b10056474430b91168057001400c961d23e6170402185eb00ca3e3401095f718066824900847123d647e4351906f08221a1c8f08921010e145c015818908360fdc01688ab1d0e047c45f81e1018e114c22c84c301be06d2016c05b02d214b449c81d1017e06fc031402b800a17ac01080192c3a47cc2e0868712362194837802b341247ac60184710c06042c092823122de4764453863b0f0a130445097291d05006601691f3218e006480d91b1027e445c11f8039007647f412989e5019a20d48ec886b284620fc17983290742025201dc019203608fc863813f017a4804ae9806f090a011c02591eb2bfa476201cd117203645bc111885704fe32fc03e8ff2805b0064863901b236200b48e88ebf222d00b601691d90032431c80d91b1027e04948fe824504a62eca016d0c70032406c8d8813f005a012c88b965d047e2a7c2bd85770b4e3fcc54991d108f21fac8f587d9094a580c25f96d3152900668638079003247cc01c91fd0076098c8ec85cf2362017488b403ba18e00648f991d100f208c493b9116807308c4028911724ee474200cc01900a200ea00cc0790462431c8fe91170072594c154801880ff0bcc143405d80721c54a67404da22e4d2c8e8403b8032225c41c90c7222e00ec05e920126762ada01dd117218e47f44f291b080334744863803b260e480405e91fd20960f3a002c437009a0064a9d851100fe0174002823931d6344c040808b31ba0a8c14e836f31760d3c12a8089185e054452b83048117013400c953b086e01740c0407f886e0174d48818080330014026823900fe00640a9807f025a022c002804d2f96017411c843701026a44151829d06de62ec1a7825501820226d448c3f22f6191a03fc005009a08e403f8153352202240e5407f80ba10dc002804d02ba08e4c598081057656e2026c43700ba020403f827f12a64ae400c858b0bba01347e6822d062e0054147827a8033022c04092b50fe6001402e8c73003256ea03fc07f3522022402e807f3522001421b812b18e6034203fc00500ba066c03f8a1502f501fe02e819b242e05b40e6831b00fd066e02e8005242a13bc21b819b0fa24d0c2198181039a06e4ce787012eb207720cdc05d000a02240bdccd318e604ae08593388117017403c808b069617642ee80bd086e0174040878b04726a4415198b305c20c3497340c1862a030432e408b811604ac0b6843700ba27e4068d8b302f50306695932d19c5022e045843700ba27cca49805d086e0304026921702da05ea060c00502b9022e0cd8433025a10dc02e867f2bee1044060823b04e20344a49808a833706f4763408ba952002caf884370336438429583ef0a26022a068c43700ba020437084ab094a075c29598bb088610dc02e98b323dd030620885c700ba02042d982e1086604b421b867f339e01e46568c731d8e62cc138819b0a5617fc045c43700ba022c06880c08117020433f93ef011507768088ff1202a54ac9fb41d780ba402a0e5c15d047210dc02e98b3057646aa0a9c05d19a5039e05e82f08183020468080810cfe40c47ef90271ff21834b0b408ba52a49f48168877229d0216059882a80ff292c8064037806e468a013c755004d010602882a8806f40341a89223201a088407380510496014403f91ab08220104689854f0de60c4c01b404180a2039c11d4027892e030200fc66101560e5c0f097d9008225749c39a41003e23ac47b806700d24d349b389490c1e0214013808b02a607ca013c48f08ca557c013884082a702ac0aa8153055d02a6b5297d90f1e3d2a049c54527f623b4492881d11d621b447b87b907266a7cae4815534a61cac99680990ec21a940fd82b308ca02a4049411189fe0442082c081020903ae32a80ea83770dbc13641a18cfe06820d8c325057d06be00a87c881c3020407041a9810257a20cfc4ed0011067603992e080231ea4008419b8b8e688a0ccc0150ef5063e04089d082ff02045714175810220120b6c081346104c60408a00825b0204cb541238c060962088c1d70e8904160ba800881d703ac00440e7882e07f2070c0e70011034e01f8292819b090c09840c3a0b6034c83540c18b6a4c340e5944e80470e5401140a1872e0bdc17c82da803f0d9400f4073a7fe002202dc3ff0455010635599a4806f491c701929f0e264a52012d2a7035212a2004c07300120204af480370012) (ReplayFast.packedGroup 6 0x1df4cb793cf0ef260e40cf84130c9e1ccc36c8115027605d407593db272a056a075c64f0c7e03ac120413b8ef21ce412e85f3043e0416021810a802b10c43e580150ef21ce439985e313dd005621899cf020a00540c883ed2712141c9b18d02820b10c407687cb020a12cc09d845d09be149c327876b04ad04ee4ba81770e6e0712082c43130ce1f2c05181f10a0e25d424083ed0e7228d2070c7750d7a380206ec7cb12ae5c1425d86b90db1034629f87310726607442586a30da6249c42288bb0cb623e44a094ad25e621bc06e845707f902d63bb92bd31c502ae0219612810b04a4021c043010a09fc0d489f902a102a6b3d91c6810b006402180910c5a0082021c08512a6038404287f30086408c36f837f015202ac00095f127660344076813f025609fcc5980b481c302a4067c01300a301440704043815202ac042804312a60b94b038012815302140548952815702ac06786e1002603862e0811e819f0104055c08532ce02a61b981b2810b02a4004802904fe4ffc08280848153105c00485630e8e02a434280ab216a468c8d991ad20ba15444489306815300243e580cf0aea06dc97e827f01c202a441540e1adb6064407040cf84fe02e40558105105502ae13f80a980124ffc05940919826024405492be8123024474993ff01223a4c06680211c821f140558141194a033c73792d9027626d2067c09108623a4a055c0ab028200840548e410f8a0492055ce99004202a4720897d0bd60ab40328252815302449ff8e928123158c05480ab012102a674c8df101520c7c60940a99be23a642b180a91b7e023410697db182502a674c8563015202ae27780ce8153008433086ef072a1f0c0a081e115d22b94c0080a912ba4e1c47788eb0bda17bc49b83e70e36182c3509316812305040108e99300223dc44488eb269a07840489337015239042f585f11a2a545c6df80ab30220ac2048c14100423a640488137182502460a080211d326004478891d11d64d3468a809101560ac40a68650812336fca8b8090819b00040668e98829b17acc0840cdaf6200047208431019904960ed83ab1106205c0a69442819b0004092816903d200840a081db064a0eac442891d10fe4d3444388b7100e220c43288cd072205cc5748ae5019a39bc11880ad26c218743939433335a1734034806707ba17bc2f6860d0c22068c04394d302ba084c74286832b86046c6f897f9078105a60008c1282bb0c9427d8121161a569c9d183c082a740748088493202d04260f4800d0212251c3ce857482a3105c00493ff016641e20a2c41124c90016002867080430014010408d800a02320a1c0051ced04b60028d10825700141464129800a35ca092c0050bd1048e002828a823f0014ccb4119800a0462075c00501d5045e0028260821700140914101800a696a07ac0051a4d037e002934081a3001434f40cd800a0842064c00503c9030e00289b68183001435d40bf800a0722057c0050fa9026e0028daa811700145ee4089800a3742041c0051b3d01f60028dcc80df0014635405b800a29ba024c00514d900cea50910a804f1d5c8df4013855200cc02d801300fa47fc313906d005647dc01390c4802700cc02d8049082e006401580130e221bfc0f680272359004e019805b0092189c015801320ba41ac60e9036802700cc2d78c7300b6070c313802b041220cc486882f113201241488081235a5334037841107d64774218801281030a443aa89ad0b0621d202dca0b010501260198c7320e247ec20b841100920062019d113222a441488c87110066020c040910f00b64442041cc7301e9016e23b91050e221a8c20b80192dc624a43ee87550b564cec68996750496410c8859a5d00b64432040d1150066444488291190e2202040218417094e03a400c911309121d547618001022d020688a80332222446484e9113220a410c0a184910e2205f40808813125e1b443aa807d882e0062019d115220a446438885ab2086444c03e910f093e105c00c875508224434040909d329200cc24b8b0f0da2440c49386c111321e0a040d1051b32177c02c858d22163fc40648e5080fb44548899043220a446438885ab08fa01f408784ad00b209dc7f8407da232427487e93e113d101be8fd90172186026c8f34063a03a1d5480b405d80ca090c07a405b8d46183428b8ee91156245445f88e30d9a114c27b99f0809b02ac0ec852e809306348f14047800a180a01dc005031100e64a18fff079500c62bf945e805b001467c402b805600b40158019006200e4a57961d138a10448f1818d23f500e6afb8019017a31cc01c8801202100e60028019017a31cc1298d110056070c40080191de620c43ee88370fe220bc05e85b5239e1a0401c91c7031a473201cc0bd239e468c7bc883b07e600e48e29a5d22d20b8c024821505ea467201cc7d903ea012cb02965f2cfa5f040908145015a020c45a40318056070c00c85b51faa41c405e95b1255a20dc44a96b712864182015c019052200acad88031256a5adc2704031800a00ac00c82912b62254c0e186c50dfe043c688862d0cfa0b7ca6a402b817a587401592b4805b00640e1802b2c3a03dc208802d0eaa58ec83291df0a92469a016c5b10386082c419890d105e22640fa901718fe47dc8ee906b07be1fdc508860d2afe59ec043825f03a6)))) (q (q (ReplayFast.packedGroup 6 0xb245cc811d0592034c03c9363052901e616480d3011663ec4d7835317a21bec5e94049a6c636ca003c007012100c60ce9795000e010c69d4007800e047200ec0093175001e00e95a5000d008e0218d38800f158c0118bdb052a13bc0038dad011200740f080bf1b9614dc39483b30e3e34e2011c0071b5a022400e806b19be26bcc7d83e106aa0d7c6d08d39059a58dc210844904e5001e0358cdf01960124018806f009200c45ea978911d623bc463850314ba00740f087b90e8e01ac13f83871032365438f8db31b4a1504cd180070bde17b431486811c9e03dc24e849b16e601e46cd882d00460b3488e407987920e4c24181970e1603142b24031803a00c41648db30e3e034a037c0431a61016e03580cb19bd0126ad2801d803a318a018c39103c21ee427e86cb13761504a6598fb000e668c475870b0e9e1a041f3401d803a50d46d14023a7f623ac46c88ef119a36b447981e10f721d1c6d98da509fa001ccd1874f0d02008c6ca97fd15ae369c06e8da8803b158c004803125c201bc02486f7177628a45138d2f06b60072024c04900b6022c04185030a4100c61b382ab033a00c4037c0890dee34e2018c04300622eea035c23100de2f5c66f806b023901be07180d706f60394071807d01ae01e403783831fd2035c1d781b907621e6c03c900d0ac600ac80a829517b65584d1d855d202d01be66f806f029e2e6409b8c6c81cb4df406b407d80fa0dec06b407d81ae4da403e8cdf1b9e17c4023832a81c7010c69940d7823a03d466f8bd700f2038a069c043177502e68d5808d805642d2031c65f25ad012e02885eb03ee106461c83f3009501766008bab186e28245fa405985da0b14178882306de065201cc3c5178500c61538d2c804f024401080270be20462013d41d004e668a015c03100b200e40188c7304a6010c02e96b735e200ac9ff833280570024015405d808600e4018801318e657ac0318b7329324044388805c8073018c0188253220a0234009803900e60cca046c03118e6094c8898ff100c612bcb5b91092e6a3424446847b0fb2443c0748cb501ca52c488540399fe200649f6914b221200e4048888d00221f64076803b30c6442a031c03100b200c48fb8043222a31cc03196b716e6473a031c01323fe53f48e74031817200c2025c1431ca6035c75087c5080500c6b0e8019021602f4021803b0836023403180fb005610bc8858ff12226442488c804b034e00c49714063ac3a006405e8062811b587408580bd0086292c12380d504622be4af5808d12e64df40fb82a30002352a046c10b1496091c04682310322035401d961d003202f4914804301a6350c23881072aca122c35187550daa24c44958839121a08147aa863521f2181c0d281ae817316f405c811e8217042c00c80bd2c3a00440488063b326018c9f6823f008652643aa92648217006405e961d00860044525824700a603549ff8231032257ac2c5810b281a11c424595650eaa02d418582cd03320b7c13e9203053631e2085c0cd12e607da075c0430666011c07540fb801203b207ac0f519f6049c0358bf881eb01e407a8047203100760aa87b70a8a007207cc7c3013a0092079cbb31a0e060c09940ed884a00ea070c0af12ed037e2c6812a81bb1bb427983b6818752dc4768925103a23ac43685450e560d6cae4844b26d60b1407b86c506f60baa05fc165298206e4a4a818a815b1c141f340a383be0eac4418937119a205c27d812128b266ac58681b12b4e0f0402580690bda0f8c14f930480cf02b432f87c503be0e44443887f110a201c45b891d26c2108ccd680670b9e18ac31495270bea1c9448283e70fb21bc41f2401d803a03e44df40938cc221544908949029a1a2a00ed3fb11da20740f0809301f6112a00ac7593345004600880150caa2764076801d071a106200ec01112960056051801126d2010c62780b30605004600e865501ba071c0e08043003a030c00a80bf082e15c43b980a302c21a14d0d80e905be054c00881cd16020c3c12982490572269a06ec043025200749ff80a303aa005405f84170ae21dcc313834f0f96030c0b083430cb265546ad40c3802a35aa05fc01d0ee600541c480ed008630e46b5401d802a1f2c05180ed08620374c3380bf0186037c076801d002a1f2ca9d850f01c20b84a9a40dfb0ce02fc00a9428817f00543e580a301da10c406e80bf21690376172986d0a4d02fe05180150712010c235401d803a03b43e587750e66255c00a995f008611cc6b5401d81da02fc172801d0462037200ec01d0f9607bc14340c3871202aa05fc01d002a1f2c41f80df0ed2030c4c8896b0016005ca54986708620b949c78015017e0e740b740df8f9607bc00e84310f961dd43998957002a03b44e5804308e6357c06f816b1af204a450a96a8803b00543e5801d037204bc2878574803b007418782e1002a255c36098670862052428784f52356657c05940eb81be46ba06ed0b5235a441426291a2803b4ed4051838906fe0b940218c4f01662aec85a40158dc21f2cc3380ed086200544e5801d0a4e043425d80f302160baa00ac43101da619c00a80eb01ba1954085c627069e010c08b40eb802a0e2407581150276010c125810a8277010c4fc8cd304a6015403b40eb81da619c0238231008602ccaf54015802a03b4c3387cb0146) (q (ReplayFast.packedGroup 6 0x4d9c9a6891702524b5c6bb404db0a25a6c0948c4f0006558c33096a71a8e363c5e48d8702ae013202cc10113dd015611781bb002e65d2025c129003e093409a880c8083087c1668027039e0a84b278418804f0b7c1708026807f007c00a8c731f0a50c201dc0432c5600de00f80a4804f00ec01b8043234642e409f80268077010cb154037803e4042013cbc306f60e2402c401f808200dc00f80d500aa4cec00a803b27fe10c40148057002200ac12580270efe06a40254027808648a41028833121a20d448a882f10764ffc094802b08e2044ca489197247a3524ab28167189e41847bc80271b021c4c368874b01021d440bc866104a202842a6403b808200dc021801f00564364021933b322500de00f933b002a064401d803f006d016ea48801923a61464901403f80560e1ca6881092cdd00de00f80d500aa057c99d803b3232162c0298191007e0194a068471292200dc02d85bd01820a1a02dc03732320a1c48481990e920b7c13e829a8077007c06a8055007600240c8815f0b160692027d0d92439009e8e2969122d1007e013801f055100c6b3797e132e9009e99d8027006201949ff934b016600da013c031323209fc00f933b002a089c0c8815f0052009c342933b00ca5784a148036804f0bc41b782ed097a1e342b7821f05a2073c0134031803e0aa4018801f2676013c021801502be5f8404f404f8062013c004801900861d1c99d801f0ffa20cc4868009228218d43038955014e064486c8279230245f4c9086852921013e018804300ca436412d403180120a8c1b798bb31ba067414e801f2676005411381910552057c4e180af004e0384018821700ea1b8c3679917016a0a04540817115bd00c600498dd053a0a8c1b7819100aa010cb4092691e56689c288847126ea5292013c29d1386172417686c3118a0f1c18480f0803f4cec00a801f0086091c02882270b160404018800900221ec40bf978f01b20bcc417883b004d00c6113801f26760054021824700a216ec102882f107600c402784312ec24ffc02185050d0a584c9fb82f31b01013e021810121b2010c02885051a461444a9d8d5d015500c699d80150086014400f85bb040a20bc41d8101044e091cbc782f32a763d44013c0431b021a14af0401fa6760054021824700a217ac0fa80bd027a00a4013801b0076550400380310092436409487630246000c081801e8093162c0c881a5007500c62c58051017a006c2df8c5d047a0b8403d4027a676010c02891a30d36578200ac01d27fe005402780bb1766064c00a801d009e010c0968d0f026602446208a0f142652dc061803119dd0056099804319a6012400e804f0702011c00a8119237d005600e83810092011c027812d1a2662cc6878091023200540134049803a1f4c024401d8266016c075801d03d2344c5d980f5025a259c442891d110e22dc4038883102e21fc19281db0f8a0e440278a0f1a2a5344677843101e6341c32f94332e1a4d840318483010e01a40d187090dda1a0c08d814a80b731040278091003a344c5d980f5025a0c9402d96a90862341a02dc12d176603d400e8d1312ce221c02d862b0c52284c50788b7100e0c942b187c507221a04033833b0862049430f80f31a0e031c04c87e480cf2204492887f07221ca4056895880b703d41b08431019100760278c710086016c00e8cd880b703d45d982c91a25013e0008bb3025a013c689850300ce0614cd288f71112259c02d4067809e019cbca8bb31a26140c09680f5020a26bc9b18c5301fd019e5d98d13064a016ebca80f4809f00445d98c47008633649b18d1701fa013cbca8c2e809f0044a4980b88093010c6694031a8e60da444e8006804766944798092800f019c9ff8da317ae001c03380111b7d001e0038db903b6016c3e2811d0092008c3948079297a0d8429f81570dea221c11b94a726260ef4306887d0b62013c0378030809f14fc39481570a3e03dc1b0847100b61f14021806b1a7229cc02780d1208e0dbc6ce40798092318c38f80e280df21fc394805b0f8a0e4432f83e706321bb46cb80791b69008e024805b023a1f141c8806f00fa0c944b3888310fe221449b891d0106008c3768b0d014666ac2a999ac8107010c69b871f18d101be6db811d00b652f40248dbd064a220c49b887f06c21f141c8843100461bb458699ab0aa6266c6d8404980b604740358db300de52f4410888514e629d448e843100923702037cdb300de36dc631808f01c501f60218d3918da023c6e5406f80de36f203cd7fd2616367416283553526265a037c53b03b60c9428086cb1dd615a47a28d9d0dde01bc63397fd18bd01be02194d11a65019e0038db880470b5c6da40078046001a024c06700c500c62188db0804b07a4cb084da8047008c08e802500622f7c6d687cd26ca5f1463680491a7236cc04e8110806300940118011001200c40378bd50712140c42191ab18c2659c6d980fd011900960008023023a01e46d9802501122f7c6d68c6d01fa1f34be2854301f234e2012c079052a36cc0008023023a1efc018809b00de31845ea83e10a8603f437d81ad004a366c09c80c707265da203cc02300624d8c03740498046004400499691b59008e1d0807917be008c0008c6d00fa0f8437d8da127a2012203ec07900460e2400880092996659c14a40798002) (ReplayFast.packedGroup 5 0x3fc200ec0012209005e00091188017000487940098002442a001c00113820bb4162805c8003007c0008c7300a200ea000c015003e094c12485dd0002000c1a582e88007007c12980510012005c1728043000608c400f80b680130004015806c80070074001800b027a00041748009002216f40c78051005e08c40218027040500760008003001604f401582ec8007006400f8253003a00bc11898e5106e1fc40018023004a20d448a882f1132007c124804304624d2c00099cf1bc246748e9841b0c7205140194025808600bc1188024806702a48304027906e1fc400f8249005e08c40008035004b4224d78844f0065008e0158016803b007c0024017803e000434782ec8003005c01f80cf0001005e000800380a2002a000c03b002a005c0008027003e092410d8217003a0b8c35b85bf027a05640019a7732ea0e6c31880aa803b000400f8249042e086c00b80270046007400480110262142c00189ee803b005c01382f100460074000801f0492086402185bb040a20dc44a802513f607fcc1590692e82472a012c001003e092410b802701be27ba011c027009a0a8a00ec02b01cd005e00a800b803e094a001c2d502b20b0c1379059298500060018027003e000400b92150056002a00bc01f002a31cc7c293c3317500060018027003e000400b82e3003a008c06681e9004a35540b189ef026207da012c0030046009c00f85912e2e0092011c003002e0074089802b008608c4004872130e9007600f8253009a62ea00bc01f04a6009c02182f1017a00e400f8253004e0bc409e85bf04921774022801700aa03bc14d401786120c1c0d5826b0469000e0218027003e000c00b93ff007e00541788239006e00ac11488e922d9005e0138003002e00ac171801f242a010c00e872d33aa00da00bc003004e002e01f82f08007009c00f82530492177400185bf0c62007c00182e304a602f412485dd0d6e16fc0ac813d0086009c011822f0ae6002c00b820104d200e2011c0430462007c00182e3007a080c419890d04a609242ee86b70b7e056430380bd027a0b141668023189e00641e285b517822efc50486348047007c00182490d6e0102001c027003e094c021802300e6012c0ce80028097009c178802b004601ccce993ff000e0aac151804321b2012c8dd4023804e0bc400f825304921774011822f281a11c402682310086009c02d4023804e0bc4015801f04a608c40218007354601342dd8205106e225415180850046004463c900f236a46ecb8e91c28047010c0d0804f21b207ac0119252809b007c0164003a6d217ac00382c500b20db4026825526d217ac09480030cc2))) (q (ReplayFast.packedGroup 4 0x4f44c6801908e21d6cab24007821e000a002c00305ca00140058017000600ac019834f04620b7c1bd8025003a1a94389800919da00840034009802e00743898009002600e401b85cf091a2142005c00305ca005c0058003005600cc16f80250492007417a80530e260c2c6f74005800a0b940014005800a000c0158033002e009c24485e72a3e018400682df06de0dec9858035003a0d24a88810d24f1001600182df06f6007402f82868007003c00d8005001e006c01682a3033a0e1c1b78389003e007400b80330e26000a00fc00f003601441188029005e00dc00e80170012051c00f40298036003c08f8589049200b4028827f00c21d74d2e83ef1c02133a00dc00f003604f467680290091006e0ce803b0062003c028801a8063003c05e82f1033a0dbc018803b801e33b40288231005e00dc005801d002e0024983888d107601fcc6a40318b1600f43d88057007601da007c253003a00e401782310552089c0c8803712aa165c0ce828705e61084018800f002e689c170802501b600fc3f08032807f00bc28784710002025a010c0210162093c71f401593f20052003c095000d00f6038800680030004ca4403b854a519201cc001222900de000910880670004888402f80024272013c00122250096000910280470004883401f8002) (q (ReplayFast.packedGroup 2 0x10cad2800300560002003c043000e00ca001c003189d001e00190d8800b007405980038006011c00a4003800a0044001802b000e57dc1c1827f0dc20b8c99c8de1153a620a003c9cb000b0014001800d000e0244005800903ed002e039862f0b7a00b400e82870bba0302004c005000e024402880230462) (ReplayFast.packedGroup 0 0x127fe0012000c007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37797 : (runProg 6 (evenMask 217) (s37797,get4 s37797 0) p37797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h104 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37797 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,(R (R Z6765 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4184 u124 124),(R (R Z7566 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1900 102),(R (R Z5010 u76 76) u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z5648 u124 124),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z194,Z3615,(R (R Z6980 u70 70) u92 92),Z194⟩,⟨Z1081,(R (R Z4430 u36 36) u100 100),(R Z7793 u110 110),Z1081⟩,⟨Z2144,Z5134,Z2144,Z2144⟩,⟨Z2860,(R (R Z5776 u36 36) u100 100),Z2860,Z2860⟩⟩,⟨⟨(R Z482 u26 26),Z3773,(R Z7200 u82 82),(R Z482 u26 26)⟩,⟨Z1361,Z4652,Z1361,Z1361⟩,⟨Z2258,Z5264,Z2258,Z2258⟩,⟨(R u127 Z3063 127),Z6026,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z691,Z4000,(R (R Z7406 u24 24) u88 88),Z691⟩,⟨Z1540,(R (R Z4861 u36 36) u100 100),Z1540,Z1540⟩,⟨(R u49 Z2515 49),(R Z5401 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3232 63),(R (R Z6371 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,(R (R Z6825 u92 92) u110 110),(R u65 Z30 65)⟩,⟨Z960,(R Z4246 u124 124),(R Z7646 u92 92),Z960⟩,⟨(R Z2001 u40 40),(R Z5039 u76 76),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2744 113),Z5683,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3649,(R Z7042 u82 82),(R Z270 u38 38)⟩,⟨(R (R Z1127 u70 70) u82 82),Z4486,Z7852,(R (R Z1127 u70 70) u82 82)⟩,⟨Z2165,(R (R Z5154 u36 36) u100 100),Z2165,Z2165⟩,⟨(R u49 Z2917 49),Z5822,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3831,(R (R Z7223 u82 82) u110 110),(R u15 Z519 15)⟩,⟨Z1411,Z4706,Z1411,Z1411⟩,⟨Z2319,Z5306,Z2319,Z2319⟩,⟨Z3097,(R Z6103 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z727 15),Z4040,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u15 Z727 15)⟩,⟨Z1606,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2537 113),(R Z5452 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),(R Z6519 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R (R Z6897 u70 70) u110 110),(R u65 Z65 65)⟩,⟨Z985,Z4284,(R Z7681 u92 92),Z985⟩,⟨Z2083,(R (R Z5063 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2788,(R (R Z5716 u36 36) u100 100),Z2788,Z2788⟩⟩,⟨⟨(R u79 Z346 79),Z3704,(R (R Z7090 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z4534,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2191,Z5187,Z2191,Z2191⟩,⟨(R u113 Z2958 113),Z5851,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z580,Z3866,(R Z7255 u82 82),Z580⟩,⟨Z1490,(R Z4747 u76 76),Z1490,Z1490⟩,⟨Z2360,(R (R Z5342 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u127 Z3165 127),Z6159,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4090 u76 76),(R (R Z7520 u24 24) u88 88),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4941 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),(R Z5486 u124 124),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3271 63),(R Z6659 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3561,(R (R (R Z6949 u24 24) u70 70) u88 88),(R u65 Z130 65)⟩,⟨Z1051,(R (R Z4332 u36 36) u100 100),Z7731,Z1051⟩,⟨Z2116,Z5091,Z2116,Z2116⟩,⟨(R u63 Z2815 63),(R Z5752 u124 124),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3745,(R Z7124 u110 110),(R u1 Z426 1)⟩,⟨(R u90 Z1321 90),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2231,Z5221,Z2231,Z2231⟩,⟨(R u90 Z3010 90),Z5958,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z646 79),Z3911,(R Z7292 u82 82),(R u79 Z646 79)⟩,⟨Z1516,(R (R Z4789 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5369,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,(R (R Z6218 u82 82) u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z767 15),Z4140,(R (R Z7544 u24 24) u88 88),(R u15 Z767 15)⟩,⟨(R Z1787 u36 36),(R Z4965 u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2633 113),Z5601,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,(R (R Z6727 u70 70) u110 110),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R (R Z6779 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),Z4206,Z7594,(R Z888 u26 26)⟩,⟨Z1911,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2701 49),(R (R Z5653 u36 36) u100 100),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3619,(R Z7003 u70 70),(R u1 Z206 1)⟩,⟨Z1085,Z4444,Z7810,Z1085⟩,⟨Z2148,(R (R Z5138 u36 36) u100 100),Z2148,Z2148⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z5780 u36 36) u100 100),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u90 Z491 90),Z3799,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u90 Z491 90)⟩,⟨Z1382,(R Z4668 u124 124),Z1382,Z1382⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5270 u36 36) u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3079,(R (R (R Z6047 u24 24) u70 70) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z695,(R (R Z4010 u36 36) u100 100),(R (R Z7410 u24 24) u88 88),Z695⟩,⟨(R u90 Z1544 90),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2525 113),(R Z5410 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3464,(R Z6859 u110 110),Z35⟩,⟨Z965,Z4255,(R Z7651 u92 92),Z965⟩,⟨(R u104 Z2007 104),(R Z5047 u76 76),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2755,(R Z5703 u124 124),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z305 15),Z3665,(R (R Z7049 u82 82) u110 110),(R u15 Z305 15)⟩,⟨Z1142,Z4496,Z1142,Z1142⟩,⟨Z2172,Z5168,Z2172,Z2172⟩,⟨(R u49 Z2929 49),Z5828,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3843,(R (R Z7232 u82 82) u92 92),(R u79 Z551 79)⟩,⟨(R Z1415 u26 26),(R Z4716 u124 124),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2341,Z5311,Z2341,Z2341⟩,⟨(R u63 Z3127 63),Z6119,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4052 u76 76),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u15 Z732 15)⟩,⟨(R Z1630 u24 24),(R Z4918 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2542 49),Z5459,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),Z6551,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R (R Z6907 u70 70) u82 82),(R u1 Z91 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4296,(R Z7685 u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2089,(R Z5071 u124 124),Z2089,Z2089⟩,⟨(R u102 Z2793 102),Z5728,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z374 u24 24),Z3716,(R (R Z7094 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R Z1259 u26 26),Z4550,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2203,Z5191,Z2203,Z2203⟩,⟨Z2976,Z5857,Z2976,Z2976⟩⟩,⟨⟨Z587,Z3875,(R (R Z7279 u82 82) u110 110),Z587⟩,⟨Z1496,Z4753,Z1496,Z1496⟩,⟨(R Z2369 u38 38),(R Z5350 u124 124),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3182,(R (R (R Z6179 u24 24) u82 82) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z752 79),(R Z4100 u76 76),(R (R Z7525 u24 24) u88 88),(R u79 Z752 79)⟩,⟨Z1712,(R Z4948 u76 76),Z1712,Z1712⟩,⟨(R Z2593 u82 82),(R Z5497 u124 124),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3292 127),(R Z6691 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z152,Z3579,(R (R (R Z6954 u24 24) u70 70) u88 88),Z152⟩,⟨Z1058,Z4352,Z7758,Z1058⟩,⟨Z2131,Z5097,Z2131,Z2131⟩,⟨(R u63 Z2826 63),(R (R Z5764 u36 36) u100 100),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,Z7134,(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z4587 u36 36) u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2238,Z5243,Z2238,Z2238⟩,⟨(R u63 Z3019 63),Z5978,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z657 79),Z3954,(R (R Z7310 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1528,Z4794,Z1528,Z1528⟩,⟨Z2477,(R (R Z5374 u36 36) u100 100),Z2477,Z2477⟩,⟨Z3210,Z6263,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4150 u36 36) u100 100),(R (R Z7554 u24 24) u88 88),(R u79 Z788 79)⟩,⟨Z1808,(R Z4987 u76 76),Z1808,Z1808⟩,⟨Z2645,(R (R Z5610 u36 36) u100 100),Z2645,Z2645⟩,⟨Z3328,Z6737,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R (R Z6796 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z937,(R (R Z4214 u36 36) u100 100),(R Z7629 u110 110),Z937⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2719 49),Z5660,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,(R Z7025 u70 70),(R u65 Z237 65)⟩,⟨Z1095,Z4458,Z7836,Z1095⟩,⟨Z2152,Z5145,Z2152,Z2152⟩,⟨(R u104 Z2888 104),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z503,Z3816,(R (R (R Z7210 u24 24) u82 82) u88 88),Z503⟩,⟨(R Z1392 u92 92),Z4682,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5274 u36 36) u100 100),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3086,(R Z6071 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z709,Z4022,Z7478,Z709⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4890,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),Z5414,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3242 63),(R (R Z6395 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z6876,(R u1 Z39 1)⟩,⟨Z970,Z4266,(R Z7664 u92 92),Z970⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5053 u76 76),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2776 u38 38),(R Z5707 u124 124),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3680,Z7071,(R u79 Z328 79)⟩,⟨(R Z1154 u24 24),Z4504,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2182,Z5174,Z2182,Z2182⟩,⟨(R u113 Z2940 113),Z5834,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3849,(R (R Z7236 u82 82) u92 92),(R Z562 u76 76)⟩,⟨Z1465,(R Z4724 u124 124),Z1465,Z1465⟩,⟨(R Z2345 u110 110),Z5316,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3140 63),Z6130,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4060 u76 76),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u15 Z737 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z4926 u76 76),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2546 49),(R (R Z5465 u36 36) u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),Z6571,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3538,(R (R Z6920 u70 70) u92 92),(R u65 Z115 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4304,Z7707,(R (R Z1021 u88 88) u92 92)⟩,⟨Z2102,Z5080,Z2102,Z2102⟩,⟨Z2797,(R Z5736 u124 124),Z2797,Z2797⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3722,Z7106,(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1265 90),(R (R Z4568 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2214,Z5197,Z2214,Z2214⟩,⟨(R Z2988 u26 26),(R Z5864 u124 124),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z618,Z3879,(R Z7284 u82 82),Z618⟩,⟨Z1502,Z4768,Z1502,Z1502⟩,⟨(R Z2374 u38 38),Z5355,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3189,(R Z6194 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z759 15),(R Z4112 u76 76),(R (R Z7529 u24 24) u88 88),(R u15 Z759 15)⟩,⟨(R Z1736 u36 36),(R Z4953 u76 76),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),(R Z5506 u124 124),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),(R (R Z6714 u70 70) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z173,Z3593,(R (R (R Z6958 u24 24) u70 70) u88 88),Z173⟩,⟨Z1065,Z4360,(R Z7763 u110 110),Z1065⟩,⟨Z2136,Z5116,Z2136,Z2136⟩,⟨(R u127 Z2841 127),(R (R Z5768 u36 36) u100 100),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3761,(R Z7163 u110 110),(R u65 Z450 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z4628,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2243,Z5251,Z2243,Z2243⟩,⟨(R u63 Z3030 63),Z5991,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z669,(R Z3976 u76 76),(R (R Z7339 u92 92) u110 110),Z669⟩,⟨(R u90 Z1532 90),(R (R Z4803 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u104 Z2498 104),(R (R Z5378 u36 36) u100 100),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3218,Z6311,Z3218,Z3218⟩⟩,⟨⟨(R Z810 u76 76),Z4164,(R (R Z7558 u24 24) u88 88),(R Z810 u76 76)⟩,⟨(R Z1815 u100 100),(R Z4998 u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,(R (R Z5616 u36 36) u100 100),Z2665,Z2665⟩,⟨Z3357,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R (R Z6803 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z949,Z4230,(R Z7638 u92 92),Z949⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z5031 u76 76),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u113 Z2733 113),(R (R Z5668 u36 36) u100 100),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,Z3642,(R Z7030 u70 70),Z249⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z4474 u36 36) u100 100),(R Z7845 u110 110),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2156,(R (R Z5150 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u104 Z2899 104),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z512,Z3827,(R (R (R Z7214 u24 24) u82 82) u88 88),Z512⟩,⟨Z1401,Z4694,Z1401,Z1401⟩,⟨Z2303,Z5295,Z2303,Z2303⟩,⟨Z3093,(R Z6083 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4030,(R (R (R Z7489 u24 24) u88 88) u92 92),(R (R Z721 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4906 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),(R Z5441 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),(R Z6455 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R (R Z6889 u70 70) u92 92),(R u1 Z43 1)⟩,⟨Z978,(R (R Z4274 u36 36) u100 100),(R Z7676 u92 92),Z978⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5057,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2781,(R (R Z5712 u36 36) u100 100),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z340 79),Z3688,(R (R Z7085 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1174,Z4512,Z1174,Z1174⟩,⟨Z2186,Z5179,Z2186,Z2186⟩,⟨(R u113 Z2952 113),Z5847,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z573,Z3861,(R Z7251 u82 82),Z573⟩,⟨Z1478,(R Z4735 u76 76),Z1478,Z1478⟩,⟨Z2352,(R Z5325 u124 124),Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z6147,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4076 u76 76),(R (R Z7516 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4936 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),(R (R Z5469 u36 36) u100 100),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3267 63),Z6611,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R Z6944 u70 70),(R u65 Z126 65)⟩,⟨Z1037,Z4320,Z7724,Z1037⟩,⟨Z2108,Z5085,Z2108,Z2108⟩,⟨Z2806,Z5747,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z408 1),Z3733,Z7119,(R u1 Z408 1)⟩,⟨Z1277,(R (R Z4577 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2223,Z5204,Z2223,Z2223⟩,⟨Z2997,Z5870,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z630 15),Z3885,(R (R Z7288 u82 82) u110 110),(R u15 Z630 15)⟩,⟨Z1509,Z4781,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5362,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,(R Z6203 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z763 15),Z4122,(R (R Z7537 u24 24) u88 88),(R u15 Z763 15)⟩,⟨(R u102 Z1757 102),(R Z4959 u76 76),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2622 113),(R (R Z5588 u36 36) u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3318,(R Z6720 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3598,(R (R Z6976 u70 70) u92 92),(R Z190 u100 100)⟩,⟨Z1072,Z4368,Z7768,Z1072⟩,⟨Z2140,Z5127,Z2140,Z2140⟩,⟨(R u127 Z2850 127),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z460,Z3765,(R (R (R Z7188 u24 24) u82 82) u88 88),Z460⟩,⟨Z1351,Z4640,Z1351,Z1351⟩,⟨Z2249,Z5257,Z2249,Z2249⟩,⟨(R u127 Z3056 127),Z6010,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z680,Z3986,(R (R (R Z7399 u24 24) u88 88) u92 92),Z680⟩,⟨Z1536,(R (R Z4849 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u49 Z2510 49),Z5390,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3226 u110 110),(R (R Z6361 u24 24) u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4174,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R (R (R Z5002 u36 36) u76 76) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2686,(R Z5630 u124 124),Z2686,Z2686⟩,⟨Z3376,(R Z6759 u82 82),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3394,Z6768,(R u1 Z5 1)⟩,⟨(R Z885 u26 26),Z4186,(R Z7567 u92 92),(R Z885 u26 26)⟩,⟨(R u102 Z1901 102),(R Z5011 u76 76),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2698 u100 100) u124 124),Z5649,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z199 1),Z3616,(R Z6987 u70 70),(R u1 Z199 1)⟩,⟨Z1082,(R (R Z4432 u36 36) u100 100),(R Z7804 u110 110),Z1082⟩,⟨Z2145,Z5135,Z2145,Z2145⟩,⟨Z2870,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2870,Z2870⟩⟩,⟨⟨(R Z483 u26 26),Z3774,(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z483 u26 26)⟩,⟨Z1364,Z4656,Z1364,Z1364⟩,⟨Z2261,Z5265,Z2261,Z2261⟩,⟨(R Z3068 u124 124),(R (R Z6035 u70 70) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z692,Z4002,(R (R (R Z7407 u24 24) u88 88) u110 110),Z692⟩,⟨Z1541,(R (R Z4863 u36 36) u100 100),Z1541,Z1541⟩,⟨(R u49 Z2518 49),Z5402,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3233 63),(R (R Z6382 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R Z6827 u92 92),(R u65 Z31 65)⟩,⟨Z961,(R Z4248 u124 124),(R Z7647 u92 92),Z961⟩,⟨(R Z2002 u40 40),(R Z5043 u76 76),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2745 113),Z5686,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3651,(R Z7043 u82 82),(R Z272 u38 38)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z4490,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2166,(R (R (R Z5155 u36 36) u100 100) u124 124),Z2166,Z2166⟩,⟨(R u49 Z2920 49),Z5823,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3832,(R Z7224 u82 82),(R u15 Z524 15)⟩,⟨Z1412,Z4708,Z1412,Z1412⟩,⟨Z2338,(R Z5308 u124 124),Z2338,Z2338⟩,⟨Z3124,Z6107,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),(R Z4044 u124 124),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u15 Z728 15)⟩,⟨(R Z1627 u24 24),(R Z4913 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2538 113),(R (R Z5454 u36 36) u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),Z6535,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u65 Z70 65)⟩,⟨Z986,Z4290,(R (R Z7682 u92 92) u110 110),Z986⟩,⟨Z2084,Z5066,Z2084,Z2084⟩,⟨(R u102 Z2789 102),Z5725,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z349,Z3706,(R (R (R Z7091 u24 24) u88 88) u110 110),Z349⟩,⟨Z1181,Z4538,Z1181,Z1181⟩,⟨Z2193,(R Z5188 u124 124),Z2193,Z2193⟩,⟨Z2961,(R Z5852 u124 124),Z2961,Z2961⟩⟩,⟨⟨Z581,Z3868,(R Z7256 u82 82),Z581⟩,⟨Z1491,(R (R Z4749 u76 76) u124 124),Z1491,Z1491⟩,⟨Z2361,Z5344,Z2361,Z2361⟩,⟨(R u127 Z3166 127),Z6163,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4092 u76 76),(R (R Z7521 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),Z5487,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),Z6667,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z139,Z3572,(R (R (R Z6950 u24 24) u70 70) u88 88),Z139⟩,⟨Z1052,Z4340,Z7736,Z1052⟩,⟨Z2121,(R (R Z5092 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u63 Z2820 63),(R (R Z5761 u36 36) u100 100),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3746,Z7131,(R u65 Z434 65)⟩,⟨(R u90 Z1324 90),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2235,Z5235,Z2235,Z2235⟩,⟨(R u90 Z3011 90),Z5959,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z647 79),Z3914,(R (R Z7293 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1520,Z4791,Z1520,Z1520⟩,⟨Z2454,Z5370,Z2454,Z2454⟩,⟨Z3201,(R (R Z6219 u82 82) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z768 15),Z4142,(R (R Z7545 u24 24) u88 88),(R u15 Z768 15)⟩,⟨(R Z1788 u36 36),(R Z4979 u76 76),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2634 113),Z5604,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,(R Z6729 u70 70),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,Z6782,(R u65 Z19 65)⟩,⟨(R Z889 u26 26),Z4210,Z7596,(R Z889 u26 26)⟩,⟨Z1912,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1912,Z1912⟩,⟨(R u49 Z2705 49),Z5655,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3620,(R Z7004 u70 70),(R u1 Z211 1)⟩,⟨Z1086,Z4450,(R Z7812 u110 110),Z1086⟩,⟨Z2149,Z5140,Z2149,Z2149⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z5781 u36 36) u100 100) u124 124),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z492,Z3810,(R (R (R Z7206 u24 24) u82 82) u88 88),Z492⟩,⟨(R Z1388 u92 92),Z4672,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5271 u36 36) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3080,(R Z6051 u70 70),Z3080,Z3080⟩⟩,⟨⟨Z696,(R (R Z4012 u36 36) u100 100),(R Z7429 u92 92),Z696⟩,⟨(R u90 Z1545 90),(R (R Z4867 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2526 113),Z5411,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),(R (R Z6390 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,Z6872,(R u1 Z36 1)⟩,⟨Z966,Z4256,(R (R Z7656 u92 92) u110 110),Z966⟩,⟨(R u104 Z2009 104),(R Z5050 u76 76),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2764,Z5704,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z308 15),Z3666,(R Z7052 u82 82),(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),Z4498,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2176,Z5169,Z2176,Z2176⟩,⟨(R u49 Z2930 49),Z5829,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3845,(R (R Z7233 u82 82) u92 92),(R u79 Z555 79)⟩,⟨Z1447,Z4718,Z1447,Z1447⟩,⟨(R Z2342 u110 110),(R Z5312 u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3128 63),(R Z6122 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4054 u76 76),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u15 Z734 15)⟩,⟨(R Z1631 u24 24),(R (R Z4919 u76 76) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),Z5461,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3259 127),(R Z6555 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,(R (R Z6912 u70 70) u82 82),(R u1 Z92 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4298,(R Z7687 u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2095,Z5072,Z2095,Z2095⟩,⟨Z2794,(R Z5730 u124 124),Z2794,Z2794⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3718,Z7097,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1260 u26 26),(R (R Z4558 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2204,(R Z5192 u124 124),Z2204,Z2204⟩,⟨Z2977,(R Z5858 u124 124),Z2977,Z2977⟩⟩,⟨⟨Z588,Z3876,(R Z7280 u82 82),Z588⟩,⟨Z1497,Z4757,Z1497,Z1497⟩,⟨(R Z2370 u38 38),Z5351,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3183,(R Z6182 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z754 79),(R Z4104 u76 76),(R (R Z7526 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z4949 u76 76),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2594,(R Z5501 u124 124),Z2594,Z2594⟩,⟨(R u127 Z3293 127),(R Z6695 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z158,Z3585,(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),Z158⟩,⟨Z1059,Z4356,(R Z7759 u110 110),Z1059⟩,⟨Z2133,Z5099,Z2133,Z2133⟩,⟨(R u127 Z2834 127),(R (R Z5765 u36 36) u100 100),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,Z7147,(R u65 Z446 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z4588 u36 36) u100 100),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2240,Z5246,Z2240,Z2240⟩,⟨(R u63 Z3023 63),(R Z5982 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z658 79),Z3962,(R (R Z7315 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1529,Z4795,Z1529,Z1529⟩,⟨(R Z2478 u40 40),(R (R Z5375 u36 36) u100 100),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3212,(R Z6279 u110 110),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4152 u36 36) u100 100),(R (R Z7555 u24 24) u88 88),(R u79 Z792 79)⟩,⟨(R Z1812 u100 100),(R Z4990 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2647,(R (R Z5613 u36 36) u100 100),Z2647,Z2647⟩,⟨Z3351,Z6738,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,(R (R Z6800 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z940,(R (R Z4215 u36 36) u100 100),(R Z7633 u92 92),Z940⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2727 113),(R Z5661 u124 124),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3637,(R Z7026 u70 70),(R u65 Z238 65)⟩,⟨Z1096,(R Z4464 u124 124),(R Z7839 u110 110),Z1096⟩,⟨Z2153,(R Z5146 u124 124),Z2153,Z2153⟩,⟨(R u104 Z2891 104),(R (R Z5785 u36 36) u100 100),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u90 Z504 90),Z3817,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u90 Z504 90)⟩,⟨Z1393,Z4684,Z1393,Z1393⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z5275 u36 36) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3087,(R Z6077 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R Z718 u70 70),Z4024,(R Z7479 u110 110),(R Z718 u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4894,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R Z5417 u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3244 63),(R (R Z6398 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R Z6879 u110 110),(R u1 Z40 1)⟩,⟨Z972,Z4268,(R Z7665 u92 92),Z972⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5054 u76 76) u124 124),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2777 u38 38),(R (R Z5709 u36 36) u100 100),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3682,Z7081,(R u79 Z331 79)⟩,⟨Z1167,(R Z4506 u124 124),Z1167,Z1167⟩,⟨(R Z2183 u110 110),Z5175,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u113 Z2943 113),Z5836,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z567,Z3854,(R (R Z7237 u82 82) u92 92),Z567⟩,⟨Z1468,Z4728,Z1468,Z1468⟩,⟨Z2347,(R (R Z5317 u36 36) u100 100),Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z6131,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4064 u76 76),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u15 Z739 15)⟩,⟨(R Z1656 u88 88),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2547 49),(R (R Z5466 u36 36) u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3264,(R Z6587 u110 110),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R Z6926 u70 70),(R u65 Z116 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4306 u124 124),(R Z7708 u110 110),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2104,Z5081,Z2104,Z2104⟩,⟨(R u102 Z2798 102),Z5737,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u104 Z386 104),Z3724,(R Z7107 u92 92),(R u104 Z386 104)⟩,⟨(R u90 Z1267 90),(R (R Z4572 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2217,(R (R Z5198 u36 36) u100 100),Z2217,Z2217⟩,⟨(R Z2989 u26 26),Z5865,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z619 15),Z3880,(R Z7285 u82 82),(R u15 Z619 15)⟩,⟨Z1503,(R (R Z4774 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5359,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3191,(R Z6195 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4116 u76 76) u124 124),(R (R Z7530 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R Z1737 u38 38),(R Z4954 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2608 49),Z5507,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3300 127),(R Z6716 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z179,Z3594,(R Z6961 u70 70),Z179⟩,⟨Z1069,(R Z4361 u124 124),(R Z7764 u110 110),Z1069⟩,⟨Z2137,(R (R Z5117 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u127 Z2846 127),(R (R Z5769 u36 36) u100 100),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3762,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z452 65)⟩,⟨Z1341,Z4632,Z1341,Z1341⟩,⟨Z2245,Z5253,Z2245,Z2245⟩,⟨(R u63 Z3031 63),Z5998,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z671,Z3978,(R Z7341 u92 92),Z671⟩,⟨(R u90 Z1533 90),Z4827,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2499,(R (R Z5379 u36 36) u100 100),Z2499,Z2499⟩,⟨Z3221,Z6319,Z3221,Z3221⟩⟩,⟨⟨Z811,Z4168,(R (R Z7559 u24 24) u88 88),Z811⟩,⟨Z1871,(R Z4999 u76 76),Z1871,Z1871⟩,⟨(R Z2670 u36 36),Z5625,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3359,(R (R Z6752 u82 82) u92 92),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R (R Z6804 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z950,Z4234,(R (R Z7639 u92 92) u110 110),Z950⟩,⟨Z1977,(R Z5032 u76 76),Z1977,Z1977⟩,⟨(R u113 Z2738 113),(R (R Z5669 u36 36) u100 100),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z258,Z3644,(R (R Z7033 u70 70) u110 110),Z258⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4476 u36 36) u100 100),Z7846,(R (R Z1124 u82 82) u88 88)⟩,⟨Z2159,(R (R Z5151 u36 36) u100 100),Z2159,Z2159⟩,⟨(R u104 Z2902 104),Z5817,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z513 15),Z3828,(R (R Z7215 u82 82) u92 92),(R u15 Z513 15)⟩,⟨Z1402,Z4696,Z1402,Z1402⟩,⟨Z2304,(R Z5296 u124 124),Z2304,Z2304⟩,⟨Z3094,(R (R Z6087 u70 70) u110 110),Z3094,Z3094⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4032,(R (R Z7490 u24 24) u88 88),(R (R Z722 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4908 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z5443,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),(R Z6463 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R Z6891 u70 70),(R u1 Z44 1)⟩,⟨Z979,(R (R Z4275 u36 36) u100 100),(R Z7677 u92 92),Z979⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5060,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u102 Z2782 102),(R (R Z5713 u36 36) u100 100),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3697,(R (R Z7086 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R (R Z4514 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2187 u110 110),Z5183,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u113 Z2953 113),(R Z5848 u124 124),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z574,Z3862,(R Z7252 u82 82),Z574⟩,⟨Z1479,(R Z4738 u76 76),Z1479,Z1479⟩,⟨Z2354,Z5326,Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z6150,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4080 u76 76),(R (R Z7517 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4937 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z5470 u36 36) u100 100),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3268 63),(R Z6615 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,(R (R (R Z6946 u24 24) u70 70) u88 88),(R u65 Z127 65)⟩,⟨Z1038,Z4324,Z7725,Z1038⟩,⟨Z2110,(R Z5086 u124 124),Z2110,Z2110⟩,⟨(R u63 Z2808 63),(R Z5748 u124 124),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3735,Z7120,(R u1 Z414 1)⟩,⟨Z1280,(R (R Z4578 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2224,(R Z5206 u124 124),Z2224,Z2224⟩,⟨(R u90 Z2998 90),(R Z5871 u124 124),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z631 15),Z3886,(R (R Z7289 u82 82) u110 110),(R u15 Z631 15)⟩,⟨Z1510,Z4786,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5363 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3197,(R Z6210 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z764 15),Z4126,(R (R Z7541 u24 24) u88 88),(R u15 Z764 15)⟩,⟨(R Z1762 u100 100),(R Z4962 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2623 113),(R Z5596 u124 124),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3319,(R Z6721 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3602,(R (R Z6977 u70 70) u92 92),(R (R Z191 u76 76) u100 100)⟩,⟨Z1074,Z4422,Z7786,Z1074⟩,⟨Z2141,(R (R Z5128 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u127 Z2852 127),(R (R Z5773 u36 36) u100 100),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z470,Z3767,(R Z7191 u82 82),Z470⟩,⟨Z1355,(R Z4644 u124 124),Z1355,Z1355⟩,⟨Z2252,(R (R Z5258 u36 36) u100 100),Z2252,Z2252⟩,⟨(R u127 Z3057 127),(R Z6014 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z688,Z3988,(R (R Z7400 u24 24) u88 88),Z688⟩,⟨(R u90 Z1537 90),Z4852,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2511 49),Z5392,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3227 u110 110),(R (R Z6362 u24 24) u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4176,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5004 u76 76),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z5636 u124 124),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3378,(R (R Z6760 u82 82) u110 110),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3395,Z6774,(R u1 Z9 1)⟩,⟨(R Z886 u26 26),Z4188,Z7583,(R Z886 u26 26)⟩,⟨(R u102 Z1905 102),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2699 u100 100) u124 124),Z5651,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3617,(R Z6995 u70 70),(R u1 Z200 1)⟩,⟨Z1083,Z4438,Z7807,Z1083⟩,⟨Z2146,(R Z5136 u124 124),Z2146,Z2146⟩,⟨(R Z2881 u24 24),(R (R Z5778 u36 36) u100 100),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z484 u26 26),Z3793,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R Z484 u26 26)⟩,⟨Z1366,Z4660,Z1366,Z1366⟩,⟨(R Z2263 u36 36),Z5267,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3073,(R Z6043 u70 70),Z3073,Z3073⟩⟩,⟨⟨Z693,Z4004,(R (R Z7408 u24 24) u88 88),Z693⟩,⟨Z1542,(R (R Z4864 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2522 49),Z5404,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3234 63),(R (R Z6384 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,(R Z6835 u110 110),(R u65 Z32 65)⟩,⟨Z963,Z4250,(R (R Z7648 u92 92) u110 110),Z963⟩,⟨(R u104 Z2004 104),(R Z5044 u76 76),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2750,Z5692,Z2750,Z2750⟩⟩,⟨⟨(R Z273 u38 38),Z3661,(R Z7047 u82 82),(R Z273 u38 38)⟩,⟨Z1129,Z4492,Z1129,Z1129⟩,⟨Z2170,(R (R Z5156 u36 36) u100 100),Z2170,Z2170⟩,⟨(R u49 Z2921 49),Z5824,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3835,(R (R Z7227 u82 82) u92 92),(R u15 Z531 15)⟩,⟨Z1413,Z4712,Z1413,Z1413⟩,⟨Z2339,Z5309,Z2339,Z2339⟩,⟨(R u63 Z3125 63),(R (R Z6114 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4046,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u15 Z730 15)⟩,⟨(R Z1628 u24 24),(R Z4916 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2540 113),Z5457,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3254 127),Z6539,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3517,(R (R (R Z6905 u70 70) u82 82) u92 92),(R (R Z87 u70 70) u82 82)⟩,⟨Z990,Z4292,(R (R Z7683 u92 92) u110 110),Z990⟩,⟨Z2086,Z5068,Z2086,Z2086⟩,⟨(R u102 Z2791 102),Z5726,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z353,Z3708,(R (R Z7092 u24 24) u88 88),Z353⟩,⟨Z1235,(R Z4546 u124 124),Z1235,Z1235⟩,⟨Z2197,Z5189,Z2197,Z2197⟩,⟨Z2965,Z5853,Z2965,Z2965⟩⟩,⟨⟨Z582,Z3873,(R Z7267 u82 82),Z582⟩,⟨Z1494,Z4751,Z1494,Z1494⟩,⟨Z2364,Z5345,Z2364,Z2364⟩,⟨Z3175,Z6166,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z750 79),(R Z4096 u76 76),(R (R Z7522 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4944 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),(R Z5492 u124 124),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3273 63),Z6670,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z141,Z3575,(R (R (R Z6951 u24 24) u70 70) u88 88),Z141⟩,⟨Z1053,Z4344,Z7754,Z1053⟩,⟨Z2122,Z5094,Z2122,Z2122⟩,⟨(R u63 Z2823 63),(R (R Z5762 u36 36) u100 100),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3747,Z7132,(R u65 Z437 65)⟩,⟨(R u90 Z1333 90),(R (R Z4585 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2236,(R (R Z5237 u36 36) u100 100),Z2236,Z2236⟩,⟨(R Z3012 u124 124),(R Z5962 u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u79 Z648 79),Z3946,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u79 Z648 79)⟩,⟨(R Z1525 u26 26),Z4792,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2475 u40 40),(R Z5371 u124 124),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3203,(R (R Z6238 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z786 79),Z4144,(R (R Z7552 u24 24) u88 88),(R u79 Z786 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2635 113),Z5607,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,(R Z6731 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R (R (R Z6794 u24 24) u88 88) u92 92),(R u65 Z20 65)⟩,⟨Z917,Z4212,Z7622,Z917⟩,⟨Z1917,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1917,Z1917⟩,⟨(R u49 Z2706 49),Z5656,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3632,(R Z7011 u70 70),(R u1 Z213 1)⟩,⟨Z1093,Z4452,(R Z7814 u110 110),Z1093⟩,⟨Z2150,Z5141,Z2150,Z2150⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z5782 u36 36) u100 100),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u90 Z495 90),Z3813,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u90 Z495 90)⟩,⟨(R Z1389 u92 92),Z4676,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5272 u36 36) u100 100),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3084,(R Z6059 u70 70),Z3084,Z3084⟩⟩,⟨⟨Z697,Z4018,Z7452,Z697⟩,⟨Z1546,Z4879,Z1546,Z1546⟩,⟨(R u113 Z2527 113),Z5412,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),(R (R Z6393 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R Z6874 u110 110),(R u1 Z37 1)⟩,⟨Z967,Z4262,(R Z7662 u92 92),Z967⟩,⟨(R u104 Z2010 104),(R Z5051 u76 76),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2768,(R Z5705 u124 124),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z309 15),Z3668,(R (R Z7054 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1151 u24 24),Z4500,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2177,Z5171,Z2177,Z2177⟩,⟨(R u49 Z2932 49),Z5832,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3847,(R (R (R Z7234 u82 82) u92 92) u110 110),(R u79 Z556 79)⟩,⟨Z1452,Z4720,Z1452,Z1452⟩,⟨(R Z2343 u110 110),Z5314,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3137 63),Z6125,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4056 u76 76),(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R u15 Z735 15)⟩,⟨Z1648,(R Z4920 u76 76),Z1648,Z1648⟩,⟨(R u49 Z2544 49),(R Z5462 u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3260 127),Z6559,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,(R (R (R Z6913 u70 70) u82 82) u110 110),(R u1 Z100 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4300,(R Z7693 u110 110),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2096,Z5075,Z2096,Z2096⟩,⟨(R u102 Z2795 102),Z5731,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3719,Z7101,(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1262 90),(R (R Z4560 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2211,Z5195,Z2211,Z2211⟩,⟨Z2986,Z5859,Z2986,Z2986⟩⟩,⟨⟨Z590,Z3877,(R Z7282 u82 82),Z590⟩,⟨Z1499,(R (R Z4758 u36 36) u100 100),Z1499,Z1499⟩,⟨(R Z2372 u38 38),Z5352,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3185,(R (R Z6186 u82 82) u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z757 79),(R Z4106 u76 76),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u79 Z757 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z4950 u76 76) u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2596 49),Z5503,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3294 127),(R Z6697 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3589,(R (R (R Z6956 u24 24) u70 70) u88 88),(R Z164 u36 36)⟩,⟨Z1063,Z4357,Z7760,Z1063⟩,⟨Z2134,(R Z5100 u124 124),Z2134,Z2134⟩,⟨(R u127 Z2837 127),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,Z7158,(R u65 Z447 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z4624,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2241,Z5247,Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z5987,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z3966 u124 124),(R (R Z7317 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1530,(R Z4797 u124 124),Z1530,Z1530⟩,⟨(R Z2479 u40 40),(R (R Z5376 u36 36) u100 100),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3214,(R (R Z6294 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z793 79),Z4158,(R (R Z7556 u24 24) u88 88),(R u79 Z793 79)⟩,⟨(R Z1813 u100 100),(R Z4991 u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2652,(R (R Z5614 u36 36) u100 100),Z2652,Z2652⟩,⟨Z3352,(R Z6744 u110 110),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R (R Z6801 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z941,(R (R Z4216 u36 36) u100 100),(R Z7635 u92 92),Z941⟩,⟨(R u102 Z1956 102),(R Z5029 u76 76),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2731 113),Z5662,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R (R Z7027 u70 70) u110 110),(R u65 Z239 65)⟩,⟨(R Z1100 u24 24),Z4468,(R Z7843 u110 110),(R Z1100 u24 24)⟩,⟨Z2154,Z5147,Z2154,Z2154⟩,⟨Z2896,(R (R (R Z5786 u36 36) u100 100) u124 124),Z2896,Z2896⟩⟩,⟨⟨(R u90 Z505 90),Z3823,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u90 Z505 90)⟩,⟨Z1399,(R Z4688 u124 124),Z1399,Z1399⟩,⟨Z2295,(R (R Z5276 u36 36) u100 100),Z2295,Z2295⟩,⟨Z3091,(R Z6079 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4026,(R Z7484 u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4904 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z5432,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3245 63),(R (R Z6399 u24 24) u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R (R Z6884 u70 70) u82 82),(R u1 Z41 1)⟩,⟨Z973,Z4270,(R Z7666 u92 92),Z973⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5055 u76 76),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2778 u38 38),(R (R Z5710 u36 36) u100 100),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3684,(R (R (R Z7083 u24 24) u88 88) u92 92),(R u79 Z334 79)⟩,⟨Z1168,(R Z4508 u124 124),Z1168,Z1168⟩,⟨(R Z2184 u110 110),(R Z5176 u124 124),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u113 Z2946 113),Z5843,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z568,Z3858,(R Z7243 u82 82),Z568⟩,⟨Z1470,(R Z4732 u124 124),Z1470,Z1470⟩,⟨Z2349,Z5320,Z2349,Z2349⟩,⟨(R u127 Z3152 127),Z6135,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4072 u76 76),(R (R Z7512 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z4933 u76 76),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2548 49),(R (R Z5467 u36 36) u100 100),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3265 63),Z6595,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,(R (R (R Z6932 u24 24) u70 70) u88 88),(R u65 Z117 65)⟩,⟨Z1023,(R Z4308 u124 124),(R Z7719 u110 110),Z1023⟩,⟨Z2105,Z5083,Z2105,Z2105⟩,⟨(R u102 Z2799 102),Z5739,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u104 Z397 104),Z3726,(R (R Z7114 u92 92) u110 110),(R u104 Z397 104)⟩,⟨(R u90 Z1268 90),(R (R Z4574 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2218,Z5201,Z2218,Z2218⟩,⟨(R Z2990 u26 26),(R Z5868 u124 124),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),Z3881,(R Z7286 u82 82),(R u15 Z621 15)⟩,⟨Z1504,Z4777,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5360,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,(R Z6198 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z761 15),(R Z4118 u76 76),(R (R Z7534 u24 24) u88 88),(R u15 Z761 15)⟩,⟨(R u102 Z1755 102),(R Z4955 u76 76),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2610 49),(R Z5508 u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R Z3316 u124 124),(R (R (R Z6717 u24 24) u70 70) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3595,(R (R Z6971 u70 70) u92 92),(R Z188 u76 76)⟩,⟨Z1070,(R Z4363 u124 124),(R Z7765 u110 110),Z1070⟩,⟨Z2138,Z5123,Z2138,Z2138⟩,⟨(R u127 Z2847 127),(R (R Z5770 u36 36) u100 100),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,Z3763,(R Z7183 u82 82),Z455⟩,⟨Z1343,Z4634,Z1343,Z1343⟩,⟨Z2246,Z5254,Z2246,Z2246⟩,⟨(R u63 Z3035 63),Z5999,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z677,Z3980,Z7389,Z677⟩,⟨Z1534,(R Z4836 u124 124),Z1534,Z1534⟩,⟨(R Z2503 u110 110),(R (R (R Z5380 u36 36) u100 100) u124 124),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R Z3224 u110 110),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4170,(R (R Z7560 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5000 u76 76) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2671 u36 36),Z5627,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3372,(R Z6753 u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,(R (R Z6805 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z951,Z4238,(R Z7640 u92 92),Z951⟩,⟨Z1989,(R (R Z5034 u76 76) u124 124),Z1989,Z1989⟩,⟨(R u113 Z2739 113),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z261,Z3645,(R (R (R Z7039 u24 24) u82 82) u88 88),Z261⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z4482,Z7848,(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2162,(R (R Z5152 u36 36) u100 100),Z2162,Z2162⟩,⟨(R Z2907 u88 88),Z5818,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z517 15),Z3829,(R Z7216 u82 82),(R u15 Z517 15)⟩,⟨Z1403,(R Z4702 u124 124),Z1403,Z1403⟩,⟨Z2313,Z5297,Z2313,Z2313⟩,⟨Z3095,(R Z6091 u70 70),Z3095,Z3095⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4034,(R (R Z7491 u24 24) u88 88),(R (R Z723 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4909 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z5444 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),Z6495,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R Z6895 u70 70),(R u1 Z45 1)⟩,⟨Z980,(R (R Z4276 u36 36) u100 100),(R (R Z7678 u92 92) u110 110),Z980⟩,⟨(R u104 Z2076 104),Z5061,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2783,(R (R Z5714 u36 36) u100 100),Z2783,Z2783⟩⟩,⟨⟨(R u79 Z343 79),Z3701,(R (R Z7087 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),(R (R Z4516 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2188 u110 110),(R Z5185 u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u113 Z2955 113),Z5849,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z577,Z3863,(R (R Z7253 u82 82) u110 110),Z577⟩,⟨Z1481,(R Z4740 u76 76),Z1481,Z1481⟩,⟨Z2355,Z5340,Z2355,Z2355⟩,⟨(R u127 Z3163 127),Z6151,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4082 u36 36) u76 76) u100 100),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4939 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),Z6619,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),(R u65 Z128 65)⟩,⟨Z1046,Z4325,Z7726,Z1046⟩,⟨Z2112,Z5087,Z2112,Z2112⟩,⟨(R u63 Z2811 63),Z5749,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,Z7122,(R u1 Z415 1)⟩,⟨Z1287,(R (R Z4579 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2225,Z5207,Z2225,Z2225⟩,⟨(R u90 Z3001 90),(R Z5872 u124 124),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z634 15),Z3902,(R Z7290 u82 82),(R u15 Z634 15)⟩,⟨Z1514,Z4787,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5365,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,(R Z6211 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z765 15),Z4128,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u15 Z765 15)⟩,⟨Z1765,(R Z4963 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R (R Z5598 u36 36) u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3320,(R Z6725 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3613,(R (R (R Z6978 u70 70) u92 92) u110 110),(R (R Z192 u76 76) u100 100)⟩,⟨Z1075,Z4424,(R Z7787 u110 110),Z1075⟩,⟨Z2142,Z5130,Z2142,Z2142⟩,⟨Z2855,(R (R Z5774 u36 36) u100 100),Z2855,Z2855⟩⟩,⟨⟨Z472,Z3769,(R Z7197 u82 82),Z472⟩,⟨Z1356,Z4646,Z1356,Z1356⟩,⟨Z2254,Z5260,Z2254,Z2254⟩,⟨(R u127 Z3061 127),(R Z6015 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z689,Z3992,(R (R Z7401 u24 24) u88 88),Z689⟩,⟨(R u90 Z1538 90),Z4855,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2512 49),Z5393,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R Z3228 u110 110),(R (R Z6363 u24 24) u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4178,(R (R Z7564 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R Z5008 u76 76),Z1897,Z1897⟩,⟨(R Z2695 u124 124),Z5643,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3380,(R Z6762 u82 82),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3397,Z6777,(R u1 Z12 1)⟩,⟨Z887,Z4190,(R Z7593 u110 110),Z887⟩,⟨(R u102 Z1906 102),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2700,(R Z5652 u124 124),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3618,(R Z6998 u70 70),(R u1 Z201 1)⟩,⟨Z1084,Z4440,(R Z7808 u110 110),Z1084⟩,⟨Z2147,Z5137,Z2147,Z2147⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z5779 u36 36) u100 100),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z485 u26 26),Z3794,(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z485 u26 26)⟩,⟨Z1381,Z4664,Z1381,Z1381⟩,⟨Z2269,(R (R Z5269 u36 36) u100 100),Z2269,Z2269⟩,⟨Z3075,(R (R (R Z6046 u24 24) u70 70) u88 88),Z3075,Z3075⟩⟩,⟨⟨Z694,Z4006,(R (R Z7409 u24 24) u88 88),Z694⟩,⟨(R u90 Z1543 90),(R (R Z4865 u36 36) u100 100),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2524 49),Z5408,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3235 63),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,Z6858,(R u65 Z34 65)⟩,⟨Z964,Z4253,(R Z7649 u92 92),Z964⟩,⟨(R u104 Z2006 104),(R (R Z5045 u76 76) u124 124),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2753,Z5694,Z2753,Z2753⟩⟩,⟨⟨Z300,Z3663,(R Z7048 u82 82),Z300⟩,⟨Z1141,Z4494,Z1141,Z1141⟩,⟨Z2171,Z5166,Z2171,Z2171⟩,⟨(R u49 Z2926 49),Z5827,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3842,(R (R Z7230 u82 82) u92 92),(R u79 Z550 79)⟩,⟨Z1414,(R Z4714 u124 124),Z1414,Z1414⟩,⟨Z2340,(R Z5310 u124 124),Z2340,Z2340⟩,⟨(R u63 Z3126 63),(R (R Z6115 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4048,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u15 Z731 15)⟩,⟨Z1629,(R Z4917 u76 76),Z1629,Z1629⟩,⟨Z2541,Z5458,Z2541,Z2541⟩,⟨(R u127 Z3256 127),Z6547,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z88,Z3521,(R (R Z6906 u70 70) u82 82),Z88⟩,⟨Z1006,Z4294,(R (R Z7684 u92 92) u110 110),Z1006⟩,⟨Z2087,Z5069,Z2087,Z2087⟩,⟨Z2792,Z5727,Z2792,Z2792⟩⟩,⟨⟨Z354,Z3710,(R (R Z7093 u24 24) u88 88),Z354⟩,⟨(R Z1257 u26 26),(R Z4548 u124 124),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2198,(R Z5190 u124 124),Z2198,Z2198⟩,⟨Z2966,(R Z5855 u124 124),Z2966,Z2966⟩⟩,⟨⟨Z585,Z3874,(R Z7278 u82 82),Z585⟩,⟨Z1495,Z4752,Z1495,Z1495⟩,⟨Z2367,Z5348,Z2367,Z2367⟩,⟨Z3177,(R (R (R Z6178 u24 24) u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z751 79),(R Z4098 u76 76),(R (R Z7523 u24 24) u88 88),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4945 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z5495,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3274 63),(R Z6675 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z146,Z3578,(R (R (R Z6953 u24 24) u70 70) u88 88),Z146⟩,⟨Z1057,Z4348,(R Z7755 u110 110),Z1057⟩,⟨Z2130,Z5096,Z2130,Z2130⟩,⟨(R u63 Z2824 63),(R (R Z5763 u36 36) u100 100),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3749,(R Z7133 u110 110),(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z4586 u36 36) u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2237,Z5240,Z2237,Z2237⟩,⟨Z3018,(R (R Z5974 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z656 79),Z3950,(R (R Z7309 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R u90 Z1527 90),Z4793,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2476 u40 40),Z5372,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3208,Z6255,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z787 79),Z4146,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u79 Z787 79)⟩,⟨Z1791,(R Z4983 u76 76),Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R (R Z5609 u36 36) u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,(R (R Z6734 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R (R Z6795 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z922,(R (R Z4213 u36 36) u100 100),(R Z7623 u110 110),Z922⟩,⟨Z1923,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2707 49),Z5659,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R (R Z7023 u70 70) u110 110),(R u65 Z232 65)⟩,⟨Z1094,Z4456,(R Z7833 u110 110),Z1094⟩,⟨Z2151,Z5144,Z2151,Z2151⟩,⟨Z2886,(R (R Z5783 u36 36) u100 100),Z2886,Z2886⟩⟩,⟨⟨(R u90 Z502 90),Z3814,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u90 Z502 90)⟩,⟨(R Z1390 u92 92),Z4680,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z5273 u36 36) u100 100),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3085,(R Z6063 u70 70),Z3085,Z3085⟩⟩,⟨⟨Z703,Z4020,(R Z7464 u110 110),Z703⟩,⟨Z1550,Z4888,Z1550,Z1550⟩,⟨(R u113 Z2528 113),(R Z5413 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3241 63),(R (R Z6394 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z6875,(R u1 Z38 1)⟩,⟨Z969,Z4264,(R (R Z7663 u92 92) u110 110),Z969⟩,⟨Z2029,(R (R Z5052 u76 76) u124 124),Z2029,Z2029⟩,⟨(R Z2774 u38 38),Z5706,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3670,(R (R Z7068 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1153 u24 24),Z4502,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2178,Z5173,Z2178,Z2178⟩,⟨Z2935,(R Z5833 u124 124),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z557 79),Z3848,(R (R Z7235 u82 82) u92 92),(R u79 Z557 79)⟩,⟨Z1464,(R Z4722 u124 124),Z1464,Z1464⟩,⟨(R Z2344 u110 110),Z5315,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3139 63),Z6127,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4058 u76 76),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u15 Z736 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z4921 u76 76),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2545 49),Z5463,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3261 127),Z6563,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R (R (R Z6918 u24 24) u70 70) u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4302,(R Z7701 u110 110),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2099,(R (R Z5078 u36 36) u100 100),Z2099,Z2099⟩,⟨(R u102 Z2796 102),Z5735,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3721,(R Z7103 u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1264 90),(R (R Z4564 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2212,Z5196,Z2212,Z2212⟩,⟨(R Z2987 u26 26),Z5863,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z591,Z3878,(R (R Z7283 u82 82) u110 110),Z591⟩,⟨Z1500,Z4764,Z1500,Z1500⟩,⟨(R Z2373 u38 38),(R (R Z5353 u36 36) u100 100),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3186,(R Z6191 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z758,(R Z4108 u76 76),(R (R Z7528 u24 24) u88 88),Z758⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4951 u76 76),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R Z5504 u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3298 127),(R Z6713 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3591,(R (R (R Z6957 u24 24) u70 70) u88 88),(R Z165 u36 36)⟩,⟨Z1064,Z4359,Z7762,Z1064⟩,⟨Z2135,Z5101,Z2135,Z2135⟩,⟨(R u127 Z2840 127),(R (R Z5767 u36 36) u100 100),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3760,(R Z7159 u110 110),(R u65 Z449 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4626,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2242,(R (R Z5248 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u63 Z3025 63),Z5990,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z3974 u76 76),(R (R Z7318 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R u90 Z1531 90),Z4798,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u104 Z2497 104),(R (R Z5377 u36 36) u100 100),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3216,(R (R Z6295 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z794 79),Z4160,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u79 Z794 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,(R (R (R Z5615 u36 36) u100 100) u124 124),Z2658,Z2658⟩,⟨Z3355,Z6746,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R (R (R Z6802 u24 24) u88 88) u110 110),(R u65 Z25 65)⟩,⟨Z948,Z4228,(R Z7637 u92 92),Z948⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5030 u76 76),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2732 113),(R (R Z5665 u36 36) u100 100),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3641,(R Z7029 u70 70),(R Z244 u70 70)⟩,⟨Z1111,Z4470,(R Z7844 u110 110),Z1111⟩,⟨Z2155,(R (R Z5149 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u104 Z2897 104),(R (R Z5787 u36 36) u100 100),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z507 u76 76),Z3826,(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z507 u76 76)⟩,⟨Z1400,Z4692,Z1400,Z1400⟩,⟨Z2300,Z5294,Z2300,Z2300⟩,⟨Z3092,(R Z6081 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R Z720 u110 110),Z4028,(R Z7485 u110 110),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4905 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z5433 u36 36) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),(R Z6451 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R (R (R Z6887 u24 24) u70 70) u88 88),(R u1 Z42 1)⟩,⟨Z974,(R (R Z4273 u36 36) u100 100),(R (R Z7674 u92 92) u110 110),Z974⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5056 u76 76) u124 124),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2779 u38 38),(R (R Z5711 u36 36) u100 100),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3686,(R (R Z7084 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1171,Z4510,Z1171,Z1171⟩,⟨(R Z2185 u110 110),Z5177,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u113 Z2947 113),Z5846,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z569,Z3860,(R (R Z7244 u82 82) u110 110),Z569⟩,⟨Z1471,(R Z4733 u76 76),Z1471,Z1471⟩,⟨Z2351,Z5322,Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z6139,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4074 u76 76),(R (R Z7513 u24 24) u88 88),(R u79 Z742 79)⟩,⟨Z1659,(R Z4934 u76 76),Z1659,Z1659⟩,⟨(R u49 Z2549 49),(R (R Z5468 u36 36) u100 100),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3266 63),Z6607,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,(R Z6935 u70 70),(R u65 Z118 65)⟩,⟨Z1025,Z4310,(R Z7723 u110 110),Z1025⟩,⟨Z2107,Z5084,Z2107,Z2107⟩,⟨Z2801,Z5743,Z2801,Z2801⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3729,(R Z7115 u92 92),(R (R Z400 u70 70) u88 88)⟩,⟨(R u90 Z1271 90),(R (R Z4576 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2219,Z5203,Z2219,Z2219⟩,⟨(R Z2991 u26 26),(R Z5869 u124 124),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),Z3882,(R (R Z7287 u82 82) u110 110),(R u15 Z622 15)⟩,⟨Z1508,Z4780,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5361 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,(R Z6199 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z762 15),(R Z4120 u76 76),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u15 Z762 15)⟩,⟨(R u102 Z1756 102),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2621 113),Z5587,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3317,(R (R Z6719 u70 70) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3596,(R (R Z6972 u70 70) u92 92),(R (R Z189 u76 76) u100 100)⟩,⟨Z1071,(R Z4364 u124 124),Z7766,Z1071⟩,⟨Z2139,(R Z5125 u124 124),Z2139,Z2139⟩,⟨(R u127 Z2849 127),(R (R Z5771 u36 36) u100 100),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,Z3764,(R Z7186 u82 82),Z459⟩,⟨Z1350,Z4636,Z1350,Z1350⟩,⟨Z2248,(R Z5256 u124 124),Z2248,Z2248⟩,⟨(R u63 Z3036 63),Z6006,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z678,Z3982,(R (R Z7398 u24 24) u88 88),Z678⟩,⟨Z1535,(R (R Z4839 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u49 Z2509 49),(R (R Z5381 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3225,(R (R Z6359 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4172,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5001 u76 76),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2680,Z5628,Z2680,Z2680⟩,⟨Z3375,(R Z6754 u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3455,(R Z6818 u92 92),(R u65 Z29 65)⟩,⟨Z952,Z4242,(R Z7642 u92 92),Z952⟩,⟨Z1990,(R Z5035 u76 76),Z1990,Z1990⟩,⟨(R u113 Z2743 113),(R (R Z5671 u36 36) u100 100),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3647,(R (R Z7041 u82 82) u92 92),(R Z269 u38 38)⟩,⟨(R (R Z1126 u70 70) u88 88),Z4484,(R Z7850 u110 110),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2164,(R (R Z5153 u36 36) u100 100),Z2164,Z2164⟩,⟨Z2912,Z5819,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z518 15),Z3830,(R Z7217 u82 82),(R u15 Z518 15)⟩,⟨Z1404,(R Z4704 u124 124),Z1404,Z1404⟩,⟨Z2318,Z5303,Z2318,Z2318⟩,⟨Z3096,(R Z6102 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z726 15),Z4036,(R (R Z7496 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4910 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z5451,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),Z6503,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R Z6896 u70 70),(R u65 Z63 65)⟩,⟨Z984,Z4282,(R Z7680 u92 92),Z984⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5062,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u102 Z2787 102),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3703,(R (R Z7089 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),Z4522,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,Z5186,Z2189,Z2189⟩,⟨(R u113 Z2956 113),(R Z5850 u124 124),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z579,Z3864,(R Z7254 u82 82),Z579⟩,⟨Z1482,(R (R (R Z4741 u36 36) u76 76) u100 100),Z1482,Z1482⟩,⟨Z2358,Z5341,Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z6155 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z7519 u24 24) u88 88),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4940 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z5472 u36 36) u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3270 63),Z6623,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3560,(R (R (R Z6948 u24 24) u70 70) u88 88),(R u65 Z129 65)⟩,⟨Z1048,(R (R Z4330 u36 36) u100 100),(R Z7729 u110 110),Z1048⟩,⟨Z2113,Z5089,Z2113,Z2113⟩,⟨(R u63 Z2814 63),Z5751,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3742,Z7123,(R u1 Z424 1)⟩,⟨(R u90 Z1320 90),(R (R Z4580 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2229,(R (R Z5212 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u90 Z3009 90),(R Z5954 u70 70),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z645 79),Z3907,(R Z7291 u82 82),(R u79 Z645 79)⟩,⟨Z1515,Z4788,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5366,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3199,(R Z6215 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z766 15),Z4132,(R (R Z7543 u24 24) u88 88),(R u15 Z766 15)⟩,⟨(R Z1786 u36 36),(R (R Z4964 u76 76) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2632 113),Z5600,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,(R Z6726 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3614,(R (R Z6979 u70 70) u92 92),(R (R Z193 u76 76) u100 100)⟩,⟨Z1076,Z4428,Z7789,Z1076⟩,⟨Z2143,Z5131,Z2143,Z2143⟩,⟨Z2859,(R (R Z5775 u36 36) u100 100),Z2859,Z2859⟩⟩,⟨⟨Z481,Z3771,(R (R Z7198 u82 82) u110 110),Z481⟩,⟨Z1357,Z4648,Z1357,Z1357⟩,⟨Z2255,Z5261,Z2255,Z2255⟩,⟨(R u127 Z3062 127),Z6022,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z690,Z3998,(R (R Z7403 u24 24) u88 88),Z690⟩,⟨(R u90 Z1539 90),(R Z4857 u124 124),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2514 49),Z5399,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3229 u110 110),(R (R Z6370 u24 24) u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4180,(R (R Z7565 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1899 102),(R Z5009 u76 76),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2696 u100 100),Z5647,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3392,(R Z6763 u82 82),Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37797 ok37797)
