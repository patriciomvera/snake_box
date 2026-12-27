import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s22840 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1753174) (lf 90119) (lf 90119)) (node (lf 91277957943850287122137102) (lf 882786896999645204) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9224371956382669815962) (lf 3350935)) (node (node (lf 9731956871) (lf 8265123247394833252438) (lf 9731956871) (lf 9731956871)) (node (lf 12886417590) (lf 882796790993518630) (lf 12886417590) (lf 12886417590)) (lf 16577798375) (lf 3195211)) (node (node (lf 3959644179) (lf 909835982755938374) (lf 3959644179) (lf 3959644179)) (node (lf 1486246156383641610) (lf 1062968266563715120) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 13577380161132323242088) (lf 6420223621556246741008)) (node (node (lf 96218610196615) (lf 3221520396) (lf 96218610196615) (lf 96218610196615)) (lf 51133264076821) (lf 8255135803) (lf 95668786282536))) (node (node (node (lf 4630618117) (lf 131956428636256) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446959) (lf 882798990016725028) (lf 62126769446959) (lf 62126769446959)) (lf 778331) (lf 3391773)) (node (node (lf 9731956873) (lf 107758515421196) (lf 9731956873) (lf 9731956873)) (node (lf 16980074653) (lf 1062942977795948586) (lf 16980074653) (lf 16980074653)) (lf 1080992019110461608) (lf 3318163)) (node (node (lf 10478164982626875818004) (lf 828737101985054728) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13893198023) (lf 9003056044246666379320) (lf 13893198023) (lf 13893198023)) (lf 7852679219) (lf 119856431841296)) (node (node (lf 31339370061863) (lf 828755793682972684) (lf 31339370061863) (lf 31339370061863)) (lf 134704738771093) (lf 16980599029) (lf 113260972589096))) (node (node (node (lf 13355835527) (lf 123158187999296) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 134148203610148) (lf 133603213631667) (lf 133603213631667)) (lf 942187) (lf 3408175)) (node (node (lf 1220629) (lf 972858889748545556) (lf 1220629) (lf 1220629)) (node (lf 11806208975238511067168) (lf 882806686598234160) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16846250155) (lf 3309929)) (node (node (lf 1269911) (lf 6789149491433807593480) (lf 1269911) (lf 1269911)) (lf 1728595) (lf 139104664576213) (lf 8265105194513416765456)) (node (node (lf 101716168335497) (lf 129749620228108) (lf 101716168335497) (lf 101716168335497)) (lf 135804116164807) (lf 2105591) (lf 131953073193006))) (node (node (node (lf 1138699) (lf 123159664394326) (lf 1138699) (lf 1138699)) (node (lf 7010591510958326464662) (lf 972886377069330468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315693605) (lf 3440961)) (node (node (lf 14429642899) (lf 860288695306485802) (lf 14429642899) (lf 14429642899)) (node (lf 14295801989) (lf 1098986069003108400) (lf 14295801989) (lf 14295801989)) (lf 7584210991) (lf 3506553)) (node (node (lf 4362346513) (lf 1098953083654111240) (lf 4362346513) (lf 4362346513)) (lf 1089988771796639890) (lf 16577650871) (lf 131951865233436)) (node (node (lf 128655344124075) (lf 801722100888240148) (lf 128655344124075) (lf 128655344124075)) (lf 794713) (lf 1056881) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 2064508) (lf 1204357) (lf 1204357)) (node (lf 131403384971407) (lf 9002956945263654748180) (lf 131403384971407) (lf 131403384971407)) (lf 68725718605909) (lf 3326221)) (node (node (lf 13892706443) (lf 666607518017028104) (lf 13892706443) (lf 13892706443)) (node (lf 11584834533905444192282) (lf 1062940778772693030) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16040911015) (lf 3342667)) (node (node (lf 12550643867) (lf 972888576562495562) (lf 12550643867) (lf 12550643867)) (node (lf 15772278987) (lf 134148203970608) (lf 15772278987) (lf 15772278987)) (lf 13577380161132188991536) (lf 8264898028930557345808)) (node (node (lf 127004935774343) (lf 111055640756236) (lf 127004935774343) (lf 127004935774343)) (lf 64327672045637) (lf 16980598971) (lf 105564391079976))) (node (node (node (lf 10000343173) (lf 113261912113206) (lf 10000343173) (lf 10000343173)) (node (lf 7583703081) (lf 1062942977795899428) (lf 7583703081) (lf 7583703081)) (lf 1827035) (lf 3490079)) (node (node (lf 5570207763) (lf 118753631862796) (lf 5570207763) (lf 5570207763)) (node (lf 138551351525532) (lf 9002839863767970807850) (lf 138551351525532) (lf 138551351525532)) (lf 131957033566376) (lf 3473761)) (node (node (lf 87971467575444) (lf 747672307484622856) (lf 87971467575444) (lf 87971467575444)) (node (lf 13893165199) (lf 972885277826285636) (lf 13893165199) (lf 13893165199)) (lf 16443662547) (lf 105562780467216)) (node (node (lf 57728185999399) (lf 1044928579017981964) (lf 57728185999399) (lf 57728185999399)) (lf 1098997070630109332) (lf 17249050861) (lf 123156577386536))) (node (node (node (lf 7305658333200028598407) (lf 116562057658446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133053122240658) (lf 1062947375842476068) (lf 133053122240658) (lf 133053122240658)) (lf 1990885) (lf 3162419)) (node (node (lf 117108525670547) (lf 105014769303588) (lf 117108525670547) (lf 117108525670547)) (node (lf 96718788228421268019740704) (lf 972878680487821360) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8389533805) (lf 3375473)) (node (node (lf 1237135) (lf 765686706665242632) (lf 1237135) (lf 1237135)) (lf 12470512453668838203410) (lf 138554908754132) (lf 6420223628153316507676)) (node (node (lf 101166412513416) (lf 1044936275599491084) (lf 101166412513416) (lf 101166412513416)) (lf 9076798002144061571270) (lf 2056431) (lf 8265006131814288850990))) (node (node (node (lf 11476787339) (lf 131956428636256) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 1062964968028782628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906709733) (lf 3547567)) (node (node (lf 963870385950048390) (lf 122610042732592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1468229558850871302) (lf 1062958370958917680) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16175194319) (lf 3391869)) (node (node (lf 12953329821) (lf 8560262102494514708488) (lf 12953329821) (lf 12953329821)) (lf 51133264076883) (lf 7852597305) (lf 117658213859356)) (node (node (lf 3288686629) (lf 909808493555744788) (lf 3288686629) (lf 3288686629)) (lf 123159866687700) (lf 8657969217) (lf 116560715481146)))) (node (node (node (node (lf 80273610948740) (lf 131955220676686) (lf 80273610948740) (lf 80273610948740)) (node (lf 1071961176664260750) (lf 765703198936973348) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 53332555767837) (lf 3522833)) (node (node (lf 7600842263877932630150) (lf 6375637004) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824091) (lf 8707908129171172032550) (lf 12550824091) (lf 12550824091)) (lf 9076870068535266164902) (lf 3195219)) (node (node (lf 12550627467) (lf 115455097012306) (lf 12550627467) (lf 12550627467)) (node (lf 1053962173398212746) (lf 7969876246530466807864) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 141303419347177) (lf 95667175669776)) (node (node (lf 1035923583082487942) (lf 127550328438796) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 119311307530437) (lf 16846250171) (lf 119858042454056))) (node (node (node (lf 2617319431) (lf 8855446061760190873654) (lf 2617319431) (lf 2617319431)) (node (lf 62125695639569) (lf 107756703318052) (lf 62125695639569) (lf 62125695639569)) (lf 70925010313305) (lf 3309861)) (node (node (lf 12013707411) (lf 129749620613132) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 828760191729549360) (lf 516155) (lf 516155)) (lf 7181262891) (lf 3162467)) (node (node (lf 221199) (lf 882780298319003656) (lf 221199) (lf 221199)) (node (lf 1974479) (lf 9003056050843736145988) (lf 1974479) (lf 1974479)) (lf 16846315731) (lf 119856431841296)) (node (node (lf 57727649128485) (lf 101158828245004) (lf 57727649128485) (lf 57727649128485)) (lf 48934106587207) (lf 1056879) (lf 100067235512366))) (node (node (node (lf 92918464454791) (lf 131955220676686) (lf 92918464454791) (lf 92918464454791)) (node (lf 93696104730989123407757334) (lf 1062950674377408548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 133056612319460) (lf 3506487)) (node (node (lf 116558232961156) (lf 107758515421220) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620231119008) (lf 1098979471933243440) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16980484331) (lf 3506545)) (node (node (lf 1318945) (lf 801715503818473480) (lf 1318945) (lf 1318945)) (lf 118211795902611) (lf 2023543) (lf 95667980976156)) (node (node (lf 1044936279962468488) (lf 1062958370958917644) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9076798001593970114710) (lf 1958111) (lf 119858445107246))) (node (node (node (lf 909820593553129611) (lf 8043744299713359953998) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3825655849) (lf 1098997064119549988) (lf 3825655849) (lf 3825655849)) (lf 15906676933) (lf 3260741)) (node (node (lf 5973155861) (lf 134148203995184) (lf 5973155861) (lf 5973155861)) (node (lf 126458200178887) (lf 1062960569982206000) (lf 126458200178887) (lf 126458200178887)) (lf 16040911055) (lf 3383707)) (node (node (lf 15101075617) (lf 81366276538380) (lf 15101075617) (lf 15101075617)) (lf 51132995625029) (lf 13872528069060052320312) (lf 8043735265026314502172)) (node (node (lf 7315218469) (lf 1044916484390125588) (lf 7315218469) (lf 7315218469)) (lf 1794139) (lf 17249050817) (lf 113262583201856)))) (node (node (node (node (lf 2483101701) (lf 131955623329876) (lf 2483101701) (lf 2483101701)) (node (lf 4362477615) (lf 1044926379994693668) (lf 4362477615) (lf 4362477615)) (lf 12839366271999406669852) (lf 3326229)) (node (node (lf 10035244958226898321416) (lf 12818186252) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 138001260109995) (lf 891806189405732906) (lf 138001260109995) (lf 138001260109995)) (lf 13282160193960349040680) (lf 3424599)) (node (node (lf 1286173) (lf 129749620613212) (lf 1286173) (lf 1286173)) (node (lf 15839346884) (lf 8560262128882793775160) (lf 15839346884) (lf 15839346884)) (lf 1153054011731837160) (lf 105562780467216)) (node (node (lf 26940786663461) (lf 828753594659684364) (lf 26940786663461) (lf 26940786663461)) (lf 117112149942421) (lf 68727329366109) (lf 100066832859176))) (node (node (node (lf 10134560903) (lf 113262583201856) (lf 10134560903) (lf 10134560903)) (node (lf 63225878437907) (lf 118753161773092) (lf 63225878437907) (lf 63225878437907)) (lf 17248821465) (lf 3227943)) (node (node (lf 12013756563) (lf 882786897200971796) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 97862709297200) (lf 1564859) (lf 1564859)) (lf 15906726059) (lf 3309923)) (node (node (lf 1319067) (lf 74772964999176) (lf 1319067) (lf 1319067)) (node (lf 1974497) (lf 9002984000946279481426) (lf 1974497) (lf 1974497)) (lf 2007157) (lf 8043708236831480463376)) (node (node (lf 31339370061833) (lf 115454224236556) (lf 31339370061833) (lf 31339370061833)) (lf 119311441748119) (lf 909407) (lf 113261375242286))) (node (node (node (lf 756683911430455428) (lf 123159530176596) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101717107859607) (lf 107758314094628) (lf 101717107859607) (lf 101717107859607)) (lf 7047258181) (lf 3522875)) (node (node (lf 450583) (lf 860288695038050342) (lf 450583) (lf 450583)) (node (lf 178127595151364) (lf 972885277557686320) (lf 178127595151364) (lf 178127595151364)) (lf 16980484325) (lf 3252619)) (node (node (lf 6509830173) (lf 972852292208689160) (lf 6509830173) (lf 6509830173)) (lf 133605092909203) (lf 16577880279) (lf 1277980)) (node (node (lf 102816082649227) (lf 1099008059235991564) (lf 102816082649227) (lf 102816082649227)) (lf 729175) (lf 1056893) (lf 105565330604086))) (node (node (node (lf 3154255887) (lf 9298167932724164952142) (lf 3154255887) (lf 3154255887)) (node (lf 466985) (lf 1062977062656868388) (lf 466985) (lf 466985)) (lf 7047274567) (lf 3211591)) (node (node (lf 10330573028833030733832) (lf 945863680263340100) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1035945575865442438) (lf 1062964968028782640) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1974385) (lf 85771570872336)) (node (node (lf 56628540203047) (lf 945837291111350284) (lf 56628540203047) (lf 56628540203047)) (lf 46734814781461) (lf 8389615707) (lf 9298140883638609985564)) (node (node (lf 7315267597) (lf 828743701471100948) (lf 7315267597) (lf 7315267597)) (lf 1126021967331868874) (lf 3187075) (lf 131954281152576))))) (node (node (node (node (node (lf 155659) (lf 1785946) (lf 155659) (lf 155659)) (node (lf 91277957943849737030778894) (lf 9002893894868871446548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 53332555817045) (lf 3178761)) (node (node (lf 11745239183) (lf 8855446079352376918102) (lf 11745239183) (lf 11745239183)) (node (lf 12416630952) (lf 891803990382477350) (lf 12416630952) (lf 12416630952)) (lf 15638257863) (lf 3244363)) (node (node (lf 6107389979) (lf 108858027245638) (lf 6107389979) (lf 6107389979)) (node (lf 1486246157188947978) (lf 1098997064119550000) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 13577312605488510992432) (lf 92368640737296)) (node (node (lf 127005338443943) (lf 101158828146700) (lf 127005338443943) (lf 127005338443943)) (lf 64327403610181) (lf 16980599027) (lf 8855220874082240544808))) (node (node (node (lf 2483200005) (lf 138554572243056) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688721) (lf 891806189405683748) (lf 62125695688721) (lf 62125695688721)) (lf 778327) (lf 3490077)) (node (node (lf 10805715081) (lf 108858027065356) (lf 10805715081) (lf 10805715081)) (node (lf 16980123805) (lf 1098971775351783466) (lf 16980123805) (lf 16980123805)) (lf 1080992019110461608) (lf 3375457)) (node (node (lf 10478164982626875817996) (lf 882780298318807048) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16040714443) (lf 7969939303522319876164) (lf 16040714443) (lf 16040714443)) (lf 7718199347) (lf 123154966773776)) (node (node (lf 26940786663433) (lf 882798990016725004) (lf 26940786663433) (lf 26940786663433)) (lf 134704470204565) (lf 16980599021) (lf 116559507521576))) (node (node (node (lf 11208417415) (lf 131954281152576) (lf 11208417415) (lf 11208417415)) (node (lf 133602945163411) (lf 882803388063301668) (lf 133602945163411) (lf 133602945163411)) (lf 1594336947366314084) (lf 3506479)) (node (node (lf 1946329107) (lf 81370236551188) (lf 1946329107) (lf 1946329107)) (node (lf 11806492703664705568816) (lf 891813885987192880) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 15772246187) (lf 3342697)) (node (node (lf 1269903) (lf 7969741112153366380552) (lf 1269903) (lf 1269903)) (lf 12470512453668972429395) (lf 139104664461525) (lf 8265123208911926280208)) (node (node (lf 128105521160359) (lf 134148203610124) (lf 128105521160359) (lf 128105521160359)) (lf 118211661586583) (lf 2105583) (lf 138550143057966))) (node (node (node (lf 2885787659) (lf 131955757547606) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925158) (lf 1062958370958917668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852564549) (lf 3473729)) (node (node (lf 12282159239) (lf 909820589593149482) (lf 12282159239) (lf 12282159239)) (node (lf 125358554259588) (lf 909835981346619440) (lf 125358554259588) (lf 125358554259588)) (lf 7449731119) (lf 3539321)) (node (node (lf 6509830161) (lf 7969822176946659196936) (lf 6509830161) (lf 6509830161)) (lf 1089990970819895442) (lf 1112522164304265398) (lf 105563585773596)) (node (node (lf 128654538793098) (lf 828743699055116308) (lf 128654538793098) (lf 128654538793098)) (lf 123709622509781) (lf 1056865) (lf 131953610063926)))) (node (node (node (node (lf 1138823) (lf 116562057658446) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 972858889547218964) (lf 131403384938639) (lf 131403384938639)) (lf 51133398294557) (lf 3375377)) (node (node (lf 11745222791) (lf 882780300131205128) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751532957909018) (lf 1098969576328527910) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16577781959) (lf 3457359)) (node (node (lf 14698127515) (lf 111057050501194) (lf 14698127515) (lf 14698127515)) (node (lf 13893197963) (lf 1062977062656868400) (lf 13893197963) (lf 13893197963)) (lf 132507192107241) (lf 8855193839290336739344)) (node (node (lf 127005875364007) (lf 115454224138252) (lf 127005875364007) (lf 127005875364007)) (lf 51132995510293) (lf 16846315739) (lf 1376296))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (node (lf 4362477585) (lf 1098971775351734308) (lf 4362477585) (lf 4362477585)) (lf 1827031) (lf 3178789)) (node (node (lf 5570453523) (lf 122610042732556) (lf 5570453523) (lf 5570453523)) (node (lf 16912957596) (lf 8707755008982864412714) (lf 16912957596) (lf 16912957596)) (lf 1925227) (lf 3490145)) (node (node (lf 270351) (lf 74770012209160) (lf 270351) (lf 270351)) (node (lf 16040714383) (lf 9002983993249698086980) (lf 16040714383) (lf 16040714383)) (lf 16443662515) (lf 8265006115321614434320)) (node (node (lf 57727112241161) (lf 1062942977795899404) (lf 57727112241161) (lf 57727112241161)) (lf 1098995421161226388) (lf 16980549869) (lf 131952670539816))) (node (node (node (lf 1122313) (lf 117661569302606) (lf 1122313) (lf 1122313)) (node (lf 133053390676114) (lf 882806686598234148) (lf 133053390676114) (lf 133053390676114)) (lf 1925351) (lf 3326259)) (node (node (lf 117108525670533) (lf 12818186276) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526433) (lf 101161244229680) (lf 12953526433) (lf 12953526433)) (lf 13429788193594314408036) (lf 3441009)) (node (node (lf 1564823) (lf 7231889363602151653384) (lf 1564823) (lf 1564823)) (lf 12470512453668972421138) (lf 134706416615636) (lf 92369446043676)) (node (node (lf 127555698237606) (lf 1062950674377408524) (lf 127555698237606) (lf 127555698237606)) (lf 8191327264458147414166) (lf 2056383) (lf 8855301942174068244526))) (node (node (node (lf 13624270987) (lf 138553498501216) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 1098993765584617508) (lf 1515577) (lf 1515577)) (lf 16443580645) (lf 3178821)) (node (node (lf 5972877333) (lf 6376095792) (lf 5972877333) (lf 5972877333)) (node (lf 1468229559387742214) (lf 1098987168514752560) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16175194287) (lf 3416479)) (node (node (lf 15100813469) (lf 9002983960264349253640) (lf 15100813469) (lf 15100813469)) (lf 48933972369477) (lf 7852466233) (lf 123155772080156)) (node (node (lf 3288686605) (lf 945837291111579668) (lf 3288686605) (lf 3288686605)) (lf 14564376788) (lf 8657838145) (lf 123157785346106)))) (node (node (node (node (lf 1089541) (lf 138552290541646) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 91262686642212) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68725987057693) (lf 3178773)) (node (node (lf 1187857) (lf 105014769303564) (lf 1187857) (lf 1187857)) (node (lf 16845856947) (lf 801734195516145706) (lf 16845856947) (lf 16845856947)) (lf 1908841) (lf 3227987)) (node (node (lf 14698111115) (lf 1062964968028889170) (lf 14698111115) (lf 14698111115)) (node (lf 1663173) (lf 882806688208945208) (lf 1663173) (lf 1663173)) (lf 16175177961) (lf 8855220860888101011472)) (node (node (lf 1035927981128999046) (lf 129749620129804) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 134704738771155) (lf 16846119099) (lf 123156577386536))) (node (node (node (lf 4764803079) (lf 105565599039546) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446929) (lf 108856349163556) (lf 62126769446929) (lf 62126769446929)) (lf 106390194929471084095537184) (lf 3326245)) (node (node (lf 14161191059) (lf 81370236092436) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 882803388063301680) (lf 516151) (lf 516151)) (lf 16040960235) (lf 3195235)) (node (node (lf 778267) (lf 909801896485879816) (lf 778267) (lf 778267)) (node (lf 1695889) (lf 9003074065242245660740) (lf 1695889) (lf 1695889)) (lf 16846315699) (lf 123154966773776)) (node (node (lf 31338833158153) (lf 107756703318028) (lf 31338833158153) (lf 31338833158153)) (lf 103367511432038939215151126) (lf 1056863) (lf 102266258800686))) (node (node (node (lf 92918464454789) (lf 138552290541646) (lf 92918464454789) (lf 92918464454789)) (node (lf 101717107957927) (lf 1098979471933243428) (lf 101717107957927) (lf 101717107957927)) (lf 1876069) (lf 3359035)) (node (node (lf 954848892909928580) (lf 111057050353700) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 891820483057057840) (lf 1613893) (lf 1613893)) (lf 139104396091621) (lf 3539313)) (node (node (lf 270365) (lf 828737101985349640) (lf 270365) (lf 270365)) (lf 133605361361107) (lf 974935) (lf 8855220867485170778140)) (node (node (lf 127555698237576) (lf 1062968266563715084) (lf 127555698237576) (lf 127555698237576)) (lf 1777753) (lf 1958079) (lf 123156980039726))) (node (node (node (lf 1946296333) (lf 8265105228598277226574) (lf 1946296333) (lf 1946296333)) (node (lf 466999) (lf 127550328897572) (lf 466999) (lf 466999)) (lf 16443547845) (lf 3293509)) (node (node (lf 5973155849) (lf 909828286174543928) (lf 5973155849) (lf 5973155849)) (node (lf 117661570228358) (lf 972892974139195440) (lf 117661570228358) (lf 117661570228358)) (lf 16040911023) (lf 3441023)) (node (node (lf 1008911880453062800) (lf 81367081844748) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 64327672045651) (lf 2056315) (lf 8265096193911231774748)) (node (node (lf 7315218445) (lf 1062930883168043028) (lf 7315218445) (lf 7315218445)) (lf 51133398278219) (lf 17248952513) (lf 116561118134336)))) (node (node (node (node (lf 4630585349) (lf 138552693194836) (lf 4630585349) (lf 4630585349)) (node (lf 3288719377) (lf 1062940778772611108) (lf 3288719377) (lf 3288719377)) (lf 12839492374438441861148) (lf 3375385)) (node (node (lf 10035244966473436872716) (lf 6375735308) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 9224227823600260169882) (lf 972870983906361386) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 132506789404841) (lf 3178845)) (node (node (lf 51129505521677) (lf 666607512983797768) (lf 51129505521677) (lf 51129505521677)) (node (lf 1695823) (lf 8707836081472738623544) (lf 1695823) (lf 1695823)) (lf 1990771) (lf 1179664)) (node (node (lf 31338833174565) (lf 1044926379994693644) (lf 31338833174565) (lf 31338833174565)) (lf 134704470319253) (lf 14020102025499227619420) (lf 102265856147496))) (node (node (node (lf 11208302727) (lf 116561118134336) (lf 11208302727) (lf 11208302727)) (node (lf 1378164161762451474) (lf 6174408740) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 15101272225) (lf 3309863)) (node (node (lf 14161240211) (lf 891794096455729172) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 1044932977064558640) (lf 1564855) (lf 1564855)) (lf 16040943819) (lf 3342691)) (node (node (lf 1319063) (lf 1044909887320260616) (lf 1319063) (lf 1319063)) (node (lf 1843345) (lf 1098993765584699474) (lf 1843345) (lf 1843345)) (lf 8389566565) (lf 8043735258429244735504)) (node (node (lf 57728186064937) (lf 118753161773068) (lf 57728186064937) (lf 57728186064937)) (lf 135804250415303) (lf 909375) (lf 116559910174766))) (node (node (node (lf 92368171745412) (lf 131955623329876) (lf 92368171745412) (lf 92368171745412)) (node (lf 135802102669479) (lf 1044942872669356068) (lf 135802102669479) (lf 135802102669479)) (lf 7047258149) (lf 3350935)) (node (node (lf 712727) (lf 882796792805621798) (lf 712727) (lf 712727)) (node (lf 1459221260487139332) (lf 107758314094640) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 1135039063399416036) (lf 3375481)) (node (node (lf 270353) (lf 74772965097480) (lf 270353) (lf 270353)) (lf 133605361344659) (lf 16577880247) (lf 116558702215196)) (node (node (lf 129205167055019) (lf 81367081975828) (lf 129205167055019) (lf 129205167055019)) (lf 6510288981) (lf 8658067569) (lf 1490998))) (node (node (node (lf 5301739535) (lf 8265123246295321624660) (lf 5301739535) (lf 5301739535)) (node (lf 106115288719529) (lf 1099005860212703268) (lf 106115288719529) (lf 106115288719529)) (lf 7047274535) (lf 3260743)) (node (node (lf 1946378259) (lf 107758515617860) (lf 1946378259) (lf 1946378259)) (node (lf 58829979639883) (lf 1098993765584617520) (lf 58829979639883) (lf 58829979639883)) (lf 62129856946281) (lf 7084252365015470014480)) (node (node (lf 10847144907794660253702) (lf 1062930883167813644) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 64327135158293) (lf 8389615675) (lf 9298167905236374257692)) (node (node (lf 7315169293) (lf 9002839851673342902292) (lf 7315169293) (lf 7315169293)) (lf 999919527894007962) (lf 3219847) (lf 138551351017536))))) (node (node (node (node (node (lf 1106053) (lf 1835104) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 7969939277134040809492) (lf 96218744414351) (lf 96218744414351)) (lf 68725987057755) (lf 3211529)) (node (node (lf 13892722831) (lf 9298167939321234718810) (lf 13892722831) (lf 13892722831)) (node (lf 12886417576) (lf 972868784883105830) (lf 12886417576) (lf 12886417576)) (lf 15638257831) (lf 3260747)) (node (node (lf 10537361555) (lf 1062958370959122502) (lf 10537361555) (lf 10537361555)) (node (lf 12175328519692063694858) (lf 127550328897584) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 13577380161132323242032) (lf 7084306408210998558736)) (node (node (lf 100616656707719) (lf 107756703219724) (lf 100616656707719) (lf 100616656707719)) (lf 48933972254741) (lf 16980599019) (lf 100066832859176))) (node (node (node (lf 4630683653) (lf 105565330604086) (lf 4630683653) (lf 4630683653)) (node (lf 4362477609) (lf 972870983906312228) (lf 4362477609) (lf 4362477609)) (lf 778319) (lf 3522845)) (node (node (lf 87970662170760) (lf 111057050353676) (lf 87970662170760) (lf 87970662170760)) (node (lf 12886425756) (lf 7231952432688632627242) (lf 12886425756) (lf 12886425756)) (lf 128108541542568) (lf 3408225)) (node (node (lf 10537361557) (lf 1062924286097981448) (lf 10537361557) (lf 10537361557)) (node (lf 13893197967) (lf 945863680062013508) (lf 13893197967) (lf 13893197967)) (lf 16577896691) (lf 138548129792016)) (node (node (lf 57727649128487) (lf 891806189405683724) (lf 57727649128487) (lf 57727649128487)) (lf 1098997070630109380) (lf 141304224719085) (lf 117659019165736))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (node (lf 102266796662930) (lf 891810587452260388) (lf 102266796662930) (lf 102266796662930)) (lf 1892581) (lf 3178801)) (node (node (lf 5704491029) (lf 1044916484390510612) (lf 5704491029) (lf 5704491029)) (node (lf 11806492703664705568800) (lf 909828284765110320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9224444023324234301610) (lf 3244397)) (node (node (lf 1564827) (lf 8560036922513145774088) (lf 1564827) (lf 1564827)) (lf 12470404365078758055954) (lf 1135041812513980628) (lf 9298140877041540218896)) (node (node (lf 128104447402121) (lf 882806686598234124) (lf 128104447402121) (lf 128104447402121)) (lf 135804116164759) (lf 2105535) (lf 100067235512366))) (node (node (node (lf 5033271307) (lf 123159932829786) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651925142) (lf 1062960569982205988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7852564517) (lf 3506497)) (node (node (lf 14429642887) (lf 105015708942384) (lf 14429642887) (lf 14429642887)) (node (lf 1468229559387799623) (lf 972886377069330480) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16175194347) (lf 3187075)) (node (node (lf 6510092321) (lf 8560117987306438590472) (lf 6510092321) (lf 6510092321)) (lf 1089990970954113170) (lf 7986913385) (lf 113260167282716)) (node (node (lf 128655344099466) (lf 882786895388868628) (lf 128655344099466) (lf 128655344099466)) (lf 123159866687700) (lf 1056833) (lf 138550679928886)))) (node (node (node (node (lf 1204359) (lf 119860592590926) (lf 1204359) (lf 1204359)) (node (lf 855780147877691534) (lf 9002983966861419020308) (lf 855780147877691534) (lf 855780147877691534)) (lf 68725718605853) (lf 3457297)) (node (node (lf 13892706439) (lf 909801897895477256) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957843482) (lf 7969822193439333613606) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16577781927) (lf 3490127)) (node (node (lf 12550627475) (lf 1044946171204460618) (lf 12550627475) (lf 12550627475)) (node (lf 14698504331) (lf 1099005860212703280) (lf 14698504331) (lf 14698504331)) (lf 16175194349) (lf 95667175669776)) (node (node (lf 819750800968704134) (lf 118753161674764) (lf 819750800968704134) (lf 819750800968704134)) (lf 64327672045589) (lf 16846315707) (lf 116559507521576))) (node (node (node (lf 13221666949) (lf 131953610063926) (lf 13221666949) (lf 13221666949)) (node (lf 7583834161) (lf 97859890708516) (lf 7583834161) (lf 7583834161)) (lf 1827023) (lf 3195173)) (node (node (lf 10134659219) (lf 6376095756) (lf 10134659219) (lf 10134659219)) (node (lf 16913006748) (lf 8707836073776157229098) (lf 16913006748) (lf 16913006748)) (lf 7315742795) (lf 3514795)) (node (node (lf 778273) (lf 801715503818375176) (lf 778273) (lf 778273)) (node (lf 8781650092016033906830) (lf 1098986069003305028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880275) (lf 8855301925681393827856)) (node (node (lf 31339370061861) (lf 1098971775351734284) (lf 31339370061861) (lf 31339370061861)) (lf 1098997070629994644) (lf 1153060609606975724) (lf 138549740404776))) (node (node (node (lf 2751602697) (lf 119860592590926) (lf 2751602697) (lf 2751602697)) (node (lf 1499191) (lf 972878680487821348) (lf 1499191) (lf 1499191)) (lf 1990887) (lf 3359031)) (node (node (lf 85771907383428) (lf 6375735332) (lf 85771907383428) (lf 85771907383428)) (node (lf 17248559289) (lf 1044936275599491120) (lf 17248559289) (lf 17248559289)) (lf 139104396091627) (lf 3457393)) (node (node (lf 1564815) (lf 765686709618032648) (lf 1564815) (lf 1564815)) (lf 120410953392339) (lf 1135041812513980628) (lf 92369446043676)) (node (node (lf 127554691580040) (lf 1098979471933243404) (lf 127554691580040) (lf 127554691580040)) (lf 9076798002144061571222) (lf 2023663) (lf 113261375242286))) (node (node (node (lf 11476885643) (lf 8043735292514105196622) (lf 11476885643) (lf 11476885643)) (node (lf 4362543159) (lf 1044953867785797668) (lf 4362543159) (lf 4362543159)) (lf 15638241477) (lf 3195205)) (node (node (lf 3825377289) (lf 129755190755376) (lf 3825377289) (lf 3825377289)) (node (lf 12027736550504854511622) (lf 111056849027120) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16040943823) (lf 3539325)) (node (node (lf 12953329809) (lf 1044909887320719368) (lf 12953329809) (lf 12953329809)) (lf 64327403610195) (lf 7047159865) (lf 138548935098396)) (node (node (lf 7315267627) (lf 972858889278455828) (lf 7315267627) (lf 7315267627)) (lf 15034163414) (lf 17249050865) (lf 131953878499386)))) (node (node (node (node (lf 872488965) (lf 119860995244116) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 828753594659684388) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 68725718556701) (lf 3277077)) (node (node (lf 18143082815497) (lf 93464864047116) (lf 18143082815497) (lf 18143082815497)) (node (lf 12550758555) (lf 828755793683021866) (lf 12550758555) (lf 12550758555)) (lf 62129454243881) (lf 3277139)) (node (node (lf 14698373275) (lf 118753631895640) (lf 14698373275) (lf 14698373275)) (node (lf 1941707) (lf 9002893914660080746552) (lf 1941707) (lf 1941707)) (lf 17248952557) (lf 100065222246416)) (node (node (lf 1035927981531652230) (lf 134148203511820) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 119311307530389) (lf 9298289549712696230074) (lf 131952670539816))) (node (node (node (lf 4765048839) (lf 116560715481146) (lf 4765048839) (lf 4765048839)) (node (lf 91882494649641645491159056) (lf 111055640854564) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 12987084341976450695200) (lf 3162407)) (node (node (lf 12013723795) (lf 747678908379611156) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 945853783786012720) (lf 516143) (lf 516143)) (lf 16846266603) (lf 3228003)) (node (node (lf 188431) (lf 945830694041714696) (lf 188431) (lf 188431)) (node (lf 15101190289) (lf 9002983994349209714758) (lf 15101190289) (lf 15101190289)) (lf 16309182643) (lf 131951059927056)) (node (node (lf 57728185999397) (lf 108856349163532) (lf 57728185999397) (lf 57728185999397)) (lf 119311441748167) (lf 1007711) (lf 105564793733166))) (node (node (node (lf 756683911430455428) (lf 117661971955796) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101717107957911) (lf 909834881834975268) (lf 101717107957911) (lf 101717107957911)) (lf 7315726437) (lf 3391803)) (node (node (lf 116558702747780) (lf 122610042732580) (lf 116558702747780) (lf 116558702747780)) (node (lf 178127595274309) (lf 909834881834975280) (lf 178127595274309) (lf 178127595274309)) (lf 16175177957) (lf 3277173)) (node (node (lf 2214830097) (lf 882780298319101960) (lf 2214830097) (lf 2214830097)) (lf 120410819158163) (lf 974903) (lf 100066027552796)) (node (node (lf 1400875) (lf 1098997064119549964) (lf 1400875) (lf 1400875)) (lf 6510288983) (lf 9445859000902036996286) (lf 131953073193006))) (node (node (node (lf 9887580933094851559428) (lf 8265123242996786741326) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362543145) (lf 129749620588580) (lf 4362543145) (lf 4362543145)) (lf 1099008067021611204) (lf 3342661)) (node (node (lf 10330573028833030750228) (lf 891820484734795844) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 126457663250566) (lf 115454895603760) (lf 126457663250566) (lf 126457663250566)) (lf 16040714415) (lf 3506559)) (node (node (lf 1315106069458231300) (lf 882786895388639244) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 51132995624981) (lf 8389615731) (lf 9298113862040845713436)) (node (node (lf 3288637453) (lf 1098959680723877908) (lf 3288637453) (lf 3288637453)) (lf 138003407855819) (lf 17248821441) (lf 119859653066816)))) (node (node (node (node (lf 1409392645) (lf 131956025983066) (lf 1409392645) (lf 1409392645)) (node (lf 7583703087) (lf 93461709930532) (lf 7583703087) (lf 7583703087)) (lf 12839492374438441811996) (lf 3424537)) (node (node (lf 10035244966473436872712) (lf 97862910623756) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12953542813) (lf 93464662769706) (lf 12953542813) (lf 12953542813)) (lf 132506789388457) (lf 3244381)) (node (node (lf 51129237020685) (lf 74769206706184) (lf 51129237020685) (lf 51129237020685)) (node (lf 12322920488879339945998) (lf 9002983986652628320312) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8255348851) (lf 113259361976336)) (node (node (lf 22542605918217) (lf 1062940778772611084) (lf 22542605918217) (lf 22542605918217)) (lf 134704738771141) (lf 14020102025499227553884) (lf 105564391079976))) (node (node (node (lf 13355786375) (lf 117660629778496) (lf 13355786375) (lf 13355786375)) (node (lf 1378164162030886930) (lf 127550328537124) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 1153045214564909216) (lf 3326247)) (node (node (lf 14161436819) (lf 909808494965243924) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 1062947375842476080) (lf 1564847) (lf 1564847)) (lf 16040943787) (lf 3178857)) (node (node (lf 1319055) (lf 1062924286098178056) (lf 1319055) (lf 1319055)) (node (lf 1974417) (lf 1098997064119582808) (lf 1974417) (lf 1974417)) (lf 8389566549) (lf 8265096187314162008080)) (node (node (lf 57727649128457) (lf 6174408716) (lf 57727649128457) (lf 57727649128457)) (lf 119311441649815) (lf 115457138689183988937637950) (lf 119858445107246))) (node (node (node (lf 92368641532038) (lf 138552693194836) (lf 92368641532038) (lf 92368641532038)) (node (lf 135801968418983) (lf 1062957271447273508) (lf 135801968418983) (lf 135801968418983)) (lf 7852630117) (lf 3375425)) (node (node (lf 5838921751) (lf 105014769352746) (lf 5838921751) (lf 5838921751)) (node (lf 1459221260487139332) (lf 1044942872669356080) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 1957999) (lf 3424633)) (node (node (lf 532513) (lf 1044909887320358920) (lf 532513) (lf 532513)) (lf 1089990970954121427) (lf 16577781975) (lf 119857237147676)) (node (node (lf 129204361715851) (lf 1062930883167944724) (lf 129204361715851) (lf 129204361715851)) (lf 6510288981) (lf 8658067553) (lf 116560447045686))) (node (node (node (lf 5301985295) (lf 9298140914424935563348) (lf 5301985295) (lf 5301985295)) (node (lf 105565532897448) (lf 1099008059235991588) (lf 105565532897448) (lf 105565532897448)) (lf 6912794663) (lf 3293511)) (node (node (lf 3959660571) (lf 1044942872669577284) (lf 3959660571) (lf 3959660571)) (node (lf 1486246157188972619) (lf 118753430536240) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 70926084186217) (lf 85771570872336)) (node (node (lf 10847144912192706764806) (lf 91262015537164) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 51133264076869) (lf 8255332411) (lf 95668786282536)) (node (node (lf 1433647) (lf 7748515297854340235284) (lf 1433647) (lf 1433647)) (lf 1126021967331868826) (lf 3285391) (lf 1687630))))) (node (node (node (node (node (lf 1138821) (lf 1966192) (lf 1138821) (lf 1138821)) (node (lf 131403384971431) (lf 945837291782946836) (lf 131403384971431) (lf 131403384971431)) (lf 53332555816989) (lf 3293449)) (node (node (lf 11745222795) (lf 74773166129160) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 1044926379994775590) (lf 1531963) (lf 1531963)) (lf 16040911047) (lf 3293515)) (node (node (lf 10537361547) (lf 945866978798223434) (lf 10537361547) (lf 10537361547)) (node (lf 14698537163) (lf 129749620588592) (lf 14698537163) (lf 14698537163)) (lf 13577380161132323209264) (lf 92368640737296)) (node (node (lf 127005875314855) (lf 108856349065228) (lf 127005875314855) (lf 127005875314855)) (lf 64327403610133) (lf 16980599003) (lf 102265856147496))) (node (node (node (lf 4630814725) (lf 8855301946572114755638) (lf 4630814725) (lf 4630814725)) (node (lf 3288670225) (lf 1044928579017981988) (lf 3288670225) (lf 3288670225)) (lf 1843423) (lf 3359007)) (node (node (lf 3422724115) (lf 115455096930316) (lf 3422724115) (lf 3422724115)) (node (lf 16913006778) (lf 8707691958588081111082) (lf 16913006778) (lf 16913006778)) (lf 131957033582760) (lf 3440993)) (node (node (lf 10805813397) (lf 666607514057605128) (lf 10805813397) (lf 10805813397)) (node (lf 16040714439) (lf 9002956971651933814852) (lf 16040714439) (lf 16040714439)) (lf 16846332147) (lf 7084369458605781860368)) (node (node (lf 31338833174537) (lf 972870983906312204) (lf 31338833174537) (lf 31338833174537)) (lf 972894631594852500) (lf 17249050869) (lf 119858042454056))) (node (node (node (lf 13356032135) (lf 8043708263219759530048) (lf 13356032135) (lf 13356032135)) (node (lf 133053390700723) (lf 1044932977064558628) (lf 133053390700723) (lf 133053390700723)) (lf 1925349) (lf 3244337)) (node (node (lf 10182981046450943836164) (lf 1062930883168428052) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705503264) (lf 945857082320945200) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 1941613) (lf 3285391)) (node (node (lf 1826971) (lf 8707610875103090622472) (lf 1826971) (lf 1826971)) (lf 12470512451469814947858) (lf 138554908754148) (lf 9298167898639304491024)) (node (node (lf 128105521160329) (lf 972878680487821324) (lf 128105521160329) (lf 128105521160329)) (lf 135804116066455) (lf 2056439) (lf 105564793733166))) (node (node (node (lf 5033517067) (lf 138553095848026) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651826838) (lf 115454895603748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6778560549) (lf 3522881)) (node (node (lf 14429905047) (lf 107758515421232) (lf 14429905047) (lf 14429905047)) (node (lf 1468220762757849094) (lf 108857825738800) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16175194343) (lf 3219847)) (node (node (lf 10805813393) (lf 8560172030501967134728) (lf 10805813393) (lf 10805813393)) (lf 1744981) (lf 7852597337) (lf 116558702215196)) (node (node (lf 1053944579064422538) (lf 891794094777827348) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 123159866687700) (lf 8657969249) (lf 1523770)))) (node (node (node (node (lf 1204363) (lf 123159127523406) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260774) (lf 1098959680724238356) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 68725987057749) (lf 3490065)) (node (node (lf 13892968591) (lf 81370235961356) (lf 13892968591) (lf 13892968591)) (node (lf 12550824107) (lf 8560118003799113007142) (lf 12550824107) (lf 12550824107)) (lf 15503777959) (lf 3162451)) (node (node (lf 14698111123) (lf 1062960569982378058) (lf 14698111123) (lf 14698111123)) (node (lf 129207314800843) (lf 1099008059235991600) (lf 129207314800843) (lf 129207314800843)) (lf 16175194345) (lf 7084333429808762830864)) (node (node (lf 1035927981531660455) (lf 6174310412) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 64327135043605) (lf 16846250203) (lf 117659019165736))) (node (node (node (lf 107762072748165) (lf 8043708257722201391158) (lf 107762072748165) (lf 107762072748165)) (node (lf 7583703057) (lf 101158828245028) (lf 7583703057) (lf 7583703057)) (lf 1843297) (lf 3260709)) (node (node (lf 10403094675) (lf 127550328922124) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 8707908131370195288106) (lf 532543) (lf 532543)) (lf 7315742763) (lf 3539297)) (node (node (lf 221207) (lf 828737101985251336) (lf 221207) (lf 221207)) (node (lf 1843407) (lf 8707908145663846449220) (lf 1843407) (lf 1843407)) (lf 16577880243) (lf 116557896908816)) (node (node (lf 26940786647049) (lf 97859890708492) (lf 26940786647049) (lf 26940786647049)) (lf 1761367) (lf 1056891) (lf 8855446054063609479208))) (node (node (node (lf 9740061023700435124228) (lf 123159127523406) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 93696104730989123407855638) (lf 1044936275599491108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990891) (lf 3424567)) (node (node (lf 116558702747794) (lf 105015708942372) (lf 116558702747794) (lf 116558702747794)) (node (lf 17248559265) (lf 1062950674377408560) (lf 17248559265) (lf 17248559265)) (lf 16175177963) (lf 3482023)) (node (node (lf 8191210140627507527822) (lf 8707628889501600137224) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 133605092925651) (lf 138554908639444) (lf 95667980976156)) (node (node (lf 1044936279962468488) (lf 1062957271447273484) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9076798002144061472918) (lf 2023615) (lf 116559910174766))) (node (node (node (lf 13624500363) (lf 8265096221399022469198) (lf 13624500363) (lf 13624500363)) (node (lf 4362543159) (lf 1062968266563715108) (lf 4362543159) (lf 4362543159)) (lf 16443613413) (lf 3227973)) (node (node (lf 5972860937) (lf 129749620613168) (lf 5972860937) (lf 5972860937)) (node (lf 127008023109831) (lf 1044946171204288560) (lf 127008023109831) (lf 127008023109831)) (lf 16040943791) (lf 3359103)) (node (node (lf 15100813457) (lf 8707908112678497615880) (lf 15100813457) (lf 15100813457)) (lf 48933972369429) (lf 13872528069060857626680) (lf 8265069172313467502620)) (node (node (lf 2885984269) (lf 81370034864148) (lf 2885984269) (lf 2885984269)) (lf 15034163412) (lf 17249050849) (lf 1572928)))) (node (node (node (node (lf 1409359877) (lf 123159530176596) (lf 1409359877) (lf 1409359877)) (node (lf 3288719401) (lf 972868784883023908) (lf 3288719401) (lf 3288719401)) (lf 12839492374438441861204) (lf 3293461)) (node (node (lf 26939175837705) (lf 4228251660) (lf 26939175837705) (lf 26939175837705)) (node (lf 16845856939) (lf 882798990016774186) (lf 16845856939) (lf 16845856939)) (lf 7584161833) (lf 3293523)) (node (node (lf 8043618171440365453450) (lf 127550328922204) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1941701) (lf 972878680756518968) (lf 1941701) (lf 1941701)) (lf 17248952553) (lf 102264245534736)) (node (node (lf 1384489) (lf 91262686642188) (lf 1384489) (lf 1384489)) (lf 134704470319301) (lf 2072701) (lf 138549740404776))) (node (node (node (lf 9597689991) (lf 8265105217603160948794) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 115454224236580) (lf 1466419) (lf 1466419)) (lf 12987084341976450662432) (lf 3211559)) (node (node (lf 14161207443) (lf 81370236190740) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 972875381952888880) (lf 1581247) (lf 1581247)) (lf 15906726091) (lf 3260771)) (node (node (lf 86441664369572614215221262) (lf 972852292208590856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16174932113) (lf 972892974407680082) (lf 16174932113) (lf 16174932113)) (lf 9224480056519836713138) (lf 138548129792016)) (node (node (lf 57727112224777) (lf 111055640854540) (lf 57727112224777) (lf 57727112224777)) (lf 135804250415315) (lf 974959) (lf 1425454))) (node (node (node (lf 79174032212100) (lf 119860995244116) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669491) (lf 945863679390810148) (lf 135802102669491) (lf 135802102669491)) (lf 7852597349) (lf 3506491)) (node (node (lf 1237015) (lf 129749620613156) (lf 1237015) (lf 1237015)) (node (lf 178126521409540) (lf 945863679390810160) (lf 178126521409540) (lf 178126521409540)) (lf 16980517101) (lf 3309941)) (node (node (lf 4362346525) (lf 909801896485978120) (lf 4362346525) (lf 4362346525)) (lf 133605361377491) (lf 7986667575) (lf 105563585773596)) (node (node (lf 3959808043) (lf 1062977062656868364) (lf 3959808043) (lf 3959808043)) (lf 6510288983) (lf 2105473) (lf 8265105211006091182126))) (node (node (node (lf 1171471) (lf 8855419053356566134862) (lf 1171471) (lf 1171471)) (node (lf 532537) (lf 134148203970596) (lf 532537) (lf 532537)) (lf 1892455) (lf 3162439)) (node (node (lf 10330573028833030750216) (lf 909834883244310596) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 126458200121478) (lf 1044950569250865200) (lf 126458200121478) (lf 126458200121478)) (lf 8855513644349823500462) (lf 6420169578360718196752)) (node (node (lf 1368103) (lf 909808493555515404) (lf 1368103) (lf 1368103)) (lf 64327135158341) (lf 8389615723) (lf 8265123215508996046876)) (node (node (lf 7315267621) (lf 7231952420594004721684) (lf 7315267621) (lf 7315267621)) (lf 138003407855771) (lf 1157563658807279808) (lf 123158187999296)))) (node (node (node (node (lf 2483134469) (lf 138553095848026) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622097) (lf 828755793682972708) (lf 35737416622097) (lf 35737416622097)) (lf 794719) (lf 3490073)) (node (node (lf 10035244966473436856328) (lf 105015708942348) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16980123835) (lf 1044928579018031146) (lf 16980123835) (lf 16980123835)) (lf 131957033582820) (lf 3277149)) (node (node (lf 10477894764999764770828) (lf 74770012012552) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12322920488879339913230) (lf 1098979471933538360) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7852679251) (lf 116557896908816)) (node (node (lf 57727112241189) (lf 93461709930508) (lf 57727112241189) (lf 57727112241189)) (lf 119311307415701) (lf 139105067245805) (lf 8855301938875533361192))) (node (node (node (lf 11208351879) (lf 119859653066816) (lf 11208351879) (lf 11208351879)) (node (lf 102816619585683) (lf 129749620228132) (lf 102816619585683) (lf 102816619585683)) (lf 876647) (lf 3359023)) (node (node (lf 7748434236364146507923) (lf 945837291984273428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 1098976173398310960) (lf 1581121) (lf 1581121)) (lf 16846250187) (lf 3211625)) (node (node (lf 1564833) (lf 747672308155727880) (lf 1564833) (lf 1564833)) (node (lf 131956429406352) (lf 9003056061838852423768) (lf 131956429406352) (lf 131956429406352)) (lf 13724936101522781798484) (lf 9298113855443775946768)) (node (node (lf 57728185999369) (lf 127550328537100) (lf 57728185999369) (lf 57728185999369)) (lf 135804250415255) (lf 2105595) (lf 123156980039726))) (node (node (node (lf 92368641532036) (lf 119861129461846) (lf 92368641532036) (lf 92368641532036)) (node (lf 135801968320663) (lf 1098986069003108388) (lf 135801968320663) (lf 135801968320663)) (lf 7315693637) (lf 3408193)) (node (node (lf 12282159251) (lf 93464864096298) (lf 12282159251) (lf 12282159251)) (node (lf 15369674949) (lf 1062957271447273520) (lf 15369674949) (lf 15369674949)) (lf 7584211023) (lf 3449251)) (node (node (lf 794657) (lf 1062924286098276360) (lf 794657) (lf 794657)) (lf 981902380739747986) (lf 16577781943) (lf 123155772080156)) (node (node (lf 102266259726474) (lf 765693303735009300) (lf 102266259726474) (lf 102266259726474)) (lf 729173) (lf 8658067521) (lf 119858981978166))) (node (node (node (lf 9731956875) (lf 9298167936022699835476) (lf 9731956875) (lf 9731956875)) (node (lf 105565532897448) (lf 828753594659766310) (lf 105565532897448) (lf 105565532897448)) (lf 16040927463) (lf 3162443)) (node (node (lf 6107144219) (lf 1062957271447494724) (lf 6107144219) (lf 6107144219)) (node (lf 1486237360290619402) (lf 1044953867785797680) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 62129722695729) (lf 7822122127965194256400)) (node (node (lf 100617059377319) (lf 93461307228172) (lf 100617059377319) (lf 100617059377319)) (lf 64327672078421) (lf 8255266875) (lf 7084333443002902364200)) (node (node (lf 91277957943850287122169870) (lf 7969876226739257507860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1126021967331803290) (lf 3318163) (lf 1736788))))))
set_option maxRecDepth 524288 in
private def p22840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf45e246ef8f322f8a375c5e3176d1ba62ed8bb28db709cc36d46e588ba2e1a157c2af17351b7e1128bf88db3006c5e046cf8b0a2e4a356c2b517911a860128b84886b04fc5b342c9855e0b220ffc2b503fd0ace20f843484a30acc1284201856a0802101c2b504051a361578b40858b0abc16242c3855e0b0a160c2af058119a60128926863b109418e46678cd2199a32cc6690cb118463348610826f1ab409b46238d5a188a32dc6ad0d19183e356860e8c3f1ab430f46338cb618ca304c65b0c11192e32d864a8d2f1a8434b46cd8d9e1b32345c6cf0d151a6636f86988dab1bac37446558dd6195235bc6f10d6d189e37886268ca71bc4329464d8de21932363c6c70da91a7e363869e8d3b1b6434e46838db21a0a323c6d90c8d1ac637286b08d1f1b9434745bd8dea16f235dc6f30b791ade37785bc88871adc22146b58d6a110a359c6b308851ac635884428d731aec22146298d72110a09bc629026d189e313813685130ac4144428b85620a2a146c2b105190ece21183b2863f109418f4433883e10ca5a1c3851685035621480d485a305c41684baf88da2eba5d8c16317612e5e2f58b96975714d45d54c1382d610f25c4c03d17112e561588b94924b0af44924b5988da2d62107c2bd041d085615e8214865b10b419643f988520fe2131c2bb04c5099e15d826684d30aec134429b85720a6a1e8c42b07a10f3e21583ce879b10ac1e6426185760982132c2bb04c90f2621583c8879710ac1e54401885210021fec42907f90fee21483fa87ff10a41ff4b6f88562dba5bdc2bb16f530462358546975b029c11d8bad018d303e07a8c0d8d4e187636f861c9817009416d4c09889a151a327c6df0c9d301e01f814e980b13ac28c4c03809a254a36bc2db0ce61b5a600c6170dad2ffe26684d308a12ff62ea820b029d2fee045808700212fe611382290e591e663cc836d070e0e0c4fe47998f320dec1bb89fe8f3328141c78b2284e309c413a826d0f3109c641282710f392fde1bd8b2497eb11a42524bf38bc60f6c2088be902b21abc09086258cd218925edc16517b510de20f843697e300ac1714bef890a12925f6c4e709ca11425f5c6a70dbb1b7c36e4be9883e0564208843297cf12142504be5805201525f1ca0316560dbc5934be1941e2cb41bc8b3a97bf17042e385ac97bb14d405e836097b7107c2f5843317320b1a5ecc4c308a12f5e059836297ab2f445e9c03b03252f4624684890ba92f3e0598360972717b45c946078d821a843034bcd8052016a5e5c26701c6016a5aec48305e918fe5ae863e979301e41004bc7898601bc0f24213857a084a5e2c20f178713cc277845085a317d41684bc188b20b6a191c32306211f6613982770fb12efe01082dc977b152429483a685bb117c16e46738d4219ca30bc6a10c2d2eee23785ab0a8d2e1608e861996ea2e1433a865b0c312ee6225844d0b292a862478aa0976f0f6c2194bb589c20ad4111807903fd2ece27084c90a092ec620f85e708692ebe2348a5c975b184c324c6e50c912cce5d6846508c22cca5d6ca5d08ba297a5d5c0bd06c9093e159824e975318143364b97855e2e5a5d3c01b05b1090e0088b53048609925d2c65d17471bc431f4ba18d4a18863758620973f16142c18450973b0adc1684b9b883e05945cb843517331994355c6ad0d552e5e0b282c8972b1604081828a8b230ae42c88b9389ca175221ec42708792e4629a80bd04912e3e0418b8d82da02925c5c5250a952e161c780a7018d2e0622d817496ff11f401a82ea96fb01b422581e7021a0042373c04f0c5a181637386048bff17fc58c8a4d08d22dfa5bcc5890ba92c762f685ac963706dc0ba4b178b0e16b2588c5f90cd517fe5bc8b1b08a62e0458e847116222c5c33985ff0c6229345c28b7c96f32de45264b89888a0bd25c3c599071a14fa5becb7d02e92e162388a4d004e2c425c1c295029d1b1633786d90d892e06526846f16ff2de458d4b7d83622b222fec5fd0daa14fa5bdc56101ce099233fc67f0dca19aa5bcc1fb138d2dde005800700ad2c5e16a8389162d2dd62318025071e0b725b9c5330b26092a5b8c37b0152031a5b7c56101ce0f325b6c159026e10cc31386f10d451856063862f0d8e18525b5c61f0d5a1b825b4c3a1019d2d9e09e813b04261734133492589d6084a36dc2b301b2155412885710c9a1bc436d40d58b0e0ff2067c0d50012033a02fc05f03ee07d4492405f923a07e449e405d80be001402e4b65890a070c5b1c25916c3010c0c94b5f819a02be05780ad029d084615e82108c7b10b427a832c8c03180431e467d8d4219f25aec6f10d9119de372867e8bf317e433b46bf8cf21a0234ac5fd0d2917ee2fd86be8cf317ec33c4b5b865e0fba31bc6e70c6d083615e820c8d0f17fc3434b59873e0b8a31ac6e50c69034e059839501a52d5e354860d8d9e18325aac0e101ca00425a9c0e301be00425a8c58702160ff2550c04703250b1e15782c68a9f014402980108a93153c2248548933f26ac4cf81fb154126ae0fb81f503d226aa5a7c981147e07cc50e4b4d94de28e40fc898c969729f452081f913292d262958248968f094c1404b45807e010c0a74b4386d60df45034927870a0b5a48dcb431236005400c897092372d0c493801f12352d0e00b801d004624725a0c1650589) (q (ReplayFast.packedGroup 6 0x12626abc03502f5355622083489aa70a3c12982449aa3161c1fc4d4f83c6112c0c84d4d851e092a6a5c47900660ba26a4c2530325329e23d8ca69a8f094c12449238ac23312323c01f0032248a31cc6470c712f265e482da9a8b18dc3164cd5804e335235cc6b90add350e232852102ea08ec324862a9a8314a42a542c782ae0b1a69fc0ab0a460d2269ec46f0a991b8e2f2856f05921ae633386e28c9708f432586b89a77113c2a246018c0219d269cc19d02e934de03283f30605236646c8d248cab086432a4d35843608ac3e54d3388f21262698c03b193d1afe35f830091b323646898d3111ba07bc44c4d3191b2344c0fa81e9112534be29483609a5b09cc4124d2b80360b6c5d4804e9a270ae415d82bd03c2344c0ef4b6b96d603d2694c1950076074a692c2bb056e1f646924d27889e151a692c281119d348e002800d01a134861238245089a00340ca4d1f80322e0268eccf50dc9316e62d849898af12c4180465198ae194233dc6950cf5346e23281749a330f641f087409a2f109403e81369a2b123c02381949a27112c00581949a2311e41724d0f807a0bda686c06709620c0a36dc5d90db52d660168b589a170ae415e8c4e9a1314ac1234d07801e0342634c02d18d134162d585489a0334040ba4d0388d6152a680c6310ce60b6267fc47900660baa67ec3b5179d33ee29180ab068d33e605980d099ef11cc1ce8bf098d311cc63448d985760adc14087d911b133d6363862e99e700b41714cf188e62fc2677c46d17e133b615d82bd0076063266cc3d919b10ac6158857b0d6d33ae326865c99d317a40b0823318710d6622682f506b20f42297c5330a5d339e2a0854317850c7603e831c99cb17042e6851899c704542c983fc99c301fc040801099bf30a41644cdd8abe09a266dc1d718a1336606d8553076525be585896f035e29e266bc1b31479335623382da99a7334c66a8a4f035e2b3266ac1bd036e28ba669c95312ca06c449745b78d4e1aa436e86cd0ae216dc280487f881a102c43f4ba182b203fc2038ba1086532fe1398cbe99a309cc06c82518aaa0942667cccf03f607e451e4ccf937e07dc4c84ccd999a26c40fb8982999b07ec0fc8a2e9997272c0fa8a50999329e458581f513ad331e1ec8860969b2d3466381fb03ee26ea663cb0103ea274a662c0e707a131260af8c488af315e45e24cc382be03da660c5530add32fe06c8cb6997b02ec05b814e997700ac02d4a7583f229d265cc0070016016a65bc5e302be0f846244cb5857204240a74c47988e32440084cb382fe0852642c1ef11951b2608380890d91309606e8c848cbf049c057465583ae16040818c25051a195432f4cb18972078a657c165184912a62c08c8a894f129c22284a8995b314c305cb57013503ae0b1841f013a182c30686270d5203ac21b4cab869a0f32650cca1021e0912654c46f0a8d329e018817c991b13d46464ca5829209a2650cb911942091a651c4c103c916762bc859c994314cc1fe4c9f8052015a64ec20d03b22d4a64dc23f17f51a2e34586a8992304146484c998162091264bc0e7079d3256170802e99270d941d54bc58bba2f12648c0c90251323e2e48212991b023c1094c8b83ae2ed4320828c991314ac5dd4c87826a0272642c557049d320e1868c8182260ffa63fc02900ae31f600680cc98f709ec5ce85c10b8631e2312c6250245190632a86408b3718942cd4c7982fe084c0a4826698ef0d345b7428b891e011c17b410182020a2a5f1c08f17c531d6304867498e717ec3364c71809605dc24981d098df00a45cd801098db122c17b4c158b0e3052635c621024531a61d182e2983f059460f4c6781620342632c447089e152a376c1e303be130c3764c638b0a0792163c2c70246188c332461180f61842630c105020e153a606c105020e004207cc437181a03e262ec4e100f21a8c3548ba30c1a1b345da8c5d0135317e2ac85d4863b138c18e452f8a5e175262ec1f30a09316e2fd862c98b3199462bc6ab086d315601e805698a7104c2ee82b298a303f42bd828c989f12e40f04c4d88e60b8a625c5870216305260bcc170a09312621b8c0d01ed311e0658128988b083410984ef03c930d62158c349887119c620c02705aa05d43198674987f2d5c21b461f858a187c07b4c3d80fa0c7a200c593080130ee0bf87d898730b1c614809a986f1b4c28246ed822a0ffa312c6250dd9269e4d381fb15592f165e282b2986b15842ea4c33890a0642618c10b07fd305618383fe8dd316ac1d646c9861601c20ffc57b0dd213840eb86c91746194c60a81fe985f0c1c616c1150b260ffa2d8c0c5024114262e683ce8a0714242d88502985717a41634c298c1e1992613c083042130962f582c6984713642a185ac97432e840914c2181062fe260fc5eb058e30765cc82b2983711ac2524c198b0e0ffa369c6670da5305e5fe84368c3f187c3324c1582620a325fec6ab0da12fe6275821097c713d41084bcb89c608025e4c6950ce12f162ce86d50d492f060d58a3c85a30adc1684bb78d6e1a8a5d9c16917392e6e01b8039029d2e4e23484a08c23026c28286110da501560058054970f1b1c2214b8580f602725b6ca3108c629025b3c4eb041d196632c86ae968302f429a824a924f0af45fe42438576090a37ac41f16d91bce15d8bca8de3) (ReplayFast.packedGroup 6 0xc441fe83930a920a7c0f28a29100d382e70b8e12988b2d04134479f8a021e7c6228e269bc3041c08882aa988b371c6228b4d1bc20a0c64b83d910c531166e38447088a173470584f7066a0fbc1f68c4508ea32ec1c88e1580720f42705cdc7175e0a0c015847506760fbc66283ec9bc308a43c54a6382be15e2385c98703f2298a382ca1b03f225f2380c70b045e087411487008dbf378436f822d0e0931166628282975f020c1658d6518891e7e02e8501888e11145d785011b9d1e0e3db821d100d1b3670a822d043a1f1a280cbaf0f3e09ac5c78501108637a419d88688a0311ac249833b045a21041f085e1045a17242e184dd1c1621043b18159086e1aa43668501099216b4422477f8f0608b410e82290efd38a610e82290f01389e7128e2c9c3b08a43ce479f975e1e7c4038447088a373c70e81cc8f97045414d479f975e38a43cf8e270f051e7e5d78b8f1c5238ac71487aa8f071f2c3cf82190f0538c602381909c5f24a40d2893a9c5b1eac715c225108538a65d78e251c4f0b2c6f24e25845208b43ce4e23926e068c50b4e2189ea0cfa70fc3e110d138666af833e975f201c70f84a7038611ac1178229172e2ebc2648736975f114c5d7893d1c32286a70fc21d045e386c0e687111c3b081c514ccc909fe264e51481eb1325386e114897f845e1c1a0f6c1f903da25fa162c5e502ba0b1270cc0311751385e117822d0e510f6e2aa83da9be3050c6f8820c8e27045408582aa8e17385c38582170e25385e10d82270f0534d669a8734993b0a441254c9b9936052464e4c9b8ba617442e6814f193609a270ac7f904321f0269ac21b0f811cb669a872d04321c4a709c7350456210a3e5c225042e1f2a708c735044e1eaa6f0cde10dbe1c2a707c34d0749180e00b86029c1b1d6440183e11b3d382e0b38de49c132edc02e4e079972078a702cb65029d380e01d803904d138062f1815f07c210da6ffc0df049537f60e384a69bf718ec33e8b7e988b016c2e985d100162e6c6228ddc98b3059462c4df9864e011c17a4c45852a31126fbc17f050137d60198d2a99d70f645bf42c599a233ac1624df386760fba6f8c29500da31126f7c29503c937a60ae8de89bdb174c2e88249048e0a4405a814e9bd7303c21b4de987c231626f2cde51bcf05240524c598bd6316434646078c0e013a5dbc16d173916062c08bb69adb377404180a5050204ec0b38d6d04d1379622384450ba6363c052842d010613da2b8c5550ae12ea600d8ba89bc700f45ae4de18456089c3cf4ba9809e2ea45d34ddf86ce34aa6eec0830419376e35486cd0a01376610384f69b1f04e40a180a48c0700c46c78603009d375e01e82f49bab148411ec0a70479374e27a8dae9ba331cc16c4dcf866613da6e6c3271b5d18066e086011b1d372e1b385489b930ccc0fe84f69b8f0c9c5c44d81888e11146c04d9b82ce0292474c0a711d135261298d9b1a91360610381910016078a676c20703c11c161178704999f0dec6c040f982be03e262ec22f18b930e60b08c38864712ec19146ad82c21ab21edc5d907b515e620285789993333c6644bd599da2f525d8c1591761088e0b182229637116c58d4dc5804605d2605c45918152de615c8b789b87008416d4d17856a345a43fc40710fd36562338d948dd707143754d5b8be62e7266bc0e319ad33162b08cc4994f06ac6534cfd88e6356a323c0270c8d314e1ca8cfc96a30564629468d8bd61a32214c42916a1370622c8ba69b7f334c0d681bb127536f623182da9b7700a40684c978ac2325a375c46b17dd1a2e23f84810ba90f6e1ed86ea849f1554127431f85661a2c18f4db982160ff26dbc02b00ad36d602282f29b67050409d812886b3003407083589b6312ec1884daf890e0bd26d6c041029d335e0c28266974b06e40df8cd68d5b087c1608ba50d5936ae06881289b53059c040814e9b4f029c30a4da588f605ea6d1c52f049510b62168085029d331666280e707260f3a5d8c40708651abe1ea86ae8c171a7434944ed89da1142111c22300f2182c5d842af8bd60aba6afc1710bea10f25cbc5c30b9216b2357c5e31981199e3578667172d23a6290823a915714a41b244279abe109c45548d58076015a455c8e911aa07d445547738a56151a30ac0230c2a05d23b8c7710ee5368614782649b3f178c5d04d5587e6355469b4d9d87620fcc42f4d9b801a092267accf502e9347e0db8d1e9b3307045e946038c6a180a680c0271a01365e01d8cba9b2b009c16c4d938bf22dfa6c8c0ab0a46192a6c7c47b006206ac0bd4d8d8972079261fc4b10d61046e00482e2812b008408d809500e91a1e03d8163187e0272314cd370d0e18a26c5c02d08e20b8a6c4c4b909b534fe1f98d3e9b0f14ac6c2c0b1049535360588d4c9b0719c416b4d818a3e30045b84d7f87e616644334d7d8cfe0b726bdc473073a33ca6bcc42b085a35726bbc5fd0ce135d61c88bf09ae701bc26183109ae314ac12546698ce219a26b7c28f054d35b614782a49ad700b41cf80d09803300429f4d6989ae0cfa5fec2b30a0f2ff42834d678bd20b0a6b2c03b00b5109e213842b1ac70f846634d6181660d7a6afc42708560fb26aec03d05e51dd62f78c128ee31dd420287708dd7107c207853d0dd62fac2b74d5b872e2fc25bcc5ed16f1356616a8c7398e6))) (q (ReplayFast.packedGroup 6 0x2012303c6970096181c0b685c3176e09ac0e0827b043a1e7c3e2ccbf10091e7e2e985d10f8a20ac041872d9be2053c06b8cb68d2f36944a586078c0e389a30fc13907f9181e4b3822b0f3e181c70f833b0e69181e4b3822b0f3e1cd419d85cd02f6181c3cf8967133a13d434b872d0096179413b886301b6187a396c4451bae0f3c06b804b0bca09dc30f4697888a13d46eb804b0b9a0fb43968697197e20b234bc2771062036434b499d92ce08643cf87d492cf210c3cfc22d0f3e38724a3ca7103ea27523cfce0b0676382c11688410c0e1e7c0bd47c9801e041c6d5479f8d9a1e7c22284f51bae179c116804b0b9a0f8462480d901b620f4412872d88d205fc39681ca8f3f1b34234826b1876072a396ce131bb91b9e52d81af12cd1a3606c824e8c0f181c713467d8bd6307434646518bc60cd60af83348c8b179c21b463b970e14fa303c6cd02f611a4302c1cd08a705fc14081d2866b33441f08650846b03940ca41bb9be2053a0bdc1bb03ea07dc6e7809302f6065c22283350c0a1e0c0fe84f508a60afc11a86450c6a2e3c0e08dd7133a29444e844539b9e1e0c27a81fd0c0a0cd40dd81f503d207dc0bd819708a6111430381c70382375c4ce8dc913ad181e27a8093032e114c4e581cd02ee060410389471b5e2abc00c8aab0066181c69946058b86373c5db8335037607d40f481f702f6181433e863b039519f622284f50b862edc33e8dd703fa065c229846d038a26744e78d448cfb072431dc20702fe1cb455346058b861f246e743358f3e1b9c10e81bb03ea07a40fb8dcf012605ec0cb8453088a174c2e88d6d02da09ec6ed833509ea020c30280510382375c6f8814f133a2744528863b0c6a19f431585d30ba205d40118b7f12f60ebc316c0af01d118160cb8445039a05dc1038df9128e2abc555804f803200cc02786050c5a2c6a19ac21d1b9e111c22284f7066a1f4a6edc16d038e37926b6c22d0fdd272e0e185cd1ad91e7e373826b1b9e05ec2e985d10f3e272c0b68cc30106376c0e68df1029e035c1f0804b0bce31226edc1c11bc9330e10e87b69397057c2f3826b045a11142e683e1086e1b3435384f50c3a37dc0e68ddd0096375c66180d901b620f470988248f3f06ec0fb84930f3d252e0b68de48f3f057c26e83e11bb51b9e2e18dcf176e08b410e81bb03ea07a40fb817b0f3e1b9c0e5894b040e05fc6968aa68dcf170c5db83e10dcd1e7e116821d037607d40f481f71b9e05ec715879f0396385c4a5c5c30f932edc366479f8b862edc373c46d0dce07143cf87d913951e7e02985c3176e173413381410f3e1f22373c5c3176e024c0cb8453039205dc3e484f50302081c4a38daf12962aac37381748f93111c22284f7066a1f22715c5c3176e07dc26e815f1bb6124c0e586cd1c2f081c4d54ddb8bce376c21b4e138382248c0738269017a2d040ec854e9c1337dc0e64dff87de0d341f64dfd875e0fb26f6c47d05d9374e08a810d06c51b9e01986e6939f009c00f89ce9b9f36944034d4593a229446a281749b93274470986350d7a34ca6e3c0e704cd3696117871a9b4300ac46a4d819b76253e0068056928f253c10389469aaf2e740b482aa92970064013894a94a311f46ab417b83762944713817b03ea07dc4d58d81133a06643ca417b83ea07dc4d58d81133a06640b68de51b8e274401a847d0b862edc229821d02f618d43158e29175e004c0ba4c9d81723272312c0ff0c4a167264dc71307fd29460dd8705033207dc4d581f51b022672514c3e3182525fe1a68ce2824304bc090470b978e0c62382c97f0f2918e617a808b04190bae71880471ba506ee2e185cd05d618e40dd8b9d176e04ec0f685010e0a099c31b4705888e11142e6803b040e33b46d081948c6f1acc11784fe8377111c2228e0b1b9e382c19d82eb0c7206ec31b81c50e0a371c3858035032e11f40fe817b0c7619f42358b4b0a0228a45bf4a4988fa00d46fd817a94530ebc1f689938ad62d3231bc1ed0c6e072a3cfc4490b9a10d41338c9b1bfe098a396c84304da20b2387c10d0a9d06ee31c82eb0b86382471341a18376068450c46978bca187a31cc2eb088e11142e185cd0c722e7409d8697039207b41038ced03c60a3c005826503291ace13987148d2f18e42e18bb705a2388438046399c4e07240f68637840e1b32280cccd14a113fe13987e288eb1cb4116822f043a1c3a1a5c34b12ca06944a0434b837a068c54742fb8372068449441ed83da264a175c5011bfa14042248447088a1e7c0cb81c108ea024c028805319921c1470b82bf059609ec6e380a10e1637b401a82eb1b92369431c823485d71c1401a8cc908f6111c22285d30ba2087451484ff1b4a292431d86370cfa1a5c17584f703c60c6c007806d05da053c1d780e885d7174c2e88df1029e0bec5a682eb075e0ec40748cbd14d10bee2298e19075e2d541dc82ed00de29a453280ab0a460d2c17d86b29c330cec1f64e178a021e7c0e08705199211d4028819708a6386470b461f82ba187a70cc6cd0a021e7c0e0822d08ea0284051804b04d6174c2e88df1029e035c65b833b1081385e23d88430d9a126410c84f50d7a36bc31a870b1c2700d46d244758a021e7c0e084471c160b2c5bb847503c628a469a447596ee111c2e985c90ba213d46f88e191736015c01584750632) (q (ReplayFast.packedGroup 6 0x107c0af85e307c21d843ca87ed175e13c40eb80fd10321f8c2aa80d901ee2044276854101f60d5c40e40fb883e16045d840f78aaa0ad403e8d170c861b842de82030ae215bc2be857f02f2115c31d40d78a8232fa061c0d70562030c19e821b0e65035e06188271041030e08b88270562030c06b84e509d2139c19e821b02f617242e184dd01ee355c135899d04f61c942f1815f083e086c15a86f90e2e1c5438e857b0aaa03641ed807d08a216f438f81371982040c39040f784360a7437c40d78ec20a744e7817b1b9207b2061c11907c2178c1588217056a209c08b817b0b8603ec0b68bb704d60aac5d780c309ca13a4090828317da035c40d88130fca01f406c80f706a6207a07bc40701fe1bd206bc5e307c20464155815f082610cc35386a50c3a193c36a833501ae3784086854f1b1d035e1f0815f0b92035c1a0829a81af174c2e881e300fe053c05280d7009603da1a0c23717221a3467187de866b104c2f18d9f03f21672090c4e704d60f842f1815f0b92173413d87970f1a104c5f6843304821a9c61286990dba1e3c357834119b1030e08c85c305560a1c5db826b07c2178c0af841f056a13744118795082613c421981210fc61a9c35180c30aaa036432786dd0d6e15bc668824f0aea15dc29d864a81f7046410d8827022e05ec69a80fb0d662674155833517d903ee27483e10bc6057c20f821b02f61374392899d0e3a104c5f6807d0866146c35386a30dba194c66d8717066a1c542aa80fb0ae10cd62e185cd04f609045ce813b04c90c7e13987b085630cd408b831f05610cd608b88270f810c7e14f89cf09ae07b2158c2b1104e045c19e87c08563209c08b82b104d609cc2e18b9d02d204ec0bd8d350f6217341328e1305550ac641381170dee0c7c3df87c30e1a0f842f1841f09ba1d3c14e87b10aaa1ecc4a182b10d450c7e37b817b1a6a1f4c4ce81970e1a1f0c1f085e309d2054c26e84130f621ee42198bed00f61a9c1d9833514920c7a37bc5c30e921d4c2e186f702d22e745f4c27b13391bde0bd85c30b9a1bdc5f6827b173a04ec6a282aa8e9304642e185cd133a09ec5ce813b0556099414788308def1bdc11387488ea71d4c380816904f62e725d7c5e317d1273e25e81e0904f330c08bc4eb022e201a396c1f703ea25ea08bc1171b4a180e19d880486a70d4c671435786a6328429b422997d60f4208bc117045205ec2758dab06ae180c135827304ee259c413460386ae065c11489cf012613ac0fe872d0c0620b2396c35709d6273c041817b1b56259c64d80a30e590d5e08b84eb1c4d045e2e189cf176e09ac0b6822901060f842f1817b09d613bc2e985c90ba217346fc828317862e3c0258baf01f232dc003800901ae053c6f8820704a607b426d85ab05460a7c29b898306a6045a114c17b06ae389411684eb1b5608a4135827312ce2092114c357045a08a44e7809303fa30ec5f98824987705ec1ab8e25045a13ac6d584ef09e613d42e68c9b1876012c65b80db10790d5e1ab8df98b86273c0b68bb701062e3c396c26b0ba6174402581c10e590d5e4e785c3176e0a0c6fc817b04d605b4114808309d613bc2e985c90ba217345c7804b175e32dc003800901ae036c0a78df1040e094c0f684db0b560a7c29b87a506ae0a8c08b4df982f62f0a4e7c4eb1b9d180e0af89cf0d4e1b741f085e30c05332e6668cca97e7057c4e786a70dba0f842f3860297d32fa409780c517e5155e13985568e0b1c141148e108a9b16ac2a64a63890e37e24a1c163086d19360d789428bb3113422784f681f715bc22b855501b20ad42ec81530c9a189c35b8cd1049e03ec53149d781b215544eb4e1384822fb26f4c26504c6038c0c84c7b8b92170c6f44c2581ce0d3c1348e3112452fae61283ce8aaf057c4e78beb0aad0d061a08c7a9bb7135c6ed455787c2178c2ab43cd869e0f326f4c4d70b59379617a89229bb717242e185410b59372625984da8243054c21986a70d4a1874310812101e936fe23f84a09b5711fc24f44f184f62eda276c4f109d93516120826499830d4c6dc43b38dba0ecc29c8cc0987705fc64d80e71bae09a461d8922997f0d4c29b4c9b82fe073263dc5390a6d31c61e683c901ca0bd2301c0d9197e0cd43018570987714d42284c0f848a14da21ac27b18f605fc21a4557866a32fc63885708767155c06e85c90b9a1a6432783b297d30f740af80c5181e2fa2612c34f07dd29b60d78a6c983b2d541e743b3876630941a082370a6d1c466df81b919a5086660e82190e2130763e3821b0e512e1e08583628e231c4411587c696d701a40f14b1b82820f42557c2771bd128ae1f68a2b07dd2aae0f1806901492a9e0d881991289298e2bb864b82f2192a4e8c39107a105ee4e8833d02f528ae1a68922935706f40d181af143107b64d581ec943f08ac10d87c693af2dac2b749d5851e07824e8c71b02f613ac10d87b6939f0f844e5c5e3086d26860738268933b267411382170e192676381821b0ef92656147824693071d8406288188c07180c6f5496782fe072a4a5ca2b03d62652384c15f02b61c220bdc17b100d20c6418898303d22682418c1f503d6287a303c1eb130905ee3038e1b0676181c0bd84c70b920c5426c8c9b04521e9c3d48a630f59181e3038da48f3f087411787108c0f0cec303469787c2) (ReplayFast.packedGroup 6 0x12140c94d438a4e14942ea4d3b8382017268bc1c317dd048e0aa8073024534062c4829a99db03240658bfa979701f45e54cdf88d2127a66dc16119be0272390c2330e41250e2f3894299b3059c09447b98786011417b41a996062c241be8ae0833f067c3dc81b50352284a663c2f106ae330e24585d499831a2c24f4cbf988a129a638c48503911f3626f84e10f992a3e145821309ea0d5a455c01117f600ec1094643833206b454743a7875a22ac1d3420189c2141431f8200863b138c18e86430401315e226854a98a311bc69d84da988b072461ec485093d2c66226849e901b19bc20e480b963220344054c3b889a01024e8c9d115b62c241c789ee986f111422584da833f2b340cf8a2e98632b6c57a837913dd18960aa80730c4930ae2e485bf0a3130962e485bf180e146260bc0e7192e2dbc5438c448c87196c3214c07893612745cf4bfd8bd230dc1614bf38386129a5f5cd5b027a24925f4c5e702b22ff25e0c9bf03de2a7a32ac1650ca907fe10e81fe933f07b44cf4a49897a2922413c467104d1d3e263874e8c77056c31d43cd8ab20f32346c2730d192ec62718c3c975f12f467643598ab20d625ccc58718612e0e2b08dc6950f123c7184645807a3852283c5070c891ee6543819b14790bae24482ea8a17142c3dc419f833e29fa5b6c48708a12d3e26586c505a92cbe37d856b0ada2c3250cc009001a016a4cfcb4f1432267c0f789c09633202c1c1838513e92ab63778799070a0dac5044aa782820ff234ec4170cdf1a743374a9b9b2619aa546c4671a0127464e889f5071227924e8c38d07162b823afc75f13a12a1604180a492c712240c7492995922c640de89628fc724a43f14a7b84ee1e72369c6d30e4129262448dd8944b254c56681ab14fd28665a781f1133d281e4b789d792be06dc51f475f8ebe28940f9898c93a32ab44e981ef14dd26ae243832709ed269e3698c2a8e1b1bdc42046d38da61c324a2c06718ad24fe1b78381167524ee1c3837f06da281a494c9ab154e38ba42ac46314f506ce0d9893e903f119458741bf837e207c49d8929035224ba40fc81f036a066c4a2481f903e25920dfc855037e069c0d98a1890ab215450a81ab149d21560db819d151d209e22f845914f1208e22d846108ce2cba40fc19f1281204e5b6846508ce2b82408c5210a7d203e1338270901b2c0c1c789ec90172b8456c838713c91f8e405895d0fc624aa405c80b1782284a405c1b7033a2a1a3f6c95d036a24aa3f5ca331bea28c23f1c1b7033e24fa3e1c51f0a7d1f064ac8a85033a28e23dcc47f17251ece49183ec8f2f256451c81b715fd1e3e4b18a4d033a2a323c6c7a907aa1e923b0c3e10f511d7e0f889a68ea7081c0904555867a1552313c5350c4d1d3e22f8b328a0f179c283474b87de1d264e883ec8e6b09cc4eb4727940e0ddc5004723937628e40f78a9a8e4317a4164471d879e358a38bc9bf0ad2270a387c0a71a851c362f485048df72b2457f856916051bde2f38c16886f05942f58437173232ba37ac6d318551b861f0876a8dbb0fbc1a883ec8dab02cc29b465996a21964628465787a6195a35bc46f0ee51abe5bb81cc82fb2d044914035806a05f22d8c4150b611a6609d843c8caf30746b1464b83a609640e6464186721cca31dc15d02a61bea2e9c165086d17462e985d101ee301c0ca4627817a0d8a30ec2770e31186e01a8dec8b7b09dc13987268b5f142c14643df87c20f7c42c459d81660e922c0cb411b0e0e9a2bfc1110e1d15ee13281c104d115de1f785fe85130a2427b8489039515d612981cc8093020402440f7808603da2b8c809100a1014401456f88fa18a22aac333051114ee1ef83d910a913c625e81e68867325c6b143db88d636aa1d9c46d1b550d5e24382f086a704ec6f34217888a085a1a0c00b000a06145a98048866b03dc0e642b581ca039c07b42298b9a08a427642b199ae090a146c4691b550a262e985c90ba2170c3458dab042f111c27b40f78ba617242e885c301ed080e19183188377174c2e88207041206ea0bcc5d30ba2273c5b58b82826f001400380908083010417a4121897a078a08bc06d029d03de5e88194818703dc08b80c30d9903f61d383ad0a52151a07dc3a50166033206bc34f07d9030e06b833b018503de19e80d7822e035c10c40f580160bd206bc0c30672035c10d88270e69035e0618827022e0ce43ea40c382f6170c26e82b1056a085c0618597054604842748137176e09ac14f80d70ebe203c3c987eb02a6109403e84f103ae03f43f080fb01b2345c31386570c360a3407a85af018a03da07dc4e709d217341e983df198e31c442c834f17d9035e0618137053e170c5db826b02420a8c158821702f6080c278875909ba13a43f381d707c2178c0af841f0b2e0ad42e485cd175e03f40bc87db0aaa03ec144880d17da328406b428981b20f842f1815f083e03da0bcc7dd02f2202a101c74b17da2ebc6ed878c826f0ac410d8723024213a406182a30b2e0ac410d811709ba107c0af85e307c204dc14f86f90d662ebc38e87170e2a075c07e817981b203da09bc4e90546086c2e184dd0b9a0a7c5f48b9d02760994133871d0df21c5c11b817700fa075c07e82030c820a22090c0c30562209c08b817b1a6a208414f85c3176e09ac1518597042e0ad42e484dd0b9a)))) (q (q (ReplayFast.packedGroup 6 0x51a1b6c37f06d9179e1b88bc88377008416b419b91b2317a0ccc199033505e60dd8178847f0d3c2f3410d821a08fa5dac4eb1cd12cbe2318e6490ab119c42a493f88b63872390c1610e4118fe1358b2e82f312f40bc42b18ab60ac22f3c44d1bc9090e2ad8242809f06dc02745d1870e24fa265c4890ba10b1613682c4834f06cc5098a2f034e24aa254c45f0995040e08184a88a0b13842f38bb50c7e141274acd010549336e03d8cda89bf137c3694e4193420faa711c1611c45350e263899e84c7098c13085c11c812c960b5812882130424153423f847e0a6a556c3b50515221628685151a851e6643586ef8ed61034432440b88ce116451e41a18f321bbc55681a086db0e0c1b68b2486d30dfc1be8369164d05662058415082222120abc15902ae0554395407980f2086c04e45d38bd6174a5e5c32d067d06ce0cd81b2843f087c5e54e9392460f9272dc2330da5199e354860d1cb5141611785048ba7199c2e94deb82be37aa5f4c4e117d12a562f88bb6906320c474941f1952a28bc0f88ace9287058c4a14e93952a28bc0f789b09d2317341964e5f82ee2f2a1b7c36f1649388e26f8e5e95530da44fe4a538bbe336a4e6ca53155207bc4e642c7845601cc1634147828e17525e4c02708ce2f2469f4cff9aee0b525b9cb7307f12e9e67f866a941b117c5d3464d9c460664326403588fa00d20d0ca0d06f22ce20cfc1a1033d2ab61e98aac9d1b096c0c94c4981b60f5c6244a93952626bc0f78a2c9c532cdc5948377167918f6047863c9b5f35c45a080b901a931ee63d851893370cc402341a5834a00f44cd8a1100b931766468daf0425293e2ea83f5066d286e2378e8894230ccc023499b991a36bc109808300b906960d2805c866f14c41b14137865204da0d2c03d19722a1c0d28e8d13360cdc17a844b03c607b24cdc99b150e069419b8e8c933732e46588a87034a35741428b8304e220c20d2c0c3056e069450d848b18b906960d280c31422390c52741a59972284454381a5133535e624585611a1d286e6bc8e291436111462e4e29889631761998dd69437286c19e84da943717c462e41a583ea07ac0fc81a51435293e71487aa9423129c19b8de28c87104c0ac8bc48343190c0d08a4e834b32c450881a5144d3a1e01e8cba9337266c0cc8e869337266c0d8897c9d1f12cc25a85d49d1b1dfc36f8e8b818639f2744cbc308a212e41084d27888e349a277cca3059a17520eec1dd09de309a52ec3851885209e29483629047208c4138a5d08aa296a639c56105052a46501837f140129e616a847b18e5286e53c81a50362286a53cca7903322a4236bc6d70a7d05ee109892502f6372273fc4b91cfd3a1e0d289909d0b009416c4b2188c611645904e8380423a0622c847b1ba1293e3218a15034a293a321c1b10c8539fe6c681e100d2084a73ec083042539ee0ac84070565272e0b189ca9cf3135c73bc5ed180926862b089a09ceb2c3c4e181f3154539ce2f7843c9ce3028c5bb4e6f8642011a736c44d0892127a735c32105e939a60bf8212813701ec039809a985330a404c4e6784da0884369417d82fa2dea5decbbd0a8d39961c48dc298bf109c6a1442b8856317a731c44d08921292730c367019e274272fc233134d3976073856116f60d56134817f050904ae087835507f5027e05780d081330264095809e99d301ec6744e5b843601e404d4e59808e325a72bcc37172539562f98bb69bd3077c0f0800f1bd130962d18c2498bb168c2ea411783be01a408b419b833606744a941b3836629fa4a1c5e718ba250a6f4c44b089e092c6f4462d8c5a053a63acc7500e9215622c88548943112c22384a09ca7112c223849e9ca32fb428c4e4f801e393600380cc9c9702bc6dd4e4987560f9a6cbc3b116fd33d60e28d968f87119467a87c29c8f02a41bd8e458a3e0d22721c5f30a31390609d8b9c89e70af427985d49c7f120c178440182261002719c58b1c660ffa71ec46b093d36e61ce83ee861f162c228830f07fd16c629385291b71166e20a859b0b6138ce2378e328803043c0084115822a10022c5c58b0b1e114271dc421083e219243ac4e91b5521b62128421083e21d41f1886c98ab00ac62a4e39805a0e6417148e79142239c4684e37823a1a1471ac69f083138ce25b84509c63008470d83058cfe0b62033c4250842019c258830491df07d44774e119c3e384471248e783ea239a717c42108460ed4717830710bd38be21284231095386e21284211c3538b61c1838912293896210841f1c4938ae21084230a3e0d0a305c4210846147c1b98e2b0c160d0a715c421083e16641b984169c4b166420b4e1f884a108425682fc9a2310942118d109c3b06d46e24e1b80ca0bfa70bc11d068a182c20c4e15823a10621a2c421084602a41a24e1385fe384633b869a99ff17e467f4e05884a26b620f884e8cfb00cc173448f895a0c0a18ec07d063905960b2867c808f011c247494b929607d40f489ac968b2d140ca4df9809a1c6a247c48f05e937d62ae83ce9bdb0d445fd4ca3852e328a6f3c4eb124a355e6ab820e9bc3112c22384a49bb714bc1234dd9901214f43ff4dc7809a1d326d2c2970555367e70289248a6314c429685d49b2715642ea853107a1361e1b98a5694cf0ddc5334d57810e07925aecb5d0906010402389249a8b) (q (ReplayFast.packedGroup 6 0x53a600c54f19c201c2063cc01018d16f62de822b1a5933be0398762999b12347464be98bda29d6061851894c305dc46c852f04ba36a42284225844a2982455c00d115529be01e804718b9016603c80591919284e15e846f1436284c26d4a69862a0cb202cc1c500f2069402c4a6581d2053a112c225044e1ca2530c79d04561c1a50bc4691879284e2d28c5e93bb11e43f046c388b634cc36189d38c66347a4c7c0c3184d26261b38d028fc311646e847b186620bc23aac19503991be65bb8cb08adf2e940ca44c596ee074a1d4c0b100210ac66b1875e84c31c7c06286f883ef2e7c2d640798de603c424d83170ade09ac67a846d0056012c19e82b106722fac6ad8b7700ae05440fb8bed06260984359831f00f218343548e01100907de078856f04d60ac46ad813b03ee03042f98cef06720adc6f1850f084e317c6c983a8856333d4078833d00563b0c67a856f0de60c5c078833d093609ac236802b0626143c5bb80570fb2098601c8cd704c20ac42e38451098a0a3c0ef45cb9d8a2902078c5cb19ea03c418b856f04d60cec3ec8b830e5b0fb4377cd631699172e078846d0ade09ac67a802b0b961f6227fca35147628dc3098980843b2c1c57889c10c262be2078c72d0ade09ac16883b3062e1bcc67a81f7018233bc249802b1312263c0288e7d1cd20c4c078839107da0fe45c184ff043a1bbc13987e4843b09cc3d887e10eaa08745f440f181e22d324c7c56f04d62636168833e880310041fe49898ade09ac18b85bf176e2ddc4becca3133d1cb62b7826b05a217c45db833e8de715bc135805d0e5a33d401586f28e5b395425346f39d66120437982708b17162c1fc46918d1e34fa2e5c5cb0072015a2e5c2670902127a2b7c4430a03071c75c43ff8b960ffa22ec4651b89110e18b81f98a0207e466589b083f307d46668ace83ef07dc2218eb9038e0c5c66541f7862e33bc39683a30886276418b81f919de1cb41cf844303ea07dc2b589d28687267c75f8bc683f30d0c2218317062626240fc8a64868733bc3968399073e3ae40e283671bc6277422e898d131e25f44c5898707620fcc28f834288bb1cb44ee8cef07320e7c2218eb9038a378c18b8a7508ba15ac530445d88ba07e4534445d8a3e15ac5378a17095a11742b7434386861a4433c8d9693bb33bc1d18443062e2762396c443062e11f6396847c86931104255834907e20c424c9cb55079511f64ee81f912e1110e6778de31d72071c1898317038a3b041cf83a306ce110c4c98a1313b60e6435a847d1465264e4c98ec488870d9c4f1839908853b164e181fb161d110e5618a7f159e11f4568844315953b0676089da9d87249401b80569d8325cc0fd89f29d7f338c6b94ebd8a5e09221fbc4bf0621051e1fb81469d77162c1ff4eb99d6e0172221cac508862b1a75bc33d094d184e054811d003a33ec30980c69a6f12b469b46b5948228d451f8a3b088628da247cb41185a2eaa221c45d095a0fcc28f86b508861a0c34a848e9b7f0c341fd405988da36fc015831306660cb404680589b7f13a46df43c7878e31b275ac16718dd3ace23684a49a8f010c01f814e817b02f429a8d468db70e3c0118dbd0ce21b1c3358649014e148440886db0475282600e811d16e1280e1c78c4293fb00a43f6482b84e620aa393c727140628241c489fc94070dc41b98a028e4f1c9c5074eb196aa032c6d94eaf856e096c12c84ef1d4f01b40a74e9794822c340db89609d1f053c60687ec8a4b151458c85250a4e143c28b85d496332c642a24427884e3a9a6d6c4271b59121e21384869c97109c74b4885884e22126edc4271bb536a62138e8e949f109c5274337884e0cda277c42709dd18b6213862c813f109c04f4117884e045a279c42709e5368e2138e4a9b27109c6c94d9f884e368a660c4271981331e2138d9e8a63109c2984cbd884e331a5a2c427168932d62138da88d17109c3454b79884e2de2297c4270a5d197e213865e98df109c65a4bd5884e32f25e8c42718dd2e6e2138b9a924f109c49346cf884e1b3a5d2c42717a12d7e2138bd48b23109c2c847ed884e2d7a057c427015d175621385d4829f109c0a7471184d62e9438887ec9d5b109c6d682f49d57109c2cf85a509a22f442284e458972078470e8c2c9bcb147c6f245fb8bf634ca6f5c46f1bd5355600781e498fb001463e47fb8fea1fdc20287fa99f719dc3478d548ddf1bbc3aec413080a1d72474cb750cd6192413988e88cf70ec46cb867b19f5033601480cc9bd712e42d584da98831194620448f891e000c722481188ca2042686c36705a90ea61f683a88e8b19dc686473b8e76103c3a240db81b637aa754c4cf09aa114202ac00700a93a9e15b85f30a613a965438c969d470f844274ea1839601726f2c467004e0ddc36b4d7788c60e242cc8d7705b903866f280e1079532b60398cac9d3f26841404a018b56267a310ca0b16862802091c62102453a76289899e827f051409f81288a9b11bc2a64e9b88d2136a6d6c0451b5918962068624934f08b44d34e9980e630e61158c389d2f31bc0944e6982ce399660681289c3b01bc26181e29bf710143d34de58792325c2ac82488093012400840d981b237aa661c3e3087a04ec6554bc9805a02cc1cc80d0969737ec01a4487890e330a4eccb4b03ea07dc4ec4147828a) (ReplayFast.packedGroup 6 0x8620cdc0450d22066c4ce44998016365a16ac48705ee15645ff422b96f60a2a0cdc1d30d8609ec16585fb008a0cc418a84d7062e14342f982b7032e13e40e68177008e20240cd82d5174a089c7548dd1084e14bc4a5853d04550b562fd86c30be6011428681cd02ee066c26b827b099e0c5c40482cb032e13e438a84770f061c144a584570a7a1264360867305aa08be11781e903ea268a3c1c29703c11c5626784d709aa0adc25a8ea9168a0aac0f08427024a252c1d58dd886c314c41b04705932207a40fa89a88d87011410c8691867a17ea321c79f1a6917ee022878285630fb415845738b8e0a4c1344227974a2d12112cd13027a2dac2258b4481bf1e341138d18808b011434886c309d6135c721404581be011415e86c309d62d9c6108bf9028604f4043803f044a0ce42f98e431ab6131c66685d50ae61c1438387ad0f52058c32185fb188e1d32382c2270e351b0e022870501be263a353c4eb057a13342f684d30b4606962ad85d482fb0af41078211007e181a06fc0450e2a069434880df0f8a030c361808304261a9c35e8433169a0fb45bd828f02f9209600588248f8b1a4438a804500960a0c3e2473f991a023c35e47158d222e3c06f80450d87030c72187048d7b0b2c75746a782e23abc1684691808a16320d0c79d18b21ea20bdcb5f033d037e06f85a30b5212e402284d902f60a7c6c6800b010e030c15e85d50426156c246819282f7011406f84d71c4d037e06f869109d601140bd8169053a356c6c68e7f010e3abc141417b81be135434885f3008a13ac18b8315067212e415e82ab052e30b42ea855b0506356c09e817b02ee181c0cd800d18fa068206fc0df008a1c1206fc33d010605ec1038dd1057a1a440b6814f097201145c78c371b12284c5e98b6308e2037c07382d107da32e438a8bd107591a461538dd103b201141568691067a0892348c2bd186e1b7c041816702f602946a3814f0326037c725443387a610ca303cba5032517ee3d187ad1d9a1ea22c6c225067a389a115ca27132207ac22b8d3304561af452b8a5914861a4452a40e197220382117c607144108ae0f589910b1a08ac11780ab126908ae4c881eb045e34cc2fd8933123a24d467d86bc83d7261c0f58a22808b2eec275822b1c8601145b381770be62fe40cd894b0672060c0a48be3057a135c7548317008e109c6c983ed074a37622c6c92d148a08bc523422b977608ac2c68c050bda0a9a2c6c22b1776135c153457987161c9a229c727071e2f82115cbbb008a2d9c0c18bf9028613ac15e822b0bda3404602852f17fd08ae5dd804516ce114c5fc803f010e04f40a18c21057a08ac1564453808a2eec2298b66896b12d40c0c58d08a101165dd8e79008a2eec2758181086a390c25c86c30d4e060402281d9177613ac4128e43062e0ce42bc833d0e7d209600288aa8e7f015c0148bbd075a1c522bcc57917751c566ec83df128d1a9e5dd84eb0302390c02286a7097210d4361cde71b1a060c6cc8e711ab51a9e5dd84eb0302390c25c85f306720af414b85d507da1354215c42b0aba11422bcc4eb09aa390a0c0c2a7052a07641568579008a2eec15e8181124a04f4045822b80ae002472541818af205dc0bf818104561fba2bcc33d17750b161f783df169906860d087ff1d8e0eb20d0c36707de0cdc0d041818e320b1438a4045977613ac15e81cd03a6060c0bf81810c0a390c2f982cb008a309439f4045977613ac3028e431ba2073410281d3059612e40c0817f008a0a745e38d8d1d66001c0078129053a2eec2758e43062e0af40e982cb029e07340bb85f303360ce406885790baa3a347624579971e0af45dd84eb039a05fc2f98e43062e074c165814f02ee066c26383390ae615e41d28427069a16522bcc3d307720fec2bc88050ae21a9a022cbbb09d6181472183171ba20af40e6820503a60b2c0a781770be6066c19c818102fe060c27c81971a560aac2ea80451d1a1b0c1d684eb1c860af42f980af09aa2092361c3df1bb22cd4538896b0d862cfa3f2c7dd0ca2205a353c16313962f14353864f19a21f9239fc29f1d862ffa2bcc57902be1cca39dc73b0806101439f4ecd881e2f12765c3ed169918b621d83e30c5936961f5843b077e053a695c5a31b49309e29883aa963f309c2e18bb6962b2f541b04b1396260e2c1c68b1496272c4c1c78b1e93f30e244fc494d871e0e3459446d9870a0e1c1c08b2c8cdb121c17a455b8abe156c2284637886a18da2fdc93903d22532130c261019e11f2117c0330db234ac336822f0bf512fe25f85d486870d0c18c4ec98fb2332a763c3ed076e0eaa412c2bd03b60a54228814f085603a2116c22d105a0b14421422d845a19444124ec5878a0e92761c42b1d653afe73f820e9d7312e42284dcf908208b44344bbb9b9e030c5dd804b1cfa060c0bf8d9913061f1616887c50fb53ace15e82051ba236340a78d97801e03a2513c1e903ea310c4d14991944e07ac4c84bbb9b2e373a0cdc19b177518b60a783eb0c5a03a45ea83aa9d1b0efc1f64e55857a07945aa8dc494cb197c093812514c9374614a806d1b19371614a814e9b2f074c6b6c1cd02fe2e3c14049839ada201a130c261045e260a696c5a30b5217522bcc7370e6615e439843c787761752022c045078d33d65c183ec96fb0bcc6eb83bd16fa))) (q (ReplayFast.packedGroup 6 0x30cc326457986ea15e459341f5938e2b240fa8a4c847f0fb411f83ee8e3b0f4c38e40b98172053a0b2c9830f5205943ce434b869628924d4c34f0c890d661228359048d2506298858a926734540e6492f80a6153c5aa8bd507a1114e5f0845317ee1c9a215c42f1ac506be0d78a728367028c49941ad885617520d1c199145e24bc0d18a14833306cc0cc81af035a25023e0cd470321193632687c0926f06f40d88936934b0fb41f783951245268e1568eb5054d179662f8d0285871794161499d9d2a0ab24cac3ed0ac21d2a4c8c3c30749263e0bb818f130f23645d2486793422a1c49147999d4a26823aec7990eba1db4203886693071eb43d484130e990ffe0a283fe8c270dd430949718532313a4b5c14100e22d4a4acc02118ea06ea4a5c4130ecd164665a85908e231c44669494798be1512476cd931bea114246ec02512e1232e2ae849086b70d6c06a48c9954a27140f78a4a9133215467f45e795822b145658ab1158e179c5174893938629040f78aa28ef3004c4d98a3103de2a5a201c4030ef1209622f83890b322d3a40fc4c103c11f463ce84370f511d463ce85d30f511d26009889911da07ec465473f850a33d2382ce5913411b766b18433008e268214ac78301ea0ae424380f5052a3ab2359ca3912b22bfc0278ae48c8712042b140f583c2077c22580f489ff13fc4ed45599a16156231bc3ab07dd16f651c8a8d15b116361ef83ef0a21156600988dd190a2262288c0130e4511f622c845515bd109e23b847b08f20bd454141ed802639d20f4c01303e1066e230881e80b310cc76540138336004c0f480588373313c14f84748337066c02c40f38a221a2c5fa40df856e109c62f83aa817f05245b2821280bf01b46f7405980b2004c25380df03da030c07980bf057a01640098339058a0fb402f82830e7e039c2b08b5d09de1d24078c06f0631017e05f80f30672004c06f83ed00b2398c078805d00be07b466581b901da11f20dccd5b027a24940b48c7d1a8a35345bd40df80b2004c2538b4d03da030c07980bf00b2004c19c80df03720a0c39f8b5d192d06e6078805900ba017c5a68339199606e43b040df81e2037a154cc7307d90986652892481e701642c640bf80b203c44ce4059855203cc2fa8013017e0af40f680c305a2070c109808719461a2c27784350ab201640788e5319820794224829d0ac60f8c1304559855201646af8982855302fc02c80f100260aa40e18218879b076c147831f8ab609a2154c0f300b203c46658637017d0866646833e81e701644c140bf81e2190c02cc3390432004c05f81c5124a021c09e8df10186209402c8013017e08640e28c8d0936071c5f58ccb124a01040788b4d086616f202cc059188e0fba02cc219002602fc02c81c5038e2fac6468b671be20fb41548d73063102fe19c8219057a004c061849d093603cc18f81c3124a32346f88b670292021c02084ef017e0f341f683b706850f361628b4d1ac60f345ec8318817f0b140a482e117f615641cf80be8ab30b145a686dd1ac50c7e10c80f3086a1aca079c2190026126c079831f038607b44928c8d008237c464683ed07de02fc6768946817f0fbc1f68149192a2fec6f680bf06b2248c4ca431f81e6086406183ed1d92158463c40f38432004c24d80f303862d344928c8d1ac6010464b828081e72d34079805e84c7317c613422d8ac20a0210cc0130432071c0f68ccb045a004c0e381c501e22ddc0ef828f04c60c7a116c0130432071c66580f10ab1086610c8893067207b43c180c3045a0adc2f9829d02d217547468116843705a46ad42198672224c1f683d303da38743c1805f018603c410c8705056e17cc2ea8e8d076e23241658117053e0454404871b0bba086c04b87d117421d424a3c2a505020a3c4d048c983da1e0c06180f1199607242ac831f1a2617cc61a4893969a0ce41f0870581e21c123a7c5611ac503ce0798cca8d6720142ab87da863f03c4359821b063d1c16399821b0fa519ce33981c8845b0864078c33d01e208b237cc06d03c91b761a883ca845b129c00940f1802608b406180f1171e071473e40f1845a004c19e82b70bf6394c0b681ed1c3a2dac052833301e20c62233c46308ce1d3c53e46cd88d61684660454788d6317c2a346918db2283a339c485168907a60f485fb88d2337c61b85a90b4633022c8c07f188d14f619d872c85ab0ee4607422d867608b2154c3ef1bfe25fc06a82a8845b030c19e8dcf0d9a39f40bf8177045907ae2418df483030ae42ea85910301052e2e7814b079d02fe36e80be8337144c009c19b00261a4402e40459b8a045a009c5fb002617b4348819b008a0b5428c81eb03d90b562fd84d7002508be2f682d50ba9004e00986910a7a17ea0f5cb770241004e022819b0d221be42fd870509f2065c18b822f0ce607ac01e80570662004c6eb86c188ee1f82339c04503361a4410c82b70df217ec3828317045e116428685f309f2065c69986c10ce618744a58d0d1bb107a6685889303d23492449c8c903ea224a49acda909b524ce050814e8f0713043c1492d85760a02455c29f05011f2e2c987ca83d707ac0f481f513491f161f680e7029d1e7e2f685188e2b11bc69384da8d871364268855a8c3b317c654453d808a14f22acca1f0c39066e02286910bf6066c29ec0c31c86) (q (ReplayFast.packedGroup 6 0xa0254dc143027a04a246cc17711b129de3f181cd0f410a460a0829104d105963f181648dab083c378820d0b9a17245fd80b10da929d66ec8b0292c728ec58281b712b50636543818d12c600fc1964a5994b217524d5cda913561752369c5d310421b4c3df4a6b89c22ff2533c0071a0d29662cd84f6949f01c45aa49f996a609a24fbc85508ca116c598461396360fea1b5c61313f227da1b4c36906d527de6c38a5e8c2729dc5338a5886d30da4309838913ed184e1b486131655215e2028856942b1e8c026872e86db17044fd436b9c520db4596836b16751b4e27086d28ef7042c1fd47778ef610243bb4a0d862a2f2a4fdc5c70b9a06b24fcc38906e229aa2e7c5c70b9a173c0d649f786e62c8a4acc00b1b1923960b18cac8fbb239460f895884df1fcc13787dc8e4f1c9c60d49c980d23a9a3e5cb6b008904563e58e1d022927161c4859909510d2e19c834a9333301c58e496b876e293a472ccef0e510a6614c8a148e13387418c466784ee1fba254c4a905b90f1e546898086970724310834b0a260f1a1a5c34b09f21c24009896a878f0f1c0e8834b15ee199c0d048cb962627dc4fc89fa878f143c28b8af700262b2456088e514fe2b3c4d883ef07da0f1c1b383af191a2d745df8a9b1585199e465834b03a217cc5ce813d124a2bdc27c8a750cce25ae5608a7f1d062b32333c33d0ccd232e56283ed0a1e17cc5ce813d124a0adc1e3c3af002607a43c183c71582254c53f8acf15862a6c50647e1876a232c75447098fc22722333c7a90e0e1e043848667139524860a4896a8fc324844e2801b0fc22662590c13d19da04a23f0c47b13921f844e246c58b120a920c0c491030112a636284a895ef0f4c562c1c90f1d2aa62a0854308a12a962368bee864b0c940484625992e189253ec46d19e5295e13881f88f1f29f452b84c70f1e0b4419c833b065e1c443d0c7070f3a1e8471187aa9547288c4184a7d94ae29c628984a694af1e3c1688a55944607e250cc70700e61d3250ac4c10b29122e2cd87c08747011c24542fb816a09220d3c3a30631068e241832c8333069c0d1819905f5122e5c182f11b6a122c13349d989ea023c10a49598e6601cc3b54929988624aa474c5d5090e158a3f3c95f125607ec48f462596c20f3a2edc4c90bb618923c7c621142a1a5c2ff892917de1e3a3c2c4e10ded188613c878a881f020c5b54403816a092a1c0c159081e100a1b7cb4306de0e04554436f96860dbc31046918d221b6237dc44f0df51db624b884287630ec45a5476184aa0a440a747278b421a2a358c33d1d161dfa32cc445181115e613c82730f0902e612585d91b3d02d605a80b888a712346968c3686933aa42738490847f114c393838d0af1067e40487e70cb21d62001c0130005016e2378da90b3e136a001ccb9047e00a402d803d1432034402e876d14aa067c1ca83a11ad60d9c0668119012627642538a2313622b345618ac1158e2b4423c8b2100420b5c4ac851f0cd6000c03283330d1e1ac41a48ac4833f1db411f805d005235944ec84a714462b2419d819f0ec11db611f8a19019a0174051802900b60a1415b8645824a2e6a2dbc8050ba61fba29ecc2d16810e0e19d82c4847f08fc02e8df313b2129c02e833b11d108fe02e85b7047e3a1c18b8cbb072e33dc01c83cb0a7908fe2db89d9094e08fc1c98a7b13b2129c18a8a73137e27c41c18b04847f16dc11f89d9094e1db4538423f943216dc02e8a7d07262a8c19d833306320fb40738561198a191411f8a56954716dc53e83930576017419d833307da158466286451b9a08fc6968ca894fb16dc02e876d06760ccc53e8a9188662d3253ec05d014229bc6ae870514da283a474ca730d2e2bfa3b6c46f0b5603f22dbc9d9094e16dc0158d650eda0a0c0cf8a730f0a09cc566476d8b6e3a1c4ec84a700ba1db45398aff067610ca2dbc9d9094e16dc14183ab172229cc4748acc8b6f16dc4ec84a714f73324539c78b092e201a2dbc3ad00ba131c1e982bb13b2028c050833b07560fb41dc834f029e32745bd826b0f16201c40284970b6e3802538c283169a07e42b68cc894db0a3c4cf4a55856e03340b48a5494af0bd4023844b19ba0c444bf824a897f176462f44bb897612fa52ac1251c95007600e8025004225ca408c811156123b628488ec949b08744f94975804e25d2525c13d0659069615d81a491d32b7458689f111d22aea512cbe3178e18f24cac02714491db60158b5313291046208840f0ed9237601088dc92eb007c0118974948f00f46e645378b9a172429b84ec948b38744cf461386e22ce21c1caf70c262bba0d4c1a907062b641c48afc87070e0c1bf8ada9487156469646fb8892136a31fc63f0df62b342b38ad0944f2f0c109401d936600744f24a2580422602511c27914f5265619d899494431b0c13446198c3228b250fca4113021a845164a158ec207d24ecc33d00b9261e00c8d388b9727642e543d789b23aaa06dc3d701b525360ae8a14870f0e1c4a64225840a089230cc0250c31044e0898dbe8b3705dc4c3415382a6166a2dbc5e10b6d13be15b84ee942b13847334a13857a331a507c561182d277e4ed89df03de25ca4ffca3115be07ec4d949c780263b02348c37d0d211b664e386d91521271e5948b2b071a27fa348c3830d2125a653689688c9b) (ReplayFast.packedGroup 6 0x2ffc0078487156508f650885ab07560d9c2cb88e9018613b427a89cf0e32146c29a8287132a204c16d866b0ce21924363853f157e08f44fa48e99422374460c85a90b4612e468586b3034a287c474800f156718f4658471994221ba41e985ab07560d9c26384dd018613b427a8535156e0ccc197871915b626cc40989e5156628c408e80a704f2185250fc531035a0d92508c3311b11254647287791293310c50f8a3a879f0bbc1e7480b90aa18623fbcabb12a206dc51647eb83de25220c7c25b031d1f6e42d883b1092388c39747b39302247c0db89be8f0b10ec6a3862c8b230d4c0528083022d01f6427807d0fa50b161de83ec83d728ec58381fb137900be162833d0bf60b1419e8e53005e16443c281eb1b351e1601782c5067a394c2c88e4f0dbb078c4cf4591867a39b40e180831cfa289c6cd85c30b92033c63e8c2306a62e3c5be4573867a1b4c19ac15f02ba1fda162c2c5005e0cec19a80cf14ce0fbc1ef8167150a32c42884335866a114e1a98d8f02ce16446cd4335839a363c7278c7d066a2d1c140878513390cd60e68d8f067a05b45c7833508a61cf2162c7eb0589132e1cf8318858b0cec1628333039a011c19d802f05022d1c36e87b31699036634b87db100a178c06c44c18982078a1a8c5d504b615ba017c4cb067a17ec017816d09960cf45c780a51ca607ae5b5899e805f132c19e85fb005d01264058b64805f132c1a981eb169a132c1a983510ae600bc0e18049063201bc4cf457383d60cec19e846d093e2f7c241874b16990d46265833b06a6363c0e1833d166233642b941eb87a60cec19e83df1ac60eb40f5846d093d012619d83ef07da0eac1a883b50091269e27089a68d6716a42d18ba489971acc19e81cd1b1e336419984cb04f6096c12982ad1a5a29244ce44cb8d66073419e8d8f1ada0a040b68a110996114a508cb2b039924a61f186268d671acc3f5c27b02da07340528225133d013e57089290fd6310c0278ad28ed30f643b446b3867607345088bd301260a0421980130d652f4e1e9826b002616da5e5cc19186e3aea58ac40304d114be1dc8b14853314bc14c85d48e1b2ff43864bc586320fde58b83f70b5915ce14082a5055a15cc2d6485f97ae176419b475190be1d4259ac48705ed2cce41d82af10b10be64d08cdd05f12c6e2268c9d19b91b9e3738b1a8f472cd43d146738ce6074a233c46716652f063c48bdb0f252766188844f1b0925a6421843710d124e636285ac906b1f3c41a885b03fe217249bc44518ad1c4e2e783d085f702d417d85d9167d0d5e1fc85a30e250856145821513b20d5a02dc5c70b7e016a0d7c939035d1e5e3cb893712d1066e0cd8a3f08aa28f23c6c78d0ea1163e6718bc703ca163c1fc485f90be174c3b6485f892e21a2203c01315fd0f561ea8769080e217a395c15d02b61caa594cadf188628fa373cb290dcd1fe63fc8b648817102c518845b15b91fe657085670ff12eee5e08a3c95c328f46218adc8ff32b846218a4081c3325c070471997761fe43fb87190ded2eee2e98bfd10412e9626881ac9743030c23a82bd0ba92df61568127019633b474743c7878e26ca59fcb3f1d792d9656c8c4314712d8e5b18ada925324a44aa46198c3228c44f28da715651866621861914812d8e6218a3a96c30e241b88afa91d314c44744b538abe13ca30ccc430c32276a584cda914b125b60c3828090e7107c211842510e506be0d7896c95eb166c0ca47198e321fda1bbcaf506ee2c224ffc31507f5277e05483750c29261e5c0845b18b5239600989de8e93004c4ff4691802623922acc3d30d210d6e2328986821f043c1ad44bd8ab21d22112c1430449082625e8208969f00f45be48998a7222625a1cda507dd2c0e72a81e28eef014c60046cd8b4e1b3206fc5f301bd149623585248ee311bc71943818ee20e043bb4ab7989e0a7c6c44aa1985a161c6418d8c94bf297c2248bce949f05040a48a4e929b30dc37d8e889283148461f45db8bb62052490c29d1b19207606580c900211fd649082648f6b030c75f8474841308245b54785993632c2369c6d30f6a1e143fb45cf8b82173a38cc1630e311a662e086988fbf02d41224071820e01c21ffc44d07fe25023dec81d0fea1f7c4a687bc831b2a8431e818c8e1f2c0c4f68a390e1e2ada1bdcaf513de0dec5844b3794162cf41bd8b3694bf35840858b128e770a045b78d6288131cec2044a5b9c820a023d9c3950f651916093864493ef10e42fb494f8012253a42ac9f710aa297c22b8a5a8527095c14985d4967f0ae41224b3b866619646eb49fb8b8227ec6364b35892e216a598c2cd0bed2a3e31c8d148c270fb46ff86128de30e942ce83648c732f8c31c408b951e022c04782f28c731bc402384450c712cb65208a8b033a25823a3c3e319250a6e4a28948852312d4148824105351d0e2348659093d16762ce83ac8e7b0adc13d8b4503991946328880488131cf43a384090e8524e60de81b11271194632887da9657363c5a2493384f624ca19ac27b06692ca60de81b11261079e63781e6964f2b5c570837315b52bce0d683ea86df0dbc6188af306e22b6242bc85710b92c8e70482848f0b1e143fc4b1b94622b740db8954897f12fc2a54b13979e35842268eba95ef1fcc62c88168de32f8c02386f118760832562cd27063e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b52060c5c70b9a030426884d915e5030606085ac8513328c10485d4821312f43ba810903ff35ec089c5ab06310426151833b065e0ce41508775087617bc2cb81130632042426881ff06ce299c6dd8d8d0b92173414482238cce20c2074c0e9124d07fe09285c90b9a04640ff8223032e142c06841ff83fe0a262fd8281050a326c52c81cc8447030c409842f0576030c2fd82231446259c14442bb95822b2c013880d05b5088e3ec8ac118822b42089cd6b0ee904261518b990bde165c18c84d109b2168c50f81a505021f640098ac71582379456840d1832e000c38840c19af60c62056c5f31809013e224846f08e2135402780491046030405683151abe0cfc27a863d01a20eb42ce83a5021230bc37883c117c60764277410997c639346c640d181820c5402484d508e2208c0568d5f067e18f404784d9057a013c2378449088a03443dc82ab1ba60b2c0a740d186d20344089858f17c5034640d88190e3e176c3ad40c1815a136423880491046013c26a846f08d211146af80c104f603441d683df0026144457e89bb1c8a1024039838081a331f464f87548183017438081a9018231f40c887e314321c1c3c087ab0f52260c11140c1875a1ffa056c4d9009e0ab2024c46f08d21e94056846908de11c402782b702da357c024827b000609ec6af864c80930a0c0cb802f014227f41d683df00260122056c823125a02b4411846f01b102b6411804f08e211bc22480a30142000c06089fd032e07041d68013003a0a04056840304aa15fc0d940ad849a268429d870e809f0424027846908de11c426a84d9062a02b4060833b0bee0ccc0b384490aa602840c780030252053c02981cb0cbe0a9c72580d10eee30b40ec83a50f061bc41e28b08815b042426c8315009e059c238846f0892030406c80a1031e053c09480ad1b460a9c1d28c2d06ca039c14040d9805e0a12060c2bb1a161f64140889e809f357c15b810902ce11bc234829d057204a41518315009e0284001865f0eee313c21a87a5018209ac06c404f856e114c2a98975009d0ae66c7818f98c2000a084c4d508e211bc2248315031e0d7408482b702d2357c19f81ff0282042c08282b9075a0d8c1d4c3690ffd0ae664f87af007a1bc4284832c83ff2e6c0ff4109831e0d7426c810905720a9a1aec143027a00dc0ffcc9f0251042641182811046063c00184d508e211bc0e0844903fe0cfc646847503522ddc4a7831509b209ac2fb810902760d742bd824b185a0ea452382928753325c378850486bb17346bc832c8213042472541ff82d6304c14282810b8217144a78b770382392c0a081430751063e0c784d508e211bc23481ff1c1606a41ae45059666215c42c435d832e1fe20ffc18f050a208a0c7c4d5031e357c19f83150c7a023c0ff828b053a05a415b847108de18e46c68dd1000e003c094814f132203420ffcd5f0431063e0c784d508d2073415187e30f561e043d6829d03fe1e6a0c7c16909aa11c4411846f08d21124223844505460c546af829d067e0784364818f0e7a24cc085850506b9063e1518169056e063c54387c10c4a042c1aec6f106ba0da441a4505888a325c0ca8005011a3a4460e41d783ae1412411c46f08d21e923d7c0291b011e96009863e8dc700a400188d503951a8622484451a91193634b87970f15154e0e9878e894311ac2ea8c07128d10b65c88ce319410f666468b5c875331bc58a40c79596278c4d88ac115621a8456840a78a42029c06342f982ba0f642a982770dc5036e001878e8197078c4ce404f819605b400180a5171e020406d804f01920fac6af8d630c9a1e5a027c00302da02940278ce081b7000c0b680a5010201fc5c7804f19c20ea425040cb809e05b400180a5171e01fc04083a901b602cc21680ca81b7000c0b68ce10149032e17c842f018209ac19e80cb01b61e92250c0b3085b219c14142f986761ea2065c5e30bc21eba05cc39519f1013e05c899f11c202e4065816d0052029415b8d8f06a610b45c7802d000e001419e809316d6045c6a784a10fc6208c0098a6d019e0a0c1b382f9009d238615b80291b1e05b45c78005067a09ec01788e10cb238f439e48e1971e0adc19e85f10b4215bc36681cc817300a415b833d017200bc2c6c5ab0e2902e619e82b70052363c0b68b8f050602e461b8e570f821f8c3c540b980522e3c15b8d8f02da0d4c2168009067a17c414f85a30172122c51040cb80522e3c00380cb11c232c419d858c92eb0adc2a4802e91c3032c1c148dd933e29b46aa8244919f25d446e489f913e233c0f788e081e32aec19980790146028419e8e530676000c0298b1907da267c0788b0296332aec1998de30676000c0e281c7163239f42e18bb703f22d3421987d896330ccc55d807915c3291418c4abb867a2ace7298e9b19be12042d78a42942311ac58c49fb9ca63a6a25fcc2d0555085e10b84be91d306a45b2409996ae026240bc05d0f1d1c662418e6a8c3f00cc6ef453f869a330c21e85c70c3d08f62ea82571bb508be6858a110b4616a411785ab03aa131c11e853f018613d4199832f13a21eec40c871f0a0a205a29fcd0b14221acc696853f097232c45b5800b13f60cb2117c4b909d206b429f8cb116d6002c117832c8a7f022c31e423d9422374460c85a90b4616ac25c8d0b075608f42748531143e) (q (ReplayFast.packedGroup 6 0x12619d816f016e37ac07887a5009236240b780b71bd6342c25c85a30b52000c1b5819700a6014419983170cda0854140829f054639fc07d80c307be16f210ac1a50866030c4744049816e01220b7c0b70972103c5c68d0b1bd6029409d8167134613642d185a902de078c72280070016003c199831701f619b4476835f075105be25c840f171a029409d89a309b2059c152821502de081c1e64215816e12e42078b8d1bd6342c15e82150f1d0af6017827c82df02dc109817f02cb0a143c740e588660a0205bc33b002605bc1b183350146000c028831702de059404182bd01ca37ac73e8c5d0b9a172426c86d5016e0a946c68509086a003c16a8498866b0cd410a8164873f1d44566433582de0cd41b1c165040e0af425c84d90bb234b219ac1651cfa2e3c1e9850b0fc61f4210ac2bd1bd600bc0f3416f82ca0af41e98deb09723a6c6c4847102de08542828963171e1f4210aca3b15b6000c0cb8a8c82df0c5425c816f185a1be46ff89fe82df03943ae40b78146020c15e81d90afe153c49781b3016e02bc724416581ca12e40b78d89189e38742388c2d0676085413581651c0e065c3ae801315b62a3451d41658972078c0058c371d36342c6f583630a0a05b40c88164842b12e40f1800b02de30dc70e8d8908e20cec6278c2d00da003c37d8e9b01ca37ac72782150ae6082c0ca80e719260f9a10ac36302da0ab20f3c1d308d2074662281d282df12e468581e3189e002c2c4816f01e20cec1f681d10b5227545bd86b883a305bc19d83ed0972078c65c8c4f053e07044ea8e9e818f11c4063416f82de079c627829f0b1212e40f1800b1a160f4c26385fb0b5215bc14081d1042905be0b7836283cf0cec2638deb07a6313c14f81e7042a342c28242158efe08520f3cc4f1bd60a7c685833b03ce2fcc017873e83cf0cec73684691d72121467a40e581ca079c1508c4e83cf079c04180e51a1603040b384b900be1f120f3c0e50546020c68581670972079c2d185a905421f7c13e8271178e363413180070016299c1cf80b90c0e1ac42f341e78546020c6858167150a063c0788051029e336453283bf1a5a0a04103820a81cb12e40728d8900be11c40418d9b01060af466c865f02ce2e6c5e88bcd00de065c19d81e706ce0e543bd80130ae22d8a0f3c2bd0cbe36ea072c4b901ca2dac6cd40e581ca0cec1b383d30972131c6c48c4f1c0e11c4722829d032e0cd40098b630ff610dc41089a70f7d039619d81e709720f9c07286d683cf001c65840e582ce002c04080e503cd1b5e60681670972342c5b5809f19b11b560418a268d7315bc10544f7896613da337c0470415193638d80730eb1117e75081d08357174459b40318062006c22f8dc1035619ac7408ba90c6a13f40ad8735194d18960cb80028c330cc403c45ff802627d22f4c47b130d176e2888bbb0ace224a15bc2a505560adc69645d98b9e0fb22e2cb7b14c22e0a2cec3a107de033c2bec0c10a9114be294852e834736ac0d1849e8aef0e7c1f7457381e215cc0d941eb802607aa2b9c8d9041515461cf80ce847308e41cf8df28473253c6b541018afa08e4080453580d20a22296c1cf0f1d142625c89c903c9141601781d281f703ec1d6449989322722278c177170513be1ef851086db0db41e4440981ce2a3a1f4c395179d0f46016839f18cd034e01480d2878b004c55f436b8382000a1accb4112460d621b1c4b915550d565c585d4846708cc6148720868309dc3f94215944615ca0f8cbc309e104161428104828b0f7c2bb41059446358c1f485fe81830ce40604103842a18f2060c32f020a03042f785ad0b0a0d044cf40c182061dd408280c1087617bc1ce85a108e60c4c17181291b662e640028009028a19b441383eb03e21c4a1a0c0c10eea10ec13141f18896111c63281f6827f274430c410785020d041424103827e09ac15182a1020a03043ba83d3087617bc19d8e0b02520c640a18145020e042c1b583111b620fdc25d8c650a720a142a88281145232cc0f8883f10661ca442181030f8d07c60f882f910c507c62f486b91acd04fe19d82a3020a382c18c836b0cce07c2082c0c1027e0ce42fd80130209098e02f8128820b030409f83390b460cbc3ba843b0bde04142438cbd1d5a0eec6e88639135504160608317027e0ce42d585a305460cbc18a8b990eea10ec2f7859709a213640948db3020a37441b187470756098c2ec85350a5a0f141aa8264878b0a043ec80c686c70fac0d685cf07a20d8c313851b0bb2397414087d9119621544e688c9119e1b5a1e0cbe306ef1c7c3dd88151032040c3f440c181820c54060899f06d70a845e34365865e35ca1aec66f05b50aee5938b6106ed082e0e5800282130e8c49140c1897a042415087750bde03042d684cb0b0a299c0ffc1e5133d0306084833b065e0ce41508775087617bc263831709a2136415181250b4603046c681e10016021c5bb8a670c5a053c0d285fb1492192c3f187a08183042418b8013102604645cc82a10672030408482a3024a082c18b801303fe28c2105c4d9065e19c434f8317002617bc21785970416107451d420b86ce0dac58980b31682217c72e8281044507fe009899505b104260ff8774818317bc084800f0eea10ec19d8009001a12f40578c9101820a241978091133e290c2d584d90416) (ReplayFast.packedGroup 6 0xdac1ef83ef041b08340248b4c8bcb0fbc4f644bd867a03c401784a686ab17b42f241758d2e2d3203cc33902ea1c9c19d80c1029a01e41aa832f062e31a42b984bc8e5728e458081fb137512f61408b6f169a271c0f58769023a12f21aac17503ee00141ce807907d61c9c0a685ef126e2e2c2b98281173e12446e6892280f301e4500817480f30cec1aa802b065e015c02e80790076072a1aac1750b421c9c2f7872b073a0d54395873502ea05342d583db039e295239ac1750e6a1d4c00381f68e6b17bc0ba85a1073a1c9c1aa472b82ea168439385ef0f1e197c0e9437b86f61cac4f583730bfd06ae39a81ab127617fa39fcda1039505d618b81748e7b193425e46c58bde16b40a686c48e77065c25344bd8e361fbc4038ce90ff905d62f785ad029a12f200cc953145e2b4400c84650f8605d4563862f17221b1c408473583562cdc2ff837314091cbe05387f68e570dec1ba838d15f51c9e0a684d908e617bc2d684bd8b12030415240bf897a02fa15ec4bd057915be25e856e8a5f12f42974499897a126206cc4bd01b1191625e86448e4312f44e44355897a0d52079c4bd01e50db625e836c894312f425046b3897a1aca017c4bd005d08f625e823c8e3f12f459a470f897a1d8210bc4bd042d164625e859086a312f41a84453897a114a17dc4bd05f50a6625e82988ce712f43394293897a0a4a380c4bd0f810cd625e83348bcb12f42f242bb897a0aea245c4bd09150d8625e8360880712f420140b5897a02d237cc4bd1269016e25e805a897712f425d41b3897a06ca0d6c4bd03591b3625e86cc8c5b12f43164547897a151a30ec4bd0c3919b625e866c844f12f41134607897a181a379c4bd1a8d1bb625e8b4e8dcf12f44fe4525897a149236bc4bd1d591b5625e8dac890f12f424346cf897a392a35ec4bd11091ae625e8da8866f12f419b409f897a027a08bc4bd022d1a2e25e8d9e8cbf12f46604531897a14c22fdc4bd18bd17d625e8b448bab12f434545d1897a197a2c1c4bd17a9146e25e8bd08a1312f43f640af897a02ba248c4bd0ba9053e25e814e881f0e4c508438199560d3455342b7897a2c743678aa88487090c2284159870221fc0ac887d082621ea0a6c14d05a107fe1c585d0821f003c632854b021e0c420fbc39d1899053625e829f02e20ce40a68e530bf61b345cb80bf097a1b342fd8bdf172e081a0a6c29f02e20cbc73980c106720cec2cb85f503fe05340fb85c9172e136415b840f092218446c680c30a1231fc0e6878a8a1327444a84491897a12cc06185c90b9a296469d8bc30a360b544b18e970dce0e2444c440f867603040a681f70186103c69d864d0f660b52207c6110d5e1e2a15bc29f056e091413d825306b318443c542b7897a2d0400680b10cda0eac1ac83ea83ef053414f833b018207dc26884d9056e156c141819707ef004c16a41f78bea0cbc0ff814d17be0a7c060850903fe17d42d68583081e05340b88e73065e0c641fb800f0e8e1ae20a6c4bd03fe05c4739832f018217d418b85ad172e2f7c36a83e305be07dc4be800b05e61244103814d0d7a126236ac5510d73172c0f589c7071a1ffa0ffc29f02e239cc2d586b9073a11cc1718c65000e07fa35cc5ab053e1c2c50046b1939e267a312cd57144d0f5e25e83d685131db43ce4087897a17cc49280870511167e237852b0d6e11442cf85a50b35011625e817904260112308c19700061f8a2f0c2df074917461c485fe8b7b12f43e5446188c2116c585427d82d209f22bfc1c70de515ce1cb8d408adf145c28785468abb14845d6453f86320cc46b941ab835617441c6837516710e1e36c83870ab20e2c59e45359b8e1bf2285c45914f114261558e4f056e2f12282c95315822b0c5668ba71b81007e4ed862519ee17fc4f78d7513d6141400f89728a0b2fc41b387c30b320c5c4f941b9809206e20a6c14d0a69040e04781028983050458d447189821bb2207c5ef162d0f3e2ae83ce879b0f8c29f43a985a6233a1d3c15f0e55012619e804887471dcc562429188920a421b7c3d30e750cd64b583608577169c393414b829623b2103ca43133d067e1d18c96831711b430c80790626068a0b7cc2b0bda16b42a08e5081f7067c40240bf83c2079405f89c8816f03ec06080b70092131c1f18deb062e0cbc21d816f09ba030c0bc83b905761cbc42d88490ece055403985e10c2105be26c8d0b0d6503ee0b7818b09ea081c2e480fb0092131c19a8a76831705bc07d84d90092131c1978a49156e29da0b7c5ef09b202dc68584b902de078c6278589034a10ec24c416f89b202dc6858deb087605bc102836f0b122e7c6c6818b09310dbe18b85ef09b202dc68584b90baa069402f8785168505be07d85ef09b212e473f829f0b1206940b7436392522eaa19ac0b70876342c2f784b9065e0c5c07d84d90182012414f8d8d093206940618a490fc60b52146ce610fb505be14087d90092074c36f8a73159903ee1468d0b0bde085450b8cdf0d16162475f40b79a1603ec09e80b709b217bc0b78215142e323c66042d58c9a0f1a15ec4d9198108566858c4f0b121a2c66f416f816e0c54550832f062e17bc26c80fb02d604ec6af816f1a16012425c84c703c6313c23a800b001e393c2c4866d11da0e9c1af836f0fb505be591855281f739cc05bc04f1b11))) (q (ReplayFast.packedGroup 6 0x242c45e8909023a0e2c1a284190d3e19c46058bbf121a243c28985ab081d019e096806101a600840008e1b0d0a1a7c089838f0166019c28985ab0e85019e06980610cfe1164096891700ce2312089c0611c3619dc335812d01a60d9c0998113118a1164718411381a60b4c089800082670d9c06982d300020e2c09989170227044c292413381a611647424103825a034c0a088bc80b7108420f886500b6109419889ac80b7034c169800102a630bc1838333063211bc02d8bcb19060fe40a18d8d0a5213b419681a702060d3462841038b6a04cc211841f106e1d04441810319161f5a0d3c46f0b4a1344243845082a7004c0d38061084a107c3b78153062a0c3413681f305ca0bfc2c788de82a7109420f81a70ede034c16980010a7216d409985b30632016c2d583f910f2054c17f42e5802604b406288b684db04b403088c7023a24620d3c0011c0a0cc40d3846f062a38ec0858bca834f381406982d30842107c172831882830e14484412d800204b417880d305a60dfc18c412d85e209b409680d305a600046a883f90632149c69e412d84da04b4178800107360e841fc83fb0b8e050465588730662016c0d3426d9c7604b6197800107020e84096830f05d904b600083810742357c1cd84250842108c438884716de04b4136882e825b109421080010742357c42382f10b7204b40d3833b0672131c39c8e5b10ed0e0617880d305a60004682831885e30e040678001070215f417843818002108420f839b07420e041e683cf06420f241e585c702820ff443243cf80020e6c1d083811c0a0f362128421079e0c84426830f879a170418743cf87921a641e5438187020bb6212842305d90e062108423083e21cc183888086ff0e6c294854c86bb047420c869f1b0502ce05988c6868b108420f890b117a385c48340b3923202cc487430f8b7e0e02177c3750689034e2128423083e034c43082ed865e212a173c10b1649034e06982e711720184176837f11f50bb61738001084a108420f82ed061e219442785b102160c84177877106310c3e06983e485db034c212842105da05ac094810b06b90bb617380d31b66018400084250842107c432884f0b62042c187846f05d90c3e187844b079e1c4c1c983ee85cf034c00084250842108c20f847305ce0c4c1ff8865109e21842d8810b061e13b409482ef14950ffe17383e582d604a40858399884a10841aec32f10990b9e03082e706ba04741cac01311d50b9e18b82e7118d0dfe08e835d884a107c3b2832f0ed50bb617688fe81a7000463488e680c3004c44d400180c222b403080d3111e0004458835d0ea20e3470883131149034e03080d3114e000445887510c1622b2069c0d306ba018400088b10ea20c4c4568e111149034e1ae8061000222c43a88421083e22441ca8887062622b4452837f0b32387c454868501a61a7c08c841a872b01841ae839914fa22bc00088b10626229470f89d30d110d7603088a10ea20184456838906ba009c448435d8ea2118c0308001116222b41ae8e24871f35f470f435f884a107c42c832f10910bfe212841f10e60d3443742fd884a108c30d42f18842107c70282e5860e2192030c2e500c10bb60fd88d085cf07ec45942e583f6004c46640b380ca10942108e1300cd018600088d711de000618b80010ea20c542b587531142018445c88fb1c361a1434086950cf202cc47c83731c5502ce05988f505ca11a468888fc85cb02cc47a84250846344417382e516fe23f4019847711b6144c25181c5111502ce059839518a60ed4226844905e20d7c19383ff08720f92000c56b0ea2118c71887530ad601843a8888f00020e244564001915a10942108423083e1a7433586710bf219dc347869f05fe0bf47158417000210fc453859705da0e3c45147538ad60c5c3a8804f11ce118c716867f115222b42b388af0a261d4c34eccd5112115ae0308317062a1d4445288f7117a242c0108421083e2cbc1c4866b0ce217e4347869f1c56106448381190d3a240433e875b111a243428080d30ad51a7634e88d307122cbc335868f1c56241c2cb838f009e24242b3890d0a2636240f788e2871f314c1da844d0f621bea030c317062a1d44210841f00c21d8447b838f0ecd1d863a88315062e01843b684570ec21dd43b6845700c21d843b440678842107c70a4061884a108445088a516ea19ac324867700ce0bfc17e889500c212ac0f28287051e375444e476d8efe1db445088a5115e11a42898b75115a1d4e33586710cee1a7c0338753112a165c6c4476d8efe108420f876d11ee1d9e5ba890b0ece19c23bfc38f0eeb0e3447d476d8ed2118c33f47698842107c70d8e3711f51d9e08e8e348ec30e3c33f469d8842107c59783890d3919fe70d867f1b8515ae231802105b619ac33b8e1b11e615ac484475b9b7a1d565888d108ea7108420f84168cfb1094211867c8ea3004c4784735834635a2393c013183d0836106833b057e1c9c1ef8af68e4f0afc1a0407180920c540384435805e0722106c20d0f9d05666168158880f1bcc303420d90761c9c041840706760f7c1f7843506d6083221ac003086a2edc2e18e7d02ee1f92203c549067a1cd419d8975097a1e8c1ef83ef080d1cd61688bb70b8639f40bb8735086a0fbc3c7473585a21f92393ca95010605b40a680a50106) (q (ReplayFast.packedGroup 6 0x34426b80a681a3001400c8c7902fe2f7c1508ebe814f001400c807101820a8405380d1067e2f8c646870b08da30f2068c33f17c628945e3831918aa074a053c2a30fb200140608a4309b2134435985d91ac607d2002c0a701a2001400c82a3172e035c09e8df70425035e0948df71be1029e151828100e202bc23a80d10542001400c80c10b2e04644cf89c70b9607840ef844b088e113c007824b01ae127c0cd8bdf1b661c240f5857b04d20e3448d874b014e333c5568ab481af0344060817481a302bc13580710546030426380d101ae038c1d382810e9e1b4a071c0d10b9a0a8400c82a31bee3afa06bc0af0542006403882a30f6a37dc23a40d1815e168c03882a30b522e8452180050542030418b89d1067e136418a822f09da312c1e086e901ae0eaa05cc9990f3d02ce1f78156815f135c00c806b933217b463d4055832e02ca002c055054208ac060805505460a040028bc916de1bba002c0c10aee01541518281024a049c1508bdf00e20c64057806b000a002c36a86f3020e02e44fc808d08522762035c07100aa02bc18c82a305020494093801901820344302864b029e01ac19240d18e322692057c645193d01a601c8c9e80ab135c038805500320a8c0938125029e01a4071828080d3327c0348ab3039901a612c828080ab168c2d484d909a201c415180c11ad20cac0d282808033034400c82a300aa02bc1508127024a290c0348003029e1e3c1df8aa31b1a39fc12f849880d30a84068805505462a8c0348d8c815f034402a801900e20a8c06082a1024e049407980af0202000c3c78d6b1546000c25985cd002637a45d781fd1bce129c5118acd14fe254c3008ac0820317242e1840704e220c46c6800b17ca1e3c0cc83d3034103ce00c8125024e17242e185cd00aa0a8c0a4820901e6203c41840f3924e122a00cc01901a301541518a54818f288c0f44019803216a42d185d5172600642d180f280ab0a8c1424019803216a415185cb199215a414281f88033006400982a100e20a8c060810100aa313c3538e211b1a003c00584b90b46290c73f81a50d16333451180c680ab000c48d8055003209342e589c701a23322080c0550032004c5dd800311ca069c126891b01a3004c15082a30182165c08c87890f261e1c657865d0ca6059c08085670aba0e345e040558032093400982a10232184402a8baf034e2394001891b12c60e342ae871104a61fda02ac0190c22015412d80d080ab0a8400c861102f2004c03885970232290c2488207033607ac2e589c70b0a07941c6805512361cba0bcc25d0d161244103800f18c504061e289e1145a2ae4232838d08ba185431781010bf9059e1508787046e2d045ca84290f2100660b385c900260a841518597023205e400c8b5f0c0e2ebc48d800d034e2eec472824508ae0e340538a928033004c15082a30182165c30880190252042c6f881ba803309f4001827100322b441c689e282f336cc0098a3b137a07bc54e817904fa288c565416780260a8403882a30182059c0bd817d0b0a064a0ddc7890f261e1c3c886550ef9064e151899f04c609f452b417d818201c415082a30026059c2d6817b898e168c521817b0c223afc3c987030f2a1e1c0eb877c82f7263c246819312b205f20b3c5190b46290c26684d30b9e09c413f878d02f61c42040c023014d01c6040816700e20a842c8814b862e267a040c0a1000601440298071062e059c15180c1031e39940dd8bc90ba22f7c6b5833301020dbc5a6408181e2082c02383c90ddd01c60b380c100e2366c1a9808501020a842c8899f0b52168c26884d90cda07fc288814b1ac507fe22983ee80e3059c0ff80a10ba20494150851b00e208ae18c8bc7133d07fe15c8cd8837731a409441a78026224a0abc5590db20e1c0ff8a0a82a70fb440b410382ae040c39388450e522d4434886a5026231aa099c33d026621ac399876b108201cc2ef8c3900f60506198884e82670cf409984130e6e211403985eb187201ec198885282671d8c00986e1086d04b643587330ed621042ef8e9902620b1a089c11310d61dac20a8858822710444a5885c8207004c3ee40d3872634ba059c119027d019e23585fb08a101861c9854880b708ac547403186720fba000c05b000202cc0188061061e0d7a030c2ed00b500c61cc805a800302cc033806101a6108420f83950226000408e84190d361a7c347867105de2efc18a8067120a38bc489400180b610e41e98067025a034c000853911760c847378315020622d446388890062231423584831c7e127c25283e30776143c250411380c2034c033812d000204cc08988c5062a231c5df81530cd5044e03080d30042108420f835c8207016c21c806700020c8401e8dcd1aba2e2433685fb07c621b42c385448167034c059811307160de448a89110282240c0818133122d040e069811307160de448881030001044e059812d01a6230c4608371117e050445d8133022623120a9c5f90cfa0bf444486eb1169050671780668267034c22c806100421d5416c4113800204b406988c306e222fc081c529131102ce096810301a5019e09680d300ce02cc081c38506fa230a059c0610166386c33b866b0376034a059c06707a604b406980610842107c48588bd0206047420c869f0cd1019e096806101a60004210841f00ce) (ReplayFast.packedGroup 6 0x247c02487ea821f000c4ae410780120732082c3330cdd030e0618105020e03c421a8eb6820b041c082833d1026298c19d85c301e212f42538dab176e065c08787d902fe1552087c093028a2b0c4a9861f1581041e19e83da820b0cf41d9410187720f9a07cc8090992201a04cc099139503ce00481d281d701a45de40d79ac610cc11a871c815f00dc196409780120cf422f400986720022042c33907bd019e00787728013002428981748013025c05783a90012144c24d84f90026271c0f5899f071602141c985170a1e15bc03385970956130c254821c810b021400440af8b3a002628981eb0a26025c00481970b960e2462140098026144c04b8009015e127424d84f9125628fc520801b138a12ac25684af08a228d450e8e1d09d601bc28b85310b1e14fa04bc0090a261d22018cad7188628da004c0090a2607aa004c03100120e3408280170a2603cc24e849b032e145c28780f901ae03ac19c8dfd001202a4018851f01e6041424d849d0a2e143c07c8313032e144c00b838d01ae2d641a386930d0614e404b80131301025e04b81011a6e28d207cc391023603e2004c49d0936002428980310a72266408280f316b2127424d83130b16041c4f589f31afe27a2083c49b093a162c289853913322d6404b897b12f235fc4bb403180620e7428985ca81ab008c06a4105815e144c05c40858a1e0212079c0f3073a00c2079c513015e03cc082801312bd03ce0798031073a041628981050b32172a082c513067a00c41ce89990e4903ce24e849b01e600261c882e30012145c28780f9866a0d8419b8ebb076e051a079cb590a2603cc082839d01f22702082c513032e004c080c9f315f2005c08240f396b2144c0cb801501e60404009810586f627cc58780d5147d04065ac8513067a0e7407c89f3023a0dd42a480050dfd03e6061808481e7004c57c40eb946e025c4c540d781aa035c04b81fb15f1035e00989b881ab117431886170c561a3c3e18e47081a2dc2063cac1145e2b4450189e2815f031c0e281c71706186428980af17d62b82063c33907d902e600987e6810b0d542a440298462058c2f1804d07c209e42838cb701f216ec09a812f01d5003e06380b9001e01a412b825d010a11ac0144085801e01a412e8257017216ac04280d7067a1b3401440858b560402007c5ab010a035c079852b193a04142a18bdd01aa29b4125800f040504162d5808501ae040605c852b0a9629b42c0408581e602e419d8d630a5616ac08080850a86041414f82850186288c56441058496003c0f882b0810b043c2d3833b067a14ac2a58217020a0214083410f867614ac0418bc319ce0414083c16d053e100a080c52b193a040408382550365041e07980b90676358c19e86cd0b56259c3af828f139d040619e86cd03a60cf4366857481e702e45b78b410b5629b205cc52b0172038e239839d0a9502e62d583190b4e02e419d80c70a5638641f78561198a150c03484bb16d902e62d580b8818f342414f828f0b56038a05cc0d70a560c6405c84470a86031c124842d001e2d6c18840c78172150c06b83190a5632740638c15065e0c843138e92818f02e42a180d7063229b4295824b1b5e031a05cc52b0b42169c06b831901e602e464e854b072603546b9899e81e73424147829f01c70a043ec81e881af14ac536824b001207dc2958a6d048e035c03485a70b4208f4079825d0051035e071852b01ad03ce07184730b4e168432f40e38a5629b423985a70b422fb403482470abe09745f6823d04961464252894f0391035e23984ed00f20cfa068c59b0321031e0078311088e043a05cc4ed06120692038c3ef0a5900663db88050e36250c4034007800e1f22002c2a30032000c0b280b90032001403882a301820f4c14282a101a2035c0638a23073d031e73b879f139e031a06bc00500320aea068c6df05762fa205cc5ab0009029e1eb81ca80d7072c0e9803b15e9006600285ab000a0064034806b0546030404080a70ac202be3ec81f8814f03046b1806a81031d3c140400180021aea035c0190546199c00282a301822d340fc83ed045a01a62d385a1092101564f9838b160d006600c807101820154287833e80ab001400c846b10e9006600c84f505421ac2014c20b0a59006600280710032150c0b780a680330a84002899f178e2ebc18c8cf10399001600284d7000a0c5c014807100d60a8c23a82a113a200645a0842907560dda00cc02900e201ac15184751026015400c4005805200145ef82a100d202045a08db304c902065ef8019000a01a466b802900e201ac1518b97017211d415080c108520dec1bb83ab06260cfc16f82e11cca36dc09e81a303a501a60358019172e02e4150800500d234841238e6d039501a6014800500e201ac1518019172e02e423a859702321f645658ad1145e278c5588465071a0202014c0d10052049c0928071003200145cb8bdf00d6035c03486730392074c24280af01121b24390830b065a039c17b40af80d600a45ef82a1172e077c103406980d2253c36740698d9201a4390402980d6001400c80d10542313c2d48125024e168c05781cb03a6089c379859b00521b0c35c84d90d92090a057c0af1565035e09381250c8a335c33940d180e202bc053c0c1067d01ae0358071018213d4275833e80d7006406880a700d6)))) (q (q (ReplayFast.packedGroup 6 0x29402782051abe1bec6e484db1b1212dc5f18333015e016c09e82271d42343c0ca82cf0b89016e0528209040a013c6e484db096e02bc1998d8917c6066c6af8b9d0b823a8402b805b029204dc38e851080b70ccc6c486fb044e016c0a58c9d029d089e2768a0c841330dc28985f309ce004c30e863e840b036c009819b0412081431f4209862a066c02780a51abe362419f8165163e014c02887a50b82019c0e587f50329081635e8ea8814b0294559855283d7144c4fd41238826048a059c3670165076e62a874a837b045463e41b18906066a0d5c4810335061e1f681f482e7321c65b416f96821c12090c595035901a60b78659090211fc03440f393ae06f40d8893c81bb0a040228283032e15441fb40a581e61e3a03fc3691b1606aa013c07f004e037425e8ab317e603d4052846d062601e44cf833f191a2dac0d140a580fe009c559899f004e2acc06e8b97097a2fcc07a80a5087610e405f82970b59029619f8c8d0e1101fe0138ab301ba01fc2338013094e065c5f98501024227dc15380a5050204640b385cb0e9207ac536838905b6268433883ed0d3e10bc20e85991651048601384a704f601fc00980dd097a065c5598bf301ea172c3a4899f03d6237402f83891292271c0b98121053a1c2a090c209019e393c63e81210c5a08620b9c027094e09ec16682cb01ba12f47368bf301ea02fc14e8297019e393c24881e30c8632341f1833e80ff009c06e8ab317e603d42368b590766267c0b982cb059a02fc14b807e82e727dc15380a5050236cc149831e81bb1b340ed40278012009c15d856e804f144c0f580dd0a261d242808013004e03d41138e9d00be08ac1028172804f006c013892a82e70cf450982cb0876061c0b9422b8a260374233822f05b219ac31a8501044e07f400983d904562a2c5758b2d14a108ae27c822a845f03d428082271d3a017c0098513161e28fc4af838919aa19d4319822f040a0d6c544422f8012284c1658284845720942208d76844f144c4cf851301ba1c2206ac37301a907be1c981ee844b0f8c187413f902604fa110c7470759085e2268290842b11646ac420386ae0fea0ffc013177507de26c86b283e3088453541ef829214ba0f4cc9f0c8a31f20dac479036907960a686fa836b06d462d893e82631c5c4d841238d222d4409881230d4907860228a9483bf37e43c541d9808a2eda0bac2a7000a0a920b6c7b7063a1ff2070c49104c203845b3416782ce191c49880151309030e184832c814b24e41564045808a000c0ec804902da0cf41a98b8f0b7a378453d404582da0764061804504f6124c0e682250149011606181d90092004c0b6836b00a2014c050833b0666109c02281750d2e2d341f683ef058a0ee45aa836700de132c18c801300021ad40fd8a4c82eb0ccc19d804902ea0fb467b83b90685030e0ec80490186140466440c383b2012401782cd018633220edce6d1821030e19e80c283b307644cf40c381861b342a341d983b2077c0ed802e83bf004c19e84a714e62eea0edc33d0b190766009816d067a000c1b58501032e014413d8ddd059a028419d8333133e2eec17d858d062e0c5421381a708161de44ca86970e460fbc1b38c4305b628745168a35128219aa0ebc04d0f5237ec3d640298f1629cc403871b005220120e4c73f00b907160158c5516ee195a057c03d015d04ae0958b7282f311b40bc41bb88e615ca0dcc39107d506ce3508be682f3120c0bc41a1891213da0cdc46902f105f6067817d033303143ff4035806a337a0a5c4090515049e242846d02f104560928127029d03d6225844702f1038614c85930d1503760048e631bc211b45f7850f0a2e01fc0a58783052e189203fc5d502f100d663884a68003000c4da857f137e260418b89c1032e070403f899719ee270c4de8001135e148401a823912e500d668e845c800327044c0826b046e0f444b9845d0c5618d401a862f0d8e17e401188970bd213f427d856516fe0374127864f000226f428e86e480ff26d44dd80e1062601fa070c1c1132e15fc4df89af0ace270c6788cfd06ce19ec4dc407f8afe26fc4dd89b5136e26f42b389c319fa14ac0708c9d13720fec6ce406d862e000c08a89c11a8601b462a8313136e12b42bf89bf1302116c0e0899708f600f403f8c5d066606cc17980f507860a1c14789b91b2226ba08ac3170626045457881fb1469045600181c1007a315403f8c5d067a15fc18b80a306660bcc6eb844b08ee33244cf81eb0b7a078414a89d501ce0f0c08a82cd03322be41f987bc833307ec2568455145a28dc291862883271c3c20140bb81762e1a0c3c33907de06440c38bf88323050c590418786622d740c38513178e0c640048de1154a379a0c3c51303b607641f683ef12fe3ac429f874b08da17620bec01313c505ee35f8d4a82f3127c00484a482df38f40048c1a82cf008400d80271239021e0438b6682cb2edc4c641479706061c2e24145961e15a458540d1839634c40e9400b828e32c400584b903c216240a280d106b105166588147028a012426241478a2611a425c8b6b1c3a012410a85ef0e6905160248147062e06e40028145032e0b520a3c5a9028a012425c8cb103c2162400580090a1a0d4409741458972078414f8284825f1abc65840b18162354a062c0c50eb1046e009892b0172) (q (ReplayFast.packedGroup 6 0x349c1b6402999ee0cec18b86ee802b001c0e9400d938e02e40778b4c8017023454d80891039001e003800b09aa005401485150a1a0034018829d00660d444b684b4806700c4003800d0662143428a84d5099e00a400480330526156c4d082f3030100ce0058031053a0a02018c007001a0c540058005099e0c5c198850d067a145419c84d5002a00a4004817504f6016c30e83ed07de17640d680310d5e20740194031808e06543098bb8802b001c28a84d5099e13ac0058005067a00a400480150c0a0a0401881c10ab6038200ac00700160ce400a84eb005209ec14e81371cfd0056003800b067213ac0148b67042205fc0c883ef002900c64a78604801b004c00380290062041c0c48ea90a2a14340c2800d167e1af418b8043007e002c08c8197037a04fa018c0070052070401e8009099e135419c8031002a17641a483ef13520fb2018c0070052070426784d5007a002413d855b1c060d241208174802b016c140400b800e135c0148007067a1454286800b0c3a005418b8031038231fc019c029000e1434004805b07de0fb406f87e1075500c6014800b04f6005418b80070a1a145430e8009020e133c26a831500b60cc406e85d901660fbc02380df0c263aa423b84f900261d740a4400b802a004c00540158672001a005c007067a09ac05740078062001c0148197067e0c5c2c6800b0382323400a827b0066016c009894f16ee0fbc37d81e919620d9c1248950802b00a4005800700620cfc0e08c8d08ea09ac263807f07a6005203fc0290016001c018833f038232340e3858d025e11d40e385da8017001c0188315067e00a400581c308d232340f584d1034606ac6d5801996d6081a005c00700620cfc2c6800b00fe02941e9801880ff00a413d8315062e023c31e808b00b60ed41de83ef0756045406e400b8062382c5918031000e002c13584c7002a0f4c02785f701021be200ac969002a07c427088410e52058c08140158f8e174c3e9400b800e00c419f858d06360c5418b803300fe18f423a85a9001600544df89b3123e02443358dc0802b024c54f8b0d15de257456e8945002a118c1824093812219ac0498dc115aa2a5c5698065096205ea049c96112b62cbc4aa40918bf219dc0488d4b0536255a048cae3128a2a6203fc029039a00c4003833f00eb0c9c0fb828a806300a42c6802f009202840518053062a0c5c01880450a1201d405a854f0eee04441524075832e004c7308950806301240148005062a00c4031c05100a6063c0508e690ba21dda018c715005d001e19d80070b561c54003c3170062001c01981e500c6376403a80cf14ce24840d3407580ea03142ff407582e204a405d823e80c700c43ff400785020cbc03185610062131c00385ef0182168c5d0828c800f00a4559832f00c6039c01882a7055a05ac63780071536348c64f8c9b0121018e01884c707d60cbc18a87db02ae01fc52f80ce806300c403186fa80630cbc01883e3075a357c03a8063055901d60b580c1024a0a0461b86d7192d00c618a8031009e357c3788c2d1796042c1524031862a00a401380310756123c03a408784420b9c25f407586ce065c009880b078e046432640318052065c1fb831507d2080c0f48063186e10ec013843900520324092803104f60a742b181cd0d721bcc0ca859501d100c618a820300c60cbc01482a7050200c43258c6e80630d9c0cb819108ea07340bb8b63100600c41f9816c80c700cc0608063016e0dac5bb8cb1191a1cf2031c4d109b201e40198ab30b4603042f7802905020a9436181a5065e0c54616806302fe0682031c5a3021a030410b81cd0442048464f403389b2053426b8317008a00a413d829f014a0fb41f7833f03ee13b41a783ab193214da014c0290066004c2538a7303be043a014c33900c600cc014406380c6021c0018a710f1601d414184d7133628ac2b840878006143428a84f914e2184403182a909220c5c0b38283050a0fb44d080870a6625c475481ff0d821de2041c03d0e3d01d60d7896280c7016c142403380920cf418b84a703fe004c3bc899504d6024c02280030066046c3d58843036e1ecc4b1815d143a370416080630cd619d433286770c120c5419d86ab00ea28d4434896909620c0c2188e7a806701241358045094e07fc00984c70066020c10884dd17fa0a22019c04904d6011409984a703fe000c08d8013098e2a1c0968495036e1ecc4b18a33143a00cc03183170ef2370433586750bf21824174809509be0a22096c4c7025904ce2538045009209ac2638ddd0c221eac096c79d03e21e02090c00d18fa0882081c70d12d102be099812d02060abc3b1405b80b601146af80a50a26135c26784d50be60c5c286861d015e05a414e8013029607a40a783a50a6205646b18e0f024105663cb88e8829f0f7c53a414b81fa098c27740af8026029426b805b008a17cc286861d062a0c5c26a851309f2357c0d480af01fa0e9463f85311d5211dc0a484bf0eb9052656d8b0512c60852057c3df15fa056415540a5862e02942d5805b1abe029426884d9008a001414f85f11566168c057827b026e1abc6c681cd18fe0eb4277413782ee1942057cab300061e2c14186110f2e06941758432814b1c540278d89002607ac2ed405b80b6135c2d585f10b460af43d2405b8412081419882090336) (ReplayFast.packedGroup 6 0x48c3d44027804e00243104027808a00d400480130002009c3ce87291082056c0268005108a1774624883d066220e43438b8507a60f743068b6f0e0a20ec3548b41008e0aca013c045053a002410d804900a6009c0738169008602b408b899e80a705a40218c97053a283c05684eb0c7203d405f404980861cb2022c8050012011400086fd02c6004c29a8e010d5218340b9404580021c6c1f08045001201343c5404580e6004c04c40358012004c00082bf006a011413580530c760ce43d48733009a012430686630581014e022826b006a0024009800106721ea4399804d0662213c03d8a53000a21aa024c013170a0502022c0350002190401a80090026011419c87a904ea300a01ac0130092174c1e982af006a00240218053000a01642758b97001e1e64215405987a617b45bc84910b0e0f545b7833102dd014e00980490ba610bc3a74049857e00245114035800217ac404842f057e00240098a23055e174c20283d31ac60f7c1988c77109a1cc40eb8cda8013010c02980490bae00d415f8667067a004c38d816105921984327800900ee04d403d8925176a05dc12883311051002601a804300a601242eb82bf0cce004c0b082c90cca183c004809d00961812029c339006a0cf40298aaf0e65014e01a8053155e1f4a029c035057e199c00985b7006a0afc33380530cca19745d1865b0012004c6b183af06623a8c0b082bf032e01b410f8bb1050209345a5405380260b0a028ce1d00c61d72023c97f0ff500d602987ef067201f41b3807f001217cc0218e4309ce13a46728c2b015a065c27c8013010201bc01a80830382011c57a80f701ae31f4042801d00a20fb44bf875d00b102163a5872a810701fc19e8009008633940098107129e033404181c51b6e1cac01c81da810700240218e43020e291c0cb84f919920074041850b13ba2a0a041c01d150217a4518406f801209ec037408180fe20144048759082602040ea80fa8103010c0098b07153a07cc4de407f8012010c72180ad053a273c021899e80fb004c1f78549029d014e0048043002600146158ce50f3e139c19c8053010a033c0cc85e480df01140e9406d89c60b04356866502ee183c0e7804b170901ae70e899c80cf0c540c64063985a11c440f8c8080a7010c15b405195ca2b644ee8afe808b011419e805d0012010c5bb80ad1c86139436e4045867a0174022899b012d011619e805d00120724004819709f2199c0098044806b010c01a804980123012022c9b115820084022404380a2012419e84f9000e000c0cb8009062e07a4009801d00860112028c05100a501665828adb12b6006c57389dd15b5014e28980070e221e2a024c04900060cc40038317008e0d2a028c513002901264cd80070a26072a021c04313ca279c4ee89f0808b2b0c56689dd1581010e0218a33151a2b4a021c04313ba2c1451e838b1885010e2058add036a28c201ac009185601aa008c0070069000630180010026004421b400d9ac6061a000c7ef0002010c0068b8f15c1010e0038001008a11a40214045800e00040e98621000e0124418403f8a821bea018c66703e900be37a8502801b0cec0068317062600c40178317000207e405c80ed138d00be006833b1b7200ba006c03f005a0c5c000800c805f00040178045050900fe01f8051008a000462680d8807f00fc0288053008a0cec1b74053808a00041cb80d880a30c5c0fc80510002074c0008051067a11b40e840518af20ccc000833d0cce05941a985c104ce049c2a94043867a32fa01fc317169900f6079896e806714ec0fa403189960fba014c5f919d5007e2368d1680030004008c33b0d2d000600980110002007c58f800306660cec01480f1067a18fc1f680310faa21444348e010aae1a8c019882c80630cec01480f100220ccc00f8a950c7e0fb40ec85d700022c7c01887d300fa21ac41884c9105613c4100403186660044000801f163e1f3401840339746397c5c1403180520044000883102be1bdc28384c70ad207b200fc001044600460008007133d0006009833b0052000c02980a1014600cc1358045007a00fc1e98001013e0dec57b4001802200cc05180a10006014c199803f0062000401e804906260d9c16f84cb003e13fc0fd821c807f00f40198045067601241b7872a807b000c024801100660cec05180a10b06153c390803d0e5601b402280e48067004419d80290006028405180f10066160c2a787210c7e00f61c88100806703c4105801106660cec0248029000601440298033007a0b8c1f38445021206540fe820d04720dea01ec31306ce0b7c2658443003e13fc10e81fb0e2d00ce078820b020a0cec024802900060144029872b1ac60f7c2f089931ac610cc1b6844b03ba0652008c00300a2014c05080a3002100c653786ec80230ccc02480108053000c02880530142028c0188029006600f41998011863200440378d7307ea163a008c333063201bc6b980110b06100201ec99f006700c4237831500060124014805100a6028405185490cb2349c654852906760ccc03182f50dce03f41f68a4f0e2500c6019803106d6003c0f082811342169c2d0808313420cec70c8a9080630cec01980310a860784078810503f2019c3ec8b7b00b100ce0188541000603c400380a6806316ac1c14029967611cc67e8cf70052))) (q (ReplayFast.packedGroup 6 0x270408e8a3f003e00f423089df15f20e44010838d03762c3a010c003007a28fc230801512be27cc6d3806f157a02f40e6401f801227cc001895f00d22c3c0778b01094e065c22e862b0c6217e430b801502f2007c0348b0f004e27ca00acacf13e6000c076895e800727cc00180151602008458580250ada2b3a012c9f3147e008c1b58a89000600545808021161600940228ae9032e2e04014862a804b000c0cb80248043065c01b8a3f14ba2b7a00ac015006e008200ac003032e27cc5858a3f0046005433a8633170100564f98a3f0006065c00a804500d633dc587845d0c5618c42fc86170076009e5748a8916fe0ebc0dc89c1160e282457c40259652015456f4021800628fc0cb8019951a2b7a00acadf13e600945ba8b0f00d22c2c23e82d88013009c00482830af2010c0fc400d80a600ac5aa807a8017002c197800080170034644800100862acc00c804300161bec0608011808601ca005c315001610e40068c9d0022168c26c84d1183211441b1859b0086030418b84c7002a015c11f83ab00c500560218007098e073c0df8058802300346b78020801b00040088069000e0034001803903a50046000800705a2005400880430016000421d802f186e0ab400983170016001c1f583af16f61f6400388310972017c09486d7007e1412017c0430002030403940158002010c263849313f605340608013100e012428186d10c1e00543ab87f102aa026a00ac161005d004618b8001001a000c0cb8061062a001c00880130cce01f406340118086053403e86fb010d003600580010872010c21d8007173a004400a807f14460032008c0430021008600382228017002c0218ab2801700c400580190001002e2d5800b000e32a42948317062a004c33385e68017002c0108249089a2d240cd8031800e1e92010c043000e008403081e68043001c030878e8033001c168400d94e62592005c001000e003473984d10d86002c09d859f04cd003600086b70017357c0038317062a0cbc0cf848f074a0da41a080328003003402189fb00160004021800d186e0ca402040018016003402180010032016c2fb80070396010c531804f129a023200cc00d062e002c003800103962ab400c807d0c6e010c38a4019800e074c000c00b001a010c37d8c37000e013418b80190002022c4a68a1b00ce039c0278003155a1c441f783ab022a008200cc00701b600340058a870c220c5400380030032008601a87ac80331844009807719ea0ed42bc877b12a62b2c0eb80468017003402186fb186e001c010804d0112004c00c800b0102020c2e1804f17660f4c00187110fa1002e0038143027a002c380800300e10066021804d000e072c00c843300a2016c01840518086013400381cb003200840cb8013062e26941f683ef1536331404085c317660172010c3170086004c026808906360c540288b05137a2bb45738adb00ca116401082d90cd617e433b8d4b128a0c044ad8a9d0956014c0f14051801a0c54021804d0112001c089875d00a20d9c1f8807500061c444c14075832e01e4009801d0ef20b5c621866b146a1d1450e4019811200340218c37011d003602184d1001a066c0d581b10b5e121400080190101017633380c6801b010c02680750112001c02e81cb09a213642d185a90b36003404081a5028604f42fa400d800e01740e585a900ea010c02684d9001a02945ce813b04520fb2006c043009a022426c80070cce024415a800c8123199c114800c80eb010c026800700ba01d40e5405d8086129c009800500ba01b44df405d8086201c24b8043094e004c002800700ba16ac098408f800e34a4033408d800e072c68a80070396051c145408989ea023c53440858a7a04aa041c45109da030a01bc06b006e062a000c001043102060008a0c80ff00040ef407d800207a203dc00103b501e600080d080ef00040a9407380021cf2037c001142901b6000864c80d700046db406380021f6a030c001129d01760008a1880b300043d04057800231fa029c00116ed0136000833e8093000438d404780021c1a01fc0010dc500e6000804900ae00e402e804d038200fc6af804708e601e41d14049809a00ac023c00103d2000402e803f1abe011c0248053087a170402c8a9b05590166000805d01d60a0422481930af636cc15640539abe05ac15640498002017401f80471abe17bc21e8139027a000402e81c104260014003800f00d60c62023cd5f0b9a170c21e8c1302760a042bd800f055900fe67b803f0632014c023859d009200045bb832319c60b9c1554047807e33dc18c8439007e01a42fd8053009200045bb805d00b2372c02381c1041e163c1b240478872082c1688967030601841f185630922011c2c982a680c309bc0fc4059807e2912029c04d000201740e08049007e33dc4a78b7700a60c641f58439029a0164116804680b3338c6b88a5a80a705342a1800100ba150402681c1007e10e467b8b770502003c2d0805306322f644cf4053800a112c2af84c109e6032a026c2d1007e199c0fc404980020e4c034805d0092072c030800f029a296a024c001129e0e4c413843b03de034c1db836b1a620b44173854900020174007857b0fb205f201fc069000e082c0218d05007e0f5c654404789760cbc188404580023152013c339004d00d600087070e9a) (q (ReplayFast.packedGroup 4 0xbe4400400f800e00140678199002625ca006c007002626ec1f78005002200342a08b6901c60e4c2a0854306ce001c0098001000626f44b9801d136626e416e80a90cd6192434785a7001e16844d78523047634fc13989b7003626c2006c01106ce001c00080050b2e004c5ef89bd138600542a883911302271c4dc83ed002e035400687b2802b001c0008005063200541838e0d1009004600380131375001e002806c8003000400382d1000a0cbc008401b933e29145ec8bc716a622aa004c009100d006600480f8802f0024011873b0f850056004804c800700544af807d0005005600a8acf002e012c01e8003028a31a400c8a3e802b005c585801b161e000c00f802d138228fc025803d133e2f2457c831315e22c1c1f98015157a02c46338085039a1e9a00dc01b003f28fc56f8017009600f4546401b98d2000a00bc01715be006c0348a3f161e365433a86331a36065c03f40178012124c403800316b22c0423685030d96193c71c8af914fa0d9c253812702f2065c5448ae90cf61a341d8401586e6347c0558cfb0c55000e0048015002e2c2c51f801f00d22c3c56f800312be27cc5018197033a2a2407786db03662af200bc0030926281c51f801f08fa000c56f89f31d0a19d4319895f002e2e0200fc9f30006257c0778b01160e) (ReplayFast.packedGroup 2 0x2c00980030032004c0008005000e00341e9800f002217bc7398d5f127205443f7853904ee0be416086650c4620043f783d31ce6054411280090eb20124401823301fe03bc08f40118d2e00360008005001a003c00883e30026053436287ef0a72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22840 : (runProg 6 (evenMask 217) (s22840,get4 s22840 0) p22840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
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
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h70 h76 h82 h88 h90 h94 h100 h102 h104 h110 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u60 := (R (R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100) u124 124)
  have good : Claims4 f s22840 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1154,(R Z7133 u110 110),Z1154,Z1154⟩,Z2347,Z3328⟩,⟨⟨(R u79 Z331 79),Z5853,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z7310 u88 88),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u113 Z2622 113),Z3663⟩,⟨⟨(R u15 Z630 15),Z6571,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7559 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R Z2880 u40 40),Z4769⟩,⟨⟨Z949,(R (R (R Z6903 u70 70) u82 82) u88 88),Z949,Z949⟩,Z2149,(R u63 Z3140 63),(R (R Z5212 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5581 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1191,(R Z7192 u82 82),Z1191,Z1191⟩,(R u63 (R u15 Z2417 15) 63),Z3452⟩,⟨⟨(R u104 Z386 104),(R Z6063 u70 70),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u94 Z1536 94),(R Z7409 u88 88),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R Z2695 u124 124),Z3756⟩,⟨⟨(R Z694 u30 30),(R Z6719 u70 70),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 Z2004 104),Z7686,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u49 Z2921 49),(R (R Z4821 u26 26) u90 90)⟩,⟨⟨Z975,(R Z6934 u70 70),Z975,Z975⟩,Z2178,(R u94 Z3210 94),(R (R Z5269 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5713 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,(R (R Z7214 u82 82) u88 88),Z1274,Z1274⟩,(R u49 Z2518 49),Z3538⟩,⟨⟨Z459,Z6151,Z459,Z459⟩,⟨(R Z1627 u30 30),(R Z7502 u88 88),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u113 Z2744 113),Z3799⟩,⟨⟨(R u79 Z747 79),Z6767,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2083,Z2997,Z4890⟩,⟨⟨Z1004,(R (R Z6957 u70 70) u88 88),Z1004,Z1004⟩,Z2229,(R u127 Z3249 127),(R (R Z5428 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z5775 u36 36) u100 100),Z194,Z194⟩,⟨Z1388,(R Z7260 u82 82),Z1388,Z1388⟩,(R u49 Z2548 49),Z3616⟩,⟨⟨(R u79 Z551 79),Z6302,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1756 102),(R Z7530 u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u63 Z2815 63),Z3863⟩,⟨⟨(R u15 Z766 15),(R Z6805 u88 88),(R u15 Z766 15),(R u15 Z766 15)⟩,(R Z2133 u97 97),(R u127 Z3063 127),(R (R Z5112 u26 26) u90 90)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z7082 u88 88),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u60 (R u12 Z2261 12) 60),(R u63 (R u60 Z3269 60) 63),(R (R Z5517 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1171,Z7162,Z1171,Z1171⟩,Z2354,Z3380⟩,⟨⟨(R u79 Z341 79),Z5959,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1468 u30 30),(R Z7318 u88 88),(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R u113 Z2633 113),Z3670⟩,⟨⟨(R u79 Z647 79),Z6611,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1900 102),(R (R Z7563 u88 88) u110 110),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2885 u40 40),Z4780⟩,⟨⟨Z953,(R (R Z6909 u70 70) u82 82),Z953,Z953⟩,Z2153,(R u127 Z3154 127),(R (R Z5224 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5609 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1195 22),(R Z7200 u82 82),(R u22 Z1195 22),(R u22 Z1195 22)⟩,(R u127 (R u79 Z2443 79) 127),Z3465⟩,⟨⟨(R u1 Z415 1),(R Z6083 u70 70),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z7433,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R (R Z2699 u100 100) u124 124),Z3761⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z6748 u82 82),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u104 Z2010 104),(R Z7759 u110 110),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u113 Z2946 113),(R (R Z4849 u36 36) u100 100)⟩,⟨⟨Z979,(R Z6943 u70 70),Z979,Z979⟩,(R Z2185 u110 110),(R u94 Z3218 94),(R (R Z5273 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z5761 u36 36) u100 100),Z139,Z139⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z7225 u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 Z2527 113),Z3553⟩,⟨⟨Z492,(R Z6174 u82 82),Z492,Z492⟩,⟨Z1631,(R Z7507 u88 88),Z1631,Z1631⟩,(R u22 Z2768 22),Z3826⟩,⟨⟨(R u79 Z751 79),(R Z6779 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2108 u33 33),(R (R Z3014 u90 90) u124 124),Z5058⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z6979 u70 70),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,Z2236,(R u127 Z3254 127),Z5460⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5783 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1393,(R Z7281 u82 82),Z1393,Z1393⟩,(R u113 Z2568 113),Z3620⟩,⟨⟨(R Z562 u76 76),(R Z6384 u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z7537 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u127 Z2840 127),Z3874⟩,⟨⟨(R u79 Z787 79),Z6875,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2137,(R u60 Z3086 60),(R (R Z5151 u36 36) u100 100)⟩,⟨⟨(R u22 Z1077 22),(R Z7087 u88 88),(R u22 Z1077 22),(R u22 Z1077 22)⟩,(R (R Z2291 u76 76) u124 124),(R u63 Z3273 63),(R (R Z5525 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5563 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1179 u88 88),(R Z7173 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2361,Z3399⟩,⟨⟨Z349,(R (R Z6035 u70 70) u82 82),Z349,Z349⟩,⟨(R u94 Z1479 94),Z7395,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2645,Z3699⟩,⟨⟨(R u79 Z658 79),(R Z6659 u110 110),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1923 u97 97),Z7647,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2896,(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R Z966 u81 81),(R (R Z6914 u70 70) u82 82),(R Z966 u81 81),(R Z966 u81 81)⟩,Z2164,(R u127 Z3165 127),(R (R Z5230 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5647,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,(R (R Z7205 u82 82) u88 88),Z1201,Z1201⟩,Z2466,Z3495⟩,⟨⟨(R u65 Z440 65),(R Z6095 u70 70),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7489 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2719 49),Z3765⟩,⟨⟨(R u15 Z732 15),(R Z6754 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z7767,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u113 Z2955 113),(R (R Z4863 u36 36) u100 100)⟩,⟨⟨Z983,(R (R Z6947 u70 70) u88 88),Z983,Z983⟩,Z2191,(R u63 Z3234 63),(R (R Z5418 u26 26) u90 90)⟩⟩,⟨⟨⟨Z173,(R (R Z5765 u36 36) u100 100),Z173,Z173⟩,⟨Z1366,(R Z7236 u82 82),Z1366,Z1366⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3578⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6195 u82 82),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1657 u88 88),(R Z7511 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u102 Z2787 102),Z3831⟩,⟨⟨Z758,(R Z6793 u88 88),Z758,Z758⟩,Z2113,Z3018,(R (R Z5092 u36 36) u100 100)⟩,⟨⟨(R Z1021 u88 88),(R Z7007 u70 70),(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2241,(R u127 Z3260 127),(R (R Z5468 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5823,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u12 Z1402 12),(R Z7286 u82 82),(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R u113 Z2573 113),Z3637⟩,⟨⟨(R u12 Z581 12),(R Z6399 u88 88),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7544 u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u127 Z2849 127),Z3881⟩,⟨⟨(R u79 Z794 79),(R (R Z6884 u70 70) u82 82),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2141,(R u60 Z3096 60),Z5173⟩,⟨⟨(R u22 Z1083 22),(R Z7092 u88 88),(R u22 Z1083 22),(R u22 Z1083 22)⟩,Z2295,(R u127 Z3294 127),(R (R Z5534 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5569 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1184 22),(R Z7185 u82 82),(R u22 Z1184 22),(R u22 Z1184 22)⟩,(R Z2370 u38 38),Z3420⟩,⟨⟨(R Z376 u40 40),(R (R Z6046 u70 70) u88 88),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1491,(R Z7402 u88 88),Z1491,Z1491⟩,(R Z2670 u36 36),Z3719⟩,⟨⟨Z671,(R Z6695 u110 110),Z671,Z671⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z7679,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,(R Z2907 u88 88),(R (R Z4815 u26 26) u90 90)⟩,⟨⟨Z971,(R Z6920 u70 70),Z971,Z971⟩,Z2171,Z3194,(R (R Z5237 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5709 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R (R Z7210 u82 82) u88 88),Z1254,Z1254⟩,(R u104 Z2497 104),Z3501⟩,⟨⟨(R u65 Z449 65),Z6131,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7497 u88 88) u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2733 113),Z3773⟩,⟨⟨(R u79 Z742 79),(R (R Z6760 u82 82) u110 110),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z7836,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,Z2965,Z4878⟩,⟨⟨Z987,(R (R Z6953 u70 70) u88 88),Z987,Z987⟩,Z2219,(R u63 Z3244 63),(R (R Z5423 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5770 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1375,(R (R Z7253 u82 82) u110 110),Z1375,Z1375⟩,(R u49 Z2544 49),Z3596⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6246,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z7526 u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u102 Z2796 102),Z3854⟩,⟨⟨(R u15 Z762 15),(R Z6801 u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2125,(R u127 Z3056 127),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z1063,(R Z7036 u70 70),Z1063,Z1063⟩,(R u60 (R u12 Z2252 12) 60),(R u63 (R u60 Z3265 60) 63),(R (R Z5510 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5834,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u60 (R u12 Z1414 12) 60),(R Z7290 u82 82),(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩,(R u49 Z2597 49),Z3644⟩,⟨⟨(R u12 Z591 12),Z6547,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R Z1817 u97 97),(R Z7555 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2859,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨Z935,(R Z6895 u70 70),Z935,Z935⟩,Z2145,(R u63 Z3127 63),Z5186⟩,⟨⟨(R u22 Z1092 22),(R Z7114 u110 110),(R u22 Z1092 22),(R u22 Z1092 22)⟩,(R Z2342 u110 110),Z3318,(R (R Z5539 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1155,Z7136,Z1155,Z1155⟩,Z2349,Z3351⟩,⟨⟨(R u79 Z334 79),Z5857,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z7311 u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R u113 Z2623 113),Z3665⟩,⟨⟨(R u15 Z634 15),(R Z6587 u110 110),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7560 u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R Z2882 u40 40),(R (R Z4770 u26 26) u90 90)⟩,⟨⟨Z950,(R (R Z6905 u70 70) u82 82),Z950,Z950⟩,Z2150,(R u127 Z3151 127),Z5219⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5585 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1192,(R Z7193 u82 82),Z1192,Z1192⟩,(R u63 (R u15 Z2420 15) 63),Z3456⟩,⟨⟨(R u104 Z397 104),(R Z6067 u70 70),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u94 Z1542 94),(R Z7410 u88 88),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R Z2696 u100 100),Z3758⟩,⟨⟨(R Z695 u30 30),(R Z6721 u70 70),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z2006 104),Z7754,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u49 Z2932 49),(R (R Z4822 u26 26) u90 90)⟩,⟨⟨Z976,(R Z6936 u70 70),Z976,Z976⟩,Z2182,(R u94 Z3212 94),(R (R Z5270 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5714 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1277,(R Z7217 u82 82),Z1277,Z1277⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3542⟩,⟨⟨(R u12 Z460 12),(R Z6155 u110 110),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1628 u30 30),(R Z7503 u88 88),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u113 Z2745 113),Z3800⟩,⟨⟨(R u79 Z748 79),Z6774,(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2104 u33 33),Z3008,Z4894⟩,⟨⟨Z1005,(R (R Z6958 u70 70) u88 88),Z1005,Z1005⟩,Z2230,(R u127 Z3250 127),(R (R Z5430 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5776 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1389,(R Z7263 u82 82),Z1389,Z1389⟩,(R u49 Z2549 49),Z3617⟩,⟨⟨(R u79 Z555 79),Z6319,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z7531 u88 88),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u63 Z2826 63),Z3864⟩,⟨⟨(R u15 Z767 15),Z6824,(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2134 u97 97),(R Z3068 u124 124),(R (R Z5138 u36 36) u100 100)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z7083 u88 88),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z2269,(R u63 (R u60 Z3270 60) 63),(R (R Z5518 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5559 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1174,(R Z7163 u110 110),Z1174,Z1174⟩,Z2355,Z3392⟩,⟨⟨(R u79 Z343 79),Z5991,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1470 u30 30),(R Z7319 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u113 Z2634 113),Z3684⟩,⟨⟨(R u79 Z648 79),(R Z6615 u110 110),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1901 102),(R Z7564 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2886,Z4781⟩,⟨⟨Z961,(R (R Z6911 u70 70) u82 82),Z961,Z961⟩,Z2154,(R u127 Z3162 127),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5613 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1196 22),(R Z7201 u82 82),(R u22 Z1196 22),(R u22 Z1196 22)⟩,(R u127 (R u79 Z2446 79) 127),Z3488⟩,⟨⟨(R u1 Z426 1),(R Z6084 u70 70),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z7459,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,Z2700,Z3762⟩,⟨⟨(R u15 Z728 15),(R (R Z6750 u82 82) u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2013 104),Z7762,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u113 Z2947 113),Z4855⟩,⟨⟨Z980,(R Z6944 u70 70),Z980,Z980⟩,(R Z2187 u110 110),(R u94 Z3221 94),(R (R Z5274 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5762 u36 36) u100 100),Z141,Z141⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z7228 u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u113 Z2530 113),Z3561⟩,⟨⟨Z503,(R (R Z6178 u82 82) u88 88),Z503,Z503⟩,⟨(R u94 Z1644 94),(R (R Z7508 u88 88) u110 110),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R Z2774 u38 38),Z3828⟩,⟨⟨(R u79 Z752 79),Z6783,(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z2109 u33 33),(R (R Z3015 u90 90) u124 124),(R (R Z5059 u26 26) u90 90)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z6980 u70 70),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,Z2237,(R u127 Z3256 127),Z5461⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5785 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,(R Z7282 u82 82),Z1394,Z1394⟩,(R u113 Z2569 113),Z3632⟩,⟨⟨(R u12 Z569 12),(R (R Z6387 u88 88) u110 110),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7538 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u127 Z2841 127),Z3875⟩,⟨⟨(R u79 Z788 79),Z6877,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2138,(R u60 Z3087 60),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨(R u22 Z1079 22),(R Z7089 u88 88),(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R (R (R Z2292 u76 76) u100 100) u124 124),(R u63 Z3274 63),(R (R Z5528 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5565 u26 26) u90 90),Z35,Z35⟩,⟨(R Z1180 u88 88),(R (R Z7174 u82 82) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2364,Z3412⟩,⟨⟨Z353,(R Z6042 u70 70),Z353,Z353⟩,⟨(R u94 Z1480 94),(R Z7398 u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,Z2647,Z3701⟩,⟨⟨(R u79 Z659 79),Z6667,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7648 u110 110),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u104 Z2897 104),Z4810⟩,⟨⟨(R Z967 u81 81),(R (R Z6915 u70 70) u82 82),(R Z967 u81 81),(R Z967 u81 81)⟩,Z2165,(R u127 Z3166 127),(R (R Z5231 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5653 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1202,(R (R Z7206 u82 82) u88 88),Z1202,Z1202⟩,Z2477,Z3496⟩,⟨⟨(R u65 Z441 65),(R Z6103 u82 82),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7491 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2727 113),Z3767⟩,⟨⟨(R u15 Z734 15),(R Z6756 u82 82),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z7768,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u113 Z2956 113),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨Z984,(R (R Z6949 u70 70) u88 88),Z984,Z984⟩,Z2212,(R u63 Z3235 63),(R (R Z5419 u26 26) u90 90)⟩⟩,⟨⟨⟨Z179,(R (R Z5767 u36 36) u100 100),Z179,Z179⟩,⟨Z1369,(R Z7237 u82 82),Z1369,Z1369⟩,Z2541,Z3589⟩,⟨⟨(R Z510 u90 90),(R Z6203 u82 82),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1712,(R Z7522 u88 88),Z1712,Z1712⟩,Z2790,Z3832⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6794 u88 88),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,Z2115,(R u63 (R u60 Z3024 60) 63),Z5099⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z7029 u70 70),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,Z2242,(R u127 Z3261 127),(R (R Z5469 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u22 Z261 22),Z5824,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u60 (R u12 Z1404 12) 60),(R (R Z7287 u82 82) u110 110),(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,(R u113 Z2575 113),Z3639⟩,⟨⟨(R u12 Z585 12),Z6463,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7552 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u127 Z2850 127),Z3883⟩,⟨⟨(R Z810 u76 76),(R (R Z6887 u70 70) u88 88),(R Z810 u76 76),(R Z810 u76 76)⟩,Z2142,Z3124,Z5174⟩,⟨⟨(R u22 Z1086 22),(R Z7093 u88 88),(R u22 Z1086 22),(R u22 Z1086 22)⟩,Z2300,(R u127 Z3299 127),(R (R Z5535 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5571 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1185 22),(R Z7186 u82 82),(R u22 Z1185 22),(R u22 Z1185 22)⟩,(R Z2372 u38 38),Z3432⟩,⟨⟨(R Z377 u40 40),(R (R Z6047 u70 70) u88 88),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1499,(R Z7406 u88 88),Z1499,Z1499⟩,Z2680,Z3742⟩,⟨⟨Z686,(R Z6713 u70 70),Z686,Z686⟩,⟨Z1977,Z7680,Z1977,Z1977⟩,Z2912,(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z972,(R Z6929 u70 70),Z972,Z972⟩,Z2172,(R Z3200 u30 30),(R (R Z5248 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5710 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R (R Z7211 u82 82) u88 88) u110 110),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u104 Z2498 104),Z3505⟩,⟨⟨(R u65 Z450 65),Z6135,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7498 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2738 113),Z3774⟩,⟨⟨(R u79 Z743 79),(R Z6761 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z7839 u110 110),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u60 Z2976 60),Z4884⟩,⟨⟨Z988,(R (R Z6954 u70 70) u88 88),Z988,Z988⟩,Z2223,(R u63 Z3245 63),(R (R Z5424 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5771 u36 36) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1376,(R Z7254 u82 82),Z1376,Z1376⟩,(R u49 Z2545 49),Z3613⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6255,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z7527 u88 88) u110 110),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R Z2801 u86 86),Z3858⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z6802 u88 88) u110 110),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,Z2128,(R u127 Z3057 127),(R (R Z5108 u26 26) u90 90)⟩,⟨⟨Z1064,(R (R Z7039 u82 82) u88 88),Z1064,Z1064⟩,(R u60 Z2254 60),(R u63 Z3266 63),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5843,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1425,(R Z7291 u82 82),Z1425,Z1425⟩,(R u49 Z2598 49),Z3647⟩,⟨⟨(R u15 Z619 15),(R Z6555 u110 110),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1885,(R Z7556 u88 88),Z1885,Z1885⟩,Z2860,Z4757⟩,⟨⟨(R Z940 u17 17),(R Z6899 u70 70),(R Z940 u17 17),(R Z940 u17 17)⟩,Z2146,(R u63 Z3128 63),Z5189⟩,⟨⟨(R u22 Z1095 22),Z7117,(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R Z2343 u110 110),Z3320,(R (R Z5541 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,Z7158,Z1167,Z1167⟩,Z2351,Z3352⟩,⟨⟨(R u79 Z335 79),Z5865,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z7315 u88 88),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,(R u113 Z2624 113),Z3666⟩,⟨⟨(R u79 Z645 79),Z6595,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1897 u33 33),(R (R Z7561 u88 88) u110 110),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R Z2883 u40 40),Z4773⟩,⟨⟨Z951,(R (R Z6907 u70 70) u82 82),Z951,Z951⟩,Z2151,(R u127 Z3152 127),(R (R Z5222 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5598 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1193 22),(R Z7197 u82 82),(R u22 Z1193 22),(R u22 Z1193 22)⟩,(R u63 (R u15 Z2421 15) 63),Z3458⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z6071 u70 70),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z7424,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,(R (R Z2697 u100 100) u124 124),Z3759⟩,⟨⟨(R u94 Z703 94),(R Z6729 u70 70),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 Z2007 104),(R Z7755 u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u113 Z2940 113),(R (R Z4825 u26 26) u90 90)⟩,⟨⟨Z977,(R Z6937 u70 70),Z977,Z977⟩,(R Z2183 u110 110),Z3214,(R (R Z5271 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5716 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7218 u82 82),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2525 113),Z3545⟩,⟨⟨(R u12 Z472 12),Z6159,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1629 u30 30),(R Z7504 u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2750,Z3813⟩,⟨⟨(R u79 Z749 79),Z6776,(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z2105 u33 33),(R Z3012 u124 124),Z4897⟩,⟨⟨Z1006,(R Z6972 u70 70),Z1006,Z1006⟩,Z2231,(R u127 Z3252 127),(R (R Z5433 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5779 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1390,(R Z7270 u82 82),Z1390,Z1390⟩,(R u49 Z2550 49),Z3618⟩,⟨⟨(R u79 Z556 79),(R Z6354 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z7534 u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u127 Z2834 127),Z3866⟩,⟨⟨(R u15 Z768 15),Z6826,(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z2135 u97 97),(R u60 Z3073 60),(R (R Z5149 u36 36) u100 100)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z7085 u88 88),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R (R Z2289 u100 100) u124 124),(R u63 (R u60 Z3271 60) 63),(R (R Z5520 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5561 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1176 u88 88),Z7166,(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2358,Z3395⟩,⟨⟨(R u79 Z344 79),Z5999,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1471 u30 30),Z7338,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u113 Z2635 113),Z3686⟩,⟨⟨(R u79 Z656 79),Z6619,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1906 102),(R Z7565 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u104 Z2888 104),(R (R Z4799 u26 26) u90 90)⟩,⟨⟨(R Z964 u81 81),(R (R Z6912 u70 70) u82 82),(R Z964 u81 81),(R Z964 u81 81)⟩,Z2155,(R u127 Z3163 127),(R (R Z5228 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5614 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1197 22),(R (R Z7202 u82 82) u88 88),(R u22 Z1197 22),(R u22 Z1197 22)⟩,(R u127 (R u79 Z2447 79) 127),Z3489⟩,⟨⟨(R u65 Z434 65),(R (R Z6087 u70 70) u110 110),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z7481,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,(R u49 Z2706 49),Z3763⟩,⟨⟨(R u15 Z730 15),(R Z6751 u82 82),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2029,(R Z7765 u110 110),Z2029,Z2029⟩,(R u113 Z2952 113),Z4856⟩,⟨⟨Z981,(R Z6945 u70 70),Z981,Z981⟩,(R Z2188 u110 110),(R Z3224 u110 110),(R (R Z5276 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5763 u36 36) u100 100),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1341,(R Z7233 u82 82),Z1341,Z1341⟩,(R u113 Z2531 113),Z3572⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z6179 u82 82) u88 88),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 Z1645 94),(R Z7509 u88 88),(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2781,Z3829⟩,⟨⟨(R u79 Z754 79),(R Z6789 u110 110),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2110,(R Z3016 u90 90),(R (R Z5063 u36 36) u100 100)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z6981 u70 70),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2238,(R u127 Z3257 127),(R (R Z5465 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5818,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u12 Z1400 12),(R Z7284 u82 82),(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u113 Z2570 113),Z3633⟩,⟨⟨(R u12 Z579 12),(R Z6394 u88 88),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1791 u33 33),(R (R Z7542 u88 88) u110 110),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u127 Z2846 127),Z3879⟩,⟨⟨(R u79 Z792 79),(R Z6878 u110 110),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2139,(R u60 Z3091 60),(R (R Z5156 u36 36) u100 100)⟩,⟨⟨(R u22 Z1080 22),(R Z7090 u88 88),(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R (R (R Z2293 u76 76) u100 100) u124 124),(R u127 Z3292 127),(R (R Z5529 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5567 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,(R Z7176 u82 82),Z1181,Z1181⟩,Z2367,Z3417⟩,⟨⟨Z364,(R Z6043 u70 70),Z364,Z364⟩,⟨(R u94 Z1481 94),(R Z7399 u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2654,Z3703⟩,⟨⟨(R u79 Z660 79),(R Z6675 u110 110),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z7651,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u104 Z2899 104),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R Z969 u81 81),(R (R Z6916 u70 70) u82 82),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2166,Z3175,(R (R Z5232 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5665 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1207,(R (R Z7207 u82 82) u88 88),Z1207,Z1207⟩,(R Z2478 u40 40),Z3498⟩,⟨⟨(R u65 Z446 65),Z6107,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7495 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2731 113),Z3769⟩,⟨⟨(R u15 Z735 15),(R Z6758 u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2065 104),Z7790,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u113 Z2958 113),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨Z985,(R (R Z6950 u70 70) u88 88),Z985,Z985⟩,Z2217,(R u63 Z3239 63),(R (R Z5420 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5768 u36 36) u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1370,(R Z7249 u82 82),Z1370,Z1370⟩,(R u49 Z2542 49),Z3591⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6216 u82 82),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z7523 u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R u102 Z2791 102),Z3847⟩,⟨⟨(R u15 Z760 15),(R Z6796 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2116,(R u63 (R u60 Z3025 60) 63),(R (R Z5102 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z7030 u70 70),Z1023,Z1023⟩,(R u60 Z2248 60),(R u127 Z3263 127),(R (R Z5470 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5828,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u12 Z1411 12),(R (R Z7288 u82 82) u110 110),(R u12 Z1411 12),(R u12 Z1411 12)⟩,(R Z2593 u82 82),Z3641⟩,⟨⟨(R u12 Z588 12),Z6535,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z7553 u88 88) u110 110),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u127 Z2852 127),Z3885⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R Z6891 u70 70),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,Z2143,(R u63 Z3125 63),Z5177⟩,⟨⟨(R u22 Z1088 22),(R Z7094 u88 88),(R u22 Z1088 22),(R u22 Z1088 22)⟩,Z2338,(R u127 Z3300 127),(R (R Z5537 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5578 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1186 22),(R (R Z7188 u82 82) u88 88),(R u22 Z1186 22),(R u22 Z1186 22)⟩,(R Z2374 u38 38),Z3434⟩,⟨⟨(R Z378 u40 40),(R Z6051 u70 70),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u94 Z1529 94),(R (R Z7407 u88 88) u110 110),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2686,Z3745⟩,⟨⟨Z689,(R (R Z6714 u70 70) u82 82),Z689,Z689⟩,⟨(R Z2001 u40 40),Z7681,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u49 Z2917 49),(R (R Z4818 u26 26) u90 90)⟩,⟨⟨Z973,(R Z6930 u70 70),Z973,Z973⟩,Z2176,(R Z3201 u30 30),(R (R Z5258 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5711 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z7212 u82 82) u88 88),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R Z2503 u110 110),Z3506⟩,⟨⟨(R u65 Z452 65),Z6139,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7499 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2739 113),Z3793⟩,⟨⟨(R u79 Z744 79),(R Z6762 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z7845 u110 110),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u60 Z2977 60),Z4885⟩,⟨⟨Z989,(R (R (R Z6955 u70 70) u88 88) u110 110),Z989,Z989⟩,Z2224,(R u63 Z3247 63),(R (R Z5426 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5773 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1382,(R Z7255 u82 82),Z1382,Z1382⟩,(R u49 Z2546 49),Z3614⟩,⟨⟨(R u15 Z531 15),(R Z6294 u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z7528 u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,Z2806,Z3860⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z6803 u88 88),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,(R Z2130 u97 97),(R u127 Z3061 127),(R (R Z5110 u26 26) u90 90)⟩,⟨⟨Z1065,(R Z7051 u82 82),Z1065,Z1065⟩,(R u12 Z2255 12),(R u63 Z3267 63),(R (R Z5514 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5846,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z7292 u82 82),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u49 Z2610 49),Z3649⟩,⟨⟨(R u15 Z621 15),Z6559,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z7557 u88 88) u110 110),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,Z2870,(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R Z941 u17 17),(R (R Z6901 u70 70) u82 82),(R Z941 u17 17),(R Z941 u17 17)⟩,Z2147,(R u63 Z3137 63),(R (R Z5208 u26 26) u90 90)⟩,⟨⟨Z1129,Z7131,Z1129,Z1129⟩,(R Z2344 u110 110),Z3324,(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1168,(R Z7159 u110 110),Z1168,Z1168⟩,Z2352,Z3357⟩,⟨⟨(R u79 Z340 79),(R Z5955 u70 70),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z7317 u88 88),Z1447,Z1447⟩,(R u113 Z2632 113),Z3668⟩,⟨⟨(R u79 Z646 79),Z6607,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1899 102),(R (R Z7562 u88 88) u110 110),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2884 u40 40),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z952,(R (R Z6908 u70 70) u82 82),Z952,Z952⟩,Z2152,(R u127 Z3153 127),(R (R Z5223 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5605,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1194 22),(R Z7199 u82 82),(R u22 Z1194 22),(R u22 Z1194 22)⟩,(R u127 (R u79 Z2437 79) 127),Z3460⟩,⟨⟨(R u1 Z414 1),(R Z6079 u70 70),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z7432,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,(R (R Z2698 u100 100) u124 124),Z3760⟩,⟨⟨(R u94 Z709 94),(R Z6731 u82 82),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 Z2009 104),Z7758,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u113 Z2943 113),Z4827⟩,⟨⟨Z978,(R Z6941 u70 70),Z978,Z978⟩,(R Z2184 u110 110),(R u94 Z3216 94),(R (R Z5272 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5727,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z7224 u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2526 113),Z3547⟩,⟨⟨(R Z484 u26 26),Z6163,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1630 u30 30),(R Z7506 u88 88),(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2753,Z3823⟩,⟨⟨(R u79 Z750 79),Z6777,(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2107 u33 33),(R (R Z3013 u90 90) u124 124),Z4900⟩,⟨⟨Z1016,(R Z6977 u70 70),Z1016,Z1016⟩,Z2235,(R u127 Z3253 127),(R (R Z5454 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5782 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1392,(R (R Z7279 u82 82) u110 110),Z1392,Z1392⟩,(R u49 Z2551 49),Z3619⟩,⟨⟨(R u79 Z557 79),(R Z6363 u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z7535 u88 88) u110 110),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u127 Z2837 127),Z3868⟩,⟨⟨(R u79 Z786 79),Z6845,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2136,(R u60 Z3085 60),(R (R Z5150 u36 36) u100 100)⟩,⟨⟨(R Z1075 u81 81),(R Z7086 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R (R Z2290 u76 76) u100 100),(R u63 Z3272 63),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5562 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1177 u88 88),(R Z7169 u110 110),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2360,Z3397⟩,⟨⟨(R u79 Z346 79),(R Z6031 u70 70),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1478 94),Z7340,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u113 Z2636 113),Z3697⟩,⟨⟨(R u79 Z657 79),Z6623,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1911,(R Z7566 u88 88),Z1911,Z1911⟩,(R u104 Z2891 104),Z4802⟩,⟨⟨(R Z965 u81 81),(R (R (R Z6913 u70 70) u82 82) u110 110),(R Z965 u81 81),(R Z965 u81 81)⟩,Z2156,(R u127 Z3164 127),(R (R Z5229 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z5627,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u22 Z1198 22),(R (R Z7203 u82 82) u88 88),(R u22 Z1198 22),(R u22 Z1198 22)⟩,Z2454,Z3493⟩,⟨⟨(R u65 Z437 65),(R Z6091 u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7486,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2707 49),Z3764⟩,⟨⟨(R u15 Z731 15),(R Z6752 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z7766,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u113 Z2953 113),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨Z982,(R (R Z6946 u70 70) u88 88),Z982,Z982⟩,Z2189,(R u63 Z3232 63),Z5307⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5764 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1364,(R Z7235 u82 82),Z1364,Z1364⟩,(R u113 Z2534 113),Z3575⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6186 u82 82),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u94 Z1648 94),(R Z7510 u88 88),(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R u102 Z2782 102),Z3830⟩,⟨⟨(R u79 Z757 79),Z6791,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2112,(R (R Z3017 u90 90) u124 124),(R (R Z5088 u26 26) u90 90)⟩,⟨⟨(R Z1020 u82 82),(R Z6999 u70 70),(R Z1020 u82 82),(R Z1020 u82 82)⟩,Z2240,(R u127 Z3259 127),(R (R Z5466 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5819,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u60 Z1401 60),(R Z7285 u82 82),(R u60 Z1401 60),(R u60 Z1401 60)⟩,(R u113 Z2572 113),Z3635⟩,⟨⟨(R u12 Z580 12),(R Z6395 u88 88),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1808,(R Z7543 u88 88),Z1808,Z1808⟩,(R u127 Z2847 127),Z3880⟩,⟨⟨(R u79 Z793 79),Z6881,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2140,(R u60 Z3094 60),Z5168⟩,⟨⟨(R u22 Z1082 22),(R (R Z7091 u88 88) u110 110),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),(R u127 Z3293 127),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5568 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1183 22),(R Z7183 u82 82),(R u22 Z1183 22),(R u22 Z1183 22)⟩,(R Z2369 u38 38),Z3418⟩,⟨⟨Z365,(R (R Z6045 u70 70) u88 88),Z365,Z365⟩,⟨(R u94 Z1482 94),(R Z7401 u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u60 Z2665 60),Z3704⟩,⟨⟨Z669,(R Z6691 u110 110),Z669,Z669⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z7678 u110 110),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u104 Z2902 104),(R (R Z4814 u26 26) u90 90)⟩,⟨⟨Z970,(R (R Z6918 u70 70) u88 88),Z970,Z970⟩,Z2170,Z3177,(R (R Z5234 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5694,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1235,(R (R Z7209 u82 82) u88 88),Z1235,Z1235⟩,(R Z2479 u40 40),Z3500⟩,⟨⟨(R u65 Z447 65),(R Z6115 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7496 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2732 113),Z3771⟩,⟨⟨(R u15 Z741 15),(R Z6759 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2066 104),(R Z7833 u110 110),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z2961,(R (R Z4867 u36 36) u100 100)⟩,⟨⟨Z986,(R (R Z6951 u70 70) u88 88),Z986,Z986⟩,Z2218,(R u63 Z3241 63),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5769 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1371,(R Z7251 u82 82),Z1371,Z1371⟩,(R u49 Z2543 49),Z3595⟩,⟨⟨Z512,(R Z6227 u82 82),Z512,Z512⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z7525 u88 88),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,(R u102 Z2793 102),Z3848⟩,⟨⟨(R u15 Z761 15),(R Z6798 u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2121,(R u63 Z3037 63),(R (R Z5104 u26 26) u90 90)⟩,⟨⟨(R u22 Z1025 22),(R Z7034 u70 70),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u12 Z2249 12),Z3264,Z5495⟩⟩,⟨⟨⟨Z300,Z5829,Z300,Z300⟩,⟨(R u60 (R u12 Z1413 12) 60),(R (R Z7289 u82 82) u110 110),(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,Z2594,Z3642⟩,⟨⟨(R u12 Z590 12),Z6539,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7554 u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2855,Z4753⟩,⟨⟨Z917,(R Z6893 u70 70),Z917,Z917⟩,Z2144,(R u63 Z3126 63),Z5183⟩,⟨⟨(R u22 Z1089 22),Z7108,(R u22 Z1089 22),(R u22 Z1089 22)⟩,Z2340,(R Z3316 u124 124),(R (R Z5538 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5580 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,(R Z7190 u82 82),Z1190,Z1190⟩,(R u63 (R u15 Z2411 15) 63),Z3437⟩,⟨⟨(R Z379 u40 40),(R Z6054 u70 70),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u94 Z1530 94),(R Z7408 u88 88),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R (R Z2694 u100 100) u124 124),Z3746⟩,⟨⟨(R Z692 u30 30),(R (R Z6717 u70 70) u88 88),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z2002 u40 40),(R Z7684 u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u49 Z2920 49),(R (R Z4819 u26 26) u90 90)⟩,⟨⟨Z974,(R (R Z6932 u70 70) u88 88),Z974,Z974⟩,Z2177,Z3208,Z5265⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5712 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1273,(R (R Z7213 u82 82) u88 88),Z1273,Z1273⟩,(R u49 Z2514 49),Z3536⟩,⟨⟨Z455,Z6147,Z455,Z455⟩,⟨Z1606,(R Z7500 u88 88),Z1606,Z1606⟩,(R u113 Z2743 113),Z3794⟩,⟨⟨(R u79 Z745 79),(R Z6765 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z7847,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R Z2990 u26 26),Z4888⟩,⟨⟨Z990,(R (R Z6956 u70 70) u88 88),Z990,Z990⟩,Z2225,(R u127 Z3248 127),(R (R Z5427 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5774 u36 36) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1387,(R Z7256 u82 82),Z1387,Z1387⟩,(R u49 Z2547 49),Z3615⟩,⟨⟨(R u79 Z550 79),(R Z6295 u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1755 102),(R Z7529 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u63 Z2814 63),Z3861⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z6804 u88 88),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,(R Z2131 u97 97),(R u127 Z3062 127),(R (R Z5111 u26 26) u90 90)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z7068 u88 88),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u60 (R u12 Z2258 12) 60),(R u63 Z3268 63),(R (R Z5516 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z5849,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z7308 u88 88),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,(R u113 Z2621 113),Z3661⟩,⟨⟨(R u15 Z622 15),Z6563,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7558 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,Z2872,Z4761⟩,⟨⟨Z948,(R (R Z6902 u70 70) u82 82),Z948,Z948⟩,Z2148,(R u63 Z3139 63),Z5211⟩,⟨⟨Z1153,Z7132,Z1153,Z1153⟩,(R Z2345 u110 110),Z3326,(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22840 ok22840)
