import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s24126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860440) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 864776894657495068) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 119854821228620) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 134152364916786) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 1080977171206242382) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 117659019165736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 909808494965243924) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549853) (lf 1098999263142838320) (lf 16980549853) (lf 16980549853))) (node (node (lf 12013756563) (lf 119856431841296) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 1080969471201902644) (lf 103916399648939) (lf 103916399648939)) (node (lf 51132995575837) (lf 1099000917779185732) (lf 51132995575837) (lf 51132995575837)) (lf 3440925)) (node (node (lf 6936696433977169445004) (lf 100062001020952) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115943859833552900) (lf 131954281152576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 8117477196528920117260) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163))) (node (node (node (lf 1089541) (lf 963862690173468712) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 864776896805077020) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 963886874932985940) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135041812513980628) (lf 114362363281476) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537279629) (lf 864770297587499024) (lf 10537279629) (lf 10537279629)) (node (lf 93696104730989123407855654) (lf 1080956277062631464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 12819300408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105583) (lf 8560226100085774745656) (lf 2105583) (lf 2105583))) (node (node (lf 116558702747780) (lf 981863890047156240) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738221977629) (lf 116554675683380) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827035) (lf 1044956066809110620) (lf 1827035) (lf 1827035)) (lf 3424565)) (node (node (lf 1269911) (lf 1135012667535654936) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 105561170116672) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056427) (lf 8117333085738890510356) (lf 2056427) (lf 2056427)) (lf 3506545))) (node (node (node (lf 4764917767) (lf 100066497495094) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 927827291588378652) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361344659) (lf 119854821277786) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077753) (lf 6936777503711955402790) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 9297861653864642740240) (lf 1187857) (lf 1187857)) (node (lf 31339772813353) (lf 116559910174766) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278219) (lf 14967079004) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067553) (lf 8560226106682844512324) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959660571) (lf 85768349646872) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 927841585239539766) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 990866690986606600) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 6509830161) (lf 113256140750872) (lf 6509830161) (lf 6509830161)) (node (lf 44535388921925) (lf 119860995244116) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210991) (lf 9002893894868871446548) (lf 7584210991) (lf 7584210991)) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 107215269396544) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416572945) (lf 95668786282536) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852499029) (lf 1044909887320743944) (lf 7852499029) (lf 7852499029)) (node (lf 16846250171) (lf 909828284765110320) (lf 16846250171) (lf 16846250171))) (node (node (lf 720655664502898824) (lf 79171280076816) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023577) (lf 1080959575597514798) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 1004413779524010034) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326211)) (node (node (lf 51131384569869) (lf 1080959575597105176) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151800) (lf 102261024456762) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007269) (lf 909804095509233676) (lf 2007269) (lf 2007269)) (lf 3359055)) (node (node (lf 100617059377319) (lf 1135026961187029016) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 138554572243056) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323012656) (lf 11945787440) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 89619862323216)))) (node (node (node (node (lf 1106053) (lf 837759151358033948) (lf 1106053) (lf 1106053)) (node (lf 57728186064937) (lf 85768349843484) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750395921) (lf 131949449314380) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 111063023042616) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 1080981569252753494) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834773) (lf 138549740404776) (lf 33538661834773) (lf 33538661834773)) (node (lf 990909030104334484) (lf 990873288258060308) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445872513900345000124) (lf 7674674294856513683506) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 14227767348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733455517) (lf 1004417079669555274) (lf 121510733455517) (lf 121510733455517)) (lf 3359007)) (node (node (lf 8117414155484147122316) (lf 12482723864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276495052932) (lf 105559559340096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196222757368004648) (lf 91269397528596) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473761))) (node (node (node (lf 4630683653) (lf 95668451147822) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 10469605404) (lf 15772016811) (lf 15772016811)) (node (lf 102158438002440724053245970) (lf 116556286394452) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 127556905664586) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3154255887) (lf 954842291477086224) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 864786790262145070) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120885333) (lf 14966816828) (lf 8120885333) (lf 8120885333)) (node (lf 2056431) (lf 8117450201319434911804) (lf 2056431) (lf 2056431))) (node (node (lf 5838921751) (lf 1134986279256850448) (lf 5838921751) (lf 5838921751)) (node (lf 12953559227) (lf 119853210615860) (lf 12953559227) (lf 12953559227)) (node (lf 8657838173) (lf 8117197971152999383048) (lf 8657838173) (lf 8657838173)) (lf 3424567)) (node (node (lf 1237135) (lf 14362001432) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 13825065036) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250187) (lf 1098959680723877908) (lf 16846250187) (lf 16846250187)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 864793393975787578) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 9298113862040845713436) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 138546787582048) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 113643749955258445950943288) (lf 936842186350526506) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 44531361882121) (lf 7600815242275805528080) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558553) (lf 131953073193006) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 16376389748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034753) (lf 8117504252211544850506) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361547) (lf 92364077334552) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 100063611977782) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 7674512144379207122956) (lf 1990891) (lf 1990891)) (lf 3195205)) (node (node (lf 12953329809) (lf 963886874261880856) (lf 12953329809) (lf 12953329809)) (node (lf 42336231399437) (lf 138552693194836) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 11140464678) (lf 16175194319) (lf 16175194319)) (lf 89619861536784))) (node (node (node (lf 79174032212100) (lf 1335372) (lf 79174032212100) (lf 79174032212100)) (node (lf 11216124826914795094032) (lf 1080956277062271016) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7852433429) (lf 936825694683004940) (lf 7852433429) (lf 7852433429)) (node (lf 68727329235005) (lf 1098979471933243440) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 936836693155233928) (lf 819734303461523472) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416630952) (lf 1135002771931463726) (lf 12416630952) (lf 12416630952)) (node (lf 53332555816989) (lf 1004423675128807474) (lf 53332555816989) (lf 53332555816989)) (lf 3326217)) (node (node (lf 85837127663781805736280076) (lf 102258474123288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 954865383637680186) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 7231952416195958210572) (lf 7047274567) (lf 7047274567)) (lf 3211601)) (node (node (lf 127005875314855) (lf 131949449314328) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 1080977167783411788) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192074449) (lf 13288128560) (lf 132507192074449) (lf 132507192074449)) (lf 95668450738200)))) (node (node (node (node (lf 1138823) (lf 927831143905607708) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 819740900531290140) (lf 128105521160359) (lf 128105521160359)) (node (lf 12396716473473078755344) (lf 963883576398102606) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 68727597867093) (lf 134152767569976) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887797105876965343236) (lf 10939727968) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325524332597) (lf 92365419806760) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269653250196) (lf 14966636582) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1056863) (lf 7305757431078695960632) (lf 1056863) (lf 1056863))) (node (node (lf 83418980840614172431630340) (lf 79172890886160) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 983092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510666338460) (lf 1099000918181838922) (lf 121510666338460) (lf 121510666338460)) (lf 3309863)) (node (node (lf 221207) (lf 105558217064472) (lf 221207) (lf 221207)) (node (lf 12027664488512300269574) (lf 954868680561950784) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388457) (lf 101165002326036) (lf 132506789388457) (lf 132506789388457)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 102265520603188) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 10469965852) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092925651) (lf 981902372954128470) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 134154378182736) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 1080943082922508304) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 1080959575597154350) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967253) (lf 14966898758) (lf 8120967253) (lf 8120967253)) (node (lf 2023647) (lf 8117504244514963456060) (lf 2023647) (lf 2023647))) (node (node (lf 14429642887) (lf 783712100156669976) (lf 14429642887) (lf 14429642887)) (node (lf 16980091067) (lf 105565330604086) (lf 16980091067) (lf 16980091067)) (node (lf 942181) (lf 101164197019656) (lf 942181) (lf 942181)) (lf 3391803)) (node (node (lf 2214830105) (lf 16912449560) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 786508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2072811) (lf 7748461254658811691028) (lf 2072811) (lf 2072811)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 102265520914490) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 981870487116922908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933445) (lf 666607518017028104) (lf 5704933445) (lf 5704933445)) (node (lf 8255135803) (lf 7231970447087142141994) (lf 8255135803) (lf 8255135803))) (node (node (lf 82209907429036952849072140) (lf 95667175669776) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 35737953542185) (lf 95665565302830) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139083) (lf 1004413778987139114) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050865) (lf 9003056057440805912656) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 864786790262095896) (lf 14698111123) (lf 14698111123)) (node (lf 35738222010417) (lf 864793389479493690) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 103363488743436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211591)) (node (node (lf 417827) (lf 1135023662652096536) (lf 417827) (lf 417827)) (node (lf 51132727140365) (lf 14362280022) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911055) (lf 111061815083046) (lf 16040911055) (lf 16040911055)) (lf 89619861766160))) (node (node (node (lf 92368641532036) (lf 1335416) (lf 92368641532036) (lf 92368641532036)) (node (lf 102816619585683) (lf 837761894768394280) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 1004423672578670604) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025498824769596) (lf 990899676335603760) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 5570207763) (lf 105562780467216) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 100063611633716) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 891820484734795844) (lf 68725718605853) (lf 68725718605853)) (lf 3457297)) (node (node (lf 121506572230805) (lf 113254932578328) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 981886981401952314) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 9002839847275296391180) (lf 16577798375) (lf 16577798375)) (lf 3277139)) (node (node (lf 8486322024707362447522) (lf 92369446043676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191291231262545068174) (lf 981901273039798348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731804368) (lf 15570108464) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 107215269134360)))) (node (node (node (node (lf 1335435) (lf 1134996726765027356) (lf 1335435) (lf 1335435)) (node (lf 127555698237606) (lf 837755299040804892) (lf 127555698237606) (lf 127555698237606)) (node (lf 131955422773392) (lf 1135020364117311566) (lf 131955422773392) (lf 131955422773392)) (node (lf 112434676557187077582389332) (lf 120958896275516) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731940491) (lf 702640708586242064) (lf 9731940491) (lf 9731940491)) (node (lf 1499191) (lf 954855486422417448) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 778288) (lf 118211661586583) (lf 118211661586583)) (node (lf 974959) (lf 7453367412465659838520) (lf 974959) (lf 974959))) (node (node (lf 85771907383428) (lf 8855391997673941401616) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311931) (lf 131948912148532) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 990907373118521426) (lf 794719) (lf 794719)) (lf 3359023)) (node (node (lf 1319063) (lf 981890277923356696) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 963875881427320896) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033582760) (lf 134150351650836) (lf 131957033582760) (lf 131957033582760)) (lf 3375473))) (node (node (node (lf 1105927) (lf 131952334995508) (lf 1105927) (lf 1105927)) (node (lf 1548429) (lf 981870486714155036) (lf 1548429) (lf 1548429)) (node (lf 133604958691475) (lf 1135024762163822678) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781975) (lf 134155988795496) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 6862891436130552741904) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 7822284274044454305838) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248956272724) (lf 14966980688) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9445859000902036996286) (lf 7674755369545411149892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1677893641) (lf 927827290380009496) (lf 1677893641) (lf 1677893641)) (node (lf 139101174472861) (lf 12214599734) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892581) (lf 120955406614536) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 2214797329) (lf 131948912148504) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 117661569302606) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2072805) (lf 9002857866071852417044) (lf 2072805) (lf 2072805)) (lf 3416479))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (node (lf 62125695688745) (lf 85769960816668) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135158341) (lf 1004413776705437704) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598971) (lf 936846584397054000) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520417976457) (lf 864770297587728400) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279119913) (lf 8855392014166615818286) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 103360468844592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162371)) (node (node (lf 8043618171440365453450) (lf 954858784151683096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288176160) (lf 131953878499386) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564549) (lf 127552744914956) (lf 7852564549) (lf 7852564549)) (lf 3162443)) (node (node (lf 1368103) (lf 117655797940248) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 16107044960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 127554489745446) (lf 1974385) (lf 1974385)) (lf 927831143100301328))) (node (node (node (lf 9597722763) (lf 10939531340) (lf 9597722763) (lf 9597722763)) (node (lf 837769598262853778) (lf 9298023796645367906344) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470319301) (lf 801722103908155412) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249050869) (lf 1044946171204288560) (lf 17249050869) (lf 17249050869))) (node (node (lf 12013707411) (lf 864770301345923088) (lf 12013707411) (lf 12013707411)) (node (lf 94902964506261946789871642) (lf 1135009369000722484) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057741) (lf 1004418178778546244) (lf 68725987057741) (lf 68725987057741)) (lf 3408153)) (node (node (lf 121508719763613) (lf 131948911951896) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 12885524544) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 7674728317161321299980) (lf 16040911015) (lf 16040911015)) (lf 3277145)) (node (node (lf 1384489) (lf 783712103512260636) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 981902372551442508) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 107764085456946) (lf 7718199347) (lf 7718199347)) (lf 117660831105048))))) (node (node (node (node (node (lf 155653) (lf 756694358065217564) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 10469408796) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412305) (lf 1135026961187029068) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 103366441533496) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 1135020366734786638) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286643) (lf 11275075624) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206549) (lf 1004413777510744084) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549821) (lf 1099005860212703280) (lf 16980549821) (lf 16980549821))) (node (node (lf 14161240211) (lf 9664462864) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393267) (lf 105561169854516) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 1004413780866187334) (lf 68725718556701) (lf 68725718556701)) (lf 3473693)) (node (node (lf 8117288054694580748428) (lf 1080963973643681816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125358554259650) (lf 12885884992) (lf 125358554259650) (lf 125358554259650)) (node (lf 1908841) (lf 8560199054298754662412) (lf 1908841) (lf 1908841)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 92369916264488) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 8855301932278463594524) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 8855401042256591503444) (lf 50033618214931) (lf 50033618214931)) (node (lf 138554908754148) (lf 127556503011396) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537246853) (lf 9663873040) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 92367030583336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 12348809272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105567) (lf 9002947957855609290808) (lf 2105567) (lf 2105567))) (node (node (lf 1237015) (lf 981863891657768976) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 1080980466318344244) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827031) (lf 6789032397843495747592) (lf 1827031) (lf 1827031)) (lf 3506485)) (node (node (lf 1269903) (lf 622616) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 1135012667535917120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925323) (lf 846758097833033748) (lf 1925323) (lf 1925323)) (lf 3539313))) (node (node (node (lf 4765048839) (lf 927841589735833654) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 927827293198991388) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056162730178) (lf 1135026961187078234) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121131065) (lf 6936804525309719674918) (lf 8121131065) (lf 8121131065))) (node (node (lf 26939175854093) (lf 756683905725431824) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772813337) (lf 117659421818926) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626206978123) (lf 15570108511) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067521) (lf 8117513256112264724548) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 85769960259608) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 954863183003811894) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1044909887320358920) (lf 1925351) (lf 1925351)) (lf 3522881)) (node (node (lf 6510092321) (lf 1080977167783411736) (lf 6510092321) (lf 6510092321)) (node (lf 51132727140427) (lf 14227865684) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449731119) (lf 7674755343157132083220) (lf 7449731119) (lf 7449731119)) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 1080969474624847936) (lf 92918464454791) (lf 92918464454791)) (node (lf 62126769446953) (lf 783718700582027304) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820693) (lf 666609717040283660) (lf 6241820693) (lf 6241820693)) (node (lf 16846119099) (lf 936849882931986480) (lf 16846119099) (lf 16846119099))) (node (node (lf 7674566190327676371080) (lf 1080943082922737680) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524279021593) (lf 95665565466670) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 936846585403932722) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 85835946946058649289785356) (lf 95665565057048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9445602264933595545760) (lf 1080966172667117626) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876165) (lf 936825693676109836) (lf 1876165) (lf 1876165)) (lf 3408207)) (node (node (lf 96218610196615) (lf 131948912312344) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967751) (lf 16912449656) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161131920359472) (lf 12348489776) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 1134996725959720976)))) (node (node (node (node (lf 1138821) (lf 864780749122306076) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 1080949679992504348) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843418129) (lf 138546787582028) (lf 62127843418129) (lf 62127843418129)) (node (lf 16309182643) (lf 114361557975096) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 117658683899990) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 927833887450169384) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269653364884) (lf 1004423673115541524) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1056891) (lf 7674692309255023198258) (lf 1056891) (lf 1056891))) (node (node (lf 29139004497941) (lf 927820693310636048) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 14630469684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 1004418179181199434) (lf 139103053766813) (lf 139103053766813)) (lf 3440927)) (node (node (lf 8117414157133615890572) (lf 102261024309272) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 105561169952832) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 93468420816916) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 107214061436974) (lf 9463472261) (lf 9463472261)) (node (lf 12550758539) (lf 116558702215196) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020455122562727954) (lf 1135023662652194900) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138554908639444) (lf 134153975529546) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 5301739535) (lf 963849490866044944) (lf 5301739535) (lf 5301739535)) (node (lf 101717107859607) (lf 11677368366) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967255) (lf 13154115652) (lf 8120967255) (lf 8120967255)) (node (lf 2056415) (lf 9002893916859104002108) (lf 2056415) (lf 2056415))) (node (node (lf 12282159251) (lf 1080943083460100112) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187741) (lf 131948912312372) (lf 106115557187741) (lf 106115557187741)) (node (lf 106390194929471084095471648) (lf 91268592222216) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3506487)) (node (node (lf 1564823) (lf 786456) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 14227767372) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 6936777493816350752788) (lf 15772246187) (lf 15772246187)) (lf 3408249))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 8043744272225569259548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 1826879) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 6936777505910978658346) (lf 2056315) (lf 2056315))) (node (node (lf 44533509398541) (lf 756683908678221840) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524816023607) (lf 11677925422) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 882796792805621798) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969249) (lf 8560226109981379395658) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550643867) (lf 92365419511832) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 1135007169977778230) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 91268860657676) (lf 1925283) (lf 1925283)) (lf 3260741)) (node (node (lf 105563922071696) (lf 981901273039798296) (lf 105563922071696) (lf 105563922071696)) (node (lf 51132458688525) (lf 119861129461846) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194287) (lf 101166210285606) (lf 16175194287) (lf 16175194287)) (lf 107212047581200))) (node (node (node (lf 756683911430455428) (lf 1335392) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 100066832859176) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 945832893937762316) (lf 64327672045637) (lf 64327672045637)) (node (lf 14020102025499227619388) (lf 1098981670956531760) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 936836693155217544) (lf 102264245534736) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 105565532897448) (lf 864791188308672564) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398294557) (lf 1099000916571226162) (lf 51133398294557) (lf 51133398294557)) (lf 3178765)) (node (node (lf 85837127663781805736230924) (lf 105557411659800) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 963872581281824826) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 7453313345080875483148) (lf 7047274535) (lf 7047274535)) (lf 3162451)) (node (node (lf 100617059360903) (lf 138546787581976) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 113257751363660) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952553) (lf 13556596784) (lf 17248952553) (lf 17248952553)) (lf 107214061027352)))) (node (node (node (node (lf 1204359) (lf 89620667432988) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 7084387479601361141788) (lf 128104447402121) (lf 128104447402121)) (node (lf 132505178595473) (lf 963883578008715342) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867061) (lf 107764756545596) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887797112474035109892) (lf 131952335061104) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 92367030419496) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 11409285162) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 7674692312553558081592) (lf 1007735) (lf 1007735))) (node (node (lf 83418980840616371454885892) (lf 927820696129224720) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 16912449588) (lf 1548349) (lf 1548349)) (node (lf 138553297944732) (lf 945870277333106768) (lf 138553297944732) (lf 138553297944732)) (lf 3326247)) (node (node (lf 778267) (lf 927847081589604376) (lf 778267) (lf 778267)) (node (lf 12027736550504384708614) (lf 8855392024062220468288) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033582820) (lf 103364025614356) (lf 131957033582820) (lf 131957033582820)) (lf 3211625))) (node (node (node (lf 13221601413) (lf 105564055535668) (lf 13221601413) (lf 13221601413)) (node (lf 12684976269) (lf 138548935098396) (lf 12684976269) (lf 12684976269)) (node (lf 118211795902611) (lf 981902374564741206) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 127557442535506) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 79172890460176) (lf 11745239183) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 837765193303277614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510256153) (lf 13556768842) (lf 6510256153) (lf 6510256153)) (node (lf 2023615) (lf 9002947960054632546364) (lf 2023615) (lf 2023615))) (node (node (lf 14429905047) (lf 864776894657298456) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021021) (lf 8855301946572114755638) (lf 139100906021021) (lf 139100906021021)) (node (lf 942183) (lf 103363220307976) (lf 942183) (lf 942183)) (lf 3440955)) (node (node (lf 2214830097) (lf 113254932774936) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 16107044940) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517093) (lf 8560117993903508357140) (lf 16980517093) (lf 16980517093)) (lf 3219847))) (node (node (node (lf 13355901063) (lf 1080966176089964602) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 981870488727535644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433491) (lf 9127583752) (lf 7852433491) (lf 7852433491)) (node (lf 16980599027) (lf 8117414162626811232298) (lf 16980599027) (lf 16980599027))) (node (node (lf 79724190736521) (lf 7822203192758487072784) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542169) (lf 927837187193028654) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733373595) (lf 1004418177033715754) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050817) (lf 9003002015344788996178) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627467) (lf 11677319192) (lf 12550627467) (lf 12550627467)) (node (lf 96716463925156082222497824) (lf 8855301948771138011194) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 1368227) (lf 981902372551442456) (lf 1368227) (lf 1368227)) (node (lf 51132458639373) (lf 14630518874) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 114360350015526) (lf 16040911023) (lf 16040911023)) (lf 837759150552727568))) (node (node (node (lf 2885787659) (lf 1597560) (lf 2885787659) (lf 2885787659)) (node (lf 133603213631667) (lf 105564391079976) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330785989) (lf 9932890132) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599029) (lf 1098986069003108400) (lf 16980599029) (lf 16980599029))) (node (node (lf 5570453523) (lf 864770298393133072) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 12482723892) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767885) (lf 1004413780731969604) (lf 53332555767885) (lf 53332555767885)) (lf 3522833)) (node (node (lf 121508719730843) (lf 116553870114840) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630403) (lf 102262635233338) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 7674692288364302270476) (lf 15638257863) (lf 15638257863)) (lf 3342675)) (node (node (lf 8486285992611741450374) (lf 756690504405811228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 116554675683404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 16375513136) (lf 1990771) (lf 1990771)) (lf 1335320)))) (node (node (node (node (lf 1597579) (lf 783718705078321192) (lf 1597579) (lf 1597579)) (node (lf 127554691580040) (lf 8855274910680699322396) (lf 127554691580040) (lf 127554691580040)) (node (lf 131955422773392) (lf 1080977168320561230) (lf 131955422773392) (lf 131955422773392)) (node (lf 112434528969722038816768052) (lf 127555966140476) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537246859) (lf 783705503086870544) (lf 10537246859) (lf 10537246859)) (node (lf 30239992635415) (lf 9298113868637915480104) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 1826864) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138689183988937637950) (lf 7674728341350577111096) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 116558702747794) (lf 954842293893496848) (lf 116558702747794) (lf 116558702747794)) (node (lf 33539064504349) (lf 138546787221556) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 1004423677276291154) (lf 778331) (lf 778331)) (lf 3244337)) (node (node (lf 1319055) (lf 105559559241752) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 981890278326222912) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033566376) (lf 6936723450620822208532) (lf 131957033566376) (lf 131957033566376)) (lf 3408241))) (node (node (node (lf 2617319431) (lf 138549404860468) (lf 2617319431) (lf 2617319431)) (node (lf 12617859212) (lf 85768350040092) (lf 12617859212) (lf 12617859212)) (node (lf 133605361377491) (lf 1080981566367072342) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 828753594659766310) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 85771570872336) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 864786792409727022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054145634328) (lf 14093639762) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105473) (lf 8117477227315245695044) (lf 2105473) (lf 2105473))) (node (node (lf 3825410057) (lf 954848888546885656) (lf 3825410057) (lf 3825410057)) (node (lf 16980091037) (lf 131953610063926) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 127552476479496) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 4362346521) (lf 8053686296) (lf 4362346521) (lf 4362346521)) (node (lf 1053955576127045770) (lf 13825212494) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573144292) (lf 7674728321559367811092) (lf 138554573144292) (lf 138554573144292)) (lf 3506557))) (node (node (node (lf 22541666230281) (lf 105564055633984) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416622097) (lf 1134992876326617116) (lf 35737416622097) (lf 35737416622097)) (node (lf 46734814781461) (lf 1004418174752014344) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 990889780730806320) (lf 16846315739) (lf 16846315739))) (node (node (lf 114908697043081) (lf 9664102416) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279119897) (lf 963865984212058158) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191345281055680184474) (lf 134155384815664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3187075)) (node (node (lf 1286173) (lf 963865983540641816) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268019740704) (lf 12483231802) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908965) (lf 134149814779916) (lf 1908965) (lf 1908965)) (lf 3244363)) (node (node (lf 30239724216359) (lf 1135024762163740696) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 983136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 134151559610406) (lf 62129454063665) (lf 62129454063665)) (lf 89619862126608))) (node (node (node (lf 10403029131) (lf 131952334995532) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376620322978) (lf 11274911784) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 117112149942421) (lf 828743701672427540) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224719069) (lf 990906273405468720) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161191059) (lf 9664299024) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 12885426228) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555702301) (lf 990899676537126980) (lf 53332555702301) (lf 53332555702301)) (lf 3424537)) (node (node (lf 103914386137229) (lf 8053489688) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940565911115702338) (lf 116561118134336) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577781959) (lf 8117450174931155845132) (lf 16577781959) (lf 16577781959)) (lf 3391835)) (node (node (lf 31339370061863) (lf 783712105122873372) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412365) (lf 117654187327564) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 114361155321906) (lf 16577896691) (lf 16577896691)) (lf 10939531288))))) (node (node (node (node (node (lf 155655) (lf 89620667072540) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 85767007666204) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 131948912312396) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 107764488110136) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 1080980469741125716) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 131952670539816) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 945837291984273428) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664395965) (lf 6936804531906789441586) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161436819) (lf 131951059927056) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 622644) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718491165) (lf 1004423676470984774) (lf 68725718491165) (lf 68725718491165)) (lf 3490077)) (node (node (lf 8117414157133615939732) (lf 100063611633688) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125357547602052) (lf 138551351017536) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642281) (lf 8117504218126684389388) (lf 66528037642281) (lf 66528037642281)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 864786796906020910) (lf 1409392645) (lf 1409392645)) (node (lf 12550791339) (lf 864776898415689756) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222141603906) (lf 981901275053113428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138554908754132) (lf 134153572876356) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 702640716170477700) (lf 79169937670160) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957927) (lf 1134999473396383784) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 14966784056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105535) (lf 7453367414664683094076) (lf 2105535) (lf 2105535))) (node (node (lf 3691192343) (lf 1080943082923098128) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311901) (lf 1135023662652096564) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 7453115184498247565320) (lf 1827023) (lf 1827023)) (lf 3359031)) (node (node (lf 1564827) (lf 13825064984) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 1080969471739166784) (lf 1663051) (lf 1663051)) (node (lf 1925291) (lf 882786895388868628) (lf 1925291) (lf 1925291)) (lf 3178869))) (node (node (node (lf 9597689991) (lf 100066497658934) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 8043735265026314502172) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8043744303020015894674) (lf 131949449314400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8658034793) (lf 9002857875967457067046) (lf 8658034793) (lf 8658034793))) (node (node (lf 26939175854089) (lf 92368640737296) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524279136309) (lf 119858445107246) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398212635) (lf 15571083368) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658034801) (lf 9002956971651933814852) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 1134992876326060056) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 963870382258569270) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 7674674271766769500168) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 10805813393) (lf 113257751363608) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921869) (lf 131955623329876) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194347) (lf 8117504222524730900500) (lf 16175194347) (lf 16175194347)) (lf 3506559))) (node (node (node (lf 92918464454789) (lf 105564055994432) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695639569) (lf 11274715176) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852433477) (lf 9396019212) (lf 7852433477) (lf 7852433477)) (node (lf 9298289549712696230074) (lf 990893079265738800) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 936828446616682632) (lf 1134986279256490000) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106115288719529) (lf 1135002771931267118) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555817037) (lf 1004418177570586674) (lf 53332555817037) (lf 53332555817037)) (lf 3211529)) (node (node (lf 85837127537679366701088780) (lf 1135002771930857496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231151776) (lf 927843784262795322) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443547845) (lf 990868890009862156) (lf 16443547845) (lf 16443547845)) (lf 3457359)) (node (node (lf 127005338443943) (lf 8053850136) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858267791) (lf 954876376337989708) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194345) (lf 12616958000) (lf 16175194345) (lf 16175194345)) (lf 89620666875928)))) (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 1134992876326256668) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192721) (lf 954876377143345230) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 120958627840056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 1080983768276009050) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 954855485617045544) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098995421161226388) (lf 1044916484390510612) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1056887) (lf 9002857882564526833714) (lf 1056887) (lf 1056887))) (node (node (lf 46731190542357) (lf 79171280273424) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029082) (lf 786484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 990902975072010314) (lf 139103053717661) (lf 139103053717661)) (lf 3490079)) (node (node (lf 270351) (lf 102262634922008) (lf 270351) (lf 270351)) (node (lf 47834057990151) (lf 927847082797678656) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860028456) (lf 9932505108) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 95668451344430) (lf 10000343173) (lf 10000343173)) (node (lf 15772115115) (lf 10469769244) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222074355730) (lf 1080980466855444564) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 120960238452816) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 981863889643962384) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 954858784151732270) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272537) (lf 14966882372) (lf 6510272537) (lf 6510272537)) (node (lf 2056383) (lf 7674755365147364638780) (lf 2056383) (lf 2056383))) (node (node (lf 14429642899) (lf 1134986279257047056) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472891) (lf 138546787385396) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 9127198728) (lf 843877) (lf 843877)) (lf 3522871)) (node (node (lf 1564815) (lf 16107044888) (lf 1564815) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 14362001484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980517099) (lf 6936804515414115024916) (lf 16980517099) (lf 16980517099)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 102265520750650) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 963856088607408156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 1564767) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 7674647268860702900266) (lf 8389615707) (lf 8389615707))) (node (node (lf 44533509398537) (lf 8855193839290336739344) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772715033) (lf 927837185985052718) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139091) (lf 1004400584847409194) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969217) (lf 8560280156475442823248) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 1134999473395925016) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 1135007169977974838) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 9395634188) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 319523) (lf 116554675683352) (lf 319523) (lf 319523)) (node (lf 51132727140421) (lf 14362083414) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943823) (lf 103365233573926) (lf 16040943823) (lf 16040943823)) (lf 734172510832263184))) (node (node (node (lf 92368171745412) (lf 1597536) (lf 92368171745412) (lf 92368171745412)) (node (lf 32439284441139) (lf 7084387486198430908456) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 1004418175020449804) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658288700) (lf 909834881834975280) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1204243) (lf 837748700628860944) (lf 1204243) (lf 1204243)) (node (lf 12886417576) (lf 100062001020980) (lf 12886417576) (lf 12886417576)) (node (lf 68725718605901) (lf 882808887433527356) (lf 68725718605901) (lf 68725718605901)) (lf 3326221)) (node (node (lf 86322065875085) (lf 426008) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 963872582892437562) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 7674674273965792755724) (lf 6912794663) (lf 6912794663)) (lf 3195219)) (node (node (lf 127005875364007) (lf 756690502795198492) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 1135020364117164108) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175145169) (lf 13959299120) (lf 16175145169) (lf 16175145169)) (lf 10939170840)))) (node (node (node (node (lf 1335431) (lf 1080953531236483100) (lf 1335431) (lf 1335431)) (node (lf 128105521160329) (lf 102265050841116) (lf 128105521160329) (lf 128105521160329)) (node (lf 16107839694) (lf 981897974907617358) (lf 16107839694) (lf 16107839694)) (node (lf 66528305913909) (lf 111063291478076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887797112474236461060) (lf 1135039058432458864) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64325524299797) (lf 1134999473396219944) (lf 64325524299797) (lf 64325524299797)) (node (lf 5839151175) (lf 14966669354) (lf 5839151175) (lf 5839151175)) (node (lf 1007727) (lf 8560136028093227171896) (lf 1007727) (lf 1007727))) (node (node (lf 117108525670547) (lf 7896161305839299887120) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738222026805) (lf 116553870311476) (lf 35738222026805) (lf 35738222026805)) (node (lf 138553297895580) (lf 990906273606893648) (lf 138553297895580) (lf 138553297895580)) (lf 3162411)) (node (node (lf 86441664369572614215221262) (lf 954868679756480536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 954868682172563520) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992019110461608) (lf 114359142055956) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 1335348) (lf 13221666949) (lf 13221666949)) (node (lf 1548459) (lf 954848888547278876) (lf 1548459) (lf 1548459)) (node (lf 133605361361107) (lf 1080981565830070358) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880279) (lf 127558113624156) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 1134986279256260624) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 837765194645454894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120868889) (lf 14966931530) (lf 8120868889) (lf 8120868889)) (node (lf 1958111) (lf 9003002003250161090620) (lf 1958111) (lf 1958111))) (node (node (lf 963870385950048390) (lf 10469212184) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559197) (lf 864791192066850870) (lf 12953559197) (lf 12953559197)) (node (lf 942187) (lf 107761266884616) (lf 942187) (lf 942187)) (lf 3506491)) (node (node (lf 4362346525) (lf 117653516156952) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 983116) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974501) (lf 9002839851673342902292) (lf 1974501) (lf 1974501)) (lf 3375485))) (node (node (node (lf 13356032135) (lf 102265521111098) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 9298140883638609985564) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933397) (lf 14966390792) (lf 5704933397) (lf 5704933397)) (node (lf 16980599019) (lf 9002857878166480322602) (lf 16980599019) (lf 16980599019))) (node (node (lf 114908697059469) (lf 783705506442493968) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023605) (lf 927837188803641390) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407855819) (lf 1004423674591936554) (lf 138003407855819) (lf 138003407855819)) (lf 17248952513)) (node (node (lf 14698111115) (lf 95662612267032) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241712) (lf 12482871354) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852597349) (lf 111060070252556) (lf 7852597349) (lf 7852597349)) (lf 3293511)) (node (node (lf 1400995) (lf 117654187327512) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 131956025983066) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 115459861659686) (lf 16040714415) (lf 16040714415)) (lf 864780748316999696))) (node (node (node (lf 5033271307) (lf 16912769148) (lf 5033271307) (lf 5033271307)) (node (lf 133602945163411) (lf 864783492532666408) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206611) (lf 14966489108) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599005) (lf 936859778536783920) (lf 16980599005) (lf 16980599005))) (node (node (lf 10134659219) (lf 7822284257551779889168) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 102261024309300) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057749) (lf 936856481008582724) (lf 68725987057749) (lf 68725987057749)) (lf 3326229)) (node (node (lf 88521223348365) (lf 117653515960344) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 1135009369001033786) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 9002857861673805905932) (lf 15638257831) (lf 15638257831)) (lf 3178841)) (node (node (lf 8486322021408760414342) (lf 756690507358601244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125265038) (lf 116556286296140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 101167015591986) (lf 7852679251) (lf 7852679251)) (lf 1597464)))) (node (node (node (node (lf 1335443) (lf 864783498371137576) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468488) (lf 9297996768450533867548) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16107839632) (lf 1135020364117508174) (lf 16107839632) (lf 16107839632)) (node (lf 139104664576213) (lf 134153036005436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86321394720901) (lf 79168327057424) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258023) (lf 981877084186689576) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 11946156082) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105595) (lf 7748515317645549535288) (lf 2105595) (lf 2105595))) (node (node (lf 116558232961156) (lf 963849491537641488) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570860085) (lf 113256140750900) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 1044950569250971730) (lf 778327) (lf 778327)) (lf 3162419)) (node (node (lf 1564833) (lf 1080969471201902616) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 981890279936835648) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 8117315071340380995604) (lf 7181262891) (lf 7181262891)) (lf 3457393))) (node (node (node (lf 4764803079) (lf 864791194952532022) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 85769960652828) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 1135024762164019286) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 846767993437683750) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 702640713149677584) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 864786794020339758) (lf 1515577) (lf 1515577)) (node (lf 1549304248285167640) (lf 14966997074) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8658067577) (lf 8560199085085080240196) (lf 8658067577) (lf 8658067577))) (node (node (lf 84626873552489231146975240) (lf 963856087935844376) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1135012671898730652) (lf 12214796342) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 134149546344456) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 6509830169) (lf 138546787221528) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173196812426) (lf 131955220676686) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 7748515297854340235284) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 9739988966106397196292) (lf 963875884313002048) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62126769446959) (lf 1134992876326813724) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135158293) (lf 990866691188293640) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 846777889042399280) (lf 16846315707) (lf 16846315707))) (node (node (lf 114909770817677) (lf 79169937899536) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953443865) (lf 963865985822670894) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675162) (lf 882803389875388466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3219847)) (node (node (lf 33537050976269) (lf 981880382318559256) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197728441) (lf 138550948364346) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 828739301008605196) (lf 16443580645) (lf 16443580645)) (lf 3260747)) (node (node (lf 88859811084653856798556166) (lf 119853210615832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300615) (lf 16912449632) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323209296) (lf 11408900138) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 107212048171024))) (node (node (node (lf 11476770955) (lf 981897979403911246) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177395601554) (lf 113260972589096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319253) (lf 882786897200971796) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249050845) (lf 1098993765584617520) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013723795) (lf 113259361976336) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 954868679756480564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 1004423676336767044) (lf 68725987057693) (lf 68725987057693)) (lf 3375389)) (node (node (lf 121506572181645) (lf 864791188308672536) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940561512599404548) (lf 117660629778496) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 8560172032700990390284) (lf 16577781927) (lf 16577781927)) (lf 3473755)) (node (node (lf 26940786663433) (lf 9297942725255005323292) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434573) (lf 117655797940300) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846332147) (lf 120958225186866) (lf 16846332147) (lf 16846332147)) (lf 131952334995480))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819744752848519196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 954848888547082268) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192781) (lf 8053850188) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846315731) (lf 108863999754296) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 117658683703382) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 11275272232) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364932) (lf 1004418175557320724) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980353213) (lf 7305739413381651562546) (lf 16980353213) (lf 16980353213))) (node (node (lf 7748434236364146507923) (lf 9664659472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 13825065012) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766869) (lf 936859779543466058) (lf 139103053766869) (lf 139103053766869)) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 864793387331960856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276495052932) (lf 927847081589702720) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605860044900) (lf 8560226075896518934540) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 11678277678) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 9298023790048298139676) (lf 11745452171) (lf 11745452171)) (node (lf 102157552558725185994768402) (lf 9298140914424935563348) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 134706416615636) (lf 114362765934666) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1171471) (lf 927820693310210064) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 1134999473396580392) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272597) (lf 12617244732) (lf 6510272597) (lf 6510272597)) (node (lf 2056439) (lf 7674728343549600366652) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 79172891050000) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810909) (lf 117654187327540) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 7674476113383164837896) (lf 6510321745) (lf 6510321745)) (lf 3408183)) (node (node (lf 1826971) (lf 14227767320) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 1135012667536113728) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 990873288056373268) (lf 16040943819) (lf 16040943819)) (lf 3277173))) (node (node (node (lf 10134560903) (lf 1080963977066709046) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 954848890963263516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929188018558074372242) (lf 1135039055815114848) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121032761) (lf 846770192460939306) (lf 8121032761) (lf 8121032761))) (node (node (lf 26939175837705) (lf 756683907336044560) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737953558569) (lf 11677728814) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357961242) (lf 16375513183) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034785) (lf 9003002007648207601732) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361555) (lf 11274616856) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 981884780768084022) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 8117504215927661133832) (lf 1892515) (lf 1892515)) (lf 3178821)) (node (node (lf 12953329821) (lf 1135020364117164056) (lf 12953329821) (lf 12953329821)) (node (lf 51132458688581) (lf 14228062292) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194343) (lf 9003001981259928535060) (lf 16175194343) (lf 16175194343)) (lf 3539327))) (node (node (node (lf 756683911430455428) (lf 1135012670153392192) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62126769446929) (lf 92365419610152) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704818709) (lf 14966423564) (lf 5704818709) (lf 5704818709)) (node (lf 2072701) (lf 1044936275599491120) (lf 2072701) (lf 2072701))) (node (node (lf 936836693155233932) (lf 100065222246416) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12886417590) (lf 1080959576134516782) (lf 12886417590) (lf 12886417590)) (node (lf 68725987057755) (lf 990889780932476978) (lf 68725987057755) (lf 68725987057755)) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 100059182432280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231119008) (lf 954865382027067450) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 1044912086343614476) (lf 1892455) (lf 1892455)) (lf 3490127)) (node (node (lf 100616656707719) (lf 138546787385368) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967695) (lf 113256140750924) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194321) (lf 13153894448) (lf 16175194321) (lf 16175194321)) (lf 92369915805720)))) (node (node (node (node (lf 1335429) (lf 89620667269148) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 100066027552796) (lf 101716168335497) (lf 101716168335497)) (node (lf 12396716473473078771728) (lf 8043744299713359953998) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007157) (lf 127555697705016) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 131952334995552) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286613) (lf 981877083783921704) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 1099000914557960212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1056879) (lf 9002947954557074407474) (lf 1056879) (lf 1056879))) (node (node (lf 83418980732527781374738436) (lf 1080943082922934288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 16107044916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297944788) (lf 1004423676739420234) (lf 138553297944788) (lf 138553297944788)) (lf 3227943)) (node (node (lf 778273) (lf 12885426200) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 927847084408291392) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404841) (lf 97866467393556) (lf 132506789404841) (lf 132506789404841)) (lf 3162467))) (node (node (node (lf 13221568645) (lf 100066497314868) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649227) (lf 131951865233436) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 1135023662652391508) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 127557308317776) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 79171279847440) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 95663954493486) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885273) (lf 13288333382) (lf 8120885273) (lf 8120885273)) (node (lf 2023663) (lf 8117477222917199183932) (lf 2023663) (lf 2023663))) (node (node (lf 12282159239) (lf 756690501989793816) (lf 12282159239) (lf 12282159239)) (node (lf 12685107357) (lf 837769592691966006) (lf 12685107357) (lf 12685107357)) (node (lf 876645) (lf 97865662087176) (lf 876645) (lf 876645)) (lf 3359035)) (node (node (lf 8191210140627507527822) (lf 983064) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 14630469708) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974507) (lf 7231952420594004721684) (lf 1974507) (lf 1974507)) (lf 3473785))) (node (node (node (lf 13355835527) (lf 927843788759089210) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 963856090218020892) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820755) (lf 630578720997998600) (lf 6241820755) (lf 6241820755)) (node (lf 8389615675) (lf 6936804527508742930474) (lf 8389615675) (lf 8389615675))) (node (node (lf 82209907356971112272592904) (lf 783705503489703952) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524279136281) (lf 95663954690094) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 1004410480452206634) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657838145) (lf 9003002014245277368400) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627475) (lf 95661001654296) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 105565599039546) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 101164465455116) (lf 1990819) (lf 1990819)) (lf 3162439)) (node (node (lf 352291) (lf 1080980466318344216) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 131955757547606) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 107763280150566) (lf 16040943791) (lf 16040943791)) (lf 756694357259911184))) (node (node (node (lf 92368641532038) (lf 16107462768) (lf 92368641532038) (lf 92368641532038)) (node (lf 92487031301390908245950482) (lf 102265856147496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045589) (lf 990868890211549196) (lf 64327672045589) (lf 64327672045589)) (node (lf 14020102025499227422780) (lf 936856480001851440) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3422724115) (lf 837748701971038224) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 1080963973643681844) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 990895278490615868) (lf 51133398229021) (lf 51133398229021)) (lf 3375377)) (node (node (lf 103914386186389) (lf 5100699672) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 981886979791339578) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 8117396131735627300876) (lf 16040927463) (lf 16040927463)) (lf 3227987)) (node (node (lf 6715398561535624495238) (lf 7084306414808068325404) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 963886874261880908) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248952529) (lf 14764703792) (lf 17248952529) (lf 17248952529)) (lf 105564055535640)))) (node (node (node (node (lf 1204363) (lf 89620667629596) (lf 1204363) (lf 1204363)) (node (lf 101166412513416) (lf 837755297698627612) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027440272) (lf 113257751511118) (lf 14027440272) (lf 14027440272)) (node (lf 68727329169461) (lf 114361826410556) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321394720907) (lf 138549404860536) (lf 86321394720907) (lf 86321394720907)) (node (lf 93091568025198314593337364) (lf 927833888658145320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 1564720) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007711) (lf 9002857885863061717048) (lf 1007711) (lf 1007711))) (node (node (lf 117108525670533) (lf 954842292282884112) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738222026781) (lf 6443073588) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 1099000918584492112) (lf 1826911) (lf 1826911)) (lf 3326251)) (node (node (lf 1319067) (lf 963875879145439256) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 963875879816708160) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108541542568) (lf 127553281785876) (lf 128108541542568) (lf 128108541542568)) (lf 3285391))) (node (node (node (lf 882786900221427845) (lf 10939531316) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400973) (lf 963856087936237596) (lf 1400973) (lf 1400973)) (node (lf 120410819158163) (lf 117655798022230) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880247) (lf 134155183489116) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 702640710196887568) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 105564793733166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967193) (lf 13959422032) (lf 8120967193) (lf 8120967193)) (node (lf 1958079) (lf 9003056046445689634876) (lf 1958079) (lf 1958079))) (node (node (lf 2214797333) (lf 85767007469592) (lf 2214797333) (lf 2214797333)) (node (lf 16980123837) (lf 12214435894) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 114358336749576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522875)) (node (node (lf 6509830173) (lf 6443073560) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 16912449612) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2072817) (lf 7231970434992514236436) (lf 2072817) (lf 2072817)) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 1135009371618508858) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189333009) (lf 1080949679992864796) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995625029) (lf 882780300131205128) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599003) (lf 846774590507466800) (lf 16980599003) (lf 16980599003))) (node (node (lf 114908697059465) (lf 783705508053106704) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638497305) (lf 954858784957300782) (lf 31339638497305) (lf 31339638497305)) (node (lf 120410684874907) (lf 105015708942384) (lf 120410684874907) (lf 120410684874907)) (lf 141304157569216)) (node (node (lf 14698373275) (lf 927837185984806936) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 12483035194) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 114358605185036) (lf 7047258181) (lf 7047258181)) (lf 3342663)) (node (node (lf 1466531) (lf 1080981565829988376) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 14630715482) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 120957419880486) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 89619861962768))) (node (node (node (lf 5033517067) (lf 116553870311459) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 864783493874843688) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785941) (lf 747678908379611156) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980598973) (lf 990902974870536240) (lf 16980598973) (lf 16980598973))) (node (node (lf 10403094675) (lf 864770299735310352) (lf 10403094675) (lf 10403094675)) (node (lf 67623924883483) (lf 1080966172666970164) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555767837) (lf 945863680263340100) (lf 53332555767837) (lf 53332555767837)) (lf 3375385)) (node (node (lf 103914654638229) (lf 6442876952) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 1135009369001230394) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 7453367388276404027404) (lf 16040911047) (lf 16040911047)) (lf 3211609)) (node (node (lf 8486322024707295297670) (lf 95667980976156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 1135023662652096588) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 103366038880306) (lf 7852679219) (lf 7852679219)) (lf 117658683621400)))) (node (node (node (node (lf 7158066364012550996100) (lf 11275624488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555698237576) (lf 105563585773596) (lf 127555698237576) (lf 127555698237576)) (node (lf 1728595) (lf 8043744303011894837332) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 111063828348996) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731940485) (lf 837748699420622864) (lf 9731940485) (lf 9731940485)) (node (lf 93694038668630720082395158) (lf 9298140890235679752232) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 14966734898) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105591) (lf 7674755362948341383224) (lf 2105591) (lf 2105591))) (node (node (lf 954848892909928580) (lf 963849493148254224) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860061) (lf 963886874261880884) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 1099000918718709842) (lf 778319) (lf 778319)) (lf 3375413)) (node (node (lf 1826977) (lf 105561169854488) (lf 1826977) (lf 1826977)) (node (lf 1035941177349128326) (lf 1080969471202164800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958123) (lf 6936741465019331723284) (lf 1958123) (lf 1958123)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 12215148598) (lf 4764852231) (lf 4764852231)) (node (lf 26941189349415) (lf 1134992876326453276) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092909203) (lf 1080983764853325914) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121131113) (lf 936839987327270950) (lf 8121131113) (lf 8121131113))) (node (node (lf 13892968591) (lf 702640714760290320) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558581) (lf 11677564974) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248956256280) (lf 14764728412) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8658067569) (lf 8117504248913009967172) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 981870486713761816) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 100062001201206) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 828737101985349640) (lf 1876163) (lf 1876163)) (lf 3440961)) (node (node (lf 4362346513) (lf 963883575726948376) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 13825409102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 8117450179329202356244) (lf 7584211023) (lf 7584211023)) (lf 3359103))) (node (node (node (lf 9740061023700435124228) (lf 105564055797824) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695688721) (lf 783718697629237288) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241820741) (lf 1004423672310235144) (lf 6241820741) (lf 6241820741)) (node (lf 16846250203) (lf 882806686598234160) (lf 16846250203) (lf 16846250203))) (node (node (lf 114909770817673) (lf 954842291477315600) (lf 114909770817673) (lf 114909770817673)) (node (lf 66524816023593) (lf 981880382721572910) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 1004410480989077554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3285391)) (node (node (lf 51129237020685) (lf 95663954444312) (lf 51129237020685) (lf 51129237020685)) (node (lf 869299194305118368) (lf 927843783054819386) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241477) (lf 882782497342357516) (lf 15638241477) (lf 15638241477)) (lf 3342667)) (node (node (lf 88859811120682653817520134) (lf 119854821228568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967755) (lf 16107110512) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577312605488242360368) (lf 103365502009386) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1080953530431176720))) (node (node (node (lf 13624254603) (lf 113260637192270) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376418857106) (lf 116559507521576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206597) (lf 891794096455729172) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249050813) (lf 1044956066809086000) (lf 17249050813) (lf 17249050813))) (node (node (lf 14161207443) (lf 116557896908816) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 105559559241780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556749) (lf 1044942872669577284) (lf 68725718556749) (lf 68725718556749)) (lf 3391773)) (node (node (lf 121508719730837) (lf 12214255640) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940565910645915652) (lf 12885688384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 7674755338759085572108) (lf 15503777959) (lf 15503777959)) (lf 3490139)) (node (node (lf 57727649128487) (lf 837755296490618908) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523155985) (lf 119853210615884) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662547) (lf 127555295051826) (lf 16443662547) (lf 16443662547)) (lf 10939727896))))))
set_option maxRecDepth 524288 in
private def p24126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147c1ed43ab86da0eaa1d7c36d075d10ae1b7842a9eb714847b6438786923d921b8c371070d046e290811a9eb3074c7ac4ed986e23b62373c3490dcd3d0e1bb8f5a9e77070479d4f4183923d0a799c3751e653cde3058f369e4b0dd47924f2986ea3ca278ac36b1e290e161b883849e0b0dc47824121869a0482126c34d0499094e1a6825287ef14941fb44d98a4213621c4c37107110e0e1b88382877f0dd41df43b986ea0ee21dbc375076d27660eb89d887e314941f843ef8a4a0fba1fac52507e90ad61a582b485730d2c15c42bb86960aea188c34906210c2e1a4830a86130d2418441f583a607d20f8c1d303e107de0e981f684f3075c13c427d83ae09f2225c377089511161bb844483df074c0f743a186e60e82252c5230949128e29184a28943148c25042b386960aca15bc34b056d09ee0eb827a84ff075c13f423183aa08c21d1c37307450e7e1b9839e87370dcc1cd439d86e60e721ddc37507750ef61ba83bc88930ddc224449d8a46127224fc523093d0d861a3836086c70d1c1b1435f868e0d7a270c52109c1137629084dc89b7148426d44df8a42137a6dec3731b79110e1bb84429e37071c7a04f078a463c1a785c1d71e353bee1a58f0a806700cc77d4f0183a63c023b8c0350ee13e062ae86229eff172c2f84f7d81d201340f94f7b8f0e1bee3d686fa9ef303ec08f4f7780520dfa7bac5450c451ca63d687288e3b01340d7426f8e3a09ba7b9c14b03013dc60e383649edf16b42d985509edb055408d4dbd80aa15fc1d14a6b817602dc00f437f86d20dfa485c40712151626229846908ca36f2166c2cd0b12251c1648a6a8b130b742c442cd931e2cc41668a729ed70d3405981209ed305040b34f678ab6165a383c7450e0d3d9632c830a870f00bc1c34f638aea165a7b0c5c70b8a15427a3c5750b2904461b4802902223d1c1bf4e7d8292026c0c0445b9ce636a422d8e7c9ebf26bc02d89069ebb26ec04788b2861b0d2418647178e721c5a7adc0fb08910a06140801f045e054c1874f59809207d2221c5210a46110a7abc57d0af21ae23cac225061509be0e8826e8f03097c55e444786ee03ec22346e78cb20c322c4c97f058e263a030c569007a162403087950f021b9a3acc1d30aea07c238cc7590e31091e0548246861f0d241874f55869219641874f538d7a184c3364f51838a02840734251869a09427a7c347038e0d7a7a6c5570b113d2e12685cf8ba6173c2a84ebb892a12f2111c1cf00e6088a691c4af095a2f6a581c3d1079e0f1475d4af195962e0c12d890695d72bac69f80c91ab92bae06580cd1a4525ee4be897b16062bac1708af096070b241678b0292f725f44bd8967059625aa7a4c5610d06188a7a3c74d0deb1ce437a4f458a8615143324eb38afe3aca122c5c1068a097c05482448f371edc3dc879a9e8702cc0734f4186723cfe36983649e7b1b0c1ab4f3b8a321b2c206852a9e7307241b247998142026c3cc804d003d03ae1b985250a460e8a072c0eb0336039279bc10508950a8e1a182a28dcb1b943a44f3586e6013c05f83a284eb007c7788275056d3cce03f83b892171034200890a9e631cec797c7c10e31059628c852b02ca3cb63c286558f721bfa329c6550ca61542795c1c9016603a20f9c1d303e53ca603f83ba9d67074c7594f278b520eec1db80190cb615421b3c34706cd0fce29280bf07e53c9603f83bc9e3f14640e18f1f0a563c8e3a0878b8f1a1e2a790c1c901d13c7e0e1835a9e3b0d2433085c50d710e1601a83849e37182c082827c9e3302cc78bc1c901c1062e2fd8626831306240cb818a9e2b15b402183928dcb1ecc3724f1380620462788c03102f60462787c6db0e8d3c3610c806e9e1718f409982b69e130044005806888bb17ac2f286b88227117407881129e0f18f409984a09e0b00cc1c24f038336066412886af057104862e582508237195c26e40718242003408d406f80e200240374ef986ea3be2780c57504220aac02881f49dff1e9408c4ef98b5602241dd47a581ee03d40d7471d8e3a1ec43d24edd86e2158c1c243f38baa0fca127c34d049d3a4e29285d507ed1e660b68175013606bc07a81d3014a007c0b681751db91e4e0eb8e928e2714941f946e38dc61c4a3aac7810ea91d663e087988e9f1ec43ac46db8db61d3a3c8c74f0f621e423b8c3711df11c563d887148dbf1b7c3b846dd8dba1e4a77ec5890a6618623a8c6dd0ea13be62b28ef89df70dc42af83849df312141c3424b869a092a77bc37107093bd63c486f18f3e1bc2779c12d0262007a778c12f0256007a1b2c34706c93bbe2ad85f09d6701540fa4b358e5e1f043da4359867e0d624ecc0f904f918ae0318065003d1896315853d0c4925f64ec8b3505b60b144be4b3593b22cd4161899e93b30b5415f82d31309129e25984b1094e2762749c0f90c0209f2747c1990342061a745c9bb180e12b45fe4e899d163a3c744828b1d453a3e14882831d1d3a2e7458e93050e3aca776c2a505cd3bae0e9854504e607da774cee91dd63bb470e4ee99dd20a441418e008d4b1a9434e814b06193bb61438df69dd7380c774ce11051637d2772cee51dc23b9e5d8840d11f53b965d98ee397b210244824ee1880e0ff45dd4edf809a3b7602881ae9db7097413388d69db300cc1c44ed78062047a76ac1c306ad) (q (ReplayFast.packedGroup 6 0x2f324d3c9a7135d41ae09984a4928b139c4a250698c9a3e5a833d06517a212dc4d45065895612b44d75063896e3a2a07fc10301fe06ba830c4370a25295627c84fb09ca295282fc02f00d94176217849ca0b7416c27c84fd126d416e4de84fb12893dee7bd813c978f12cc5e349a78962269a82cc4f909f613cc524505783760c8c36182d306ad415682a892707f6244a82ac40907fe305a829c349029606ba828c14b061d413e47c8403171d41364968403183930266048c44a097175405f83f4a03b04a480e5049a05a3ba27f3c3331fcd3e2e0e18f8a91fb0fec20488fca08f306c6228ee1180d306e80b8c0998120fec60d5017880e2ed2797cf2f124e24ac20389109ff7052c3734f2f9e5e10242068c089e5f31142058c068b3712143134245837e09143668f2f0e760d6a17fc1410ca213a417f901702d116662cc85390b353fbe0a58fee8e031b2c0e08ffa8dfb04a431981950e560a8a0f5c0bb03d60942062c42f0941030e0a08341036603140b180c3018e1c2437d813c818b1c0437e86fb0dc2031409e5045846e0c3a821c5610c45073601d81cca03f175480f5041849606a415d503f82ce40f60c8813ca077097c2f046f98e621be281cd01702cd40de81b8a590a0a301a81bc4fd09f228f281ac02d00d140ce1ec90318eca1e220a3c147022a060a817c26d05f9409e0949026a05b03e413c502b8266128a814c7c70cd9409e28e83410c6609b4151872d0d35409605580a915a93e5e3608f96a04709440f181eb05d140865358250a03f02fc128501d8c660a8a80dc013023140660a881aea0230b941b3869f0d42404280bc7050e691ef60a0864f0f7a05a237fc4fd0dfd4056113824ea0270d0439786e105fa048c13582b6a01f0784126824b0d5e403a808c1e104a2403e0d482b8a01b10bc7834ff786523fda805c2251e3f02fc78f50098122401e376874c9fb70d247ed5005805a1f0c00f5003834603a2800c57b07413e1e0e18f8684e308ac1384fff8ef61e127fec7050e813fee2df80ab01a13fe62e48fbc9fef3f1c1128365032e066c7e24ff58d523e8a138c271003d3fce36a8f389fe3051c0a4862a9fdf08947aa4fc182823f027f6c1470292007a7e0c31f1f813cfe0e48f3e9fd705340c34fe98ef61d8a7f3c14b1ea93f960a3811503093f8e6b28d5f078e35827f0c22504753f7e31a86b89fbb0e9c2e1c5c307b13f6e32e830d1fb3181435c4fd7838e3f5636a83649fa73f4c1e983cb1cd93f4e73883c91ced3f46330830e9f9f02a42e080d09f9b08947d181a31ea93b5618f8ed49f973c2c2704fc989fa1b041c74fc7844a1a74350830f03463e8a7e2cfa31f871aa41874fc18c9e0bfa7dfc4e11e160c327dec6d50be13eee3378fb98f4e1cf27dbc1e1057206a40904fb5816a3d427d9c651074e13227d8c065013e03927d7cef105713eb611c80e49f5716d42a84fa9813e026400f4fa789c2137c21785149f433e842524ed58c9e13f43608ed49f4b00c40524f9f8b8209747cf4fa3844a093a7d0cf0b06213e7e7c78f9d8f461782347c6bf0a0a050c32683a70cde1a3c26447bd8cde1c1e38387bc9f3702cc7a84f99809207ca7cbced5071d3e562ba81f29f27158c1c145898b9202d42f88eef0b120fd27c8c14d09bd1ce62bf83a08d1f1ce43dd45e38d5e128a2efc5e30d1e177a7c7c1b506b31b341ac4f8d8166093a7c5c6cf06b13e260598f269f0f1b3c1ac8f239e460e3a7c2ce71079e35927c1c65709bd1e8e3a187a29edb023c0b54f658f8601aa7a5c38f0f431e2c3d04f3d81660894793c5cb049d3c7e2ea824e8b1315cc2cb445b8b12116a781c6df0e95131e32684c69dfb0f247104ed58cde1f1e3d387848f8b08146f847c3808a011c0d747c18ab61652379c1950e19034606885e10de61e8a3dfc5c907e91ee600880668f6f172c12647b3820a182c13f47b18012004c08f47ad8f4e19c2140c1d705011e66018879884eb0d2c13a47a98aaa3bf23cfc34d1e9505960db81648f2b0cfc78f4247868a091a3c6c34d0f291dfe19f8f3c8a57067478143b186ea3c9a1adc33f06b50e4e1b683b0871f1464295436b86d60e3a0efc36b072507360e681de83bb07340ee43ad86da0eb2150c34305410a7e1a1829e85f70d0417d4745867e3b521abc33f06ad0d5619f835486a70cfc1a9437d86d20df21bdc36906f50e061b4838088530dbc214439186d60e421cac36b072910961b78424885b0dbc216442786de109a264c51b09910f6628f83d88e871d143a147378e8a1cda396c7450e591bce3a286f2832b1e340ca47058f1a1c123b3c78d0ecd1ce63c6877e800f1ce400346ed8e721bb2374c7390dd11e763cf879c8ecb1e7c3b247218f5a1c823d3c7b90f6d1dee3dc877a8e631ee4398470b8f821c2a370c7c10dc11d863e087608e5f1f0439747258f821c923cbc7970f4d1de63cb87788eb71ea43ad471b8f521c6a3bbc7b30eed1da63d987688a6f1ec429b46d98f621b623b5c7b10ed51a6e3e3869a8f1f1f0c34d470d8f8a1a6a385c7bf0d3514de3c78536832b1c340ca47098e160652370c7090329001e37080068db31b6400346ff836e146429587850f721bfc0a081670f6e193c33687830f821cbc14682fc890300d4240838885f30d0417c42fd86820bf217fc34105fd131e28d84c687b7) (ReplayFast.packedGroup 6 0x88c1bb8f3719d6074429b8c010a4614941d48c17182612b489642238a42121c68f84c11849073e29185210a6a17cc1d791171a3d03ae01385570d561a8c290846b224e1d1c3a5879701d6121c6128c2909ce13a430c8c2f148e17cc2fb85f50d120ccc1778ce481d711ac2ab85230a420ddc79b80fb089617cc30c86690aae0da465a8c9f1952074429b859d046a325201cc5230a4214946198c13074e2ff2003c007039e1dc4180822319fa0f240138cc50aae110c68d807506da148c290852506de2fbc5f88be510ee0e04210842307521d1c36c853700720e34075436f8886114468d422386020dbc22f83cb011a088a1b7c3cb08860234355819f034e148467c84c121f22ffc27a84f7180628e419d81868603110c0468d0b1a1e33cc1e984570447067c0d3852117e22fcc27384e917ee28d43418186839f110c046819f034e14846458c830306321c26081cf089e29120e7cc831916110c64384c107961aac87c852109ee2ffa003c00718e901ce260842a800f3314226848508fa0c046668073039e1c5c68d8d0f19fa0dbc2ce8557004e0f241c087470e9a1c543b58223199e33a407985f90852001c29b8495007203ae2b380eb1a091c5e662844d090a11f41808ccd00e6073c0d386ab0e2e342c6798557004e0f4c1c087470e9a1dac3ae85350ebe44fc670475f88fa342c1b7844d0a4614940798429000e125401c839d1a051d763b5871506de01cc0e78223199e338407985f90852001c29b84950072159c0758d028e2f16746688cf909820ebc3af875d0e2e1b7c2158cdf0446333a668c59d0796155c01383810e8e1d3c1d78cbc999f1804177c0f904fd088e1778222999b1aac0d38ccf19a2334c66a8557004e130489887470ed610ac666913f8c0203e413f8f49061d0c0623e8485089a33146568cc1197a32d42ab802707a6449c26080750e8e1d343b586ed0856327c30080f904fe0c04654816101253cce29085251e6544f62b2909aa0df148c25b906ea22742c40cf81a70a421dc4889513b8d0a143a89cc5f90851418e291906317f53a2e2918e8aa197148c29084af219544de23c8442a26b148c2929108a2671a0429084830a1d12062b18480a2630f241c0447b88f64442897c60104fd4496290912d074e4492896c525225926e61fd84011371270e4d98407138544b64e084ab138944ae7dc866a939714844e5510f8a461484887512985760b9a893c3d3070144964ee84ab13bd448e4a0893f09ca24da4e6c9e712ee184c4f24945928a27344ee84fd13c1273627484f113cd272e4e589cd09d224ea890c6010c45447e2728beea23b12ec88dc7770e91348e29184b71a45446634084830c49445e07d844aa22b12bc59351118a46148488844438bfe110a889c1810a21444607d8444a21f0ddc79b510d8a421494885c5a3076d4426025839c8ce31b043384fe38cc6055c1874fd39fa63f8a883c1d304311ce602a8738928b24fc4a28940a20b431c48f41dd808607721d7c07507960eba881c78f22031cc417e50ff88ba164a87ec573073d43e620f84e321f143ee31f84b882270a540ae8112a1f3136426083cb17e143de2d183baa1eb150c0f950f38b560ef2878c50f029a1452877c14d09c143b615281f4839b15ac0e650c5854a09f2835c63d20d51c6e29d853907ba0e7c00883ba8e1f08ac0a9830884d30774134871b0e1d10ae07985f908551c36862870ca147158485150bb805642ea875c00d002e0292871c55b21c543a61a4834b20590ebe26083aea1cf097c13389508dcb0d241a690e480bf008c1bf86e500bd439611d85a50461438e2f685928e131ca438450e18a8616ea86fc5610c4240ee2a485ba8e33097c81d8719048d2ae6133825f157143762d18f28940315845004ca186960d1c4bd8ca0a1b715243114ca185ce328286cc07d0461435e1a4834d21ab16ac0448230a1a7124c5fd90631369433624990cd1369434600683888927124c74584ab095e26da867c5430775433625b8bfaa19712dc618461b8aaa0a3430d50c98dbe1d4a863c4af096e247248fc91f116612b449350c58a3e02b40ca461b8bee186a47ec8fd17760ffc48150c38afe01540fb50c1802207da85fc5a31e4942f62af8384a17701a485cc011014942de2b4836aa16b132c79250b380960e8230dc63f08d2186a858c56508fe3b62857c5a30b7542b62af909aa1572c0412d8ab0a153180413d4af9862e2be2853c48302fa01c2852c01702393b5e0be8ed6a14717fc500c6810c5127fe50089ff063228327a6c5691e9942862b983a0a13f11f484ec0fb0239426e0178ef69e8717fc7a15099809207ba81dc5c120751efe20987bea12f0c8c3bf50958682193c3855093a1262bec18c8af2a1270c741918b4ea123280c589831f15e5423e2a2839f211542360ea81d30499422e21f84a49fb318247ec50898c6209b416282a0a10f193c3375015803e29ac80a50858aca3c12841c24f04a208a40f28550a103068427045c3815a170a814c4e70c9a1b040db8fc9064e40a283fc1570cc6137283ec0af0162007a83dc1410c9e0bf283cc3311ea941de19a8364a0eb1ca439947c78f8e19c2839cd311c1e082c6f147bd863e1ef2615cef3094513ae27884eb185541c625b84ab093a26a217fc1b705fd41be25784b5184141b64d58d239a46))) (q (q (ReplayFast.packedGroup 6 0x41a238bc5c10e311c0620287008e2b1b347cf46ff863a1bfa29bc4650a6d110e2b78442875f04041d7403989d200e2374c027226109be2ab8f7682270a341374025804a044a275c4e909d51b8625b8bc6848b099c12246d9815a3f72358c1451f651aae23a90a28d471b541b34421825e10820e6c205039919a631a908a8c8b0c7c83d461b86623fba30cc1b71f9117de36787448b9b11f47a14587816a1efa2c1c1970346039a2b5c8ed16c2100c5af4569a0e6082469d45679516100c54845378ab20dfa29ac4cb0779149631e902a8a4315bc2b886b88a23071c83b44bf8a1212fa262c6310545130e19782251fc513061c7903107b512fe21784bd829a1372249c053073911ee0d081990305115e009812d211d110e2cf855b0aa110a62bb839e8847013c0d7442183ce0ae2208c409081a2eca1a9c207041a37c2123c25b06a63cc412343af834e06941c6cfd904fd0e0629280b5035d0da60e983730afe194a0efc7f70ff215420e8c1b5037e06ec44c41cf911612b4448419f837206f4493415b95c602a44934137862a0c5c504411184da0a5a087c5ab0112142c1de40ef866e3cfa075c5cd0aa101ce354871280bb1b3c3ca4041810e134c1de403f8a42406201cc143036e05a2003c03f226e001c01c80eb1a3500e600381cf007200fc0e884950aca148c0cf81a701d61dc463a818300ba010484d8c5f027224f202ecc750a46426c62f8139136901066388025011e010484d8c5e808300f409c81df07020172003c1cf007200fc291819f034e14842718007092a1dc40c1804100e62fec2778c3080e7148c29084fb09d22fe2020c5230a4228dc52584e51499001e2718039007e44dc2b2819f034e160c63680070212060c0af852121360ebc62d4039807e159484d803f0aca44dc0e790b10ee2010401c8073092600fc0e7913721621dc463a803918b604e42b2804100e63ccc8928d0a80e731d42918521213601cc62d40398aca44dc8588771008231d479984952136148c290803918b201ce09c89b513a613944ea40398a46148426089d3219600e2020cc751e66148c29085251a36343c24a909b18be04e44da89d3074e26fa01fc58300e632b409b803f221e0e342ab802906fe1d2c3bc81cf0716056c88786b1085100fe09b8cad071a155c020803f022101060768423008100fe0e7803f026e32442108049195a0e342ab802906fe1d243b4874b0ef21d1c3b58cb9193e03bc142810f194a0da4211820f1982003429383cd00d612fc54180c10b0a1042214d0711355056e75d8cbc821f32f424a9138808303c40778ce4807f0fe409b8cad071a073c2ab802906fe1d2c3bc874d0dea1d1c3b586db03a2145c0ad84e306d210a40ef84bd09760014020803f0c8a043c0db838f0f0632f4213814318961b82214c15b06d2110a0adc137071a073c084852302b6108c24484291391108e29185210bfe112a0adc137195a0e340e7855700520dfc3a686f50212148c0768111021e056c211910f091227244e584951a35108e660842302b614843418944826f32442108049195a0e340e7855700520dfc3a486dd0a46148409b85ff08960034691806d03f23d32222c04900d104de0e78429088a32b41c681cf0a462f342ab802906fe1d2436e81370e8e1b6c0e8836b03be00fc2918521096e161c2df84010d960e3c3c1876107b22f2c1d39062888b32b41c6855700520dfc3a587790212148c29084e3091241bc22184b9223e307a221c1cf0853125465e4421884204e462a44219356148c2104423993e0a246544421a0ca26a2000c00106fd0ebe09c912284df03bc2fb826f0c350ea61129078871b0e341d4846708d234021d4c455071a1134221846719f10e362b1844d0a4614841c690d108890e3622a8cbc86df159476c407398ea001c66286ab034e14841b78cbd18ce42fc3b89133196a32b46608557078e115c1bd87470ed601cc64f8ccf047241121c0c6e90ead0df61be911512ed0df625584b712e90dbe23e911086db158c782436988ea110a08fc017023d025600b8118800f4434003409381f20462003c00718ea024c013837c8127001c63a848106de024c6568525012a0f3c1e484151a11025664d8cc50aaa0db465e8cb508b201d404a838106d232e2049c00718ea024c1be83c919690df62408cac8127001c63a8481195a32d40038cc506de155403a809286df31d40038cc506de12048998d111a0201d42ab83c9012716dc290850f0a2611340ad8381200e024a1b7cc75000e0dbc8998cda86df001c63a836f226634421b7c37d07920dba1bec481226634021b7c075198a155c89980951a2e0df41b4c0cb20110256662855700ea149404a841b089a03048048380812b33142ab83690e9a1bb429085250a22106c0ad80c101290db623b911086d30f241be40eb8a4211fc89d9112800f02340cf81a7000e03ac6458c8303060f2c6478cc50c7e0db451e84e9180d03ae0038cc106d203ac1e58e8a86db148460040eb9982001c0758369079611ec662863f0a42347c2608bff0a4614842558bf886d33314688863f0a462f6c8328bd081d703ac6564301898a130c37940eb800e33046628cc90c7e07440754223809201b20e8c56b0ad2073e2918525192236f465840eb87a6009c2ab83690a4614840758d1108be449c3a3874f039e) (ReplayFast.packedGroup 6 0x128c2bb83e3148930d6357809f0132105410d83e303a630aa4ebcc4b186a275c4f14f378a0a3cda61ac4b7095e30d2841c4ad149e0bec61e4c3ba22630ec84189d7226d30ee8898c45187644ea889d113210644dc255899704ba256a841c4b7095e420a889cc45227612b488951578aee0e8a8aac25d15c9454e8a984e096a7180413e4a23816a0fc2505ca0b16022d4c18d8a22a2a7137c21b8514a2a302c402b514f80a241da8a6c1c3036e06f4499514b870210527becbdb17ba184c5864b9188661b8462291371efa2e425b8cb71144145260e280a101c1451e292906ca28b15dc1cd4a37833228da8a1c0b1025e015a89dd13b13d1450600a80110012079c7788056a27f41dc10d4dad9d2e36b41468e84a277267c12e8962a273263c12e8952a26f278c4cd825d12bd44ce615906ca263108413a4c2b9db230aa50ec31506420c8c50e4fcf83323f3a896c10b1e65449e4cd81b114414496251906da0ce41b2891c98f1706447e25b8b7ea22f1b8483650d185c20b544b650718c0241c2847c5d7211e4342889cadd04ba2e62888cf7d16fd420e8418ada9efb3df45ec510f8d921b345ef4ac389562b0a886c32120223ff67fe816aa1f30c3411850d18af2086a865cb8116fe10042038b869d133a2458850b1959609745ef509584ba2b2a798c55b1e612dc65b88a56a11f1adc35486b50d421484798853b0bad2dc612e89f895ef050c0a08b70943714142788bfe91170c8c4454163836a0c848088ffd02c5282e50d8a0b062e2bda50dc321062a286a4fec321064627f283bc6b70d521ad43509076a117169c1dd5087816a1052622cc45174209745714f7d84ba2b1a2b7c56f1ef9420e61a825d172d232635b86b5118f01ec03c81ae8acf159c46483fb118d41ee027839ea0f309b480e50779eae07da2b7c56f0af208720efc4ab03bd400e0cb9002a0eb122424885ff0c4541c6745848ca0df0b9c107906b02663a2c15d506983460c425c8c4b71721419608587069f9306647e44b35966a421a831c4b70b8e172435784b520da04c44368bc310d610c47b0504587161292820c123057540fe83a82f88e0f193427881430e0d40e625a8bf2972312d45c85031880226925e8c7f70dc2419468f8bd093af12ac4eb502b9e52138278ac5091e29409e15e8216a04707540e981d72081406635784211df604cc2148e8b094940563418628a02306d41908356a013074c10b429f88761832088c125022209b414f871ea00f15142a485d69fdf138477c83108e0f059c3838f529fd30c94327866a9fbb0adc15a812f03e53f3e0d480e89f9306a40734fb38636030a7cfc43109413e460cb83649efb07dc10e479d8d8a184c3ce86489eef074c0eb82b49e871ecc7834f37a12a193c18f87b50cd93cce322831f028240e2798c56f0b253c8e17289ca81d717440754ef582663bd48354f15886a12f277ac60b057504c6250849d02620e7a76cc37706e6127275dc13305763c1c745c1d706ee182c2a8452b85ca40440f0852a9b7b00ac0364d9789f60e3a691c1d503a626a268fc4310939346e2188f068ad315a410390729a2f13e41918f230efd32960e183211949344616a894e9a1f0b4c58846159816185458d4d0b8d623fa436c4d0989c206842524d058dc22f0c25a8bda9a0712dc5f14d01874e3ab230bc617162133f64d183fb134933e625b8a9299e70e942704ceb8e520a8a674c6bd20ae0c8c3098c94948b29143fb821a99c333847174ce59f323df2670c1ff1ba5337e10581fd1bb11ebe3d7821a99b71b3c0dd84f91e46415a285c50b1f21335682a891099a72b441ff8ad498bf317c56783ff15a5317e201840915990bee0858c5e853f1c94397829f047e0bea668c1330575317e1938c5e8acf10242b347c78d8e184c27e8619064e1f1a666c059043533260f08218948f29642598a468e23365c3888e38998338c46ca828d1bf519c63d386708e230a346ff41dd8e22077265ec9a717b132e61738218996b0e2c2924cb19c5e082c69b4cad824a1312652c4fb194932a63678ca59e4617da3d5c7a70f55327e36586fe9617086c0f082e7043d1a3e3478b0a993712dc5c14c958f5a1cf2648c21b03c20b9a647c56d0729322e09982b8990f004c0344c839dea033a0eec56d03b931d60da8c71864a1dfa636c41501c91dee3bd873c98cf06cc27e861918be1e1c3c280c70df6195481f4c5f89fa1864796816a98b71b0437f4c59873e02ec1254c5597fa01542ea8428989731144f48c3b895a30ea619c9a316f20b845da4c29829e18aa0fdc20903f63762612c20703f634aa60fca651827251c08589f0972b12cc5ca4c0182ae0c425fec05503e52fe669581ff1a75269e25b8bde8dc31b844d34bf1896e22c25f7cbdf17b212dc4d64be58c9e409a5e3c4b716212d7e4a884b715752a2e58684b712d9292e005801100d91d5671882871bf51c4638887551e2929161f187af80aa0e7a3cec79d0f5d28de0d480e093a71d04085870502d5272e0e4836693930aec17449bf87be3be24dac04b21f926a6059824a8f3b1e742ee488b8c260b5474b4877832e068c07047f9838a06023fbc04b073d1efe78584a08f330714070479583a61e623afd08d20291d762e790828dfb147437e47458176408a2a6c25f1f9d09d62a68274848f06fc123471989ce)) (q (ReplayFast.packedGroup 6 0x172436385bd05ce2e94499899112a2264c4cb84fb015232d42604ba584b624c44aa8ca5129d2e760e080cf096e02ac0548956972b086402488e496ef0fec4524abd8bd245924f4cba5096e05924efc5e922ca05924c6c5b90aa124ae10f8219009241da3c0c8f9125a244466a81c30d9e345a38ec8f9125a1be40e186cf212e1d043c58cd5071d059604685e902ca22cc4f48963133e17245c589c5007216dc4f540398d4214444a18b110d521b0419386ff0c3226343c1878506521d8432a836106ca170c01c82e5032e0e947df89de82cb2c442f486a90d4205944958511144a1e0420485c50b923ca44b085b715d11ad635b86b5229e1c740fb4961837a1b0466d84f9157a2e3c1c787830ec21b645ce814d09be14245ca492b82ca06f45888f31011a1a8449589610b922e2c2db8b77057a0d841b383290332087c10c8049174e41da5bbcf3102ca25842e48b8b125606f4588808d0d421abc5bb82e508420d841b3832903322e9e88987b31e0e420a5c5c40908062faa5bbc5c9204a06f4798808d0bd22d1c83b87bf14ba1b0481b8ccd174d1efe0de8b110a321aa435086af02160bec5a681251f662ddc841832906ca065c0cc87bf06192586837816492572c440b285e90f021724046896112552b463678ca4944b2e2c12d8ad092c317a42db87809257247c0de8ae919060bea48fca2504b627ea0b2cb110bd21a840b2851112221e0447c85c919aa336c48f4165811a17a40b285c9162222fc0de8cd505f6247e2db892c82cb17a449586cb117e247c588810b011a1a8435784b31236334c19b836503323cbc48884fb12c2059406281431245334e45f81bd162224b479782fa923f2c44085808d0bd21aa43c088d911f217142e486cf02c604fc0a184b31246246c48f842f2055320e827825b19a52e9e641838e95d32ba412d8ba6a2cf241c4819165896e228a8b1d0eb1e253426684898e9a230b8412d8d10a2bf041422448d991b2457c47c82db1141457e16982d51165236658888d905c22272647c8fd11f5010e0218c8e91cb00ac03448c18d82130245bc8c106460c9445b48c191820c84472513b84b606fc61a8931064a25923f8c7db0fba3d823f5c7f104b61faa873c7df04ba1f52855d0e7119d2aa6855826704be2aa2873c8e304ba2362837cbdf04be2b2a832c25b131d044630981109e6317947984961a20a247c89c84ab115524964b08924974b17a48964961974a099c4b04925a0de249276dcb7f04b62b1a5f8c99b16bf096c4af4ae795c6096c5d0499f933e096c4b147af8f022b9c5af87ae974b2e7c12d8ae096bf099c12f8b5e95cf2b9c5f8892495cf23c412e88d08f0341943c08ba504b62b9a3c0cedb0f014196832892a93d327a44b1825f116522c645890e71142097444d496184be2aea458c99d1162096c4b0513992be278c12f88aea25b228c4d6825f12a542e685c825b13fa2aba85cc8e1064222f2837c8d504ba23da832cedb11f1418e2468491085e144a56ed03115c612b456e5031896e12bc56d501981f6121a791c00f00320292684c2db15f532e618e8a14993f2b1c12d8902968f002485c47af9592096c5c046f9924e24b427e88be8bd32d1c05086a10a221ebc03186f90b9210a48368c9f20ee342435085110bd232e264fc0630b9210a42e285c70b6a327a684cfc90bc533f635486af1a112d1e3d786f9168e1a8479180630b9210a42e285c70b6a41b464fc6af20de40625a3cc9f0df22d1c4d785c90d4216f48188f3901de0ca479b86c719fa24d44b689b10dfe262279bc941130227044db89cd13ce262c318851f0d7a3cda818c6f9168e26bc2e489ab126a263c4d186c719fa32944b64bd184da3cca5a3c7af0df216d483185b50d5e17242e38bd0942328445768b4b20ca2d1a60dc6bd17452f46439887117b62f447b046f98df21a8460d8511227226b260dc6f9183626b264fc6a1057a272c4bd4c1b8df2457c64f86a122763ce40778329225a306a64fd0311355306e4f28c1b193d457e37c89ad016a1be4350913b1e72072407783290472039c1fc8c9f225b457c4b64269808609a284ac31b169d311607785ba8df332f435086f91396425435086f91396311237cc6a1057a1be42889095057a1be4350851118891be63d780590d421be484a8f391e4603bc1948313096e28b45638bdd1efa2c3459c8b570223042c32781108df32c446228f391e460ca4077912d145a2d245b98c490362042c092826d0df21912896c1bd167a2f8c5ad8a3104da13f489650df8d02437a8b0c5610b75457e4d589b10f8e24d264fcb1113ca250c4f58c9f13191c365048aaf165a2c74576870d15e941960d890648df31be409e513ba12a44ea8aec22b011530a60a98c28a2b32fbc84a9158a2b70adc10782baa2b344ec6228cbc8e1b06c41a281410c9e18c428f870ca12b444425b9138988b44ec6229095193544de43887f3225312dc43551138d5e0adc83b8218a11f083c894489383ae0404315482d9126219412e882c989704cc8364c358d920d5a522d03718911ebe2cf86b70d421ebc79c81c90472039443b8a370bce0e0484747af8d6e1aa435a86af148a17242e3845d0bce3f3c83687af0945291679886af20da3b6488886e1148a03947d88fcf0132128c250821b00aa10cc0e9801e948b3cc43578c35146e) (ReplayFast.packedGroup 6 0xd8418683a505ca3f2a0b3c4b702cd0e8e204840317d9059e1d181d10d92172458890250a522e2c0b389fb0b92290c36081bd0b7a1abc2568a47149e40dc51e838f09821e0c1c5876120ba1b64529416782160c9c27e86c1037a1a8435786ff0c32319c3c282bd0caa0d841b384ad0966059c194819916da2da40628af68a53172481286a11622006c2f486af209a14a415e82c306c20d9c5a6832903320adc3d984ad1e0e30f2294ca5d0df612b42598529187a30bc605808f0f7e0b9480685131add1bee5888a5d0b9230740de85bd1816023c27d87bf098232d484143a3896e0e8a37cc7b320d50e8e36485e9117e235c49686f90b92244c05686c1037a16f435784b3123644144888cd50c3213043c1838b0ec2417436c892283a31b242e485e90d52074438e8bf10bd21b242e486a903a21c7457380cf027e1eb45bf82db037201f412d90b90746415c4fc8ad30e7e1d0425a810b0df61d9c56b870715be10bc39080cb019a40f40b147218b7a0f6c1ec838b074a33f238ec6a90bd21b242e481d10b7a1c74363872102ca20a44c9893312d602ac20186130dfe186481489870f0626643b0815707b20e942558fa7132d20a6688825b227624c44ab874108061e2c30c47218b7a17a436485c90d52074425b871da29a2c444cf891f15d2409408583270d8213f438e8b8f209e1304633838b12f612b42928b988e3b13f4360832702160b4c2b780cb18cd074646c871d11ee249c45780cf1252238445e81d1116e30d430984af021612d439f873d123a1c1c48b87210f4e248414b842f04d63fa447781571fdd1c7646c914d0e3a228444c889d116a229c84b87410f162ddc30c47dd896e23e238ec4b70e3a2c423d6cba304b62b92393c4b711dd1bc60858125059e09b40a08fb3195a1a5c8808726822324a447788bd11aa044447046ef966a3f02364c5e90dde246436485e9096e44b2377c5e912062af4364c5e909df41bc48344eb86360c74513419f86420c5445c416592ca096c4d0401b8d42006c28881650bd2067c4cd8b5f115d067e0cf801b02ca1a842888eda833f0594350801b0a2217a403d819f12b612d448b85b50fe2346c863416b82d61f6a1d1c25b2061067e350801b0a223cc447a416b90be096c414415b8fba20ac12d8860827f2bfc12d8aae819f1b2460d407d815602a4569407b95ce249a00dc13f0d42006c172823906c1006e00d816513ca1a8409f895b0b923cc42f486a90b7a2d1c2db90771e6e0ca41b28197061e01f410d802b0149006e4ad85c50b923ca42f48b47027e0594798808d0d5216dc0ad801b117a27e45208a3b037202a41ff819f00b200ac06780a50dde01ec3b086d914a23e9c2578a4c803704fc0ad85e91e62256c2db86a121d63c4c2e285c91e522d1c0b286f105b6042c4e9801b05ca0d841b38db306520664889912f0c7e36d200dc6a10056029403d807d003617242e28f290b6e1bc408586a9011a05ac0d890eb1e262d1c79185c70d5e41dc2f382390b6a0d941878f61033212bc1d18fa70a2613bc7cf84ea89df37146ce8da1047e317a1d1c3a309de1eb24e9c13f1e62087c1728f310bd22d1c89f494f864e1c1a277c6a90d5e138c26f894f1a3e13ae27584ef17fd253e61884f118711eb65a28b6b17a230e2381c19906c91bc6354808d02d606c45a38aaf163a2c5c05483ff033e016401580cf014a1bbc03d87610db22ca47d39114833f253c89f416b83622384494890d02161af430983270a0a1c1c257816b124224743828fa70f76055c336864f11dd056e2f4895b0b6e05945888a59033e042c2f4895b0b920594603905514b2056c58889271e6202346248a45064e05ac38186f1019e01643d6894f85ca087a3d6c5e902ca056c046895b0b92301c82a8927148a29645888c49064e05ac38186f1019e01645a38f31227d04fe4ad85b7027d15be085910c827f15bc09f898e8adf04fc4ad85c913be17a455c8f31168e42ec214856f095e14945be413f92b6277c55c825b0d92344409f913b1262253c4b289550e7a27f428286130f5904fe2e285c91e52023435489f70d9206fc555810b13a6058c271813f0286137c56249d393fa274c8084ab9811a247c512899f15d22c440d9810b0a0a0c9c0b586550e7a415c5c144ef8a0a13bc2808c2693bf277c2db895a93d3087c155821a93bf17a40b2808d13bd15be173856e93bf23dc85c88af117a2384494890d03a2415c08585051ff9256e0b285e91257240c48cd139197a097c56348f585ce24aa469cab91726096c56c47898f1223d2464cea10c7e3a8a3c4c91904ba234a0e5c59f0b7505960b289e90b92277c0e58409080612dc4d941cb9e6217a446089e90b6e072c17289df03821a8428889e90b92171c0b286c71e6202342f484b7168e416c0fb838f04361e2402c86f1173923065ca821e839727a42e489df159a05940e580a30136172446041cb82ca12ac25b85e903963cc44f485c913be2b344ad81c10d8e023410f892b00b200ac0528b9d11921bc40998789219a365c49e4acd8812100c566825b170d256e4ef89e90b9205945d280a30136230625b84ab0b6e07042de86af12b6096c05487ef134226444c9899709f223024adc1c10b7a1abc3f4896512aa255c4ad84f901562306615838b11812e960b284ab096e0af44ef81c113d2)))) (q (q (ReplayFast.packedGroup 6 0x1b242da85b70d4200e428885c90b8e17142f486a9015201f403d815b02d61eb40678b8915762e342a883ff027e006c30984af16a22e5c18e864f0cd61eec3b386d90b862e6c1d2843b21dd02a60b386c90b6e1a8401c85110bd201f403d815b0f5a033c09f801b015101f60b386c90b6e01f20b3c6c90b6a16dc35080390a2217242e385c50bd21aa40b388a5116a228445787cb113622cc45387c909f21af40e183fb0aa20e3c3c187610b861b641d288ad21de3c5421d84a71151059e35080390a2217a40b387dd11ed059e36485b50b6e1a8401c85110b9217a435488d903a2059c49488e1121a1fc467484b509da245c78a892082cf17a436485c90d4200e428885b711b212dc0e8401b8d9216d42f286a1007214442e385c500361aa40a5832f061a02b42a8827311e902a6309825b20ae0c8c55a873d0c9e1e9c335407d896e06e435080390a221b242e485e90d5216f403d8b8b00fa02a48128a2502ce1b0427c83a520660e3a0e8c07b0f022c420b3c07b171601f45888961144900e601c85b70d9104f62828c94824f255c12d8992822335b40638d44815b075411d40a992262b5412d8b8e80fb2ba449640398d92172400d85e90d521a840e88039015227944bb88af128227044f389cd12be01f40d983270a3e0d14088832906c20d940cb830d024e0af40564127819616d48908d74822325dc4f38941064e1aa435085bd0d5e262c0a0864f0222260417283672026065c0cc87b5056e3d4c3d984e309ba2512088c64f0d7a18c4136878f0e621912056c3450a3e25dc19386bd0d521a842de836106ca0b940cb8199130218c405689d502223c2c186898b0282193c136910282231abc25040ad930225dc35485bd015a0c345f2898a815b260435485bd04d63c2c80e86fd0e56050c3b389dd19e60f62054c03903a21b242e4801b015a01f4088813d024e059c16d80a914820ffc51d4167963a0ffc58b40a98d92049c2da80ad0196074401c81110036172403e813d0bd202a41ff8b170216184c19384af02ce0ca45fd829705ca35c48908efa852f15ac3788b3e82cf1a8435783650a5235d40cc86231f3e434a093c039145a006c36481d1007202b42e4807d022204f40dc86a10b7a1abc0b382bd05b60b3c1b08367163a2abc57683130652066428f8345024d059e36481d1007202b4088801b0b9201f409e81b90d4216f435780a902ce042c3098327095e0e8c172836106ce0ca40cc82b704d61ecc14b87230e3e1d9c39783db0c8a0e2c8358b6a87471b240e88039015a044400d85c900fa04f40dc80a902ce042c25783270a3e1abc1d18329098228445a28b2f1f66048c250842f096a2d0a260c1b902160c9c38384af0d521abc25a86f109822d9c5b58b6f034210bc26e872109c61d8c5b086551ed90e8e36481d1007202b4088801b0b9201f409e81b90152059c0858613095e0c9c35086a90d5e0d940cb819907460c342608a11168a0314294c0710c4a36e2260c1b902160c9c38384af096a1bc45b38b6b018a2dba1d1c5bd0d5e09ac78582970e461c7c3b3872507b632b41c584a51689059e28f86bd0d4216f43578aaf068a059c172836106ce0c4c1948199024f2bd415b81410c9e09ac3d982fd0e6a1d9c0ca83db024e0e2c8358b2682cf2abc1a2851f0d521a842de8aed024a1c341948365032e0c341358f0b195a1cac3b3819507b2050c1d284e1165102a60dc86a10d522c740858327095e1c1c6088c1502ce2d04172836106ce3bec194819704d61ecc0548b6482cf06e408583270e0e30542578c110d421abc25a86f1181a2d9406283290e0504f60dc85c914b2305c0b3813d07fe301a0b3cb1102161aa435086af057a0b0c1b0836716920ca40cb819916e60adc13587b31e66138c27884dd188104f62e48c170a3e1a845888327021606e4357813d05ca0d841b3832903322dcc15b81410c9e3ecc13587b305fa049c7998735186e13c43b38721188104f62e48c170a3e2c4408581b90d521a845a481251f662dcc1948365032e0664186826b1e16059c37b813d018e179c6b941678b7a1abc3928761203a0f6c8228c36822317246248a5b165a306416d851f02222cb408582db0d521a843578b4b024a3ecc5ba832906ca065c0cc830d1e1612bc2508c388223306428f8a5b0d422cb408586af05ca0d841b3832903322dd415b8fb30f66049c7838c38815b00e40e886c90b9217a435489271252238445e82db02160c9c0d88707095e248448e80ad11d2044419481571fc63be47d340ad8362042c35086a905ca0d841b38efb0652065c13587b30e4e02a679984e309b900e60e886c90b92059c05680a900720e8c204840313650e8e36081c10b920e8c49c89310156172449c85bd0d5e12ac258893d1276416c49b838f09821e0c1c5876120ba1b6449f43a38f8e18643c3872909fa1b040e086a10d5216f435789711daa02ac260896907160ca41b08365057a0b940cb819912ce0c341358f0b203a12944ba40398d9217242f48b8b1286258c4e28f5d007102a605681c10d9217244f58965074602a436385c9138e16f435784ab0962276c4e8905b137a13041c7838b0f0641743b086d913c102b636485c90bd2226444d889d116622d445386130d8e02b45bb86a1113a1aa42de86190dfe40a43c1889f115a1d84194815707b2) (q (ReplayFast.packedGroup 6 0xfac270493b893e12740d486af07e924e67dd8356926f146c28c8bd29267426c0724393889a0e4a3bac1a90949197e67e83ee8cb7196c32f85508ed302d41fa459da1920e422aac5591265154e28e85191799134e04383bc823f002c08f44598ae218d42a843939a3a0e0c22c8cfe814b02941c984d28a7f0e1424544d386f63c146324393814a0dec1c280a5198e0e4c269844d0aa611343ba876b0bea11ce65d8473197d134e7c980a48727138c1e88f930726122a207c5a30aa10e4e28d851d09a502966558cc707260f3c1e6853f0b3a32cc03f80a5197e168c85a8cba814b155428f851908b224cc2fa802100521db465f8c9918e61da40be85db081e029229fc59d196631bc29f8c6b08b217d43b687770aa514fe2aa84cb08ca14fc49c802908ee318a2cec555127d0e4e6638555127901de28f851b00ee16741c9440f8182103a1bdc56306f5154e28e851921f5134e5d6842f175d0dee6558cc7126e0dec26983cd197d14fe28e851908ca18fc49d837e89a7154c49e437b926e331c2a9837b079e24f21bdc937198e154c632894308b224cc2fa8021004600a43b686df0ea21d2c493837b0782150429f853b0a2e31346298c73195e32cc025817d00fe3ca400f80f509a5250e663893718ca14ec2a98cbb216a32cc49fc3c1127b147428c84650c7e0dec49dd11b09710eae28f851b075524e628d8bc09267116449949378ab6330a499c37f1e0617d628d851d0bea1092269c02b1e4a0fac03f84d3035e0364052493180fe007a496c51d0a3204e422a84bb01e21dac3ba492980f201fc38949278a3e147485b49238ef212ea1d5c075075503c628d851d01e2109a48fc03d072124662b18384922f1b4c1b049138d960e3a488c1c3195123f62b0903b1e9123e664788fd1762100c5d448f58b5e3eaa477c08921e5235e02a88d691d33b7c0fb48d992da016c46d48d78afe0e7a46ac6390945185e7ec827a8c23184430b48b79df222dc1dd48d38c0e180c35c48bf8c6a1ae430384a4917b2fdc58a861317e922e687b8ef9116f02dc12748b58aea07d2456c5fd0bf61ae2453c115022e29aa452c55b0b25227e2d8898c8f13234c3c442039bc637c41018dc8913b15ec35c489b8a42164a44cc8210b312096849882490df2aa485548698e7209442ea914490c3423400f8a6b00920942129c1d304a520ae007801500d520a60df8358904b2e1418a8b5c8f571eac3354821842e15d42c944718a8a41ea235c46b1ce23a042388da6809f0e840278712876f16a41db4007800e33121aac6cd1f3a0d523ffc02f04451fde2b185ba8dfb0dcc37e47f194de27c418b8a728fd727bc53c831f14d91b2661f8c4709e2295a363c6c90d8d1fa65ee8b7f064a28b23f3c6351f3d0b3e1678cac8caf18f477a44578c6a115a29bc0230a6d142e32b850a8fbb18f464547cb8afe2ff2334c12d0cd10cce1998ffa8603146c18047c58af231523dfc3e308511bf62bb85508bbf177c37e47ad9fa6434a3d1c6430c8e3a0a0efc00d002601b20e7c1df039e1ffa0efc1df0ff612bc44341df896e077a3d0c3cd078639b237bc6f708ca119c6d4478f93e629c418b8a748f0f169c1db4783950a2a0c2038a7a8f0333846f64763801e00540364761809610a2089ce7f1d02396c0898da68c8b19143b08ac904aa2e023b0c25904c62ada39bc56321351cd62bb83e90fed1bee02486fa8e63068426e472d878e35fa0acc08709ae056238ecd5707823552237c71d1aa111b61e883d31cdd11ae2368da908d63692236c46f08da39ca395c5e701c91c9e16f89e48e0f02cc07046c98d9209541318ae08bc31b2c7a585e08dc31c1c370472381ca21dc51b914a8d8f1b1c53b472186820d6a38fc57707c6175a1acc34106b10e8e1d18bb286831e8c1a0471d9c260f2470a470d9eb643da383ccdf17f11c0e12c826310491bfe3f38821095a208a37ec94915260b8453a4205840a34ec69582031a610816102820d04023762102cdcb040a383a37dc57903e51bde73984691b491b8669687c51b911b666998e1b040a3732364cb9f04b22aea363caa104ba298a322ca6114e60974542463194f62a141fe8a7c898313045d8461990d221ac203886e8bd32a1c54184ab1501177e5bc82dd1345170e2e18d3687f70fec5de426984d22ed22e2ca87150612dc4a345c39c5e08146e9456b8c16457a0b5c16b0ad515b65c08b79080e2dfa165cbdf05962cea294c529180d15ae8a691268a5340e44db44c5a02e2f7a260cee117b1129e3708d0513550d6e366835a874710045d442a18c620a821a0c6cd0bc10a5e3d085de81c706640d480e284d312dc4d141d1896e24d20c8c191079a0f0c75241919d5e0f04754416ba29a06ec0da894082cf04142464165844a052c197830e82b70314289413f82a2454a09ec56d04d1049e2898490819f0c8c09e901081531584890407d87923a7a03dc3410c620b14136869b0e5a1cdc01cc4c503220bf200dc6a10072144436485c90b8e171435485b70b6a059c00d8165133e049c3f586bd00f61fbc4a8899b132215440e08acd09f20e3c3c187610db2170c4cc83a521de10d421d84a7132901ee3508511024e02ac4cf86bd0fd61aa42de825b037e1fa44af8c5f12aa154427c838f0f061d841ec83a5074e257487784350876129c4ac401b82ce) (ReplayFast.packedGroup 6 0x1d3c3a686e90a5e0eb2522ca4301de012c0ef87cb226a44241cf84290a72150c52285ba948f15ec31e90b29487290c2e24a458daa272c1a386d51fe60ca4174838d1329290e4dd87cb05da07ea51ec15322b928ee4f88c5b14dd28d605a841301cd26ee2b98f6683f707ec4dd4a278096417a512c4cd0cc9271e4e38d4a89e713e42798a9a942713542474a118b921d82338c4fd18e20c94338873c93ff167c2d086b8903713d454a47cf903a1f3c12d881a929b2a9c55284b7129927f629c90e093f718f475d49f7867a08ea4fac5cf0aa2169412749ef9e0e3a2c4ac49eb83223ac475383d31ae5260e339867509211bbe2cf85a51f191b0636084fd0ddd249680f908b124925e629d90da820b26540828f06924b3be412648b1930625e416482c3160112ce45884b31249279619a8f4e933b2cac20488e292f325e415f899c93c327846db84651b71278623384691d55277e80f8ef8925f27d425b892e92932a4467c894893072bbc4c182d31665276e6e084611b7d07fe4e8845108be11944ed81ff1c6638d43558e3893b7376c6ea86ab1bad275628a8513099612324e9d0610a2904fe09f851293a3373c0ff8e22939b38a40ff8dd0932715244c949c783fe35624e2c3ff152d270e05a80af077526f66a783cf1c1526ee6e581ff1c1d26e62e5801a936f1a7c35785f093671a048b049a18b92455a4cfc0b304a1266605a85c908261c4a4cbc40709f617824cac63d19a1264e114879e8e1311d43844991877a261c87a498d8b5213441de498b87ba235a4c3c8ef1e3e0ee2491c9230ea51c6e2a2853d0b25167638d83dd1dee002400590cf073d12562b28ef6807b00f424a859d084d1c262ff84cb08910b3e0928709059d26060d9808f0a991ef628287bc92eb0c5c7c746f98df23bea275c9ff143a13ac5094971899617324b7c33706c91df61368e84800f001c45647658a463f7a358c4f91f2d194683684c98fce129a1d3c53d0b750636133840506b105161d38651028a1ac4264877d031a1d941ec42f982820be2052c1c7014925a6248853509192566099863d1df60aec4abc1e105d91c66203871892a325444f189b707fa27024a8c9b9138524fe17682b889930e3c7ff84c885fb1a4c17e43618daa0d8245ec337122d18561468df280bf1b544e5403b8076155c02f4297881a0a5c79d4039863a00e2308c8bd0c22185249ec93d1a1e26ea49ec2d505c225ba49dc93b1dfa389a49dc3c5079e387a498c6af0df60ae2489c5a30779076e12a81da8f6b1a9c252407d80fa35a46b683c11ad501f603e8e9b078a3a6203ec3cf00f91c962a385410b2519ee2b988a48cbf150c29d85948bf7151c2a085948ba7152c2a085ba8ab3150c29d859284a7075412943af8a4a1f2c3ee4307837606fc45742c7860e0eba0edc2c703b638ea28bca3517ee13f45f94501880e244a162c563215d00e6162826d0c9e1af430980390f6a19aa0c2c335030900e6392872f007112f63e580bf11ad11fe1a685d30d710fa60e280a1030d0e667b085f0872715cc1cd437b88fe250a0aac1550725064e015893080e7146428f80731775029619a8fd480e702942b080730d3e154c76c83f9126e064c350851907320dec435855107661c4c05a895886f70fe4039869f0aa63b6449b839903261a8434e80a50a320fa4217893f06f50fa6368862086eb3bec2b58f0686bf07241af41938a32064c28d8bd2832702942ff80730d3a1a7c28e8519032641fc26e84bd03420dd41f484a1184229342808d1908aa1144644877119f50fa6039869d014a17fc0c984dd03421a7c28e851909422fea1bac0a50c3a180434f851d0a321f9c61c8bfb149a2c9c5b58505064e339c677826d067a2d141ae82b6832701cc05285490a32138c33d837508fe14240c9900d1762029433d851917ba029430786910a32458436a897b16fe28b40678b0c83271a5c0c9818f0a3a146461c8bfb149a2c9c61b83271ea61eec3828169079e32aa1bdc3ef127a1c4a1bac073014a19ec3124073814a0fe42a983750bfe17ec1bd893700e612821bdc0a506ea17fc2a9851707f215641f4893a86eb02942b0837486ef28b4586810b13550dd61fc8553126e0dd428b851912a20dea1bac37706ea0dcc32f437b81d60e641bd865b0aa20ecc38981ad12ae1ae24b3c65b0aa20ecc26f496583361a8a4b0c5fd0bfe12f24aec1570cc60c322b7c2d30add256e2b990b292b32ec4481840b17b1255e353849712792556465840b1541250e2b28382881f0dd42b0840e8ab322b42ff85fb0356128221dc43b09410e662a28547072e0dea1c9c151003d02560058094814b147c28c80a517750dee07583ef07ea0ecc0d488d50aa1029683680a5126e038e21784a6814b02948364073834206a403984e0814b24dc1fc893b014a1abc35483e921021282052c3f912760e5c1b9893706f61464052886b0cb5029649b83f9128606a438983b5025a24ec1cc8373014a0dec66389551a3a0e4c2fa86df0e96038c0528cc70a3233fc435855906fe008400f495587f224ec4a1849b0a2e06ac35c839706f6331c28c85930da23df2071c519176226ac1c183851e0a426c25f80e3145a240c0478c630272313a4a8c7fb225222424a1c3f912760e5c1b9893706f6146425086a70c6a24f4389893f876621ac2a8493d8346))) (q (q (ReplayFast.packedGroup 6 0x4a4405886310b605040db84fb0a021e1432a816906030c6c4194129811a01ec0e981c305fe0c5c40a880f0b82097420381290e42036c81342ff839e01ec2a081d5001e391c12e881510f60bfc27d888d1ca61a042838e55110a0e242328e5085e3075c0ea81cf070e202442881d703aa073c1c38849036e075c0ea81cf070e01ec2db884d10a613ec21d42bf862a0afc3be41cf85e2007400781cf10760c0440c832102322004085830a860320ec52e8857062a0c620e7c1cf0602297418c832314f90c06180831983aa01ec0e98de51bbe08fc6e6430b80f6074c0ea8da31b3e08fc6cd430186460c9440242f185e2073c419886700f6153c2a081d303aa219431186131cd6391411f8e5485ef01ec0eb81d303aa392c72b823f1c810bc605681cf10ce0bc43ea80a110160c9c41942f1839e219c17b82f110910bde06080ad14ba3c8a178c31d10650b3e316904084ab01ec11e82550f9e02b40508802856b29b46fb41cf85fa073c2e9429d83ae074c17282b505661a7c0cc836284a7071c7f541cf8daa1444503407b904e074c0ea89a900f506363f284b7102d055e40084b7112d05160eb81d3132a02ae2a785410a96151c0e740a783a61b8203dc07b104e29d442e841a80f7209c03d80a71a460c2c129840310ba1f7a053c07b104e029c69187c9096e1f82053c82700f6029c42c908d03aa074c125819b0d420d940558bc70fd902ae350854f03ae00742a0800f0a220cdc08c86231981029e03d81c10a32209c53a81d303aa055c0558145031a423412586af0b7a029c811829d10850516413807b02ae02ac133812983ae075472c82f11c9102ae3678a7504a62174055831306320c5c44a8815015a423486e887b0b7a142c0a2888c815702ac0e081d303aa423412586af0b7a1aa40d181a92046211c09482c90ff904a6367833f0bee24443a084e30ece0f6c1ec838b074a128c26f8889111a18cc094830082af209c03d815703ae074c0ea908d0f6e092c354906910a5094e53a81d303aa1edc4404157838229d40eb826704a63e1c0c6884f02ae21f427484e710220ccc441425394ea0c4c129884f015a0234380407b904e29d443f885d111e16fc28f81d703a60754691908d04961f6c18586af0d421aa405381a30336408c188884510a20d0c14e885f06ca0c4c3fd8891106e06e4362807b04da393417b82ce853b0d0c0eb81d303aa099c36681bf1cb2392471f82f305370bd414d829d0de521760e981d50f6d1fbe3f784ad10b90c2e4138a7515260c2c3ed4a93904e29d4206840510fd1f666fd8e0b050a3652185c4010fb1094e0eb81d506120c2c0d186a904a529f6419883b063220c253cc1bf031929d605f85d504a529c6203891094db0a3470e466d89e219b252ec1d703aa0cbc3764a5b880e13ec7c34a59814202b2529c1d505fa3c8c11d4a1183a638f217ec0ef1fe6174a151c2fd05451b0618481970d820c2a0abc15714212946528845108aa36ba528cdb108ce3a72527c5d5211529266038beb08023022523c57504263d62522c5e70bde22b250dcbdd143628b2521c5571be101ae017806a8f43290c3d08e77078239c2521ce751cf60f1c737445388ca114c7614a1d88c2117c2278ec4836706dc0da81b311ed28460eb81d50cc60c42503cf23015927ce4f98323064229224f9cb25064a281a4f5c55b0b7527460e0854d881a15324e3c6d313951c1e0e280a10e0d25be16b82e316210c7e18f8f688e6733ac399486d8da625ba0c6c5bf03191fd643687f490e702d41fb486d90da12dc43949818816260221dc5c104ba10ea336c64d0d8619b20d3c1a70d711bb60a58308885b147428d842c89d713ac3764991891a1a1424448d19e1e0dfa101c1fb04051e3e0bf848c897b0cac25e46c18d3a0d92352c31f0d81178671b8dfd050e3832196c6d3065a3e44373414589ca0512297c0bf1d2512f63528f708877101c2f043739d66407a03ac0750e9a12f4508908d00960dcc29788d70afe3acc5238133149623d4037843b133113ae19284ea8ddb13ac50e8af8887710ec4c8452f897a01d4508874d203e3dac4da804b073e1bb40cd81a911a201ac017802d005615ec05b81a30da21b543db822504423dac2f78235124a06040ad852f0f1e1fc44f5478f94e22a544f98a910f1e1b02297c9d10a5e271a468c41707a91d3639c901f221112f62cc84bd0b891c6638c8d990516363a38cc289052a3802376d01f0852094225ec4bd17dd112635c84d5089112f61b980750dda074c25e857f0e723acc0998a4709421d3446b8f1f0b4a01bc025806d005a292c3e2834d226a234429a83f301be1c644fac67d0cea1ae238cc13309420d340d784cf02b6414c3d98719139b2a2c588415b82b61452468c37300ea1bb40e984bd0afe1ce47598133148e12843a6804b00da00bc016874f8922129a3a6c5ff0ac227d238cc7110b0a26bc5ed8bb516b62f5c5f181bd063a1c62376c075069a44d4025901f085209440d1819b01663d94015802f138e274420c852e80eb01d403746eb84b22342374c3dd21ed14be3c080cb079e23ea224c8d308910f564dd85f0875b0cbc7b941ff948e0ae203ac7cb009603044dd806d1b7a00840178a43039229141ea80b501ce0f7403a85c48123052c8724075938e27444e680750792024437586ed03fe) (ReplayFast.packedGroup 6 0x3f6207fc52301fd0e9629183a48f3f148c7ed47978a461f0a3cac5231ead0d16291834488bb148c22e47858a463c723bec5231dfd1dee29187a48d73148c35c41af8a4606ba1a9c2bd06a615a469647678a4605b477f44e994aa13a2301c5450c060aec8ad8f988ebf01241098f948b2b15142ca44a9896212a459344ab964212ac58f45958a7a1652291c52320d91d7645788ab095622ca3a1c00920350b5e3a182d705a30b444c74743928e0b4c539470b805a0462381c2a505d11c0654a84e7151d13a62748a3f09ce28e2274c4e909fa300a37fcaa50c262a8a379c4f900b91ad62688a12873316d41cc858f0a99165e00587b88a9f0b54067c613019d150627c891086731f2c292432b97760c065dc84ad134905162cb812d093d00763a587490f2e1b743d44015906a074c00a854110561b8440f4015828a20fc00a82e710e21fcc00e800f06020cac08c854f10190cae053832b0672212c01c88748a9f029c35a82550652212a180c07b003a0754007854f0de604643e6810b1b1608fc18046f3814e0cac19c86fe802b005400786f28a9f029c2a783370fc5153e2a786131be51bfe3f180390fa51bce03490088de313c4263454f814e153c7a446cb885e127a35ac10b1b191a6e2b090148847014c21144358c3a10d4243466d874a060a32dc0bd003d19562038ad0898f050c263877b18e9194e3e583f311ad18ce2d185630ae63bdc004800b07420ef422c85bf21fd165e24e85250c6a09f22a0c5470a82165a02bc5470aea15cc02b801e8c5f03dc0b681188b1b0cec0c4458b8b1a14b42c5462d8aee2272315c7f5204118563fa899283271fd40c945f78fea227a2e7c7f512cd16fe3fa865a88b31fd422c41558fea05521ccc7f5073116f63fa88608af31fd4453456f8fea3fb22a8c7f51f5d15363fa88f484e31fd4138454b8fea30a2285c7f51fe113ae3fa914089bf1fd444940eb8fea03aa221c7f50885114e3fa875e88771fd483e43db8fea1d721ecc7f50b9d0e963fa900487171fd47d443898fea3dba1adc7f51ec10a063fa828086b31fd43cf43458fea1e521a1c7f50ca50d063fa8ef0867f1fd477943338fea18aa00fc7f5003d0c663fa855085471cfc39d87290e5e0a8a185c37d16210c1e30a8de08603074c6c442478b82091a17fc6a90be1069e0d281a6848714f412142fd864a19b217dc46108a50bde1a784ea85eb0cc47e640079942001a100c54f040106562a781948387070c183407380e633d2179c0731a290bc60398ce2859f01cc65b42c980e631a214ec0731a0d0a6e0398d1284eb1fd411e807b14d5033e36180ce84ab0c6c37842438a8a41c2120c1bb0add080631b9130839f06c417d41958c6e09d2068c5790d6902b66e48de3040234b2053c255053a029c0e78f1b015a01ec068825b04be218a068d0e700f502b60ea823b015a01ec0e98e471c7a090c06887df0faa1f5c0ca8359080e1f6a0cac1c30fb5034606881c1037e217a068c1d3015a38f40ea8e4705ee336404680d1032a1b2c366885e832b218c367888e81a301ec12082c905ea090c17980ad068a0a6c0688863108e065444740d180f61534068840b10f10b260eb81d5039e0e1c053884d053a1f4c056807b0b6e214c78d85c104be102c4148848815b02b414eca59014d05a605a8712815b095405381cf1e3602b403d823d02d20c5441b87d1107221bc0e1840d0b820d041ad8145105e0b243f64169815a075c0ea81cf070e01ec3e988531062214412d81bf0b8210341a0835b05aa2152056c07b0faa218c056808d10be04a636589d0814f294c05381d703aa073c1c3812910160c044244129814e075c0ea81cf070e04a44048315100904a60eb81d5039e0e1c0538317064220c2053c1cf014e0a74094880714a616dc41e807b108e097452d884082530a740eb81d5039e0e1c094880902d2294c424416983ae07540e7838700f60954429825d14b62132094c1d703a60bc4720812905e60a7418582ff039e16dc50380ad01820bf4046831910160b3c43181691e5a140218cc85b05fa1f5a185c1d703a60bc4720826d142201ec12e825510710bc6094829d05fe0bdc03d8241048614640e7834505e609b414d85b705e10bfe0e181c1036e202c17e87cc85e31b2c41c429d814e04a40eb81d5039e0e1c03d834503a62144409884502820bdc50382fd04aa217c4478715036a1b342e0825d00e638f4120829a814f04a40eb81d5039e0e1c03d80a7053a217c428881304aa223c2e0825d0d9a25d43a181d703a62654443851d03aa073c1c3885100f60d14448862f0d360bd417b429d814e075c0e98995039e16dc3f780a703ae074c4ca829d05fe0bc486942ff80f608f4416825d09562222178c1d703a6265452d89d6853b070c03d8815101e170412e829c859f202c27d885a853b101c1ac42558b6e073a053c1d703a626540e78015001e0a7417e85b700ce17ec05386fe832b146403d834503ae074c3678f8b0e821cec0ca82cf0e1504a60e781291e7e281a094c129039e01ec11e85b704aa202c40e885f10c6216c0db87030b82265a12ac1cf03aa16dc056808d02520bc418582ff062e09546ee430b82520bc403d823d03aa204c36383171c8d04a617881cf00f60754094885f10260c5c72385b704ba223a094c2f1140e073c056808d0b6e)) (q (ReplayFast.packedGroup 6 0xf3c6ae494582ae080c2e24137928a04dc57f831b16a104de09b832115e925165108137143125065828bb516aa2edc01c8b36908b21145014939829e0e2a45fd003061d1fa65bf87e9117d21164228a30837706ec474c32310cd22fe5ee88b310cf1b0c49c415790ce055a3bfc0a505cd055e0ab88be810b152c04246bd8d8644ac3bf415782ae0b9c19481ac898f279c4a089dd128a131a324c6bd0c2619220d6c1ad17b9055e0ab886781de0b9a13bc22d04ee0c32431c065069228f443143d1a0da0cfc83684a70fce15342c783d110ce2352438c33f0941055e0ab88be90cf235c10d415784720ba40ab82150c7717b4072415782ae039451b819d05d216bc2da872b046a17bc7c4821b03a6430c16f9066831b326c4c7415785d2018c10785af0e6e18ec173833510ce21c40ab89cd0f8e063231dc2e905ce072419a86d5068e08d439b806500c641b4253863b01ae179c3be885f10c118ee0e48a350daa0d1c4db82ff1f9218ec2514867839228d436a83471ed60fe44db82ff1f923ef440b863b0036270c251895690c325cc0328491091a27544e9882e908b28545198039141d1fae5188be318b62d6a042c085046113d682c84f48f2b0c1411d451794062bec1928b1289ef0bdc3f544f58a2e13d427b8a3e8b6726945818866871307847b5423f8b661b441c483430ec904f611f813c8773037c06b81ae83fb211435c409d9bc634c40fe8dca810f021c1dc4097812e027400f41a786060e320a5c14d034a069c0a5886083ff1f2c0ff46b599421e52224c6b908921f0c35a88e886730ce44ca49d18d8619ac7dc9056934b3afc5818d7a932f2a2454184fd13e1264e0538187031200b42b7497f86960d0400f81af02020aea49dc15509a51c7649d871d1aa525d61e08d8287a30e5c2c343c387a20f0c1e68d7692e712442468173099e144a09ac79702690d4e1a9907292d71b843e591468c431ee431042df8f9e235418c42d192de0b4416f8b1092cf18e42c0488d825a22323c7c5130f1e143a16fc2e305be25aa38ec93b0e391bee2e586fa85d70bac10141db957e29ec0ed8b3692bf0d240d749579156434a4a7c77b01fe1232499ca4b226523d61118a4b068224fa474c5a90cc9234e1a583190c6e1e947ee47278e4e266a463d06d228e235c4ca48bf9fe60b9a459c4e9143507460e88a30915f280c27d8b0c915b442c41748ab8fe60f3c1e08d608f3310ec3cc48a7896e2cf2450c2b711361a7c3578eee913f2d6c5658bd71a162efa443c0d9110d227609881a90e25226e31b82b6912f3c2410b489583523c04128486590ca2caa449c637057522468a382e6911f071c35148819102085a055c0ab0c6d2236219849e9113257c8188ae284d309a45d8488781a61dec199472383920d1c391484b90960c42442c4691b8d220e03f83f6910315d43d4487f8f721f0c246487d994203fa424c57311a91e161a486b90f0a212243dc6b30356128a43cc65d062121d635981ab2249219e1e08d8090cb278c0858a5690c7152c19f81ae8cc7198c60048618fa61992314c5610faa18a242fc7b920852176085894e907f2bfc3098ba087d72e1457d8613170506b65ab8b39107e2c320cec19d035a038217fc69d05fd014e02983eb035d1b2627486c890b713a44fc8acf0a0a2b9242ccbe116b22cec01c8bde90af07140c148558f2a1ea206ec0dd01aa06ba429c6370d7120a60088828851b38446fa828d1b2101ee11e807b069a1ae412886370afa07d2428c969094d213e3ca81f4909b1ae43ca863703e90f5e7058e0707ae38220a2cf0b0289212e2d088498cba0c62423c487222d20a6004882890832f744208be2908b1d9431c8318908713f45024841896e26c2247c48f222d20fe01c8bda907b262401c897e907706f44504839869a18b479a429f8b7e0a7a234c46708d2118c763463b8c5a0e7a31bc63b0c6e0c623aed1050eb9200e2d486b889bf137c4014837962225cc25b8b20906b169418c4833800e3d223fdc6770cfe1ae2029c0530ff520c60ce81ad01d120be199843b011520b641686470c863ada416ce970c7e3a521e3c69d06190ac665087a505621f4c18c419183220f1c753482b994206bc1a087a89053004c2de474992ae0b9a09ac135035d0f1e0c883c68b1703e440045378a6e18fc2c5874884ef09dc18c43c79d620f1c75648278cf21ee200ec63f08ca007429b481f841e3e6240ed165120d2066400832c902f0724073481585263872409cd09170520463ca81f6901f03e400f480d852637ca405c15509b920260ce81ad01cd201e02f859889bf021426f4805867e127a401c0fd035d20063d2827c8ffb2c3c583840116191b760a7801e8b171b742c547fb893640023fac47912851fce6af8e6f078a39b23f7c36d0ac624ca095c12b020d0ad615a8d92845f11646154153845e054c7e247ed8bde3f22028c051009a06ba3f2c4831dad1f8e250812d02391f86016877c8fbf02140d747db87760ee42d484dc8faf06bc2b7877c8a471abc2bd8169073d108e29184228c5b148c316466d8a4619b2319c5230c651f562918a448c2f148c30b47d38a4627fa224c52308911f4629189f488ff148c23f47cf8a4622fa1c6c52307191f36291889a8f93148c46347c38a46234a3dcc52311591ea629188e88a43148c29047a58a46) (ReplayFast.packedGroup 6 0x16421d3c549074d160651391468aa306640c040ab87f202aa287c60b0c0510d6283843489ef423431543db8a7618521acc4dd07b5054e26e8358816f02dc0a944dd9a460052234d137226511762d189688827017c63641b7836e19c2138c1d704e10f562b38a9087a316d402f80150a9a0d6c2c041ff83fe398a1e1c8ab0fe639d41e48d6286733bec0f68e8a860b007c13bc14f04ed0b8e22f82e285ef11a44ed42e388ca2212170c05f00dd0b1e5828bb7176a28a44d18baf020b06c442e407d851637f203dc2f7058d017e03e807b00be041411b8f89067241b216bc2d705a10b1e8498b8480f701f403d805f0aa20392159c89b03a60aca03dc05f00fa1544082807b00be01f47e489b7056e0aec37d82019f7a0bb20f5c0ab1d9236141e48ebe81570f0c2d9407b80f60394209807d00be231a03dc07b082626d48a3807c80f701ec2f5810500fa14447cd82ed0ca101ee2da85af1f92017c03e807b0ebe265405582ba80f717ac08285e507aa16d42d785b71f9242b403e834b03d642347b580b303da01ec18c85fd0c0e16fc3e78513108d065600881f280bf017c11c8ff3046e3e2403e809903ae027c1a085b50b5e18dc082834b05da0ae410081950bde179c06e82c70d7108062f285eb0aea234a0cac07d0696017c04c81d7013e0d042da85af0c6e041411c8ff305da0ae40ca82371f121f2c27b83530df217a20cac1d701b2034c02483d1035d017e082805f146a161c20980e5144e012c0e48fc9133216d403e81d70b5e18dc2db82ed01520ae43e5857f1e3e089c2a68195005a214202fc07d0402017c2da81d70b5e18dc1a585e50bd617b43d28fc90a9a15d415c405f80be08042da807d03ae16bc31b810506960b8c2f785e70d720c1451b82e0860b077c11d830507190b8e2da807d03ae16bc31b82011f920b8643182b880bf080402f8353020a171216bc72705ba0b8c5d042d194ee2a8c170894a848726f470241ff9cc20f146ae405f820a292c87b820100be16d403e81d70b5e18dc47a802d0e6e08d47c485b70696090c19e827306060d6c35c87ed03fe451a153c2d105ae2992121c1df065e1ecc13f85450c12090c7cc90ef0a1e11ec15c420180fa0a9415385b503ae16bc31b8105069608042f285eb0bda117407281df034e3fcc49f4201820a08047f982ec840301f42da81d70b5e18dc08282a5054e24fc19486d50402110637085c48403041403e834b03be0e343b09146820b01f410081050c76029c41f841313321cac2da809f01320d042d790bf0c6e0aec8ad81e903ce400c2a685bf0716110426e812b22321832395c0a70e5520fe03e81050c76029c10088c70e5716d42d786370132027c172834b1dda1cac10d858f0bca17ac3d2854c8e570364069806312fd18ee11c810580fa080431d820f020a26548364105820a029c31d807d0476019403182710f66055e783906c820b18ec39b8065040208542db807d046a04142098fb502ae024c0eb80a910c2129a082c07d020a231a0abcfc9136e456a082c5b7046a18ec0328201041e01f417281d702ae41b42538105201a22b231dc07d04020b9407285ed08ae039403e85518826231a22bceed04350e2641f8ba2840301f42d785b50712027c04c82390402029c2a6863703d215421c4c07d0c7601941c48651220e1cac0f4854d040202bc2d780630b6e017c45f8fc911423d4477584571332218a45fc07d0e56104c431c8d7228d1cae1c4863b043219462da85af0ebe17b47e482b30572075c31b463b8b6a16bc80480e5146e1cac31b85ef11360ae40f482b08b233ddc2a843d182020e2a1dbc3310f66264209ec2d3135d01f62db807d076e027c04c8239014e0f441db8239014e16bc03e813d013e02642c880d901a60ccc43e906d08b221c21dbc07d027a17b47e483b688af43544fb43b78bd617b41db906c87af1f0c25043b7894e1f9c89b839882af142c2a5833c827b01f40ab91070b6a04f47c485cb0166089c1ed821f00ca16f41db841308ae41b21dbc13d1f1208dc03e80b302ae441c2da83db1f92194209ec07d02ae441c09e8099013e086410f90c301b626dc899413d80fa055c883813d043a03940ce8a370e56430c2f785b50b5e25ca09ec13d01ae037c2f78413094e01f40318157220e086486181f7194215f4408906d20ba3d141db8862827b01f47e489b702ae4494861821880fb16dc03e85e5027909de0538277061d0cae49d81ae845f04040d7407d82ae017c1668157027a17b403e8239014e17ac2da85af013e02641ea858721ba161c11783d7065516264cb8a83122229ca03ec13d00fa18ea274c09d0b89076e274891080fb055c02f82cd027a17b485685eb148e3dac0ab805f0b1222fc03e81da917f292c87b44f785fe22fa09ec13d13490c964f88a89064a29ca09ec13d1e7a42644a2414b94ca27c45418ad114e504f60ab805f0296028409e833d059a0d4c27b8e02827b052c050815700be17640608239046e3e2484c820309ee0b347278e431cba04f403a8e908297052c4d2c1570c470d4c2e2414b82ae017c0a5833d0476055c02f833d0b6a16bc52581df046209e47b58f590a8a188c77489cc8297055c2e2820321321bec7ac82231f123e6c2a2857d005a08d42f7814b0ff1076e0ed8b7892e70b7c836493380da012c49949579cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x38c203ec07d1c6d200e35386af0d6607f2269c5a309a50c06180827c8fbf2f145e18bab16f61954515432b8b460f8419546f18de20ff23e0c7c11c2d1bc6378899c8f8338c414a8d9489c316fc270479f9522206c5464589864a162238cc71905260a1c6d547199b720a14746422d8f3e08b438c478181021f7a38cc79f0e310e4e1c983a1002202f448987128ef729dc1918aa4827b204c868813d16211d7e03c88828a2f02243af42f785ee145a3b1c083035d13a608a816d0846007a1eac4b507a907ee274821703f513a610b84e8859b24d44208c5b131107ee83682cd03f5125e30e861f063111662468499092d0f5e424831908b20f5a116c22d0631081e1038d368acf198c289404f809e0e4a254cb11095212aa25ac567138a232a258cb11096212d44bb472d8d9a26021cdc8d707351a16117827c8b371a1428a441780be105a2bdc8b5013912ae2558b10815b1ee42cd409d815a309404e411195d6044473144938a420c6215cc63705710e6e3ee839b092615ec15c472b94f623142048a828e333f4418c4497891a124424b815a859b1f74090896505990b664d68585135d019e033896f135e0b644b6406780ce2a1a1d7c2871bc107ee83685c5139a0ebc4b782d903f51bc6205840711c10bde3788b85064e287a171c2e305ed1bc61918321146519b65168bd30de22f72111d093104a2c4a0f5c9f316f5055648a88a9095e246a055c0ab03d6088c3e0408782aa021a322ca0916522bfc3788b2c8bbf38941458df88a0306f47bd8500850308bc14042b58e320ad22d9c3cf12e9169e61189cf095e30b22a8c6790ce61e8a234d1610dae1f4a111c3d30e5905e60d0855082e705e40b981ae805f088c037802f01b236f4025802b1496165c1b3869f08d1165e0178dbd009605c2175c4a70d9641b2111c06f005e36f4025802b0446017c2cc914705d6171216ec2dd0c2a2c42202c5391ee90b6e00f822f81fa08ba155c77b0239080e0e982ab0fad077e3579124805f00bc253406d829a142442b402f805e41b2033ca6505b6251a017c06700ea292c036802f05c201bc06b81df13961a7c350905d082a244c1fb41df805e019c1708a4b00ea149420a8645203e14bc7ac89870c7241720b8d14705d101b6174806700ea451a033ca4b00ce077c03782030ec601b4385835f02fe19b2036c20300ce077c385802f00de037c016806d05c216641538cd71aba399c3cb81711cca16cc1e987371cbd080e03381df0e1600bc03780df005a01b43b182ed068e1e5c0b783650d3e24ca033c4a7040644f4170806f0406019c2b090750d063cfc17685de87472d4c3008301820203f44af827a84071cdc10142dd8e56378a160cb1114ca1614587420385c2166422e87910b6637c20ffc5a7077907ee160898480cf26cc3408978805f01bc41f802f05c21914037834d1f920c02017c2a7005e0bb4731402f83fe0b841d182dd215a00bc101840500ce165c401406780ce01240fd878084070e8c17082031bc60a9c3ff863112de2542101c40505ba00bc85683a305c2019c02482030f01165e4e382c485bb211c406807500de3f2420283a305c20b743ff904b0ed21b1c498840711610b7642382e10b2e0b72423c4050746090a406c06f080a0e8c0ff85a31386205c15389568cdb0d1c38581c70cda3d3a202c803080a1ffc0374405900607fc406840490070b84401884700ea412c32248478746177e1538de2860301d42cc83010092177a401ca4b21ee07fa2cbc1ff101a07fc2cb90f687470e8c170806f1012160c7e482ed03920e041fdcee107f613021d1c06f05da0d1c7e4858303920e0417083a28b4f169c401483f83fe0d1c7e4858303920e04406c817015e43da336c16f0cd91ffe05a8816880b0b84201c403080911ae23584cb08b51fce4bc91608f8335e41e58eb88807242c487840317d11e064aa8409080e2332395c80d1b19197e34191608ca70ce483545fb851637ea2cacec10e563b2a2c8d109216617440b4458181f61c2a0ffc06f03fe01d417086530602197c2ca85fb1f921f0422189eb11aa267c0778c3a860317148a382e903f507fe2c887810b021e040378591144e288c8568fc905c20c0429284a305d21a7c0ff89cb05991e063ff859082cf03e40b3465380de3f2440480490ca6177e89291470d3e1a9c427459185c216641e1806f1f92160c40482e10b22177c3f981c907021e023f9c2ed040625223c0c2e112920e8c3c045df8f96451c84c45919e820fcc17685df1cc6399c31885911491096612c8a691186097c52f425984b2095c1328ab084b3238c12c88ce8b0342b42c0894905d2080a0f6c1ed0f950ff658c88dd081a2c5a183c3071b190b7e2f182de860317a44eb87810fe60c041fe8585182d1fce6b383c51cf11fb627d8a328f9f066c1fb47a38696214a3c8cd4d1bce0f246f5475f924a1bea395c3c91b0d16ae2d5823112ba23ba196c95d065a12f4289437386e6412a362c6c5130107b611481ec85bb254486582dd0c6110164868be7080a3012393c6a10e1310541fb86fb91de257486a46718946127409687088ca310ec40b43a387462ec231dcb9f10ce311a315c5a513d510063c88f4c8603100418046158f46399c31f8e688c0703ac1fa45fd87b209422d9ca7b176a16462c28bb283db07b418c45878c6e) (q (ReplayFast.packedGroup 6 0x29c36984a706ca0664333834705d207e400e898308c911ae15a89cc88d32f1c4b6401da2c640b4053823b139a41b4134889b085e23bc00e4465a0da1f9c16f86fd03f911866a483c91b85116e77c823a887339ec6c280c71a8d10d637390e4848f1ebc15e81d9054a0c1c46d8b0f15f6091c555441f841634d2131cdf30c7e37c2122c5a5047507ae3d786f108c9059e17b8de4824f407c4cf8418821f049c20f890504c623c202ec2ed00ba043c0f581d5046a08dc122816688231d0c0fb424590ee1e643fc416782ce01740878c91043608dc07282351dda0bdc6f2801b07f2105445480b508de262c38441eb857a017411a810f046e03941fc81670b4a458420a80b5229207ac28a82f708c1059e02e821b046e043c51b84a703aa0b9c0f485f70fce41b2087c05d046e08d411082bd081e059c122810f0dc109165398a85118a09145304167881e017411b82350436043e08781d90f5e169420e83a722c2104418883c3011216ac29a82a513b2116c2468166821f07643d78237046a1074208831107861a0433a867d011223bc2d5810f0d6a141c152872d03ee1ec4235441191f62ec45d98b7907fa2afc3678716881f3244176438785f613020f5cbab17922f0c5bd81eb0a810bee82384b712a106361d389fd0ac2103c0e583f682d7099c59d416797562f0c47f840916f62f1447f82671bd9049e4628a7304ce2a1207bcb0f15f6099c46d405d824e017405082bd02d603dc10d86e10f06231453d8a8914e62a1454182670de503de093805d02d60e9c05082390fe603dc0b382231dda1bb20b3c41d02cd03de050841d19420d140be80f701f603e408a82fb06122c245e1828b0a4e01f20b5c12700ba028411c8fe7083a05ac10d86e1110a1e0c5378a73062a385a0b5c0a10146026c11c80a7057a0bb43a482e71dda07a40f385f70ade007c0b5812b0bfe10e40c6416b822a129a0b3c1671e3e11a20b3c8830e41017615e8127047201740b3821b0dc21e0c2c44167824e08e402e87f3074e0bdc0b582bd062e278415a87df02ce431218bcb05161e2bec58688af14e105ae4fe8f1300e21d0c8b180fb02d607dc236914682d73c7c3778f8d21ba4584354813f090d04de78980dda2c603d407b80dc80bb10d409382bd098e08e415e87491dda0e1c208805c82532bcc57d8317140501760b587af026e04a402e4435824e104421a44c784361b84238c7830297052c53d44118822129a236c7391e0e430a208c5b10b7208e405382e705da18dc10d81e71dda07a41c585f7092e10e42084435824e08e421a823908d31ebc6f244359e3e106c7728e16883f09941308b8082a73c7c46b815308e2092a208c5f7068618320cfc1e1043504de09b8a0b080e067a1f6c50d0b190f366f683070de10c461888f851cf50c462368d5f079a358a0edc97911260b9a0c0c1a3033606020c6c18d0dee0c1c42941bb84360bb2093c127094d06362598788824f08ec21a82ed031a049c197821b05ce27a415686d719421f4c0f08469092212340b988610d72196c1f69146824f0634176821b047610d41738ca1054a0ab419e866308d2049a0c6c23b05da086c0ec8ca1086a174c15e86d705ce3bb44f482ad03ce07a40f087d3031a0cbc0bb8115022e05bc0bf81af003e10ec05c80830cb6175c41984870c0e199420e900d0156434a0c6c23b062605ac19e8663082221dc072887906220fe47a4864b0a26121c20f88b300ba1fa40c6816b03b619142638b710cda06ec8aa863a8cdb216c38a86c8882305ac8b388b30f5e017483691231e0e107c208866c916b0f9420d4799822a045c3cc40a981523c2c24647ad996237b221ac2e7086a08ec19d867f0cee1a0c2d885b905da086c0f081d31dda01c43d1801b0dee0c1c41b443585ce08ec34386830922121c07d833b0cfe19dc2d885b905da086c0f081d303d204643d185f70016006c21a843112261eb2431d09110c632e45194863864e0c6c5ae480d8c7e20347124721960e236c57d8a79161d1b661448d948b13162417b86d880bb448c02e8bd90e422b1a32dc8630d7102e605c865a8e3f1f4c38f86b8809b01341fa48b1814e0fa408b856e8253119409b812909f6287c456c315142904a60948b78915703ac45043fd9dce2eca0cfc3fd026e282c206819f11e5177e8369147072e27ea145c7c105de17ea00ec46f0bbe20341458dff003a34ba094c129062a285a094c31b02c22d8c5b08ab3025223b2454cbb316f228a438a8abe8e1b1c3488548a1872e259a2e0c6b50bed11965558b0f11b6119457d43558b820d5244dc8030941221653286f10b8517ee2fd8e1691073b943e046c58d8a29ea2b5c9950ad63c1a429c8df1646214c2058b1490cf002c85248638d6a175a430c6750c0e2892362c8c5150a27c454386c514c121762b887d08e5b28ac5bd8bc517562b0439688fe901b20346ad43c59d7a0f146be485391be2bf45568b2308cb06fc390446188c2119230bc0a70b720d0c3444609a05a2764304905087cf09e430b827b045e0f9c80342fb943a0bea230c45f08c23aaa427c69f107d211e783911685f70bec76384511da5119675a84651d511c862e08720907f1a9c35781fc8ad715ac7f187b280fb01f470c48259a7a0a2c697481b84f6401c30b48138c3a19cc31685f6901b0f2471545fb8bf6) (ReplayFast.packedGroup 6 0x12c02d89fd0ba60e7c1d08fb502d2168c49d84a708b2160438584871e0e03d40ad82e70d6607240294109803a012c02d89fd073e0f741d085d301b600bc03284a702121164246850b0ff210cc11a882e82130074025805b13fa0e841cf83dd0ba60e9c06b80df01b600bc0328059057a04240c582e713b20d1c3eb87e102460cd445884bd09c609a423789cd108206b45f7831d0a0226220c5c34b02661f5a03ac05b0fe6007420e804b00b63c244728069005a01d4253845d13fa0e7c1d0871308b20cd40c04075803a012c034802d11ca3c24017820f083a016c173818b00ea11743d783c3091a27f41cf83a10e262654806819b0f660eb4163418b8e9a02fc1128f4312b105560c5875d04be275a03ac4410f1201d43088df280eb11043c48ded02aa08dc11c856b00e905563c48d4d1bda0f3c6f340758a6a055202dc05b00ea00740f6802f00361504077889083db16e426e83d90d5e129c68f906c80b701d40f6834d04d221d402d876907f637b202dd13700b50d36077801d005e083c259405b803a105406d80df01ae0fdc017806300ca083c07785b10b7224ec274805b04761964115830d09be0cca0f6c41d07fa37b403a834d083a00542d885b9003a01bc784820f04d211fc3d786d310da06640f6447f8b6216e41268251124a08dc0d480ab224a41b433e883e83270054875819280eb0074017858901de007402585b10b72083c03a87350aee1efc2c889fb05cd01d62c4801d00ca01d42d885b90b1a169c11c809901b2034c053833310fa148c64b847e8b4f16c42dc88090b4e0c4413445a78d0e029c23f458d8b12007410780ef0b6216e420a85df05cd162603a8541883a0ff46f645358816169a274c6770cfe0a2a263c20f005d01d600e8075041e141c26384e88a47012c29a852310e2164229ad0bf1276046a274c01d00ea083c28384e9046a0cdc05f87ae8a0f01d43b0901f003513a6283834d09d1141e00e84fd809623921a6c347069a1eba274c01509d2007403a820f009616c42dc8f0900d2003413484fd0f5e439436982e5103113f61288925015619d433e81fd107113a600e8075041e012c20e87bf098f03bc259c99f22b111fe33a867d03fa18b4859446193fa0a5a209cf1f08250e7605f90c282a70bb4173821b055a078400d87fa817f3c7c0a940bb90d202ec05f839c82a7054c46b853918b1110625986f6862f05d42744305866a0fa202bc8491149007602b814f0039062e4448add1586258a0a7c55913d501762308dba80af015c00e805d066e1b4c1b281990ab6054419b86d306ca066405385b10bee185c24b818b0bfe128488b40d5814e4354044830480bb0d1c36986750ab61f3202bc0570b32007202bc05d003a035418b83310ab608dc04c809f1eaa06840d1814f00ae164a18bc01d00ba28dc45281518ae615c489240d5803a084402e8317088208e404c809f014e229406a85730ae23f3c4189151071611fc0538c2b02a2445a23fc55b08d719cc33c87cc82a3406424840d5882a017406a8239014e027c04c801d1e6222942b983f7217e054408d85710ae6027c04c82111856445c21b838b22860b9a0a8c1a102a2015a220c01d042201740ce80e5082a3cc445285730ae21fec02d4317803a19d433e855b05b332843e6428b8f460b9a02ec05d05b2186c20e83fd062d017616c801d0b320ff420e82111e62017411b824d062d0176108833b0476017445285730ae210741458e8f0156128c869428b8a8a0ff420e82bd0d0219d433e847f051607aa02dd01f0476439402e805a85b3007416c865906620d242ad841d07fa1f347e383178f5e37b216cc0150b6200742ad82bd083a0ff4173834b0c6e0b6479888a50ff615442a2828a85b304a418b405d93be435202dc08107ed007602e801d04721c8c02d42cd951228ec5414297868e0b943d4821a80b7017400e833506520cdc1fe82cd22ce02a402d82970fd612dc16c8934859b0b94160c1ad139a0b3425b87ea852f2c4c58782c1052e280a02dc05b12050b664d682d913620a5e13284fd052d016e5418bd913562f6c02d858504ca350a208c4b7146109d613a824a845b082c69c40a995122a1c5328a830f8e27c200ec05d003a3ce435080ef074e27f4391823701423e3405487f3045a086c220422d845a0b9415286c1056a218c1608e1a845b07241a387a903461a1436082b508d206b2054cf390d4208dc7c680a1013e1a7c0e483471e2604dc054809301ea33944e440a99e721a84172821b13b202a411b80a11f1a1042054cf191e721a7411d8f1710ee169404090f8803b00743f984c7003a0174253822d05ca02a423544c7803a0e9c4fe805d098e3fdc2838535097a1c0c22045358e861b140f986e08a0f0b9410d89d903ee12f43a144c7883a0ff400e83a705de11962fd89cc845b0ff420e87c108c9007602e86d306ca065c00e86591fee16e41fe841d014e37b465885c50436006c35a822c87fb0ff4771840b080e240a260c1530f95119620e86f10f5a299200ec05d0da60d940cc85b10b72029c1a3801d094e204c0f6c2df20d9007602e86d306ca06642d885b9014e129c00e82e50c6e07b44c1848d0f461ecc15d87c5228d07b602e801d05ca3c6c2dc80a70da6129c1b2819922c608ec2e2906d228e1b843f381ec803b017478d85b10b72))) (q (q (ReplayFast.packedGroup 6 0x86c801810705ce0a640cf81e7055a0e2c09586d708ba274c0a9811300361ae40b485a909aa3c92083c0911f9e400c7d882b5014e017c0e483651e563c8414b838108ba1a7421d8543020e054e58887fd02a507ae02f87ef003902c62b1801c8123024402f801d043602c407782e71dda067c1b68edd10ee002c21a40b180be07ac00e4091846a086c0e9823910ee28dc02f801d0b2202440f48563054a212c15682e501c2071419e867f0cee1fec38f801b0bc613a4185409180be08e404880b11e2e0b9a048d07703ee15f40484591833e3c64173446180be03bc2304411926a1044516458d8a76180a2b5c62d074104a6094856b064222b220fc41f1bcd1626440821e8b0b074c02a801e8b030c0c25241018c0204022bbca2f145a101c514456f904a34ca2b5d095143d14d62038b0c88bb15ac22e85348ad72c6c4218b168a232a0c2888bda8acf0b3453240e180be0384072422d845a38d229aca0d09f62cb2291c05f0e45038684380e08a2316145ec41c39bf61b6470b41c1838607020dcc1c30a2206e447b451782f6458a288c1c30382266a20fc41f1c45141e5218de68867005c2198870828b14940a2450183c2407a274ceed060d07060e0883a8317062c40044df9172168c86083ba89a71f6c26d412f8d5e265415d812f1341133e2b08620878b0f142ca44b38ace0cf21e3c5190a3a147c60842079bda081c70543378c260f1a09fc5b7066d041e28a8107027d0cde19b868300ad12c6018811c84ef005c13b8230893f1dec533445b9e52116a23fc3090e1e1b72237c3030941031e10580c71ab1117627c8505141110e60f483d0852b097c17d8b108197045414a40c98872032c064445983d20ac21e2c5b30789112e7058d37041a38ba08fc11f1ef2046c48943cd8c3a19cc33c85c0834b06941e64441a0920a420c9cb47032510de02f8c44834f1a740d3441b8ba222821fdc5a110c10f6e26e83da87db075c40743eb83aa20d21f3c065105d0f660e9882a8563075c15843cd832e1d9a19cc3390fb9069e35481a6878f0c8c4e843bd8522276477441878ade061a1d6c69f1ee1033608b8115003d032e06680cb1a51040613e827b02023d521a3c4d30ec6244a1a2c4b1106d0a56650834485230a5414888151b250a46148828f1b310a567018e11052a3642181c69f10050bee7058e310522385a12fc25f11910bbe1a98f470139097e32186471da10916177824480eb21c419f8074848f20b458887191b590916774807b105a2c420a4c563070a0fb2045c149011507ae1b682450fed01ae024806a820f005c08384370779054e767863f1d99015e176801d02a604242b18ef70706002c006841d0b2615c42b985450ab227ac7988211002a0ff443a87d10ff6122c3e0805710de37b202bc5fd124a22540d18f8300ae112a0a9c2ed02a6097c00e415385f6042400e8563041e0db417381530b76169411d8313048d054e17382a51942042415e8153060e07aa17dc01d05ce078412fc737043508ae7c9801c819335040648d6482a721bc0a982b483db055c17341df91ae0fcc23641598c6a1f8a09ac45303ed042648c801d803a014c10a802e81231fec4fe405380a600bc00e405ba18a1514876405382120eb41728347012204d40ef805300b605640f6823906ba0ca43ff881b0ffe06b44e682fb198107b679c86a10ed227341c387c082b30eb400e809100ca04d40ef805302b20cd408c8071111a41b20acc1c9068e019405381ed02b2194400b80f90605024609a81df003a016c1d682e5069a0244194833504f20f6417283cd04be330438885db10b102461d68347026a077c00e83c7038e08ac784834d002a00b481a83a5008a1d9c04843c787b208ae1fe87c104be37b20acc0a7047616940424135803a107406b80df00ca0eb41a3805303be0b9411583350efa1d3c0ac801d00b6107406f80d7075a0b9402981df04560cd403283470efa068409a812d046a036c2e989d5105d04d61a38135129e445a0acc01d083a035c06f8065075a0d1c02d805303be0b94115833506520d7418980db07721df41f3906d0946127c35780ff02b20fdc3a7884507f2138c2678941113e0f1c4068710878f2c3c589868f160d08ae06b80df01b608ec1b2822b0e4d0eb61738053228d08ae11d80a70456005c372822e84570ccc115827884bf236c587825f155509d60bb816f0f2d077e00e820f03be08d412581a9049a1abc029912484a30e9c13e41df803a083c0ef802b046e09d44d4834c83bf0074107805300b608ec11283c703be3e6c12886a10a220eb2128c829206a09421d6c20f203e088c1d641df841e0fac4cf8fc903bd0fae107901f07d60f64172834d1dca09e466089cc87d701ec1d643d98e8640d21d6ce1d0e420fac6f283ad0c26241c1338bde878f0074107901f08290eb64848b8504ce2f821a6c00d190d0c0e1b283c721c909461268251046e0602154c2a906061ae21a4c0b907e90b1e05c841a84c7145c11d41ed8132221a0c5c34904f1014e0298577003a062c3b085d5103e016c09187611f6a1cd4354804b0ba6141c13487a1078604fc1c5418b80a615dc00e87610baa207c025805b11ca1cd4091859f22c2141c1e182631769056e11382748247012c3df405380a6042602d87f280eb1a7c44d405380ea0074017810900ca) (ReplayFast.packedGroup 6 0x115c2a5807b048a091a091c5a501fe27ac3fb89bf035600bc031812308c21054297914720ed06ae35b85a501fe16ec058800713d61174081c1ff0b8903fe11b800701fe26fc0818a370d5e0f8c89241038d6e014c0c8802f01be035c1a381230fc21054297801b05b903fe07785b9046a001c2d281d505de10dc0c8806321360d1c20a84611942040c07a887306d20b6207ac41501ae037c031806503aa02240d5832b06663ba419f8341129e03fc07a897b14a212aa081cca101ae037c03180650b4a075434f867d010a0fdc04488ef12760ccc07f811a810b328406f806503aa1ce411382b70f02128404281030b79089e0ea833f0266089c8614437800e08dc177819d03fe02441f5c375042d0bbe01780ef0b72171417682ee86e31f9c1f540af816216ea003c5a50ac216ec21b802f00c601940c885610b4a075434086730cf2121c18c84970bfe202c1b881d9041e001c12480af20ed0dc621b856103aa1694243849706e2064423044878cf219cc21b81910d6a1cdc2304437886e07542438237033a0a7a243c62b086d0f8e1f18414886f10dc235c45d043e171221bc5610b4a075400e843722c20e0c1e681ba88c3007423044218032166220dc05f03920d7c00e80b1068e3c1407043d786da00721dcc9ab114610344d6421d9e1a0872106c9051592095c542413ba03e15fc8254061841a191c09d80608733006410d43938bda19ea1b1ccfd21de0fdc353877485c30b8428284f914590b863f68bdc855b0ab40fe42db8ab63cc42c9885d13f90aee4dc8fbc85633bec15887dc812b026c04a42b799420ee214fc561083611aa131c263154a13b4548426389ca1c0205dc0bb209500ee6988e0f1c0a00ec6e5423f81220bb20fbc6d303ed07fe048821e83ef07241b141ab83ae435c04482da809f3fd43c6404191fe2eac2048bc2803341b4170858f194217ac2f2805f002a07dc02f801505c2163c2a680410bca017c00a82e10b1e328411f8019042217b42f5855b0a921e943dc87650c6a0e842df81ab009e42fc3c782628083179402f801505c2163c65085eb008207de3e1854c8083179402f801505c2163c650823f0bd6156c253885f02610066170858f194217b42f585e50ab6017c00a85af07321f0c3d287b9008204c488b884f053e0e8402781ff0032225a098c53f090d010602082b705c207dc2c78ca10bda17ac2f2805f026243dc26f88968263017c00a83990b1e013410b90ad12b60d341a4802d10fe445a026c73920960132020c5af056e01042f285eb194217b4170805f002a0e643dc87a50f8607dc2c7855b109e0f5c14f81ff0262066400c8f09203e162215bcca10bca17ac2f682e100be00541cc87c30b5e156c836884f009e12720fbc2bb05c2163c65085ed0bd617942ad805f002a16bc1cc86370f461f0c3d282b7084216fc7838199214207da15dc05f002a1794170858f194217b42f5855b042216bc1cc86370f4627ec3d282bb0b7e06641c981f783ee231a1d0c84f09390b864dd82e10ab605c4225404f8ae6013c44e83d6835715cc2ad8ef71f26002487e83a10fce06a40d586330e25112e2cc8f6303f510d606d84fc87db084c01743758aea229219dc7391df60e720d2c743008a00240d281750f2d0b660fe856a82931f743e586f8815f0dd488b4053867616dc225849100a610740e280a100c612344c94053815e124422585b702920b640298b95015e16dc24884930896052416c80530b620cec1f6802d031226cc14a43ed80a610d2057c5b70922124c225814905b2014c2d8833b014e02842858fb100c63d441f487f9015e26cc1f6825f1d11124e1fc83871f6a0ff2248c02f08970b642db814900a6087c2db849107fa052416c8053083a112c2e24491838a028407042fb908e0b9a16cc5b70b720bec33c867305b10bee17d81c50142064407042fb8b6e0cec20e83fd02920e0417d89cc82933e4c1b68148891b14342534461843200ba22ec1f9005e0d4a22dc87708af142c0174435888a0862219c681099d106e368855d0ce616b42f288270925105e7a18994882b105c20a43ef80c600ba1d8c02f01c90e2e01780e886a3017c01a801c868f1cdc00e430180be0e1a0c8c05f0e4a1c6c2ac802f0426019410a819101b6035c06f84150ab6229479885bb0ae215cc4398301062332843fd430184c608ec044858706010646856805f0ab200bc10a855b086e229479885bb0ae215cc3b483871c160d1c1a881910f42437418843518fa20d2c4bd4191868e017c2dd84370ed221d43fd845b03220d448914347886e30ca041c6c30cdd00662ad80190b4615d418c80830112005c008800b0bda17942f58f27026a1f0c3d1846d06920ec20fbc3ef07ea06a41a3404da18601340fb43818b6e00721a2c04b20690cf61cb84a28617254c83288a2860f14bc1fb81a3033606a43da8854855b106c2df410989220fec24640918122017c08442978d720ab44084151900a41b2048c091052e039451b815121c50a963e089cc852f024402f80330039054e1a082e68227129c831906c820f017c4d684071355024604880e50142086c08380ef1dda041c07780910436074c8018fb105ce079c0f082ad071604ac089805f060e2e4461d4113868a10cc18541078122400c08381c91e561182083c45704720ad4053809100be)) (q (ReplayFast.packedGroup 6 0x14747838c0e853718043c984470c7a04cc20a83dd094509f61ee906a838311f42ff869a830715643fb40eb87ba105201ec51d0a322f3414d803d18fa319428c80eb03060e9c67d418381d60a6c01e8c7d0a36147428c8a2d17a6060c226842f19ee03c43b68777097612e40858a8a83071464012803d053631f46328a2d02ba166c67640eb853600f463e851b0a3203ac5e985091786009422a90a319ed03ae14d847b004a147c28d851917a62eec4358961029a15840e085ce807b0b3c14d80250a3e146c28e85190aca00f413e84e307062f4c5dd8bcd10d625840a685cf01d6060c1cb87ce8707167401e84e308f600942b2851b0a3a14641c18bd30d962f3213ec29b004a0dec64480250aca426c62e87f507d900f601e8c6482bf118c093403d804a159484d851b0a3a0dec1c18ef70fea113400683c702be31446448c85007a31e4300912f04fa03ce83f8f07179500f628f851b01e610ac01e876f18fe1d6c2ce8c8107960eaa0afc15f18ba0fb64968d18878f146451643a782be28b21c4c51f0a322eea183c77119e10a7601383f119960fb462b429b995609be3b8802484b7249c1f88c60841317e4079842c83ff155c1bf418f84b609ba093c51d0a3204e449183f080ef008c0148c508087147c28c83c7085e3032013c51f0a3a010a012c027059e00942d1859d1dba002c489800f1f26158c14e8552804b07fc6328cb3004e331c13483cb12323e4c22684730bea1dcc3b786f50eb601dc6398025194e08d46494027859e009c6518127198632ac14d8c9904d20f24663851f0a320824320818f196632bc1ee8c16824f32642f6855b004e0c1c79885930aea16ec09388bd01e90c1e65582690b460a6c164c3c919650a76181905c853707fc632418f8802249a013c1ff004e3194655826907a632fa013c26903fe331c0c782c900e60f24013829d126e132c2aa829a831f138c00e85af070202c415e8cc70d2e146c0c78519060e0e2459443078bda17bc2f3805f002a147428c8415179a0ab60fe82ad09a216fc26683068713144c62180a511d20e22183c57f060d096e787892683ff326412d81ff083a0b3a0ffc25b046e146416780db074e07fc11c836d082a007478f835f0d8d0e9e28c823704b60b3c20a8239006600741af8f1f07d61b1a12dcc99046e0b3c20a8f1f06da09a42f785ed0bce017c046818f0d22147428c82390b6a16bc2db83ff1fc60e9c48e8b6b18722b6c3de825b149a02945cb43a780be00540fe8303055a16fc2bf80f50ebe017c7ea80a50332066c8758fa5094a0e9c1fb43ff80be146c28c892115be096c5cd80a5026e044a1f8c51f0a3a247a183d06b060d0fae0c8805f06da00741f543e189b60f8426943e3937203fa1b4c36921f902ce18980b302510a7e34180a7053d037665080dc855b328415642ab99420aaa0ffcca103fd08fe650823e853f328414f42db99420b6a13acca104e90b6665082d8879b328421943a199420e82048cca101210c1e6508306852f328414b42a999420aa20eacca103a902b665080ac845f32841174173994205ca1decca10c5107f665081fc874f328422443a5994221fa1c6cca110bd01466508050870f32843eb43699942108a1accca10c590d2e65087d4868732841c6433f99421f2219ecca10f850cae65087b8807f328401f43199942148218bcca10f490c3e65083a4861732843cb430999421df20d7cca1035d0bbe650884c85bf031421787308037006c1c340178016005a15bc32f009d079678f841483c716bc2da85cb09ba08947d187b70346079418c87850c0a212a059c0b309ba078a14ac8e50475056e00c821e802f005c0ad428f80323dfa0fac0a1066a048a0f8c1d30d6a1e8c0fa874503e108360fc820d04ca1baa141c1f9005e1b82140c0f90fc909de091841c84e300d4049425785060a3c6c741e3844a093c12581e30d523f8449c830e810713c4326873d0f4e020a124c687122d013e11283090346013a06ac0d50839091e05282ec81bb05f406e87e4834b069481a42459942221a113d0e90b15069665081a48407074c1e64103869e040a0e0c639067906e60e081b8834f1ab40d340b18b6a02c2003c05f000d076e89081da83bf0d2c10141d580620c5a0c6c5d3031902b62b280ac835721ec16f4187814e061a09bcca1026d067632987dc82cf15842a8413b88160ffc5de40f5820603d44c7805f19364442091c05f0245040e07a805f020642c425b91108247001c11d410392a609744d640ff803217c207ad123193e2bc425b830a81ab172420a40858812101c46d807b80be2c3a026ca651556095c46d40498b92006e02f88f8800f001c03d808503221cdc11a81eb08c201344fe83a700360ef44e6401b83220a540c8802f1f620d7c2498301016a3324024801b216611b477d82710f65006e1fa801b02cd01360178fb10092064411b8fc9046a16940ea85b9009a07a466482b3052a0d0c13b80d51d160c0421d81df07e101360178fb10092064414a8301016a013483b90c30ed101360ea813b06b20924229804d087e11ba042c07b046e039203dc0070b4a08dc07f85bb13d602c422e807b033a040a03dc123046a169407f85bb01620d7c00389eb0fee0e9c0ea802f00ca018c06f80d708c2105465080f510e61ce4042849b0d4e18f415b90c30502) (ReplayFast.packedGroup 6 0x3bc5ee407b80f603bc02f8be080f701ec0fa818700be06c41938a568363061c0e4805f03620ca41b2812310ca1a7404f8d930c5e024c18641b1834207040d8805f1765070602f8a2e8363017c2828b59021606c402f864f063e1c143dd8f5317bd06ee35f861303821e742ee86930375070630986990d2a1eac32441bb8f3619aa0d0c9ab030f11a40c381a102460cd40e841a1814207420c3c0ef030e063c0db8329024602340dd81a1136106ee0e78d02836f062c4c441a18f8e26ba0c7c3f903d5062e25b8b5a830f03bc02f81871a0612dc2628c5a830f26c40838c5a8307050481741678e363e020b0cd931c060a146fb40c38096030a01ec03d224103ce2ba80f282bf242445d890311b623c44838613036d046e0af80530d0e07dc134811b0b6e1a048918411139a0c844168bdf0caa2f6a0afc15f023616dc340824907fa097c0ae8e6282bf16dc20e415d920e2f7c1338b82823719f433a855b0235053e0fe906c820f041c4d141398666034c117413780320dd2079c55f01e5049e0b78177035d047e2a1853b01e5046e18c80f2806717b40c1855f1dee003c08d84430bda00cc2fb8571062209da08dc5ed0e3503161318a8f018a2a7a08bc79f09e62a9427f8a98822308d4260410d8ab6087a079c0190b2503c61538110802f005c49240ed9d160aca075c0091db9039e3ee81e90561038e15e888f0279025e0e28fe5014e025c0c48117030d03760038f8c818b13e454e40c3808a0fda04ac01900be087203bc3f50352128a01bc0a3006d01ce0c582a90685010e77681ba807b00f419890a8807b010c01e861f222d00f601e86010c4e0cc466783b680873c1c19887b28077081401d403d8c020cc413f800d092900a635a81f28003000406140279042087a012c0e7016a0c02011c4f517ba28b42818bc2800300040138cc28003000401180250272314a000c001059d009601180c508ce00a428e8519223a07fa000c03d086a00046574023807a00940118043210a31f2021c023008600f40ba80730049010e011803d012a009402180738ee201cc09b803c8087010c01e8031004a147c28c817b02fa029c0ea909f055609bc67b807319f60f942278c0c8087000418380248047008c28d85190aa6038c5e9402398e60b3c011800119860e4c657402380460b3c000803d01b60d14657402398a6155c011804306fe1d1c3b5803d004a146c28e8cbb084e08240768c9d0962333c0798b52808700f4012845101e100060008cbb01ba046c01285ff140203ac0628077004e096c36d8747021a155c021837e821b03ac013810c823703ac0628077004e096c36d8747004a113423a837f0aae04366468c6102be348206ec02501ba00f2075c00101d632ea078c45f214e3462075c0eb004a03c423e8c7281e303ac01e802b213a31ca075c0c5004e119c0c78cc281bb00c484f40c581e232aa013c025000b0064001c29f029d0006000803d004a0014226844f08aa000c062820901d61dc406e8cfa800b000401e80050eda1d4401380c501e201cc63e8ccb024e315c01580db088903c601285651e0a00f2062c76d0ea200040128771124e0a7467f40058002147c28d851d01e208242138425000a03b429985f3072a1d5c3a986e30ef200f4012851d0a3212e4062810d18fa31e42b28033191a426c3238c5118f62d4c8628299039a31da086c025090a33743c980f3199d031601e84b1000700f4012836f18f9000628f851b0a3a11440008427084a000c06240018a3e14743b686df0ea21d2c1b583910a5a0002075c03d004a0bc414082f2818b001429888d10721010e233845f191100f628d851917a614645d880c518ca1464047803d00be240a01ec2cf082a010c63282c90079010e0218025076626ca062c0eb078d010e0758519008604340628a2c821b017c28c8902818b31940478268808703ac28c8a2d0086047c134803d18ca00941e9811b19de0ecc32f404381d6031401e8c650a3e14645208be71382010c1e9810d1911047e0628c6502ba05846444043818a00f41bc851f0a32010c2448c0c81d70b3c06280eb004a0624341811f0696410a08fc5d3083a116c42b40eb8a3614645e98025059e142486f8681077903161678415018a03ac08f811b004a1a048788515126e154c0bf80a70ac21aac270839706c5047e28c8529018b24dc07580250a3a1464241847d0236136426d86a7034203145fd411b807a31941e483d31a1903ae14d827d059e00942b085a3023e11f408d805f002a154c07583a08237009416785a30712158401e83790a3614748b0801d0d0619cc38680a707be059c0fe8bcb004a1a0c28e851920fe046c0cb8367164e2d145b582bf172d047e01282cf0b460e242b0829b070617fc22385cd0382135426b80a703fa0f7c1ad908b0396002c029811e8707009416785a307060e262b086790bde16ea1c1c2cf004a0a6c1c483df0aa6168c2b083830d0619cc05381fc87070b3c01285a30ac20e0a1c4c5a30ac21c341c1c3bd0b750a6e28e8519179a0b3c1c483dd07be009424186710d3e0f3213ec2cf004a1e4c13e802512e2147c28e829b1e0e2ee214dc02512e2147428c83dd20d62f3213ec2cf004a1e4c667851b0a3a0a6c83f838304fa2f2a14dc0250f26333c14d80f3804a146c28e848308fa03ca1c1c51f0a36)))) (q (q (q (ReplayFast.packedGroup 6 0x16bc21085c5050607c403784150b6e005405282e9018e02ac45985bf0afe451a063c513055a41b2055c22d1bdd02262108008810306841fe8019003606841fe83f90b92080203ac72b00be1e0a02ec3310f1900a6040808907ed0026004802f0c45002600485b504021a842e580ab00ba091c01440098b6a16bc00487cb1d661f1439c857f1f7a27ba004c02f03f616d42d782ff00be005417682e90daa3ef409783590b9210a48a28e8b0012004403a405d805e05c40fd40298b920bfc02f8029032a00245a387431dee29ec25a8a6518260172055c02f0b6a0bfc02f828305da1b547de80a5005206545a380091dee107c13487ad079e0f041e183c504163492054c69d034e1e541a14021873200dc2c240178f963acc39c83391e0d000e0c88017046e000c5a380a88007061c07885991bda085410980170322014c4f581a500060f6c4f28239018d005e0c380f1005e37b410a821304d242b40c8855b05b602ac01080170f5d008645e802081e306441fe40d98626088c7e381e281a31524139823081970c5c15a84a8818b0d3481a82750e15029e0938742812f046c34440798eaa382a036c28d01e20362028c05100a601b427f8a8880db29fc028807900da138c062814d038e061404b80310a2e3d3a04bc33504a501e602880c5012e192c03c4097951213e424f8a6700da29dc46581bf0dfe0b4435e4079897e17a2036c94d018a045c02884e309f201b40a6807880db017c3c18aa1104605340e280a1060a01b40a382d714ee0344096870714c501e618983e880a32a0c27d892e806305d40b680cb00a205ec0538079006203340c9407980f2025c065821102ea083c19f89e905cd01e603c817b1fae05ec0c740cb80f205ec06580a5031d032e04d80a1012e01e40bd80a702ea00c4065843503aa0e6445a82aa8197047c01880cb05cd047e04d80a1012e01e40bd80a702fa05d40188fe5019a069417384eb07320b1a065d09d108d025e0508247083a01e60ce817b014e032c4488079012e0844018817b02ea05f40ce8fe506ca1a8427b805305ca3f5c053807b023e1c6c0b389d9097a43640aa83491dca05420aac17b014e05b40ba81d512520da2065c09b03a9025e0bd817502fa06740b6803101960c2c04b8068819701e40ce80cb04350546304846480f301e40ce817b014e067c018817502fa3f9421d80b91faa3b9203cc17b014e00c40ba817d033a3f940cf843b0af201e40ea8151035e17ec0a28fd702aa37b20d7c17b014e06740cf807903aa0ba4588852506f9067e0ba816d035e312c174415182ea05b40bd803102a206bc05382e901360d020a8c19d08fa05ec053803100f207540a8419d8062064e84e82fb222e05ec01883ad0fc5060e18d8182830f064420e41398b6e08aa012c3f9004904462a38110826f01ec403410d821a00ba096c25d06a904ae053847e822314e445540f1850e0a4c6c740d99b323804142828c81a7236453240d194960c3a043c07b139501fe34188fc807f00ac03f81930322034c03180db01b204348838219003e091404388ef1df203c401f812d0175021e19d8087149e093a043c0d10a8615241ec858d010d034600f83bb12761da409580d0821b03640eb813881e308cc37d40c7852221ba054c2390529018603d82e6806b03942c183e6804342bc055400f801e002c0048021004f03342534021804200d400e80b1070216bc03080270a2a008c6f7406180be009c018800f003201848b3841104d201f404782e11ac901f683685c908ee144c0f686d5055901860138415005b006c6f64021805a043401680271bc60d4c10f8027005a00c453d80211bda03943954021804e00d40188791006a009c283802d0042002c3748d2d1bd201846f8405b9bc60ebc6f94027833a009c01a801d004e01f4052835105ca03c41fc802d006a00c4007800d00120e0405885ed0bce061c8a380a922ce1b84063805b022215bc4e640f1804e01f409b80f1033b00d4013801d00fa00b400c80f5033e0bb209bc035004e007401681370032103c07a413783f200d4013801d00fa00b436a80191efe25aa078c2e50b89009e01680310362009c09b856901e203940ce87831ff20f520cec02d026e15a401388bd13ca06c405440f187f200b409b8569004e22f44f281b10ace0ca41b0818e804f00b4018802701ca06c409b856901e2231209bc02d021b06c407f4027836200b415380ff0ad204342da802708e1043601681b101fe15a403e800f001204340138071026e043c07a86ef033a41b209bc39b20da04cc3ee839706e21302086c1fb0bde179c2db85af05de192c539894714ca2a2419b8a8681ff156c225407d821a06ec4dc85b7026e0b9c36a80a501fe041411383f904d20b044e682e106520cb403e41bb806a007409bc02d026e043600482e9005a17142bd8568804f00d4013801d13c9009e013802d021e1c1c07a4027805a00d400e810d004d06c60168137843e04dc10b41958b96171c2e48195211501ce0398cc0834301ec176418f883610720c3c6d5065610142a641058daa16dc1c6407b831e01ea077c3f900be0e2c05a863080f727340d881a103ea061c077807b05ca2f6c51681ad020a042c193832917a6048c6c9895d013e024a03dc9cd00f606c40fa818700be0af45ed8a2d0a220c9c0dd41b1830e) (ReplayFast.packedGroup 6 0x3c0148e210e6e008a014c023005209a2015c87d007d00a60148099021a02841f7802b001e001c11c812b083604a470b4029806200a40078fc91bda001c2d189c3102e03d47c68f1f05d61e1a014c0310e6a003c0148ded01ba03d2018c00f06f21c72014c00f102e1ffc4e1854320f5008e0078d36803f0394007c0050046003c2ad805f1131003e002802307f2003c0508239043e117420d814b0046001410f8066801f007c00782a70046148a007c007004600a4209800e8053129c22680050052008c060803a801f007c00280310066251c5418c1f1b2212b4007874301262a0477d81ee8067001422e401f8046007a018c1c500460382014c02900f6008c11f80310fea055a018c0610053008c019846a802338840148031002200143b880f304bd00460088005217a087c543401180221dc47184011898e183c54381d31c1642b400880f91e2209c402980e3058a08d401a80c4806300a47108771217a001412f8219150d00a60fc802f000a081a013cfad06bd008e011802f000e00140328edd01be035c014802703ca03d2014c02d0046064401780050c2a019476e80df01ae2c44013802912f900b60028de28053008c0c8802f000a1854588910700c6019406b80df04320b7402d82af070d009e4e389e50612044a011c05f0fe6036c3418122804328bc45d8267143d007e002821e803b0894331401184be01e4588400d82820b4c0da8321024a09b415183570d161a34399818280170d345854005801610540058005003a029400c800d0e6e010c46382e6801b002c002806b003a008c016801b001a09a435080a50b5e03d445b871c801b001400e80a500a601ac11c8e1701b203d2005c00500be002c00e8031002200f42e48015047600340148026801b0014035805f0016003c00e8031002201a41cc80410bde172405280150afe1ce42a6833d00ae0562005c03d000a007402f801500d6010400583dd001a0db411b80a3013610d478f8021003e0e64236857f0e7210fc2a6400d807a002c0068005003a029439b80571f250036002801d014a017c03580410b9201142f7803d001602c400a85af00220b6400680a90d4e05e48478036808b001402f8011003a00f4034800b014a015c253403d847200f2005c00500be00740528015001601140cc8e7d02a5002e00285af003a172402f80410bde029405880150016028c0c4818107ee263414540458162001477b85af00be005402085ef035600742e4806b00320294029838d008a15341738637087101161d280ca804302f400985c9018600841fb403d894e01ac002801d002201042f780b10b5e08d4022832f0b92014c02f8015008e1cdc01e87a3071a0422023c0050b92004411a8f1f008217bc0358399052e007419780a500a6011c058800500be0054035838d05ce07a4098833d0a99011e002801d014a0fec0f640459e3e0cbc2e4805300be0054007903502fe05bc0bb8399052e011408a80cd0172022c0ef83b51e8a04d2022c11d10ce427415583e107ca1994334906c80830104836800500be0054022854d02661322022c06b0082001400c808920d9010600285c900323ef41734011807a0014035801103ce0e62008c011003a014c002805f002a01ac00c820f008a011c025812101d600f417280b10b5e076c31b889307a2034430586570476029c0b9848e807b00743bf8004803b00f400e800f023203ec0f6403d803a001402f80b10b5e16dc00a806b00321b54038802300fa0074007800500d601c408c80fb0daa008c2e48105016204c2011c41500360f8c6f6401d803a008c01e8737008237b402482e700ae451a020c06b000a0af42db804080af0014035839900be005400c87390afe1534585843108d900f601180050b6e01ac15e80410046007400285b7016237b402482f71bca08d483a84b3007a044a024c005003201247de4041803209a415d805f05ee03d414786bb02be0b8402081b300ae2c3457d80851221015e02b8b8316fe2e1420487c680af0d5c3a0878b00ae10241c7405797ba033c5ed4041943e28b42048910804700142f385ef0b5e02c402f8015029e008c1b680050bce3b7400680a900d61cdc1cc85ef0b6e0e341fc801d00be0054020848b067a15340f482e7139a0ad419482c0808300142f384150bde16dc2d780b100be005400c80c6804700142f785b70bce0e34089401d800a16dc00e83bd1f26044a00ec023000a3e4c2db801d0a2a0b8a011c0050b6e008c28a805f008238b200ec1390c490016002801d1286001400e847900e607b2002c00500ae01ce4e6801d0ac601ac1728ef7001a0e1400283fd011e024403982511981024603582e500fe2d4c0e1408f883a0016035800703d6105405a8f1f011e001400e834712861fd410d820308da0632047c06b068e0242044c54503d20442040c13b080501ce1c0856300f60e142db83fd083a04fc152406b834201cc044801d00d61084040841d0f5a1712039c089034210742cb80730102022421085c3034209a41eb801d00a20dec06488c480e7022404084210b860684039805304d202c41eb801d027e0e143e089ed01a6230c0478d2680e7022404081a1003a02bc2b1836d1dee0e1402b859f0b4a00346f683db04760d74039825881ab179c6f640ab8bde37b2044c2ed0342022406a80b10bde)) (q (ReplayFast.packedGroup 5 0x92c126831303463f0a005c34f0002040c087800303c2099c0ae8029095e105c5e740038002099c0df834f01ee057416a810f03f2040c11e8b3b000600dc18a826d007230d45f0873f0e76014c00287290e5e0084844907905f200340ee8221017e3a1a001c00104ce0d3c07b815d05aa040c01d801306462f82000c34f01ee057416a910f0206000c000801312120c8c00582b7003a008448080832021002e002834f02ba000c07b8103021e0b5400080131212002c445832f0042153c134400b82ce002c5a94013800a0ea41988659032e068c0278fc70746025a000c34f02ba000c07b82d50062014c0004003869e043c08181e1000a085c0018cc8801b09ac13382cb1676443c1a7815d0206005407b8f0b0642404401d873f006e09ec13c8729028241e42a285490a7a004c07e800d179e0e7c2c0403b869e00f401d8020807b099c081900b177a0cbc0b284c3016e19841df8bd504d210640408d008077099c587910f069e05740818225017e043c13382d520221cfc39e87290f4e00148078b3b00762f8417a865906621a8402e8101012d00ee16a861305fa2f5400e826b028a40745e7400180420004014400da03e3c7c0ec8221207e0a82000c00d006e0004092816b166100de5a7826716b1003647388f1001a23aa01ac03301ea006400a85cb0b6e00146648269007616d42d781b920da0c0c01a8841006e1a740f190928077006c8058031081206b201bc269003203d40028cc90b9600d4420864b0d3a078c35881ac806b03d4420906d006e00ec01a81ac807726bc41e896c806f3e8c11281a3035202fc7d0403592f641b44208223036e00d448884b709c6139c25382df17ad00d657d8b3100722e0a019c0330daa00544dc80050d46066401a80050b5e16d41598459057100d6019800506c21b541f183f9065200d2019c033008200f402180370066240c59c8bdb16ae00fc01d4043806614ac49540419fee24aa01ec033161900de4d5803388d200cc2958ff7006e26bc41e89b1000a22f201bc0330a56229c01b8ee508d200cc7fb818b037a049416184b7120e000451880531082193c18e86b104d10006085831b000100de01b80332016140401f8b0d007a26aa01fc053035900f64818b3916ae2f6c01dc255145900de019900b0a0200dc1dc8034806f00dc25b8906806f00cc280900b134e103401ac005117a27941604033925644b425b84ee8063239c48388db11d600e44844029931e26b413388a28047003c011805901ca003c01180591f5a008c02c8029000a0fac07f40298836003c70b8ded0142008c02c87ad001e400c07a80b301ea1fc41d483248047) (ReplayFast.packedGroup 4 0xbc00285b50b5e005c0fd400d800a0252005c019093215fc00285b5001216bc0764009800a086411a839c800f2734002891900da001c005807f02c1001e00c8379000a001c006800900221f62004c00d0626001439b826906a6087c028800900da12042f040098bde179c004400d800a3ba43b8800b02c1001e1fc80068017095c6c882891be9001e39b800680130cac0028f49015a0582003c00502b60022001c00308350006000800703f2002c07a807b026e1172005c001001e001c0fc802f1f9e0ec404f80990046006c80f8f1f07e6412c05d837304523c942c2863d087a1282003c001000e0004005841b01ea3c7c006400b8002002c07a800d0baa0372006c01b0045002e0008003810e1a8403d81c9001e017c01180ef066a009404c801b0c3205a405a80e900560cca000c00b000200d4001806f014a00141b088bd065201340068013013a41b40a48758802701d4166400d801211741fc82cc80170014000800306c21a8c0cd82351e4d000e001881d000200d42e282612245000e000803512062a0c1308b7e80030004001815d223e00a2001c0330b8a00145f78265041a3fdc47588bd13ca240c48488bb00060884352400393ca22ec45e890912063fdc4758f1f1dca316c46d4001869e043c08180010006078400582250076))) (q (q (ReplayFast.packedGroup 3 0x3d409e8e5f1cce39a469f86151ebe14da009c00b000a003405e85ed00be40d400082dc8023002c2f785a300be00342e4838d00221cdc00980e31e120d343858850802700040164011800202ac06a8ded0bda00140ad8353000216dc543838d0c29003620a800b800237b2004c00500220254008800500be006446080150afe153439c800b136e00241b0821f0e6e0034134897b048500367db81330a1e3c1a005c011000a017c00a85af001216d42f385ef012a15fc02a87390a9a0b64073832b0cba11044e640098032002400580050e720862005c02f000a16d411a84c103f500260088019001a002c78380088023) (ReplayFast.packedGroup 2 0x5042718f1317a62d5c07d907e8017008c02f856d020e2fbc16985351279002600f8003800a000401781f91bc6000c09e4007800e0fe40048019136e00342e4800a801b006c003400b80ee41b2003c5b7001617bc002800d0b92002400883f703360d9c29785ed00be17641c68013002a001c0a2906c802b)) (q (ReplayFast.packedGroup 1 0x8c02f8bef0012023405081070aee15b4366800b001a2ec429382411609003602f8bef0d9a008c0508577020e02342038b0d06ee058c1208d910286) (ReplayFast.packedGroup 0 0xe00042a080050012000c00780268013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24126 : (runProg 6 (evenMask 217) (s24126,get4 s24126 0) p24126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4118 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z978,(R Z5104 u90 90),Z978,Z978⟩,⟨Z2038,(R (R Z5809 u102 102) u124 124),Z2038,Z2038⟩,⟨(R u113 Z2947 113),(R (R Z7226 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4638,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,(R (R Z5271 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2180,Z6139,Z2180,Z2180⟩,⟨(R u118 Z3220 118),(R Z7563 u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4863 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R Z5539 u90 90),Z1478,Z1478⟩,⟨Z2366,Z6568,Z2366,Z2366⟩,Z3454⟩,⟨⟨Z718,(R (R Z4987 u76 76) u112 112),Z718,Z718⟩,⟨Z1737,(R (R Z5714 u36 36) u100 100),Z1737,Z1737⟩,⟨Z2645,Z7012,Z2645,Z2645⟩,Z3756⟩⟩,⟨⟨⟨Z35,Z4230,Z35,Z35⟩,⟨Z1023,(R Z5144 u112 112),Z1023,Z1023⟩,⟨Z2095,(R Z5839 u112 112),Z2095,Z2095⟩,⟨(R Z3012 u124 124),(R (R Z7250 u18 18) u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4740 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1363,(R Z5307 u112 112),Z1363,Z1363⟩,⟨(R Z2238 u108 108),(R (R Z6186 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3250 127),Z7670,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4894 u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1512,(R (R Z5568 u90 90) u112 112),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6691,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3566⟩,⟨⟨(R u79 Z747 79),(R Z5011 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),(R (R Z5748 u112 112) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7078,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4434 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1141,(R Z5168 u112 112),Z1141,Z1141⟩,⟨Z2128,(R (R Z5864 u112 112) u124 124),Z2128,Z2128⟩,⟨Z3086,Z7321,Z3086,Z3086⟩⟩,⟨⟨Z353,Z4767,Z353,Z353⟩,⟨Z1396,(R (R Z5466 u36 36) u100 100),Z1396,Z1396⟩,⟨Z2300,(R (R Z6220 u18 18) u82 82),Z2300,Z2300⟩,⟨(R u63 Z3267 63),Z7751,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4917 u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5628 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6802 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3618⟩,⟨⟨(R u15 Z767 15),(R (R Z5032 u76 76) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1925,(R (R Z5769 u36 36) u100 100),Z1925,Z1925⟩,⟨(R u63 Z2815 63),Z7136,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3881⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4540 u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1199,(R (R Z5212 u36 36) u100 100),Z1199,Z1199⟩,⟨(R u44 Z2148 44),Z6019,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3165 127),(R Z7504 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4822 u90 90) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1413,(R Z5503 u112 112),Z1413,Z1413⟩,⟨Z2347,Z6420,Z2347,Z2347⟩,Z3327⟩,⟨⟨Z691,(R Z4963 u76 76),Z691,Z691⟩,⟨(R Z1654 u88 88),(R (R Z5676 u102 102) u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6951 u88 88),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3680⟩,⟨⟨Z948,(R Z5050 u76 76),Z948,Z948⟩,⟨Z2007,(R (R Z5787 u36 36) u100 100),Z2007,Z2007⟩,⟨(R Z2883 u54 54),(R (R (R Z7202 u18 18) u82 82) u88 88),(R Z2883 u54 54),(R Z2883 u54 54)⟩,(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,(R (R Z5111 u90 90) u112 112),Z988,Z988⟩,⟨Z2045,(R (R Z5814 u102 102) u124 124),Z2045,Z2045⟩,⟨(R u113 Z2956 113),(R (R Z7230 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4682,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1294,(R (R Z5276 u36 36) u100 100),Z1294,Z1294⟩,⟨(R Z2184 u108 108),Z6155,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3226,Z7571,Z3226,Z3226⟩⟩,⟨⟨Z459,(R (R Z4867 u36 36) u100 100),Z459,Z459⟩,⟨Z1494,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1494,Z1494⟩,⟨Z2381,Z6604,Z2381,Z2381⟩,Z3460⟩,⟨⟨Z722,(R (R (R Z4992 u36 36) u76 76) u100 100),Z722,Z722⟩,⟨(R Z1763 u102 102),(R (R Z5721 u102 102) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2671 u36 36),(R (R Z7037 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4354 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2107,(R (R Z5848 u112 112) u124 124),Z2107,Z2107⟩,⟨(R Z3016 u90 90),(R (R Z7269 u18 18) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4744 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,(R Z5420 u90 90),Z1371,Z1371⟩,⟨(R u44 Z2245 44),(R (R Z6192 u18 18) u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3254 127),Z7693,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4900 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1528 86),(R (R Z5577 u90 90) u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u44 Z2466 44),Z6727,(R u44 Z2466 44),(R u44 Z2466 44)⟩,Z3575⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2743 113),(R Z7094 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,Z5177,Z1168,Z1168⟩,⟨Z2134,(R (R Z5871 u112 112) u124 124),Z2134,Z2134⟩,⟨Z3093,(R Z7404 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z366,Z4776,Z366,Z366⟩,⟨Z1400,(R (R Z5470 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2319,(R (R Z6232 u18 18) u82 82),Z2319,Z2319⟩,⟨(R u63 Z3271 63),Z7799,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4928 u76 76) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5648 u112 112) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6894,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3633⟩,⟨⟨(R u79 Z792 79),(R Z5036 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1931,(R (R Z5773 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u127 Z2840 127),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4554 u36 36) u100 100) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1205 u22 22),(R Z5232 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2152 44),Z6075,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3196,(R Z7511 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z404 u88 88),(R Z4834 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5508 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2352,Z6436,Z2352,Z2352⟩,Z3359⟩,⟨⟨Z695,(R (R Z4967 u76 76) u90 90),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5691 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6972,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3690⟩,⟨⟨Z952,(R (R Z5054 u76 76) u124 124),Z952,Z952⟩,⟨Z2015,(R Z5793 u102 102),Z2015,Z2015⟩,⟨Z2891,(R (R (R Z7206 u18 18) u82 82) u88 88),Z2891,Z2891⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R Z5123 u112 112),Z1005,Z1005⟩,⟨(R Z2056 u36 36),(R Z5824 u112 112),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2977,(R (R Z7237 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4714 u112 112) u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1301,(R (R Z5281 u102 102) u112 112),Z1301,Z1301⟩,⟨(R Z2188 u108 108),(R (R Z6172 u18 18) u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3235 63),Z7634,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z483,(R (R Z4874 u102 102) u124 124),Z483,Z483⟩,⟨Z1499,(R (R (R (R Z5549 u36 36) u90 90) u100 100) u124 124),Z1499,Z1499⟩,⟨(R (R Z2396 u102 102) u112 112),Z6628,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3505⟩,⟨⟨(R u15 Z731 15),(R (R Z5003 u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u36 36),(R Z5734 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2686,(R (R Z7041 u18 18) u82 82),Z2686,Z2686⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4374 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1075,Z1075⟩,⟨Z2112,(R Z5853 u112 112),Z2112,Z2112⟩,⟨(R u63 Z3025 63),(R (R Z7277 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4748 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,(R Z5428 u90 90),Z1382,Z1382⟩,⟨(R u44 Z2254 44),(R (R Z6200 u18 18) u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3258 127),Z7714,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4906 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1535 86),(R (R Z5598 u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2511 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3591⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),Z1897,Z1897⟩,⟨(R u118 (R u86 Z2788 86) 118),Z7112,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4498 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z5183 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2138 44),Z5959,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3140 63),Z7434,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z377,(R (R Z4803 u36 36) u100 100),Z377,Z377⟩,⟨Z1405,(R (R Z5479 u102 102) u124 124),Z1405,Z1405⟩,⟨Z2329,Z6320,Z2329,Z2329⟩,⟨(R u127 Z3292 127),Z7831,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4955 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1617,(R Z5659 u112 112),Z1617,Z1617⟩,⟨(R u113 Z2540 113),(R (R Z6906 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5041 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1939,(R (R (R Z5777 u36 36) u100 100) u124 124),Z1939,Z1939⟩,⟨(R u127 Z2849 127),(R (R Z7180 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4582 u36 36) u100 100) u124 124),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1273,(R Z5249 u102 102),Z1273,Z1273⟩,⟨Z2156,Z6088,Z2156,Z2156⟩,⟨(R Z3203 u54 54),(R Z7527 u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4849 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R (R Z5519 u90 90) u124 124),Z1452,Z1452⟩,⟨Z2358,Z6535,Z2358,Z2358⟩,Z3395⟩,⟨⟨Z704,(R (R Z4971 u76 76) u90 90),Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5700 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6981,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3703⟩,⟨⟨Z965,(R (R Z5063 u36 36) u100 100),Z965,Z965⟩,⟨Z2025,(R Z5797 u102 102),Z2025,Z2025⟩,⟨(R Z2910 u88 88),(R (R (R Z7212 u18 18) u82 82) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4186,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5134 u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5834 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2986,(R (R Z7244 u18 18) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u86 Z276 86),(R Z4733 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1341,(R Z5294 u112 112),Z1341,Z1341⟩,⟨Z2230,(R (R (R Z6179 u18 18) u82 82) u88 88),Z2230,Z2230⟩,⟨(R u63 Z3241 63),Z7644,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4886,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1504,(R (R Z5556 u90 90) u102 102),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6659,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3536⟩,⟨⟨(R u79 Z743 79),(R Z5007 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,(R Z5741 u124 124),Z1809,Z1809⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7052 u18 18) u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3826⟩⟩,⟨⟨⟨Z88,(R Z4410 u90 90),Z88,Z88⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5160 u102 102),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2119,(R Z5859 u112 112),Z2119,Z2119⟩,⟨(R u127 Z3061 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4756,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,Z5457,Z1392,Z1392⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z6208 u18 18) u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3263 127),Z7741,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4913 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1542,(R (R (R Z5613 u36 36) u100 100) u112 112),Z1542,Z1542⟩,⟨(R u113 Z2525 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3613⟩,⟨⟨(R u15 Z763 15),(R (R Z5026 u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),(R (R Z5762 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z7127,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z4514 u36 36) u100 100),Z141,Z141⟩,⟨Z1189,(R (R Z5188 u112 112) u124 124),Z1189,Z1189⟩,⟨Z2144,Z6000,Z2144,Z2144⟩,⟨(R u127 Z3154 127),(R Z7494 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z390,(R Z4815 u90 90),Z390,Z390⟩,⟨Z1409,Z5491,Z1409,Z1409⟩,⟨Z2342,(R Z6359 u88 88),Z2342,Z2342⟩,Z3317⟩,⟨⟨Z669,(R Z4959 u76 76),Z669,Z669⟩,⟨Z1630,(R (R Z5669 u36 36) u100 100),Z1630,Z1630⟩,⟨(R u49 Z2549 49),(R (R Z6914 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3661⟩,⟨⟨Z917,(R (R Z5045 u76 76) u124 124),Z917,Z917⟩,⟨Z2001,(R (R (R Z5783 u36 36) u100 100) u112 112),Z2001,Z2001⟩,⟨Z2859,(R (R Z7185 u18 18) u82 82),Z2859,Z2859⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4606 u102 102) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1282 u90 90),Z5267,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2170,Z6119,Z2170,Z2170⟩,⟨(R u118 Z3214 118),(R Z7543 u88 88),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4857 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1468,(R Z5531 u90 90),Z1468,Z1468⟩,⟨Z2362,Z6548,Z2362,Z2362⟩,Z3433⟩,⟨⟨Z713,(R (R Z4976 u76 76) u90 90),Z713,Z713⟩,⟨Z1712,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6994,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3729⟩,⟨⟨Z970,(R Z5098 u112 112),Z970,Z970⟩,⟨Z2030,(R Z5802 u102 102),Z2030,Z2030⟩,⟨(R u49 Z2932 49),(R (R Z7217 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4122,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,(R (R (R Z5105 u36 36) u90 90) u100 100),Z979,Z979⟩,⟨Z2039,(R Z5810 u102 102),Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R (R Z7227 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4646,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1289,(R (R (R Z5273 u36 36) u100 100) u112 112),Z1289,Z1289⟩,⟨Z2181,Z6140,Z2181,Z2181⟩,⟨(R u118 Z3221 118),(R Z7565 u88 88),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1480,(R (R Z5540 u90 90) u124 124),Z1480,Z1480⟩,⟨Z2367,Z6572,Z2367,Z2367⟩,Z3455⟩,⟨⟨Z719,(R Z4988 u76 76),Z719,Z719⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5715 u36 36) u100 100) u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2647,Z7013,Z2647,Z2647⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4238 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),Z5145,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,Z5840,Z2096,Z2096⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7254 u18 18) u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1364,(R (R Z5308 u112 112) u124 124),Z1364,Z1364⟩,⟨(R Z2240 u108 108),(R (R Z6187 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3251 127),Z7672,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z512,(R Z4896 u124 124),Z512,Z512⟩,⟨Z1513,(R Z5569 u90 90),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6719,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3569⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R Z5749 u112 112),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7084 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4438,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,(R Z5170 u124 124),Z1142,Z1142⟩,⟨Z2130,(R Z5865 u112 112),Z2130,Z2130⟩,⟨(R u44 Z3087 44),Z7332,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z356,(R Z4770 u90 90),Z356,Z356⟩,⟨Z1397,(R (R Z5467 u36 36) u100 100),Z1397,Z1397⟩,⟨Z2303,(R (R Z6223 u18 18) u82 82),Z2303,Z2303⟩,⟨(R u63 Z3268 63),Z7755,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4919 u76 76) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5634 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6803 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3619⟩,⟨⟨(R u15 Z768 15),(R Z5033 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1926,(R (R (R Z5770 u36 36) u100 100) u112 112),Z1926,Z1926⟩,⟨(R u63 Z2826 63),Z7145,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3882⟩⟩,⟨⟨⟨Z173,Z4542,Z173,Z173⟩,⟨Z1200,(R Z5218 u112 112),Z1200,Z1200⟩,⟨(R u44 Z2149 44),Z6031,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3166 127),(R Z7505 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z401,(R Z4823 u90 90),Z401,Z401⟩,⟨Z1414,(R (R Z5504 u112 112) u124 124),Z1414,Z1414⟩,⟨Z2348,Z6423,Z2348,Z2348⟩,Z3328⟩,⟨⟨Z692,(R (R Z4964 u76 76) u124 124),Z692,Z692⟩,⟨Z1655,(R Z5677 u102 102),Z1655,Z1655⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6952 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3682⟩,⟨⟨Z949,(R (R Z5051 u76 76) u112 112),Z949,Z949⟩,⟨Z2009,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2009,Z2009⟩,⟨(R Z2885 u54 54),(R (R (R Z7203 u18 18) u82 82) u88 88),(R Z2885 u54 54),(R Z2885 u54 54)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4146,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R Z5112 u90 90),Z989,Z989⟩,⟨Z2046,(R (R Z5816 u102 102) u124 124),Z2046,Z2046⟩,⟨(R u113 Z2958 113),(R (R Z7231 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4686 u124 124),Z244,Z244⟩,⟨Z1295,(R Z5277 u102 102),Z1295,Z1295⟩,⟨(R Z2185 u108 108),Z6156,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3232 63),Z7581,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z471,(R Z4868 u102 102),Z471,Z471⟩,⟨Z1495,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1495,Z1495⟩,⟨Z2384,Z6608,Z2384,Z2384⟩,Z3463⟩,⟨⟨Z723,(R (R Z4998 u76 76) u112 112),Z723,Z723⟩,⟨Z1765,(R (R Z5723 u102 102) u124 124),Z1765,Z1765⟩,⟨(R Z2672 u36 36),(R (R Z7038 u18 18) u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4356 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1057 86),(R (R Z5150 u36 36) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2108,(R Z5849 u112 112),Z2108,Z2108⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R Z7271 u18 18) u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4745 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1375,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1375,Z1375⟩,⟨(R u44 Z2248 44),(R (R Z6195 u18 18) u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3255 127),Z7696,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4901 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1529,(R (R Z5581 u90 90) u112 112),Z1529,Z1529⟩,⟨Z2478,(R (R Z6748 u18 18) u82 82),Z2478,Z2478⟩,Z3578⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1893,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1893,Z1893⟩,⟨(R u113 Z2745 113),Z7096,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4474 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),Z5178,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,(R (R Z5886 u18 18) u82 82),Z2135,Z2135⟩,⟨Z3124,Z7412,Z3124,Z3124⟩⟩,⟨⟨Z369,(R Z4780 u112 112),Z369,Z369⟩,⟨Z1401,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1401,Z1401⟩,⟨Z2326,Z6255,Z2326,Z2326⟩,⟨(R u63 Z3272 63),Z7800,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4933 u76 76) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5649 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3637⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5037 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1933,(R (R Z5774 u36 36) u100 100),Z1933,Z1933⟩,⟨(R u127 Z2841 127),(R (R Z7176 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4574 u36 36) u100 100) u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1235,(R (R Z5237 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2153,Z6079,Z2153,Z2153⟩,⟨(R Z3199 u54 54),(R Z7521 u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4839 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5510 u90 90),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2355,Z6448,Z2355,Z2355⟩,Z3372⟩,⟨⟨Z697,(R (R Z4968 u76 76) u90 90),Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5694 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6974,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3697⟩,⟨⟨Z960,(R (R Z5056 u76 76) u124 124),Z960,Z960⟩,⟨Z2016,(R (R Z5794 u102 102) u124 124),Z2016,Z2016⟩,⟨(R u118 Z2896 118),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4174 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,Z5127,Z1006,Z1006⟩,⟨Z2066,(R Z5826 u124 124),Z2066,Z2066⟩,⟨Z2978,(R (R Z7238 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R Z272 u22 22),(R Z4722 u124 124),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1304,(R (R Z5283 u102 102) u124 124),Z1304,Z1304⟩,⟨Z2189,(R (R Z6175 u18 18) u82 82),Z2189,Z2189⟩,⟨(R u63 Z3237 63),Z7636,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z484,(R Z4881 u124 124),Z484,Z484⟩,⟨Z1500,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1500,Z1500⟩,⟨(R (R Z2398 u102 102) u112 112),Z6631,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3506⟩,⟨⟨(R u15 Z734 15),(R Z5004 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1789 u36 36),Z5735,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7042 u18 18) u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4378 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1110 86),(R (R Z5156 u36 36) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2113,(R Z5855 u124 124),Z2113,Z2113⟩,⟨(R u63 Z3037 63),(R (R Z7280 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4749 u76 76) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1388,(R Z5445 u102 102),Z1388,Z1388⟩,⟨(R u44 Z2255 44),(R (R Z6203 u18 18) u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3259 127),Z7717,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4910 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1536,Z5605,Z1536,Z1536⟩,⟨(R u49 Z2515 49),(R (R Z6753 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3593⟩,⟨⟨(R u15 Z760 15),(R (R Z5021 u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1911,Z1911⟩,⟨(R u118 Z2790 118),Z7115,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4502,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R Z5185 u124 124),Z1181,Z1181⟩,⟨(R u44 Z2139 44),(R (R Z5963 u18 18) u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3151 127),Z7440,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z380,Z4806,Z380,Z380⟩,⟨Z1406,(R Z5484 u112 112),Z1406,Z1406⟩,⟨Z2330,Z6328,Z2330,Z2330⟩,⟨(R u127 Z3294 127),Z7839,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1627,Z5660,Z1627,Z1627⟩,⟨Z2541,(R (R Z6907 u18 18) u82 82),Z2541,Z2541⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5042 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1942,(R (R (R Z5779 u36 36) u100 100) u112 112),Z1942,Z1942⟩,⟨(R u127 Z2850 127),(R (R Z7181 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1274,(R (R Z5258 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2167,(R (R Z6103 u18 18) u82 82),Z2167,Z2167⟩,⟨(R u118 Z3208 118),(R Z7530 u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4850 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1464,Z1464⟩,⟨Z2359,Z6540,Z2359,Z2359⟩,Z3399⟩,⟨⟨Z707,(R (R Z4972 u76 76) u90 90),Z707,Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5703 u112 112) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6985,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3706⟩,⟨⟨Z966,(R Z5064 u102 102),Z966,Z966⟩,⟨Z2027,(R (R Z5798 u102 102) u112 112),Z2027,Z2027⟩,⟨Z2912,(R (R (R Z7214 u18 18) u82 82) u88 88),Z2912,Z2912⟩,(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4194,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5135,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5835 u124 124),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2989,(R (R Z7245 u18 18) u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u86 Z281 86),(R Z4736 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1355,Z5297,Z1355,Z1355⟩,⟨Z2235,(R (R (R Z6180 u18 18) u82 82) u88 88),Z2235,Z2235⟩,⟨(R u63 Z3247 63),Z7645,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4887 u124 124),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1506,(R (R Z5558 u90 90) u102 102),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6660,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3547⟩,⟨⟨(R u79 Z744 79),(R (R Z5008 u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),(R Z5743 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2699 u100 100) u124 124),Z7057,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4418 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5161 u102 102) u112 112),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2121,(R Z5860 u124 124),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z7308 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4758 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,(R Z5460 u112 112),Z1393,Z1393⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z6211 u18 18) u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3264,Z7744,Z3264,Z3264⟩⟩,⟨⟨(R u44 Z585 44),(R Z4914 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u86 Z1546 86),(R (R Z5614 u36 36) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2526 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3614⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5027 u76 76) u102 102) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1920 u102 102),(R (R (R Z5764 u36 36) u100 100) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7130,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3878⟩⟩,⟨⟨⟨Z158,(R Z4518 u102 102),Z158,Z158⟩,⟨Z1190,(R Z5189 u112 112),Z1190,Z1190⟩,⟨Z2145,Z6008,Z2145,Z2145⟩,⟨(R u127 Z3162 127),(R Z7497 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z392,(R (R (R Z4816 u36 36) u90 90) u100 100),Z392,Z392⟩,⟨Z1410,(R Z5495 u112 112),Z1410,Z1410⟩,⟨Z2343,(R Z6400 u88 88),Z2343,Z2343⟩,Z3318⟩,⟨⟨Z671,(R Z4960 u76 76),Z671,Z671⟩,⟨Z1631,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1631,Z1631⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6916 u18 18) u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3665⟩,⟨⟨Z922,(R Z5046 u76 76),Z922,Z922⟩,⟨Z2002,(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),Z2002,Z2002⟩,⟨Z2878,(R (R Z7187 u18 18) u82 82),Z2878,Z2878⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4610 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1283 u90 90),(R (R (R Z5268 u36 36) u100 100) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2171,Z6123,Z2171,Z2171⟩,⟨Z3215,(R Z7548 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1469,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1469,Z1469⟩,⟨Z2363,Z6555,Z2363,Z2363⟩,Z3434⟩,⟨⟨Z714,(R (R (R Z4977 u76 76) u90 90) u124 124),Z714,Z714⟩,⟨(R Z1733 u36 36),(R (R Z5710 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2634 113),Z6997,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3735⟩,⟨⟨Z975,(R Z5100 u124 124),Z975,Z975⟩,⟨Z2032,(R (R Z5803 u102 102) u112 112),Z2032,Z2032⟩,⟨(R u113 Z2940 113),(R (R Z7220 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4134 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R (R Z5106 u90 90) u102 102),Z980,Z980⟩,⟨Z2040,(R (R Z5811 u102 102) u112 112),Z2040,Z2040⟩,⟨(R u113 Z2953 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4662,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,(R (R Z5274 u36 36) u100 100),Z1291,Z1291⟩,⟨Z2182,Z6147,Z2182,Z2182⟩,⟨Z3222,Z7567,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4865 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z1491,Z1491⟩,⟨Z2368,Z6588,Z2368,Z2368⟩,Z3456⟩,⟨⟨Z720,(R (R Z4989 u76 76) u124 124),Z720,Z720⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5716 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2665,Z7018,Z2665,Z2665⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1051 86),(R Z5146 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2104,(R Z5845 u124 124),Z2104,Z2104⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z7256 u18 18) u82 82),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4742 u76 76) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1369,(R Z5309 u112 112),Z1369,Z1369⟩,⟨Z2241,(R (R Z6188 u18 18) u82 82),Z2241,Z2241⟩,⟨(R u127 Z3252 127),Z7689,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4898 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1516,(R Z5571 u90 90),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6723,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3572⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R Z5750 u124 124),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7085 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4454 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1153,Z5173,Z1153,Z1153⟩,⟨Z2131,(R (R Z5869 u112 112) u124 124),Z2131,Z2131⟩,⟨(R u44 Z3088 44),Z7352,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z359,(R (R Z4774 u36 36) u100 100),Z359,Z359⟩,⟨Z1398,(R (R Z5468 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2304,(R (R Z6224 u18 18) u82 82),Z2304,Z2304⟩,⟨(R u63 Z3269 63),Z7758,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4920 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5639 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6822,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3620⟩,⟨⟨(R u79 Z786 79),(R (R Z5034 u76 76) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1928,(R (R Z5771 u36 36) u100 100),Z1928,Z1928⟩,⟨(R u127 Z2834 127),Z7154,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3885⟩⟩,⟨⟨⟨Z179,(R Z4546 u124 124),Z179,Z179⟩,⟨Z1201,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1201,Z1201⟩,⟨(R u44 Z2150 44),(R (R Z6035 u18 18) u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3175,(R Z7508 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z402 u88 88),(R Z4825 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1425,(R Z5505 u112 112),Z1425,Z1425⟩,⟨Z2350,Z6428,Z2350,Z2350⟩,Z3352⟩,⟨⟨Z693,(R Z4965 u76 76),Z693,Z693⟩,⟨(R Z1656 u88 88),(R Z5683 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2575 113),(R Z6955 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3684⟩,⟨⟨Z950,(R (R (R Z5052 u76 76) u112 112) u124 124),Z950,Z950⟩,⟨Z2010,(R Z5789 u102 102),Z2010,Z2010⟩,⟨(R u118 Z2886 118),(R (R (R Z7204 u18 18) u82 82) u88 88),(R u118 Z2886 118),(R u118 Z2886 118)⟩,(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4150 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R Z5114 u90 90),Z990,Z990⟩,⟨Z2050,(R Z5819 u112 112),Z2050,Z2050⟩,⟨Z2961,(R (R Z7234 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z247,Z4698,Z247,Z247⟩,⟨Z1298,(R Z5278 u102 102),Z1298,Z1298⟩,⟨(R Z2186 u108 108),Z6159,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3233 63),Z7587,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z472,(R (R Z4872 u102 102) u112 112),Z472,Z472⟩,⟨Z1496,(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112),Z1496,Z1496⟩,⟨Z2393,Z6615,Z2393,Z2393⟩,Z3465⟩,⟨⟨(R u15 Z728 15),(R (R Z5000 u76 76) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1783,(R Z5728 u112 112),Z1783,Z1783⟩,⟨(R Z2673 u36 36),(R (R (R Z7039 u18 18) u82 82) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4362 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2109,(R Z5850 u124 124),Z2109,Z2109⟩,⟨Z3018,(R (R Z7274 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R Z4746 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,(R Z5424 u90 90),Z1376,Z1376⟩,⟨(R u44 Z2249 44),(R (R Z6196 u18 18) u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3256 127),Z7705,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4903 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1530,(R (R Z5583 u90 90) u112 112),Z1530,Z1530⟩,⟨(R u49 Z2509 49),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3579⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1894,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1894,Z1894⟩,⟨(R u118 Z2781 118),Z7107,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4478 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z5179 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2136,(R (R Z5887 u18 18) u82 82),Z2136,Z2136⟩,⟨(R u63 Z3127 63),Z7416,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z372,Z4781,Z372,Z372⟩,⟨Z1402,(R Z5473 u102 102),Z1402,Z1402⟩,⟨Z2327,Z6300,Z2327,Z2327⟩,⟨(R u63 Z3273 63),Z7827,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4936 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5652 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R (R (R Z6903 u18 18) u82 82) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5038 u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1935,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1935,Z1935⟩,⟨(R u127 Z2846 127),(R (R Z7177 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3978⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4576 u36 36) u100 100) u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1236,Z5247,Z1236,Z1236⟩,⟨Z2154,Z6080,Z2154,Z2154⟩,⟨Z3200,(R Z7523 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z406,(R Z4840 u102 102),Z406,Z406⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5517 u90 90) u112 112),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2356,Z6495,Z2356,Z2356⟩,Z3380⟩,⟨⟨Z702,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5696 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6975,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3699⟩,⟨⟨Z961,(R Z5059 u90 90),Z961,Z961⟩,⟨Z2022,(R Z5795 u102 102),Z2022,Z2022⟩,⟨(R u118 Z2897 118),(R (R (R Z7208 u18 18) u82 82) u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩,(R (R Z4066 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,(R (R Z5128 u36 36) u100 100),Z1016,Z1016⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5828 u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2981,(R (R Z7240 u18 18) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R Z273 u22 22),Z4726,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1307,(R Z5284 u102 102),Z1307,Z1307⟩,⟨(R u44 Z2191 44),(R (R Z6176 u18 18) u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3238 63),Z7640,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z492,Z4883,Z492,Z492⟩,⟨Z1501,(R (R Z5552 u90 90) u102 102),Z1501,Z1501⟩,⟨(R (R Z2400 u102 102) u112 112),Z6639,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3517⟩,⟨⟨(R u15 Z741 15),(R Z5005 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,(R Z5736 u124 124),Z1791,Z1791⟩,⟨(R Z2695 u124 124),(R (R Z7046 u18 18) u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5158 u102 102),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2115,(R Z5857 u112 112),Z2115,Z2115⟩,⟨(R u127 Z3056 127),(R (R Z7287 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4750 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,(R Z5450 u112 112),Z1389,Z1389⟩,⟨(R u44 Z2258 44),(R (R Z6204 u18 18) u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3260 127),Z7729,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u86 Z1540 86),(R Z5606 u124 124),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2518 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3595⟩,⟨⟨(R u15 Z761 15),(R (R Z5023 u76 76) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124),Z1912,Z1912⟩,⟨(R u118 (R u86 Z2792 86) 118),Z7117,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4506 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,Z5186,Z1187,Z1187⟩,⟨(R u44 Z2140 44),(R (R Z5964 u18 18) u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3152 127),Z7443,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z383,(R Z4809 u112 112),Z383,Z383⟩,⟨Z1407,(R Z5486 u124 124),Z1407,Z1407⟩,⟨Z2338,Z6336,Z2338,Z2338⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z4957 u76 76) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1628,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1628,Z1628⟩,⟨(R u49 Z2543 49),(R (R Z6909 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5043 u76 76) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R (R Z5780 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z7182 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4586 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1277,(R Z5259 u102 102),Z1277,Z1277⟩,⟨Z2168,(R (R Z6104 u18 18) u82 82),Z2168,Z2168⟩,⟨(R u118 Z3211 118),(R Z7539 u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4852,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R (R Z5528 u90 90) u112 112),Z1465,Z1465⟩,⟨Z2360,Z6543,Z2360,Z2360⟩,Z3420⟩,⟨⟨Z708,(R (R Z4973 u76 76) u90 90),Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5704 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6991,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3725⟩,⟨⟨Z967,(R Z5071 u124 124),Z967,Z967⟩,⟨Z2028,(R (R Z5800 u102 102) u124 124),Z2028,Z2028⟩,⟨(R u49 Z2920 49),(R (R Z7215 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4210,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1021 u88 88),Z5137,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5837 u124 124),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2997,(R (R Z7247 u18 18) u82 82),Z2997,Z2997⟩⟩,⟨⟨Z284,(R (R Z4737 u76 76) u90 90),Z284,Z284⟩,⟨Z1356,(R Z5303 u112 112),Z1356,Z1356⟩,⟨(R Z2236 u108 108),(R (R Z6183 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3248 127),Z7646,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4890 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1507,(R (R Z5562 u90 90) u112 112),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6663,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3553⟩,⟨⟨(R u79 Z745 79),(R Z5009 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),(R Z5745 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),Z7064,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R (R Z5163 u102 102) u124 124),Z1129,Z1129⟩,⟨Z2122,(R Z5862 u124 124),Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R Z7309 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4764 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,(R Z5462 u124 124),Z1394,Z1394⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z6212 u18 18) u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3265 63),Z7745,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z586,(R Z4915 u76 76),Z586,Z586⟩,⟨(R Z1549 u90 90),(R (R (R Z5615 u36 36) u100 100) u124 124),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2527 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3615⟩,⟨⟨(R u15 Z765 15),(R (R Z5028 u76 76) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1922 u102 102),(R (R Z5765 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,Z7131,Z2806,Z2806⟩,Z3879⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4530,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1191,(R Z5192 u124 124),Z1191,Z1191⟩,⟨Z2146,Z6015,Z2146,Z2146⟩,⟨(R u127 Z3163 127),(R Z7501 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z394,(R (R Z4817 u90 90) u102 102),Z394,Z394⟩,⟨Z1411,(R Z5497 u124 124),Z1411,Z1411⟩,⟨Z2344,Z6411,Z2344,Z2344⟩,Z3320⟩,⟨⟨Z688,(R Z4961 u76 76),Z688,Z688⟩,⟨Z1645,(R (R Z5671 u36 36) u100 100),Z1645,Z1645⟩,⟨(R u113 Z2569 113),(R Z6947 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3666⟩,⟨⟨Z940,(R (R Z5047 u76 76) u112 112),Z940,Z940⟩,⟨Z2004,(R (R (R Z5785 u36 36) u100 100) u112 112),Z2004,Z2004⟩,⟨(R Z2880 u54 54),(R (R (R Z7188 u18 18) u82 82) u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4630,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1285 u90 90),(R (R Z5269 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2172,Z6131,Z2172,Z2172⟩,⟨(R u118 Z3217 118),(R Z7556 u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4860 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R Z5535 u90 90),Z1470,Z1470⟩,⟨Z2364,Z6556,Z2364,Z2364⟩,Z3451⟩,⟨⟨Z715,(R Z4980 u76 76),Z715,Z715⟩,⟨(R Z1735 u36 36),(R (R Z5711 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2635 113),Z6998,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3738⟩,⟨⟨Z976,Z5101,Z976,Z976⟩,⟨Z2033,(R (R Z5805 u102 102) u124 124),Z2033,Z2033⟩,⟨(R u113 Z2943 113),(R (R Z7223 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4110 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4138,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z987,(R Z5108 u90 90),Z987,Z987⟩,⟨Z2044,(R (R (R Z5812 u102 102) u112 112) u124 124),Z2044,Z2044⟩,⟨(R u113 Z2955 113),(R (R Z7229 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4678 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1292,Z1292⟩,⟨(R Z2183 u108 108),Z6148,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u118 Z3223 118),Z7569,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z455,(R (R (R Z4866 u36 36) u100 100) u124 124),Z455,Z455⟩,⟨Z1492,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1492,Z1492⟩,⟨Z2380,Z6603,Z2380,Z2380⟩,Z3458⟩,⟨⟨Z721,(R Z4991 u76 76),Z721,Z721⟩,⟨(R Z1762 u100 100),(R Z5717 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2668 u36 36),Z7019,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4330 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1052 86),Z5147,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2105,Z5846,Z2105,Z2105⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z7265 u18 18) u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z300,(R Z4743 u76 76),Z300,Z300⟩,⟨Z1370,(R Z5312 u124 124),Z1370,Z1370⟩,⟨(R u44 Z2243 44),(R (R Z6191 u18 18) u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3253 127),Z7690,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4899 u112 112) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1519,(R (R Z5573 u90 90) u112 112),Z1519,Z1519⟩,⟨(R u44 Z2465 44),Z6724,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3574⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,(R Z5752 u124 124),Z1873,Z1873⟩,⟨(R u113 Z2738 113),(R Z7091 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4458,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R Z5176 u124 124),Z1154,Z1154⟩,⟨Z2133,(R Z5870 u112 112),Z2133,Z2133⟩,⟨(R u44 Z3091 44),(R Z7400 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z365,(R Z4775 u102 102),Z365,Z365⟩,⟨Z1399,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1399,Z1399⟩,⟨Z2318,(R (R Z6231 u18 18) u82 82),Z2318,Z2318⟩,⟨(R u63 Z3270 63),Z7765,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5643 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z6865,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3632⟩,⟨⟨(R u79 Z787 79),(R Z5035 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1929,(R (R (R Z5772 u36 36) u100 100) u124 124),Z1929,Z1929⟩,⟨(R u127 Z2837 127),Z7169,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3886⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4550,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1202,(R (R Z5231 u90 90) u112 112),Z1202,Z1202⟩,⟨(R u44 Z2151 44),(R (R Z6036 u18 18) u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3177,(R Z7509 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4828 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5506 u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2351,Z6435,Z2351,Z2351⟩,Z3357⟩,⟨⟨Z694,(R (R Z4966 u76 76) u90 90),Z694,Z694⟩,⟨(R Z1657 u88 88),(R Z5689 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2594,(R Z6956 u88 88),Z2594,Z2594⟩,Z3686⟩,⟨⟨Z951,(R (R Z5053 u76 76) u112 112),Z951,Z951⟩,⟨Z2013,(R (R Z5792 u102 102) u112 112),Z2013,Z2013⟩,⟨(R u118 Z2888 118),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u118 Z2888 118),(R u118 Z2888 118)⟩,(R Z4054 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4154 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,(R (R Z5117 u36 36) u100 100),Z1004,Z1004⟩,⟨(R Z2055 u36 36),Z5823,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2965,(R (R Z7235 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z262,(R Z4710 u112 112),Z262,Z262⟩,⟨Z1300,(R Z5280 u102 102),Z1300,Z1300⟩,⟨Z2187,Z6168,Z2187,Z2187⟩,⟨(R u63 Z3234 63),Z7617,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z481,(R Z4873 u102 102),Z481,Z481⟩,⟨Z1497,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1497,Z1497⟩,⟨(R (R Z2395 u102 102) u112 112),Z6616,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3501⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),(R Z5730 u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2680,(R (R Z7040 u18 18) u82 82),Z2680,Z2680⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4370 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1063,(R (R Z5154 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2110,(R Z5852 u124 124),Z2110,Z2110⟩,⟨(R u63 Z3024 63),(R (R Z7275 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4747 u76 76) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,(R (R Z5427 u90 90) u112 112),Z1381,Z1381⟩,⟨(R u44 Z2252 44),(R (R Z6199 u18 18) u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3257 127),Z7708,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4904 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1534 86),(R Z5594 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2510 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3589⟩,⟨⟨(R u79 Z757 79),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1896,Z1896⟩,⟨(R u118 (R u86 Z2783 86) 118),Z7108,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4482,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R Z5181 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2137 44),Z5955,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3128 63),Z7423,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z375,(R Z4799 u90 90),Z375,Z375⟩,⟨Z1404,(R (R Z5477 u102 102) u112 112),Z1404,Z1404⟩,⟨Z2328,Z6312,Z2328,Z2328⟩,⟨(R u63 Z3274 63),Z7829,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4952 u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R (R Z5653 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2538 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5039 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1937,(R (R Z5776 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u127 Z2847 127),(R (R Z7178 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3982⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4578 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1259,(R (R Z5248 u36 36) u100 100),Z1259,Z1259⟩,⟨Z2155,Z6087,Z2155,Z2155⟩,⟨(R Z3201 u54 54),(R Z7524 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4845 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z5518 u90 90),Z1447,Z1447⟩,⟨Z2357,Z6519,Z2357,Z2357⟩,Z3392⟩,⟨⟨Z703,(R (R (R Z4970 u76 76) u90 90) u102 102),Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5698 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6978,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3701⟩,⟨⟨Z964,Z5062,Z964,Z964⟩,⟨Z2024,(R Z5796 u102 102),Z2024,Z2024⟩,⟨(R u118 Z2899 118),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u118 Z2899 118),(R u118 Z2899 118)⟩,(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4182 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5129 u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z5833 u112 112) u124 124),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2984,(R (R Z7241 u18 18) u82 82),Z2984,Z2984⟩⟩,⟨⟨Z275,(R Z4730 u124 124),Z275,Z275⟩,⟨Z1311,(R Z5288 u112 112),Z1311,Z1311⟩,⟨Z2229,(R (R (R Z6178 u18 18) u82 82) u88 88),Z2229,Z2229⟩,⟨(R u63 Z3239 63),Z7642,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z503,(R Z4885 u112 112),Z503,Z503⟩,⟨Z1503,(R (R (R Z5555 u90 90) u102 102) u112 112),Z1503,Z1503⟩,⟨Z2401,Z6652,Z2401,Z2401⟩,Z3525⟩,⟨⟨(R u79 Z742 79),(R Z5006 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,(R Z5739 u112 112),Z1808,Z1808⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z7050 u18 18) u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3823⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4406 u90 90) u112 112),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5159 u102 102),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2116,(R (R Z5858 u112 112) u124 124),Z2116,Z2116⟩,⟨(R u127 Z3057 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4754 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,(R (R Z5454 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u44 Z2261 44),(R (R Z6207 u18 18) u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3261 127),Z7731,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4912 u76 76) u102 102),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u86 Z1541 86),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2524 49),(R (R Z6757 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3596⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z5760 u36 36) u100 100) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z7118,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3874⟩⟩,⟨⟨⟨Z139,Z4510,Z139,Z139⟩,⟨Z1188,(R Z5187 u112 112),Z1188,Z1188⟩,⟨Z2141,Z5991,Z2141,Z2141⟩,⟨(R u127 Z3153 127),(R Z7490 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z386,(R Z4811 u124 124),Z386,Z386⟩,⟨Z1408,(R Z5490 u112 112),Z1408,Z1408⟩,⟨Z2339,(R Z6354 u88 88),Z2339,Z2339⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u79 Z660 79),(R Z4958 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2544 49),(R (R Z6910 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5044 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,(R (R (R Z5781 u36 36) u100 100) u124 124),Z1978,Z1978⟩,⟨Z2855,(R (R Z7184 u18 18) u82 82),Z2855,Z2855⟩,(R Z4014 u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4593 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,(R Z5264 u112 112),Z1280,Z1280⟩,⟨Z2169,Z6107,Z2169,Z2169⟩,⟨(R u118 Z3212 118),(R Z7542 u88 88),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4855 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1467,(R Z5529 u90 90),Z1467,Z1467⟩,⟨Z2361,Z6547,Z2361,Z2361⟩,Z3432⟩,⟨⟨Z709,(R (R (R Z4975 u76 76) u90 90) u112 112),Z709,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5707 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6993,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3726⟩,⟨⟨Z969,(R (R Z5092 u36 36) u100 100),Z969,Z969⟩,⟨Z2029,(R Z5801 u102 102),Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R (R Z7216 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4214 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5138 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨Z3008,(R (R Z7249 u18 18) u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u86 Z285 86),(R Z4739 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1362,Z5306,Z1362,Z1362⟩,⟨(R Z2237 u108 108),(R (R Z6184 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3249 127),Z7660,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4892 u124 124),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1510,(R Z5566 u90 90),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6672,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3563⟩,⟨⟨(R u79 Z746 79),(R (R Z5010 u76 76) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u100 100),(R Z5747 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7071,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4430 u36 36) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1130,(R Z5164 u102 102),Z1130,Z1130⟩,⟨Z2125,(R Z5863 u112 112),Z2125,Z2125⟩,⟨(R u44 Z3085 44),(R Z7313 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4766 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1395,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1395,Z1395⟩,⟨(R u44 (R Z2268 u36 36) 44),(R (R Z6219 u18 18) u82 82),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3266 63),Z7750,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,(R Z4916 u76 76),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5621 u102 102) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6794 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3616⟩,⟨⟨(R u15 Z766 15),(R Z5030 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R (R (R Z5766 u36 36) u100 100) u124 124),Z1923,Z1923⟩,⟨(R u63 Z2814 63),Z7133,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3880⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4538 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1192,(R Z5208 u90 90),Z1192,Z1192⟩,⟨(R u44 Z2147 44),Z6016,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3164 127),(R Z7502 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z397,(R Z4819 u90 90),Z397,Z397⟩,⟨Z1412,(R Z5499 u112 112),Z1412,Z1412⟩,⟨Z2345,Z6412,Z2345,Z2345⟩,Z3324⟩,⟨⟨Z689,(R (R Z4962 u76 76) u112 112),Z689,Z689⟩,⟨(R Z1653 u88 88),(R Z5672 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2570 113),(R Z6949 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3670⟩,⟨⟨Z941,(R (R Z5049 u76 76) u124 124),Z941,Z941⟩,⟨Z2006,(R (R (R Z5786 u36 36) u100 100) u124 124),Z2006,Z2006⟩,⟨(R Z2882 u54 54),(R (R Z7191 u18 18) u82 82),(R Z2882 u54 54),(R Z2882 u54 54)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4634 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1286 u90 90),(R (R Z5270 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2179,Z6135,Z2179,Z2179⟩,⟨(R u118 Z3218 118),(R Z7561 u88 88),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4861 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R (R Z5538 u90 90) u112 112),Z1471,Z1471⟩,⟨Z2365,Z6559,Z2365,Z2365⟩,Z3452⟩,⟨⟨Z716,(R (R (R Z4981 u36 36) u76 76) u100 100),Z716,Z716⟩,⟨(R Z1736 u36 36),(R (R (R Z5713 u36 36) u100 100) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2636 113),Z7009,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3739⟩,⟨⟨Z977,(R Z5103 u90 90),Z977,Z977⟩,⟨Z2034,(R (R Z5807 u102 102) u112 112),Z2034,Z2034⟩,⟨(R u113 Z2946 113),(R (R Z7224 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4114 u76 76) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24126 ok24126)
