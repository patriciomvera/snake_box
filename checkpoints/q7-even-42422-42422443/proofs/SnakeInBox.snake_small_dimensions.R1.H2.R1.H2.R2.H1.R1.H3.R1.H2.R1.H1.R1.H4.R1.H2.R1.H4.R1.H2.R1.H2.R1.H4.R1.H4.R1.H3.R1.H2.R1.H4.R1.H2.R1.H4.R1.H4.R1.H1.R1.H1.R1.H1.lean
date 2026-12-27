import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s33069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 1062977064804384872) (lf 57349)) (node (lf 12282355879) (lf 8264952072126085890064) (lf 12282355879) (lf 12282355879)) (node (lf 50033081278475) (lf 1008905279020564532) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679251) (lf 122608700391460) (lf 7852679251) (lf 7852679251))) (node (node (lf 13490004103) (lf 1135014318145765392) (lf 134148203675684) (lf 13490004103)) (node (lf 133602945179827) (lf 819738700165857304) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007237) (lf 7600959383852160712768) (lf 2007237) (lf 2007237)) (node (lf 16980599027) (lf 134153237332024) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 136352529498158) (lf 1062957271447273528) (lf 5570207763)) (node (lf 1531963) (lf 136351119163420) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 1135039055815114828) (lf 1876131) (lf 1876131)) (node (lf 9482761497348356702400) (lf 6567707497755597504520) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6107389979) (lf 963883583041880142) (lf 6107389979) (lf 6107389979)) (node (lf 17248559293) (lf 1116992774823395374) (lf 17248559293) (lf 17248559293)) (node (lf 7315742763) (lf 9396019256) (lf 7315742763) (lf 7315742763)) (node (lf 3211577) (lf 127552744914980) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204363) (lf 3506545) (lf 7231889370199221420052) (lf 1204363)) (node (lf 129204361715851) (lf 8265042144118633463824) (lf 129204361715851) (lf 129204361715851)) (node (lf 1495254455082893380) (lf 1135043457619820596) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 68727329415221) (lf 1004396186532397094) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476885643) (lf 963877532842246168) (lf 1099005860212703268) (lf 11476885643)) (node (lf 64325524299827) (lf 7600923333064909127704) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 8265105220901695832128) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025498824900668) (lf 1004418178778546244) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 29139004465157) (lf 963877534855512118) (lf 7748542341442337062972) (lf 29139004465157)) (node (lf 9224227823600260169882) (lf 864793387331960860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 1135043461646352496) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 1098953083654012936) (lf 3457297) (lf 3457297))) (node (node (lf 188431) (lf 1080983770423492698) (lf 188431) (lf 188431)) (node (lf 11953940561512599404548) (lf 8855337970971087274030) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930637) (lf 127556167762024) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293509) (lf 846770197829746730) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 7305793440084505690132) (lf 10000375941)) (node (lf 61026049810471) (lf 9298167898639304491024) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174932169) (lf 1117005969499996214) (lf 16174932169) (lf 16174932169)) (node (lf 16712114357) (lf 882810541734133802) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301723147) (lf 10939367452) (lf 801734195918815274) (lf 5301723147)) (node (lf 134702859460787) (lf 981868287690899480) (lf 134702859460787) (lf 134702859460787)) (node (lf 14698569931) (lf 1135017065582264392) (lf 14698569931) (lf 14698569931)) (node (lf 115457138689183988937637950) (lf 1062972120894373958) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893331) (lf 927848738507571264) (lf 10268893331) (lf 10268893331)) (node (lf 8389140541) (lf 927851479636181020) (lf 8389140541) (lf 8389140541)) (node (lf 7449927719) (lf 122604673761288) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 8560136001704948105224) (lf 3473695) (lf 3473695))) (node (node (lf 2214830097) (lf 684626310076760080) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 9298167915131978907694) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 122605479067668) (lf 7584210991) (lf 7584210991)) (node (lf 3490125) (lf 107761535320120) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 1098971775351734308) (lf 11208417415)) (node (lf 16174817455) (lf 7379481339386699038744) (lf 16174817455) (lf 16174817455)) (node (lf 50033618214931) (lf 8265042167208377647162) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 1044940128856637490) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784712) (lf 819750800632234030) (lf 9002857882564526833714) (lf 1224996691971784712)) (node (lf 93696104730988573316399126) (lf 1117012564556595224) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827035) (lf 1135043458961997896) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 1099005865245966440) (lf 2105473) (lf 2105473))) (node (node (lf 31338296188937) (lf 1008916280780783688) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564735) (lf 1008926169741606940) (lf 1564735) (lf 1564735)) (node (lf 13282160193960349040712) (lf 1062954524547579912) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457325) (lf 882786900220870676) (lf 3457325) (lf 3457325))) (node (node (lf 303139) (lf 900799095143366672) (lf 303139) (lf 303139)) (node (lf 7047028745) (lf 9297996781644673400884) (lf 7047028745) (lf 7047028745)) (node (lf 1657386792662171752) (lf 1044957719029415956) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3211609) (lf 945863683283238980) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155655) (lf 3342691) (lf 765693303332306964) (lf 155655)) (node (lf 8486322024707295297670) (lf 819734302119346192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 7896134304032744914996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 122609103093796) (lf 7718199347) (lf 7718199347))) (node (node (lf 110511187435657) (lf 878297595049787416) (lf 1098981670956531748) (lf 110511187435657)) (node (lf 6863008549520194945170) (lf 8855256894083166552088) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134154513055892) (lf 1117002671636152384) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315707) (lf 1004411581171810364) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 864790095440904244) (lf 1098987168514752568) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 864790088797028380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 1117015866715406414) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 7305577260705321746440) (lf 3285391) (lf 3285391))) (node (node (lf 981886983751221386) (lf 1080977173353726030) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 581699) (lf 8855274920576303972398) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 107761535320127) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 801732002532704294) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3195253) (lf 7231925398996240449556) (lf 1597587)) (node (lf 1053937981793255562) (lf 981863889644388368) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920488879339946054) (lf 8265006136212335362102) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724936101522781798452) (lf 1004406082137194534) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 79174300680324) (lf 1080971123154092056) (lf 6936741474914936373286) (lf 79174300680324)) (node (lf 33538930286629) (lf 8855301930079440338968) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510272537) (lf 8855446067257749012544) (lf 6510272537) (lf 6510272537)) (node (lf 17249050813) (lf 1062957271447494724) (lf 17249050813) (lf 17249050813))) (node (node (lf 10182836931263069331460) (lf 864793393975787578) (lf 8560235113882099269700) (lf 10182836931263069331460)) (node (lf 35738222026781) (lf 1008908577555300380) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 76974941528072) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 8707628889501600137224) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 1080987066810892384) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1008901980485681198) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 129751768203359) (lf 8389501005) (lf 8389501005)) (node (lf 3260743) (lf 945849389632077866) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 3473791) (lf 9002902902068126203924) (lf 1105927)) (node (lf 11142328850567594819598) (lf 810731499300290584) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079625) (lf 8855446061760190873654) (lf 16175079625) (lf 16175079625)) (node (lf 16443547829) (lf 1044940128319766570) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956871) (lf 119857706909724) (lf 882798990016839722) (lf 9731956871)) (node (lf 134153036538034) (lf 1134990677303197720) (lf 134153036538034) (lf 134153036538034)) (node (lf 9224371956382669815962) (lf 8265105225299742343240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 1044946177043005514) (lf 2105567) (lf 2105567))) (node (node (lf 12282159251) (lf 1008911880586788928) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 136352864206876) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 1004410478170505224) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 8560172030501967134728) (lf 3195173) (lf 3195173))) (node (node (lf 4362346521) (lf 6862873421732043227152) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 7084369478396991160372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 882786897200971796) (lf 16175194343) (lf 16175194343)) (node (lf 3457359) (lf 127552744915000) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 927831143100301328) (lf 891810587452260388) (lf 1122313)) (node (lf 16174817425) (lf 1116988375300423704) (lf 16174817425) (lf 16174817425)) (node (lf 12470512451469747699730) (lf 136351924715578) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410315284712) (lf 1099000916571226162) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731956873) (lf 900815593925050414) (lf 7748524321546269409330) (lf 9731956873)) (node (lf 855784546461073558) (lf 9298167903037351002136) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585337444088922144) (lf 136353266909260) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657969249) (lf 666609719791747080) (lf 8657969249) (lf 8657969249))) (node (node (lf 88520954912905) (lf 113260637044812) (lf 88520954912905) (lf 88520954912905)) (node (lf 516143) (lf 1135030259721961500) (lf 516143) (lf 516143)) (node (lf 136904835915977) (lf 105013293711380) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506479) (lf 1044916486806503444) (lf 3506479) (lf 3506479))) (node (node (lf 1368227) (lf 136349105750032) (lf 1368227) (lf 1368227)) (node (lf 15638012103) (lf 7896071253637961613364) (lf 15638012103) (lf 15638012103)) (node (lf 132507192107241) (lf 1099000914557960212) (lf 132507192107241) (lf 132507192107241)) (node (lf 3359067) (lf 909835985775837254) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 882786895388770324) (lf 1138821)) (node (lf 1908873) (lf 8264979093723850162192) (lf 1908873) (lf 1908873)) (node (lf 129207314768011) (lf 8265105214304626065460) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662547) (lf 127556167467044) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 864780748853870616) (lf 1062957271447273508) (lf 1138699)) (node (lf 8929061901273685835922) (lf 7379535382582227583000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839151127) (lf 981890277923455040) (lf 5839151127) (lf 5839151127)) (node (lf 9298289549712696230074) (lf 1099000917242314812) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 963877534721294388) (lf 1099005860212703288) (lf 14161207443)) (node (lf 103916399583387) (lf 1008905279020367900) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 1117015867252277334) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 801715503818375176) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888305635348) (lf 981902379597906006) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630403) (lf 7600923345159537033262) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 108864470089798) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 891803995080278054) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 8707664924895688933396) (lf 2483101701)) (node (lf 7315218469) (lf 1134986279256686608) (lf 7315218469) (lf 7315218469)) (node (lf 13893198023) (lf 900819986133090358) (lf 13893198023) (lf 13893198023)) (node (lf 136905641320629) (lf 1004418176765280294) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9463480452) (lf 95668450738204) (lf 891803990382542886) (lf 9463480452)) (node (lf 64325255864357) (lf 7600959361861928157208) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054145536024) (lf 9298239982621621616704) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16980484285) (lf 909835982755938374) (lf 16980484285) (lf 16980484285))) (node (node (lf 10268876933) (lf 1008908582051905594) (lf 9003074065242245660740) (lf 10268876933)) (node (lf 68723570860085) (lf 900825483422728220) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241477) (lf 1004384089891045384) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 9002812823478508863496) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 136354475827296) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 8265069182209072152622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957302051044) (lf 105013292859412) (lf 131957302051044) (lf 131957302051044)) (node (lf 3195211) (lf 97865930571826) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764803079) (lf 89619861569552) (lf 846767993437601828) (lf 4764803079)) (node (lf 11745419407) (lf 83567984214040) (lf 11745419407) (lf 11745419407)) (node (lf 131956429406408) (lf 1135043457754038326) (lf 131956429406408) (lf 131956429406408)) (node (lf 16712130803) (lf 105015306289202) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 131952334995484) (lf 8560172049193664806954) (lf 11745222791)) (node (lf 134153036538004) (lf 1117005967486730264) (lf 134153036538004) (lf 134153036538004)) (node (lf 2072801) (lf 8855419050058031251528) (lf 2072801) (lf 2072801)) (node (lf 2056415) (lf 1044950575089516626) (lf 2056415) (lf 2056415))) (node (node (lf 14429905047) (lf 136352328081472) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021045) (lf 119852807847964) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911015) (lf 909832137216704520) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 8707908112678497615880) (lf 3162407) (lf 3162407))) (node (node (lf 6510092321) (lf 8043465042451602014224) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 8855256909476329340980) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911055) (lf 1004411578487455764) (lf 16040911055) (lf 16040911055)) (node (lf 3195219) (lf 891816089708183612) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9739988966106397196292) (lf 981891930814890000) (lf 1098976173398310948) (lf 9739988966106397196292)) (node (lf 63225878470707) (lf 810731500911099928) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134419) (lf 8265123232001670463546) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477928) (lf 107758515421240) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 9731940489) (lf 927848737299611694) (lf 882808885621522488) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 810743593928343580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 136353803845708) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 76974941208584) (lf 17249050865) (lf 17249050865))) (node (node (lf 84122707067016) (lf 119859854393420) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564847) (lf 6862999539014284247086) (lf 1564847) (lf 1564847)) (node (lf 16712016101) (lf 9396019236) (lf 16712016101) (lf 16712016101)) (node (lf 3277107) (lf 93467883946020) (lf 3277107) (lf 3277107))) (node (node (lf 10773348927598900822020) (lf 7084333429808762830864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495625) (lf 1116998272784269364) (lf 13490495625) (lf 13490495625)) (node (lf 16175177961) (lf 105015306240036) (lf 16175177961) (lf 16175177961)) (node (lf 3539291) (lf 1098987170125742150) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1062930883167944724) (lf 1138823)) (node (lf 32438747488267) (lf 1116998270368350224) (lf 32438747488267) (lf 32438747488267)) (node (lf 1053962173196812426) (lf 1117015864970575924) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315731) (lf 129757338239012) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476770955) (lf 89620398833688) (lf 1098987168514752548) (lf 11476770955)) (node (lf 31339638579221) (lf 1116994972370288664) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 1135012667535753280) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419772) (lf 909834883244310596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7748434236364146507923) (lf 1080962877555081268) (lf 8707746011679214305340) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 864791188308672540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 1117015867520712794) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 891787497707962376) (lf 3293449) (lf 3293449))) (node (node (lf 1279055281669775380) (lf 1135024766928781398) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 11953940561512800755778) (lf 9298023799943902789678) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1941613) (lf 111060070424650) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 1062940780920668198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 1044916484390191124) (lf 4630814725)) (node (lf 164933992415274) (lf 8265123208911926280208) (lf 164933992415274) (lf 164933992415274)) (node (lf 13893165199) (lf 981884780365316150) (lf 13893165199) (lf 13893165199)) (node (lf 16980582645) (lf 1099000915765919782) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140973575) (lf 102265520603164) (lf 7305793449980110340134) (lf 1140973575)) (node (lf 64325524299797) (lf 1117002668951797784) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 981894675969966152) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 1004418178912763974) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 900827140743299136) (lf 9003074072938827055186) (lf 1237015)) (node (lf 4362575925) (lf 1080969471201902620) (lf 4362575925) (lf 4362575925)) (node (lf 1099008067021611204) (lf 1004393985495842824) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490077) (lf 1062924286098341896) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 136355549569136) (lf 1826967) (lf 1826967)) (node (lf 118211393167559) (lf 9298122879135705120814) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 1004396185324437524) (lf 1957999) (lf 1957999)) (node (lf 3342667) (lf 1044932979480920114) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 878300893047848976) (lf 1062940778772611108) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 136349642620952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069697294480) (lf 8855301948771138011194) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16577880279) (lf 1004410480989077554) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 138549404860444) (lf 945853783786061874) (lf 1187857)) (node (lf 31339772698647) (lf 8855401009271242670104) (lf 31339772698647) (lf 31339772698647)) (node (lf 778331) (lf 1117015866312753224) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 1098993770618060882) (lf 2023615) (lf 2023615))) (node (node (lf 31337759301641) (lf 109964249628744) (lf 31337759301641) (lf 31337759301641)) (node (lf 1135012671898730676) (lf 138546787221532) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9076870068535266164902) (lf 1004418174752014344) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 765693309909024788) (lf 3162411) (lf 3162411))) (node (node (lf 12953329809) (lf 9297843639466133225488) (lf 12953329809) (lf 12953329809)) (node (lf 57729259986953) (lf 7896044232040197341236) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 945837291984273428) (lf 1974385) (lf 1974385)) (node (lf 3342675) (lf 1062952875548573756) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740205143287027277830) (lf 1080971122617221136) (lf 111055640920100) (lf 9740205143287027277830)) (node (lf 92487031301390908245950482) (lf 8855247886883911794712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728661) (lf 1117024661466382394) (lf 1728661) (lf 1728661)) (node (lf 8389615707) (lf 122609640030264) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187977) (lf 1008901984982138926) (lf 1062952873400696888) (lf 1187977)) (node (lf 35737953542169) (lf 95662612267036) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 1080987063388209228) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 909804099670196232) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946378251) (lf 131954482479180) (lf 1946378251) (lf 1946378251)) (node (lf 96718788228421268288241696) (lf 8855247898978539700270) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016073) (lf 105014770106410) (lf 16712016073) (lf 16712016073)) (node (lf 3359031) (lf 107761535320100) (lf 3359031) (lf 3359031))) (node (node (lf 10846928735012479320070) (lf 6715425569931664982032) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 8265042163909842763828) (lf 1663051) (lf 1663051)) (node (lf 17248952553) (lf 14965735460) (lf 17248952553) (lf 17248952553)) (node (lf 3440993) (lf 1098989369148997706) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 1099005861823414376) (lf 155653)) (node (lf 12282290311) (lf 8855247882485865283600) (lf 12282290311) (lf 12282290311)) (node (lf 99740291233317385855918146) (lf 1080962874132234292) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852679219) (lf 108864469516324) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268778629) (lf 83565232750616) (lf 882808885621522468) (lf 10268778629)) (node (lf 102816485367955) (lf 7600878297068635340824) (lf 102816485367955) (lf 102816485367955)) (node (lf 1613973) (lf 7896107289032050409536) (lf 1613973) (lf 1613973)) (node (lf 16980599019) (lf 134155384815672) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422740499) (lf 1135002774548742190) (lf 1098986069003108408) (lf 3422740499)) (node (lf 33539064487979) (lf 1135002771930857500) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 138555109113932) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 666607515399782408) (lf 3162371) (lf 3162371))) (node (node (lf 12550627475) (lf 1008919577168183374) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151776) (lf 7084387489496965791790) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 14966423608) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 129751768203300) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3539313) (lf 9002776801278559600660) (lf 1335435)) (node (lf 129205167022219) (lf 8855337954478412857360) (lf 129205167022219) (lf 129205167022219)) (node (lf 182526178598986) (lf 1116994974383554614) (lf 182526178598986) (lf 182526178598986)) (node (lf 1675407238955417700) (lf 1004400584578973734) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13624369291) (lf 981891931351760920) (lf 1099008059235991588) (lf 13624369291)) (node (lf 29140480991253) (lf 7896071238244798824472) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 1117010368217661504) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599021) (lf 1044942878508122180) (lf 16980599021) (lf 16980599021))) (node (node (lf 83417800140907063963435012) (lf 1008906383028650038) (lf 9003074060844199149628) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 900822184887795740) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 122604673818632) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 7231871349203642138632) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614215221262) (lf 136354073174106) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369576645) (lf 1117002670428192814) (lf 15369576645) (lf 15369576645)) (node (lf 8389533805) (lf 127552744915039) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 882798994848776234) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 8560172037099036901396) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 1117024658647810064) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893181585) (lf 8855401025763917086774) (lf 13893181585) (lf 13893181585)) (node (lf 16980549861) (lf 882798991828877354) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723143) (lf 13086851100) (lf 6936777505910978658346) (lf 5301723143)) (node (lf 134702322573461) (lf 1008889885857775640) (lf 134702322573461) (lf 134702322573461)) (node (lf 14698569883) (lf 7896134315027861192776) (lf 14698569883) (lf 14698569883)) (node (lf 2105595) (lf 1098987173548294214) (lf 2105595) (lf 2105595))) (node (node (lf 10268893319) (lf 963877535526600768) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311901) (lf 963880277192015900) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798663) (lf 860290892048072712) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 8707709954294892953608) (lf 3490079) (lf 3490079))) (node (node (lf 4362346525) (lf 6420151563962208682000) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 1117024660661076014) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960527) (lf 860290892853379092) (lf 7449960527) (lf 7449960527)) (node (lf 3539277) (lf 108861046964280) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355901063) (lf 900827137522073616) (lf 97860293378084) (lf 13355901063)) (node (lf 1581201) (lf 783709903146827800) (lf 1581201) (lf 1581201)) (node (lf 63228026183699) (lf 1117002671233499194) (lf 63228026183699) (lf 63228026183699)) (node (lf 9150697582724241866934) (lf 1044957721042681906) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 149535729000456) (lf 837765199141748782) (lf 7305793456577180106802) (lf 149535729000456)) (node (lf 135801968418983) (lf 9298140881439586730008) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 981897974504865868) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 1099005867393450088) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214797321) (lf 1080973874818842696) (lf 2214797321) (lf 2214797321)) (node (lf 532543) (lf 136354072313884) (lf 532543) (lf 532543)) (node (lf 1621353597059760200) (lf 1062924286098661384) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3506477) (lf 891794099475628052) (lf 3506477) (lf 3506477))) (node (node (lf 319523) (lf 79169937702928) (lf 319523) (lf 319523)) (node (lf 13490512069) (lf 7379562419573154644020) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723052) (lf 1062930883168428052) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3277145) (lf 1044942875085570116) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 801722100888141844) (lf 155659)) (node (lf 1368201) (lf 7896026197850478526480) (lf 1368201) (lf 1368201)) (node (lf 129207314800843) (lf 8265069185507607035956) (lf 129207314800843) (lf 129207314800843)) (node (lf 111830139851395719213236274) (lf 115461539381284) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13490069641) (lf 878300893584719896) (lf 891820483057057828) (lf 13490069641)) (node (lf 8929061901273753084066) (lf 1116992773347000344) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 9298059838636526469184) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 1044940129527726140) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 900827139937992756) (lf 1062964968028782648) (lf 10403094675)) (node (lf 103916399648939) (lf 98961147199516) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 8265123247394833252438) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 8707529810309797806088) (lf 3293443) (lf 3293443))) (node (node (lf 33537051025429) (lf 136353267867726) (lf 33537051025429) (lf 33537051025429)) (node (lf 614467) (lf 1116994973846683694) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 107764958462020) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 91268860805158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7305712375291212873748) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 1008885487811264528) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322848423038629232654) (lf 8855301946572114755638) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1675407238955302964) (lf 1004410480183771174) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 79174300680324) (lf 136352529317912) (lf 801731996895559718) (lf 79174300680324)) (node (lf 33538930286613) (lf 1116998270905221144) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839069209) (lf 1117015865775882304) (lf 5839069209) (lf 5839069209)) (node (lf 16980549869) (lf 1098986074036666436) (lf 16980549869) (lf 16980549869))) (node (node (lf 99516071190675) (lf 878307492936286266) (lf 8707809066472044118084) (lf 99516071190675)) (node (lf 68723839311931) (lf 1080966172666970140) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 122604942852104) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 801715504221143048) (lf 3195157) (lf 3195157))) (node (node (lf 1564833) (lf 1080987068958376032) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 1080959575597350958) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016824881924623630630988) (lf 134153237528692) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293511) (lf 1044928581434409002) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 9003074038853966594068) (lf 1006706695)) (node (lf 11745452199) (lf 837753097467166744) (lf 11745452199) (lf 11745452199)) (node (lf 15101141137) (lf 1117015865104793654) (lf 15101141137) (lf 15101141137)) (node (lf 9298276040563618513076) (lf 1044957720505810986) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892722831) (lf 119859854393372) (lf 891806189405798442) (lf 13892722831)) (node (lf 1098981675319574676) (lf 7896134288639582126104) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843419) (lf 1117010368754532424) (lf 1843419) (lf 1843419)) (node (lf 2105535) (lf 1044957722653294666) (lf 2105535) (lf 2105535))) (node (node (lf 14429642899) (lf 1008913531800387648) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 1135017065582231580) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 891817738707189768) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 8707745983091911983112) (lf 3260709) (lf 3260709))) (node (node (lf 6509830169) (lf 7084234350616960499728) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 7379517383576880857140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 1004410478975811604) (lf 16175194319) (lf 16175194319)) (node (lf 3490127) (lf 129751768203320) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13745036271623) (lf 927848735286345744) (lf 945853783786012708) (lf 13745036271623)) (node (lf 131954281660560) (lf 9297942723055982067736) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512453668770955282) (lf 1135009369000869946) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153058410315284712) (lf 105015977410616) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1187983) (lf 900827139535339566) (lf 9002902918560800620594) (lf 1187983)) (node (lf 1107989974220161190) (lf 1117024659184680984) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2105569) (lf 1135020364117164108) (lf 2105569) (lf 2105569)) (node (lf 8657969217) (lf 76974941044744) (lf 8657969217) (lf 8657969217))) (node (node (lf 720660063086346376) (lf 113262784528460) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581247) (lf 136355548889116) (lf 1581247) (lf 1581247)) (node (lf 16712016103) (lf 81373256474644) (lf 16712016103) (lf 16712016103)) (node (lf 3522863) (lf 1062930885316018196) (lf 3522863) (lf 3522863))) (node (node (lf 1400995) (lf 1134986279256293392) (lf 1400995) (lf 1400995)) (node (lf 13490512009) (lf 8043645206227906461748) (lf 13490512009) (lf 13490512009)) (node (lf 16175194349) (lf 105014500835364) (lf 16175194349) (lf 16175194349)) (node (lf 3391835) (lf 945864782794866758) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 891794094777729044) (lf 1204357)) (node (lf 15570616456) (lf 864770298393133072) (lf 15570616456) (lf 15570616456)) (node (lf 1053962173398212802) (lf 1117010367412355124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662515) (lf 127550328922148) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033517067) (lf 878307490654584856) (lf 1098986069003108388) (lf 5033517067)) (node (lf 1482805) (lf 837753098675372056) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 1008911876090331200) (lf 5839052823) (lf 5839052823)) (node (lf 2072701) (lf 891820491177246788) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 981891933230809140) (lf 1099008059235991608) (lf 12013756563)) (node (lf 138001394393259) (lf 1080962874132037660) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 1117024663345430614) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 74770549080072) (lf 3178761) (lf 3178761))) (node (node (lf 10478020867438799962132) (lf 1008923977362178134) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1663171) (lf 8043645202929371578414) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 108861047169094) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 909818393589792806) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 9002812830075578630164) (lf 4630585349)) (node (lf 7315365931) (lf 8265069165716397735952) (lf 7315365931) (lf 7315365931)) (node (lf 16040714443) (lf 8855337975369133785142) (lf 16040714443) (lf 16040714443)) (node (lf 16980549875) (lf 1044957720237375526) (lf 16980549875) (lf 16980549875))) (node (node (lf 9664831620) (lf 107214061027356) (lf 1062940778772758566) (lf 9664831620)) (node (lf 64325255864341) (lf 7896107267041817853976) (lf 64325255864341) (lf 64325255864341)) (node (lf 189122443132952) (lf 1135043458425126976) (lf 189122443132952) (lf 189122443132952)) (node (lf 9445872513900345131196) (lf 1004413780866187334) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12147957909) (lf 1080966176089964602) (lf 8707773038774536716358) (lf 12147957909)) (node (lf 4094124061) (lf 105558217064476) (lf 4094124061) (lf 4094124061)) (node (lf 16443613413) (lf 105012487553032) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 846751500763332616) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 1135030262339436640) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 1117005968963125294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 138554573168874) (lf 122605478903828) (lf 138554573168874) (lf 138554573168874)) (node (lf 3244363) (lf 846774595876257842) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4765048839) (lf 783715955024183312) (lf 882796790993436708) (lf 4765048839)) (node (lf 16040452263) (lf 963853888912588824) (lf 16040452263) (lf 16040452263)) (node (lf 123159128375440) (lf 864793388137316410) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712130791) (lf 122607492333618) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 131954482479132) (lf 846774590507515954) (lf 13892706439)) (node (lf 1499191) (lf 9298086838244058185752) (lf 1499191) (lf 1499191)) (node (lf 16913268954) (lf 1117012567777820744) (lf 16913268954) (lf 16913268954)) (node (lf 2056383) (lf 1044950569250971730) (lf 2056383) (lf 2056383))) (node (node (lf 7896026202252887867526) (lf 136352529645632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139101174472885) (lf 123151745384476) (lf 139101174472885) (lf 139101174472885)) (node (lf 16577781959) (lf 909801897895477256) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 9003074032256896827400) (lf 3211559) (lf 3211559))) (node (node (lf 10805780625) (lf 8264825971336519286800) (lf 10805780625) (lf 10805780625)) (node (lf 40136939708425) (lf 1116992775226048564) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 909808494965243924) (lf 16040911023) (lf 16040911023)) (node (lf 3227987) (lf 909830488217698364) (lf 3227987) (lf 3227987)))) (node (node (node (lf 79791760533807327459983364) (lf 1008895936393117712) (lf 103358120001572) (lf 79791760533807327459983364)) (node (lf 63225878437907) (lf 7896017195049270280216) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 1117012566838296634) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200461544) (lf 122608700391480) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10805715085) (lf 963877534318641198) (lf 891816085010481208) (lf 10805715085)) (node (lf 35737953558581) (lf 837765192095219740) (lf 35737953558581) (lf 35737953558581)) (node (lf 827459) (lf 1008926169741606988) (lf 827459) (lf 827459)) (node (lf 17249050817) (lf 846753704886894600) (lf 17249050817) (lf 17249050817))) (node (node (lf 87971199107208) (lf 123156241842252) (lf 87971199107208) (lf 87971199107208)) (node (lf 1581121) (lf 7084360467899201519662) (lf 1581121) (lf 1581121)) (node (lf 15638241481) (lf 14966423588) (lf 15638241481) (lf 15638241481)) (node (lf 3309875) (lf 97865930522660) (lf 3309875) (lf 3309875))) (node (node (lf 1368103) (lf 7895990169053459496976) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 9298023803242437673012) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177961) (lf 122607492284452) (lf 16175177961) (lf 16175177961)) (node (lf 3318163) (lf 945866981818122314) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1098959680723779604) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 9298023783451228373008) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 9298167918430513791028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 134153237332004) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624254603) (lf 107212584878104) (lf 1044950569250865188) (lf 13624254603)) (node (lf 64325255864371) (lf 9297996766251510611992) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 8265069192104676802624) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619388) (lf 1004413780731969604) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1220629) (lf 1135006073083625524) (lf 9002893916859104002108) (lf 1220629)) (node (lf 9224227824150620029098) (lf 100060658843676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 1117024664016519264) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 945830694041714696) (lf 3326217) (lf 3326217))) (node (node (lf 270363) (lf 1008926174237950042) (lf 270363) (lf 270363)) (node (lf 11953832472922519257092) (lf 900815588086579246) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68726792478797) (lf 115461539856466) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178821) (lf 1098969577939697702) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 1062930883168108564) (lf 9463472261)) (node (lf 164933992415268) (lf 1117012564019724304) (lf 164933992415268) (lf 164933992415268)) (node (lf 131405532717255) (lf 1080963973643862070) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028021) (lf 860285396771553322) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154255887) (lf 105564055535644) (lf 9002893904764476096550) (lf 3154255887)) (node (lf 64324987297813) (lf 9298059816646293913624) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765570287405265141786) (lf 1008916274136842312) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1007711) (lf 1044943978019749958) (lf 1007711) (lf 1007711))) (node (node (lf 3691192343) (lf 105564055633984) (lf 9003074085033454960744) (lf 3691192343)) (node (lf 35738221977629) (lf 136352327270428) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 860280996443275272) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 1098953083654176776) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627507527822) (lf 1135039058432458864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 1117012566032990254) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211051) (lf 860285395295158292) (lf 7584211051) (lf 7584211051)) (node (lf 3375437) (lf 1062947377990434866) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355786375) (lf 878301992559493136) (lf 801734195516096548) (lf 13355786375)) (node (lf 1581231) (lf 1134990677302804504) (lf 1581231) (lf 1581231)) (node (lf 131956429357200) (lf 1116998273186922554) (lf 131956429357200) (lf 131956429357200)) (node (lf 16577880247) (lf 891817741525762098) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784712) (lf 138551552344092) (lf 1044932977064607794) (lf 1224996691971784712)) (node (lf 30239992635415) (lf 1117010365533306904) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 9298167929425630068808) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 1099000918718709842) (lf 1958111) (lf 1958111))) (node (node (lf 31337759285257) (lf 927851487487967304) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551351550138) (lf 963883575726948380) (lf 138551351550138) (lf 138551351550138)) (node (lf 1908841) (lf 1044940126038065160) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 801722106928054292) (lf 3326251) (lf 3326251))) (node (node (lf 15100813457) (lf 783705503086903312) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 8264979113515059462196) (lf 7047028805) (lf 7047028805)) (node (lf 62129856946281) (lf 1004418175557320724) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424599) (lf 1098981672567603260) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205143287027277828) (lf 136350381768720) (lf 115454224302116) (lf 9740205143287027277828)) (node (lf 92487031319405306755432466) (lf 1116991673835356184) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400389) (lf 9298239979323086733370) (lf 16443400389) (lf 16443400389)) (node (lf 8389615675) (lf 127556167467064) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319057) (lf 1008913530592428078) (lf 1098981670956531768) (lf 1319057)) (node (lf 1405158271937331252) (lf 963865983540641820) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1925349) (lf 136354475016268) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 1044912088491556872) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959660571) (lf 16644595788) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 1116991675311751214) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9150666052579048063176) (lf 93467884380202) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424567) (lf 108861046964260) (lf 3424567) (lf 3424567))) (node (node (lf 10847144912193109418018) (lf 6862999522521609830416) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 50033081294923) (lf 9298059832039456702516) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974505) (lf 105015977410596) (lf 1974505) (lf 1974505)) (node (lf 3473761) (lf 1044950571666964562) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3195235) (lf 1099008060846669932) (lf 286725)) (node (lf 15503646887) (lf 1116991673298485264) (lf 15503646887) (lf 15503646887)) (node (lf 99740291179273090748661770) (lf 136351522062388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986896979) (lf 122608834625572) (lf 7986896979) (lf 7986896979))) (node (node (lf 13490004101) (lf 107212584484888) (lf 891816085010481188) (lf 13490004101)) (node (lf 133603213615283) (lf 7896026202248525037592) (lf 133603213615283) (lf 133603213615283)) (node (lf 2007189) (lf 8265042170506912530496) (lf 2007189) (lf 2007189)) (node (lf 16980598971) (lf 882810542942093372) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 819754099167117364) (lf 1044943972181000248) (lf 5570453523)) (node (lf 94902964506261946789871642) (lf 819754091852234780) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990887) (lf 8265105228598277226574) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 6936642379230459625480) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 837765193303277614) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 105015978065980) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 134149814779940) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3424627) (lf 801722101290909716) (lf 1597579)) (node (lf 837765199679471754) (lf 1117002668414926864) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 182526178598980) (lf 7379562420672666271798) (lf 182526178598980) (lf 182526178598980)) (node (lf 1675407238955417652) (lf 122606687027238) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 13624500363) (lf 1008895936929988632) (lf 6567806593440074252326) (lf 13624500363)) (node (lf 64324987412517) (lf 8043645190834743672856) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 8265123235300205346880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598973) (lf 1044957722250641476) (lf 16980598973) (lf 16980598973))) (node (node (lf 10182836929063844724740) (lf 136352529563702) (lf 8560181070686570725444) (lf 10182836929063844724740)) (node (lf 35738222026805) (lf 102259682131996) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 134153237332063) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 8707610875103090622472) (lf 3522833) (lf 3522833))) (node (node (lf 1319067) (lf 1135026963804553306) (lf 1319067) (lf 1319067)) (node (lf 13490495621) (lf 9298059828740921819182) (lf 13490495621) (lf 13490495621)) (node (lf 7584194637) (lf 127558315245672) (lf 7584194637) (lf 7584194637)) (node (lf 3162439) (lf 891806194103533610) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 8707745989688981749780) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 1135043455203901456) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16175079631) (lf 9298122883533751631926) (lf 16175079631) (lf 16175079631)) (node (lf 139104664461493) (lf 891817740988891178) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301985295) (lf 113262784528412) (lf 9002812842170206535722) (lf 5301985295)) (node (lf 134702859460757) (lf 1080947480969445400) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846119115) (lf 1117005970707955784) (lf 16846119115) (lf 16846119115)) (node (lf 2105591) (lf 1099000917913403462) (lf 2105591) (lf 2105591))) (node (node (lf 12282175639) (lf 981890282822516800) (lf 12282175639) (lf 12282175639)) (node (lf 4094074909) (lf 1008916274136809500) (lf 4094074909) (lf 4094074909)) (node (lf 6912794663) (lf 882810539452432392) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 9002857859474782650376) (lf 3522847) (lf 3522847))) (node (node (lf 6509830173) (lf 6641512492847125954576) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 1135043457217167406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 1004406080929234964) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 111060070252600) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 89619861962768) (lf 846774590507466788) (lf 13356032135)) (node (lf 1974465) (lf 8264925054926368129048) (lf 1974465) (lf 1974465)) (node (lf 12470512453668972421186) (lf 9298059835337991585850) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775554793) (lf 1062954527366152242) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956877) (lf 864786796906020910) (lf 7748515314347014651954) (lf 9731956877)) (node (lf 135801968418967) (lf 8855446045267516456984) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827023) (lf 1008919572671742028) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 1099008064269221996) (lf 8658067553) (lf 8658067553))) (node (node (lf 3825410057) (lf 136352864206883) (lf 3825410057) (lf 3825410057)) (node (lf 516155) (lf 1080987063388209180) (lf 516155) (lf 516155)) (node (lf 1621357445551800392) (lf 1098983321566609416) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3359023) (lf 909808497985142804) (lf 3359023) (lf 3359023))) (node (node (lf 352291) (lf 927820693310242832) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 864790089602433076) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657395039200723048) (lf 1062972117538930708) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3293529) (lf 1062957273595084868) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 81367618846740) (lf 77978150488493595035746308)) (node (lf 1908903) (lf 8264961079325340647440) (lf 1908903) (lf 1908903)) (node (lf 120410416439435) (lf 1117005969365778484) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 115455096930340) (lf 16577896691) (lf 16577896691))) (node (node (lf 13490135177) (lf 819738699561877528) (lf 945863679390810148) (lf 13490135177)) (node (lf 8929043885775664726162) (lf 9297978751853001097240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839151175) (lf 927847081589702720) (lf 5839151175) (lf 5839151175)) (node (lf 16846250171) (lf 1044957721713770556) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 107214463926324) (lf 1098993765584617528) (lf 12013707411)) (node (lf 103916399648923) (lf 927840484519739420) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 8855419057754612645974) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 9002677715489687502856) (lf 3318163) (lf 3318163))) (node (node (lf 33537319477269) (lf 1135020366734786638) (lf 33537319477269) (lf 33537319477269)) (node (lf 680003) (lf 9297996778346138517550) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 107761535541316) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 846767998806491174) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3309941) (lf 7748434233061047418900) (lf 1089541)) (node (lf 8633913991695749628042) (lf 1080943082922934288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339945998) (lf 1116998272918487094) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028083) (lf 1004411579695415334) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 79174300680324) (lf 1134996726496591896) (lf 846767993437749286) (lf 79174300680324)) (node (lf 64325524332597) (lf 9298023787849274884120) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510157849) (lf 9298167925027583557696) (lf 6510157849) (lf 6510157849)) (node (lf 139104664527037) (lf 1099000917779185732) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268876947) (lf 107214866579514) (lf 8707908145663846449220) (lf 10268876947)) (node (lf 4094124085) (lf 136351924568092) (lf 4094124085) (lf 4094124085)) (node (lf 15906709733) (lf 860268901815189512) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 7231925392399170682888) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 136354475016227) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 136351119409198) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135039063399416036) (lf 134149814779999) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342663) (lf 1062942979943923754) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 89619861889040) (lf 801731996492808228) (lf 1543577607)) (node (lf 11745452175) (lf 864774695634042904) (lf 11745452175) (lf 11745452175)) (node (lf 16174882961) (lf 9298167919530025418806) (lf 16174882961) (lf 16174882961)) (node (lf 2023543) (lf 1098983323848310826) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 123156241842204) (lf 1044928579018096682) (lf 11745222795)) (node (lf 134152566751380) (lf 8043708241229526974488) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980386011) (lf 9298122893429356281928) (lf 16980386011) (lf 16980386011)) (node (lf 2056439) (lf 1062960575552520266) (lf 2056439) (lf 2056439))) (node (node (lf 12282159239) (lf 1080969474624847936) (lf 12282159239) (lf 12282159239)) (node (lf 106115557187765) (lf 113254932774940) (lf 106115557187765) (lf 106115557187765)) (node (lf 15638257831) (lf 891787499385962504) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 8560181037701221892104) (lf 3309861) (lf 3309861))) (node (node (lf 4362346513) (lf 7379382255796850196496) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 819754093328646196) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 891817739512496148) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 134149814779960) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13745036271621) (lf 963877532305375248) (lf 1044932977064558628) (lf 13745036271621)) (node (lf 1466419) (lf 7084360455804573614104) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 8265105217603160948794) (lf 14698602707) (lf 14698602707)) (node (lf 140754200477940) (lf 122608163455032) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88520417976457) (lf 95668450983982) (lf 9002956961756329164850) (lf 88520417976457)) (node (lf 1107989974220161174) (lf 9298239960631389061144) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843361) (lf 981902372551442508) (lf 1843361) (lf 1843361)) (node (lf 8657838145) (lf 765688911594078216) (lf 8657838145) (lf 8657838145))) (node (node (lf 720660063086346376) (lf 117660831105100) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564859) (lf 1135039055815114780) (lf 1564859) (lf 1564859)) (node (lf 15638257865) (lf 122605479755796) (lf 15638257865) (lf 15638257865)) (node (lf 3162419) (lf 1098959682335047700) (lf 3162419) (lf 3162419))) (node (node (lf 1466531) (lf 6641611572038928285712) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 8265006135112823734324) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194345) (lf 122606686879780) (lf 16175194345) (lf 16175194345)) (node (lf 3473755) (lf 1044943974597197894) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 945837291111481364) (lf 1335429)) (node (lf 1400875) (lf 7600923328666862616592) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1117012566435643444) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880275) (lf 127558314950692) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 900809545872900120) (lf 1044943972181000228) (lf 9597722763)) (node (lf 33538930286643) (lf 8264979098121896673304) (lf 33538930286643) (lf 33538930286643)) (node (lf 7986667543) (lf 1080969471202000960) (lf 7986667543) (lf 7986667543)) (node (lf 68727329366077) (lf 1004411581708681284) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 1008905283517022260) (lf 7305793462074738245692) (lf 14161240211)) (node (lf 102816351084699) (lf 136351521865756) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 9298239994716249522262) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 846751500763168776) (lf 3211529) (lf 3211529))) (node (node (lf 1279055281669775386) (lf 1080981571400237142) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 1728707) (lf 8265006131814288850990) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 122608835199046) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 945847190608822310) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 846758097833099284) (lf 2483200005)) (node (lf 7315365925) (lf 1117005966949859344) (lf 7315365925) (lf 7315365925)) (node (lf 13893197967) (lf 1117002670965063734) (lf 13893197967) (lf 13893197967)) (node (lf 16443662517) (lf 1062954526560845862) (lf 16443662517) (lf 16443662517))) (node (node (lf 1171471) (lf 98966985670684) (lf 7231970444888118886438) (lf 1171471)) (node (lf 33538661720085) (lf 8265042148516679974936) (lf 33538661720085) (lf 33538661720085)) (node (lf 189121771929624) (lf 927851479636213832) (lf 189121771929624) (lf 189121771929624)) (node (lf 1056891) (lf 945864786217418822) (lf 1056891) (lf 1056891))) (node (node (lf 12147925125) (lf 136351925428282) (lf 9003074066341757288518) (lf 12147925125)) (node (lf 8389107771) (lf 927847081589604380) (lf 8389107771) (lf 8389107771)) (node (lf 15906676933) (lf 74773166325768) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 882780298319167496) (lf 3391773) (lf 3391773))) (node (node (lf 1237135) (lf 1135030264486920288) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 8855401021365870575662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138554371817700) (lf 1004393986301149204) (lf 138554371817700) (lf 138554371817700)) (node (lf 3260747) (lf 882803392895287346) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597689991) (lf 878297594512916496) (lf 891803990382395428) (lf 9597689991)) (node (lf 96218744414351) (lf 1008889885857382424) (lf 96218744414351) (lf 96218744414351)) (node (lf 131955221397648) (lf 7600923351756606799930) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130775) (lf 860290894866645042) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 16644333596) (lf 882803388063350834) (lf 13892968591)) (node (lf 31339772796967) (lf 8043744270026546003992) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 9298140907827865796680) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 1044957723190165586) (lf 2023663) (lf 2023663))) (node (node (lf 1253401) (lf 1135012670153392192) (lf 1253401) (lf 1253401)) (node (lf 105565801365684) (lf 131948912148508) (lf 105565801365684) (lf 105565801365684)) (node (lf 16577781927) (lf 945860934235734024) (lf 16577781927) (lf 16577781927)) (node (lf 3260711) (lf 81373255991316) (lf 3260711) (lf 3260711))) (node (node (lf 12953329817) (lf 8855121781696298680336) (lf 12953329817) (lf 12953329817)) (node (lf 7047028807) (lf 9297978767246163886132) (lf 7047028807) (lf 7047028807)) (node (lf 16040714415) (lf 1004413777510744084) (lf 16040714415) (lf 16040714415)) (node (lf 3277139) (lf 945859285236727868) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740205138888510980100) (lf 1008913528579162128) (lf 107756703383588) (lf 9740205138888510980100)) (node (lf 92484965266054652776169490) (lf 8043591147639215128600) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728709) (lf 8855446063959214129210) (lf 1728709) (lf 1728709)) (node (lf 2056315) (lf 122608834625592) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 981880387217866798) (lf 909830483788398648) (lf 10805715085)) (node (lf 31339772813337) (lf 864786790262095900) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 1080983764853276748) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 882782501905924104) (lf 17249018097) (lf 17249018097))) (node (node (lf 87971199090824) (lf 123158389325900) (lf 87971199090824) (lf 87971199090824)) (node (lf 11806208975238779568160) (lf 810743595539005486) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803273) (lf 105014501670950) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326259) (lf 9395699748) (lf 3326259) (lf 3326259))) (node (node (lf 30239724199943) (lf 8264925050528321617936) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638012041) (lf 900818886621462580) (lf 15638012041) (lf 15638012041)) (node (lf 17248952557) (lf 12818251812) (lf 17248952557) (lf 17248952557)) (node (lf 3375457) (lf 1044946173620453450) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 7231871355800711905300) (lf 1335431)) (node (lf 102816082649227) (lf 900799095412162576) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710789) (lf 1117024661063729204) (lf 59928551710789) (lf 59928551710789)) (node (lf 16309182643) (lf 134155384815652) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 927848735823216664) (lf 1062964968028782628) (lf 11476787339)) (node (lf 33538661834789) (lf 7379562404179991855128) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951430) (lf 1117005970171084864) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227553852) (lf 945863686705791044) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 29139004465171) (lf 864791194952532022) (lf 7453376421863937851452) (lf 29139004465171)) (node (lf 9224227824150620029082) (lf 136351656099868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 9298240000213807661152) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 1044909887320260616) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 1008926176385433690) (lf 270351) (lf 270351)) (node (lf 97926681079912863791333380) (lf 7600959373956556062766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389501035) (lf 115458116935762) (lf 8389501035) (lf 8389501035)) (node (lf 3195205) (lf 801734201555959850) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 1098959680723943444) (lf 10000343173)) (node (lf 1433647) (lf 8855446040869469945872) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 136351656280118) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 105014769418282) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301739535) (lf 107215269134364) (lf 8707755006783841157158) (lf 5301739535)) (node (lf 93091568025198314593337364) (lf 927825091357147160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696389844703002650) (lf 1080973869248512072) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007679) (lf 1044957722384859206) (lf 1007679) (lf 1007679))) (node (node (lf 5838675991) (lf 107215269232704) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 1135012667535654940) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274567) (lf 860285394489851912) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 7231970428395444469768) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 138555109433468) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 8855446057362144362542) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211047) (lf 1004400583371014164) (lf 7584211047) (lf 7584211047)) (node (lf 3391821) (lf 1098976175009464370) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 837759150552727568) (lf 93462246801444) (lf 11208351879)) (node (lf 1433745) (lf 6715398552731947221016) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 9298023806540972556346) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1004411580500721714) (lf 16577781975) (lf 16577781975))) (node (node (lf 149534722342920) (lf 810743601377476654) (lf 1062947375842525234) (lf 149534722342920)) (node (lf 93696104730989123407855638) (lf 8265123213309972791320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 1117024662405906504) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 1062977068226936936) (lf 1958079) (lf 1958079))) (node (node (lf 1677893641) (lf 963880284506996808) (lf 1677893641) (lf 1677893641)) (node (lf 138551150198964) (lf 1008923970718318620) (lf 138551150198964) (lf 138551150198964)) (node (lf 13282160193960349040712) (lf 1044909887320743944) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375405) (lf 81373256155156) (lf 3375405) (lf 3375405))) (node (node (lf 15101075617) (lf 810727101253779472) (lf 15101075617) (lf 15101075617)) (node (lf 4899512329) (lf 8855274923874838855732) (lf 4899512329) (lf 4899512329)) (node (lf 13577380161132323242088) (lf 1044940126843371540) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539287) (lf 891820487754694724) (lf 3539287) (lf 3539287)))) (node (node (node (lf 84122371432583) (lf 136352529252368) (lf 127550328602660) (lf 84122371432583)) (node (lf 102816619602099) (lf 9297969744653746339864) (lf 102816619602099) (lf 102816619602099)) (node (lf 14161584277) (lf 1135043458022473786) (lf 14161584277) (lf 14161584277)) (node (lf 8255332411) (lf 127558314950712) (lf 8255332411) (lf 8255332411))) (node (node (lf 1204243) (lf 1080959579020197934) (lf 891820483057057848) (lf 1204243)) (node (lf 1405154423445291032) (lf 1008901980485435420) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1990885) (lf 1135030259721961548) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 1062926487001071624) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107144219) (lf 138549404860492) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 9297969756748374245422) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 105015306977330) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 111060070252580) (lf 3506487) (lf 3506487))) (node (node (lf 10847144907794593103878) (lf 7084360451406527102992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829174317131) (lf 963869282075770932) (lf 58829174317131) (lf 58829174317131)) (node (lf 2105585) (lf 122608163455012) (lf 2105585) (lf 2105585)) (node (lf 3490145) (lf 1062964970176479314) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 747678904554389524) (lf 90119)) (node (lf 127005875364007) (lf 9297969740255699828752) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233316286277107722) (lf 1135006070465986612) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255332435) (lf 111063492804644) (lf 8255332435) (lf 8255332435))) (node (node (lf 10268844169) (lf 783715955561054232) (lf 1062952873400696868) (lf 10268844169)) (node (lf 133603213631667) (lf 8264961083723387158552) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443285653) (lf 8855337980866691924032) (lf 16443285653) (lf 16443285653)) (node (lf 16846315739) (lf 891817742196850748) (lf 16846315739) (lf 16846315739))) (node (node (lf 82814444134824463330082835) (lf 837768497676632116) (lf 1062958370958917688) (lf 82814444134824463330082835)) (node (lf 94905178124558541550665754) (lf 837768490630152220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 1117010369157185614) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 7231790284410349322248) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 1080977171206242382) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 8264979110216524578862) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 103363489030204) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 765703205513674790) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3178869) (lf 6936777493816350752788) (lf 1335443)) (node (lf 1053944579064422562) (lf 9298059812248247402512) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 864791189114060854) (lf 1695823) (lf 1695823)) (node (lf 1675403390463279156) (lf 860290894061338662) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 7453250302387237781643) (lf 1008913529116033048) (lf 765703199876530214) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 8265006119719660945432) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510272585) (lf 1117012567240949824) (lf 6510272585) (lf 6510272585)) (node (lf 17249050861) (lf 1062957277017636932) (lf 17249050861) (lf 17249050861))) (node (node (lf 10182836931262867980292) (lf 1135007172595253302) (lf 8707755023276515573828) (lf 10182836931262867980292)) (node (lf 4362575931) (lf 927843783054671900) (lf 4362575931) (lf 4362575931)) (node (lf 7852564549) (lf 105012756807688) (lf 7852564549) (lf 7852564549)) (node (lf 3522835) (lf 6936741458422261956616) (lf 3522835) (lf 3522835))) (node (node (lf 1319063) (lf 1135026965952036954) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 963865983540887598) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501029) (lf 129755191017580) (lf 8389501029) (lf 8389501029)) (node (lf 3211591) (lf 909820592613048362) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882786900221427845) (lf 3383707) (lf 9002893894868871446548) (lf 882786900221427845)) (node (lf 11142328850567594852366) (lf 783709901133414424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101190289) (lf 9298140897932261146678) (lf 15101190289) (lf 15101190289)) (node (lf 16980549813) (lf 1004411579963850794) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956875) (lf 117660831105052) (lf 846770192461004842) (lf 9731956875)) (node (lf 103366241173652) (lf 136349643014168) (lf 103366241173652) (lf 103366241173652)) (node (lf 14698504347) (lf 8043744296414825070664) (lf 14698504347) (lf 14698504347)) (node (lf 2105583) (lf 945866978798223434) (lf 2105583) (lf 2105583))) (node (node (lf 14429659287) (lf 981891934036115520) (lf 14429659287) (lf 14429659287)) (node (lf 8389107765) (lf 1080973869248479260) (lf 8389107765) (lf 8389107765)) (node (lf 16040927463) (lf 882780300131205128) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 7305793433487435923464) (lf 3178789) (lf 3178789))) (node (node (lf 2214797329) (lf 6715299469142098378768) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 6863008549512073887796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 882810540257738772) (lf 16175194347) (lf 16175194347)) (node (lf 3408207) (lf 115458116829240) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7305658333200028598407) (lf 107212048007184) (lf 882803388063301668) (lf 7305658333200028598407)) (node (lf 1974417) (lf 8855220865286147522584) (lf 1974417) (lf 1974417)) (node (lf 12470404365078690807826) (lf 1080966172667117626) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303956283625) (lf 1098983324385181746) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956873) (lf 878307492130979886) (lf 9002893911361545863218) (lf 9731956873)) (node (lf 135801968320663) (lf 1117015863091527704) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 1080977167783411788) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 1099008066416705644) (lf 8658067521) (lf 8658067521))) (node (node (lf 84122774184073) (lf 1135017070347386952) (lf 84122774184073) (lf 84122774184073)) (node (lf 516151) (lf 136354475016220) (lf 516151) (lf 516151)) (node (lf 1621357445551784008) (lf 1099000913752653832) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3408175) (lf 945837295004172308) (lf 3408175) (lf 3408175))) (node (node (lf 417827) (lf 1008885487810871312) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 7600923348458071916596) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657395039200706664) (lf 1098983322371915796) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3342681) (lf 1098986070614114372) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1106053) (lf 3260777) (lf 846758097832935444) (lf 1106053)) (node (lf 15637733513) (lf 1116992772810129424) (lf 15637733513) (lf 15637733513)) (node (lf 129206509461643) (lf 8043744285419708792884) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846332147) (lf 122609640030244) (lf 16846332147) (lf 16846332147))) (node (node (lf 7379382255801213173892) (lf 837753098071392280) (lf 1044942872669356068) (lf 7379382255801213173892)) (node (lf 8929061900174174208146) (lf 7084387477402337886232) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7986667603) (lf 963875879145537600) (lf 7986667603) (lf 7986667603)) (node (lf 16846119099) (lf 1098983325056270396) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 927848737702264884) (lf 1062977062656868408) (lf 12013723795)) (node (lf 138001394393267) (lf 981883680853491740) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 1117012568717344854) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 765686706262540296) (lf 3326211) (lf 3326211))) (node (node (lf 10478020867438799962132) (lf 1135020368882270286) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1614019) (lf 864786791067549742) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 122608700981316) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 882796795825520678) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3342709) (lf 8560090972305744085012) (lf 1409359877)) (node (lf 4093992997) (lf 136349106143248) (lf 4093992997) (lf 4093992997)) (node (lf 12322920488879339913230) (lf 9298023804341949300790) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712114419) (lf 1004413778718703654) (lf 16712114419) (lf 16712114419))) (node (node (lf 9664831626) (lf 1135014318682636312) (lf 882796790993584166) (lf 9664831626)) (node (lf 31339638464533) (lf 900803493458673688) (lf 31339638464533) (lf 31339638464533)) (node (lf 189122443133000) (lf 1117024661869035584) (lf 189122443133000) (lf 189122443133000)) (node (lf 16980549821) (lf 909835989198389318) (lf 16980549821) (lf 16980549821))) (node (node (lf 12147925139) (lf 963877535123947578) (lf 9003056050843736145988) (lf 12147925139)) (node (lf 33539064504349) (lf 1135009369000722460) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 666607518017028104) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 7305712368694143107080) (lf 3293461) (lf 3293461))) (node (node (lf 1269911) (lf 136354475565152) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 1135002771931103278) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135039063399416036) (lf 134155385012340) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162443) (lf 1098971776962953258) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 878285499884830736) (lf 91263223513124) (lf 2617319431)) (node (lf 16040452267) (lf 900803493189877784) (lf 16040452267) (lf 16040452267)) (node (lf 16175079569) (lf 1117024661197946934) (lf 16175079569) (lf 16175079569)) (node (lf 7986667575) (lf 1099000916034355242) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 123158389325852) (lf 1062942977796014122) (lf 13892706443)) (node (lf 1098981675319574676) (lf 8855364980474223640600) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2072795) (lf 8265123239698251857992) (lf 2072795) (lf 2072795)) (node (lf 2056431) (lf 1098989372571549770) (lf 2056431) (lf 2056431))) (node (node (lf 14429642887) (lf 1080971125838446656) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472891) (lf 117653516156956) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 1004411577682149384) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 8707754990291166740488) (lf 3326245) (lf 3326245))) (node (node (lf 6509830161) (lf 684626313297985552) (lf 6509830161) (lf 6509830161)) (node (lf 4899528773) (lf 8264961099116549947444) (lf 4899528773) (lf 4899528773)) (node (lf 16040943791) (lf 891794096455729172) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 882808890453426236) (lf 3162451) (lf 3162451)))) (node (node (node (lf 40133852274697) (lf 981874338628845584) (lf 1062947375842476068) (lf 40133852274697)) (node (lf 32439284441139) (lf 7379508360984463310872) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309215443) (lf 9298122885732774887482) (lf 16309215443) (lf 16309215443)) (node (lf 136905708437736) (lf 107764957872184) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 9731940489) (lf 107214061273134) (lf 9003074055346641010738) (lf 9731940489)) (node (lf 1107989974220062870) (lf 1135043455740772376) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 843877) (lf 1008923970718318668) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 801717708613107720) (lf 17249050873) (lf 17249050873))) (node (node (lf 87971199107220) (lf 119857706909772) (lf 87971199107220) (lf 87971199107220)) (node (lf 1564855) (lf 138555109113884) (lf 1564855) (lf 1564855)) (node (lf 136904835899593) (lf 12818939940) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195187) (lf 91268860657700) (lf 3195187) (lf 3195187))) (node (node (lf 3557072901) (lf 6862972500923845558288) (lf 3557072901) (lf 3557072901)) (node (lf 15638012101) (lf 8855301945472603127860) (lf 15638012101) (lf 15638012101)) (node (lf 1974511) (lf 105014769303588) (lf 1974511) (lf 1974511)) (node (lf 3490139) (lf 1062958373106712646) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1044916484390027284) (lf 1597573)) (node (lf 3959808043) (lf 8265006115321614434320) (lf 3959808043) (lf 3959808043)) (node (lf 1053955576127045770) (lf 8855446060660679245876) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880243) (lf 129755190755364) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403029131) (lf 900827138058944536) (lf 1062958370958917668) (lf 10403029131)) (node (lf 31339638579237) (lf 8855274908481676066840) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 136352327368768) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020102025499227619436) (lf 909834889686761540) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161436819) (lf 1008913530995081268) (lf 8560172059089269456956) (lf 14161436819)) (node (lf 138001260109995) (lf 1135006070465789980) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 1135043459901522006) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 882780298319003656) (lf 3260681) (lf 3260681))) (node (node (lf 1279055281468424212) (lf 136353804738646) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1613893) (lf 1116998272381616174) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 111063493345354) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 1044926382411153446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 882786895388934164) (lf 4630683653)) (node (lf 164933992267812) (lf 1117010364996435984) (lf 164933992267812) (lf 164933992267812)) (node (lf 16040714439) (lf 9298059833138968330294) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028069) (lf 1062972118746890278) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973579) (lf 107214463729692) (lf 8707709970787567370278) (lf 1140973579)) (node (lf 64325524299813) (lf 8855337958876459368472) (lf 64325524299813) (lf 64325524299813)) (node (lf 189122443018264) (lf 963880277192048712) (lf 189122443018264) (lf 189122443018264)) (node (lf 1056879) (lf 945864779774967878) (lf 1056879) (lf 1056879))) (node (node (lf 810731505810817156) (lf 1135009371618508858) (lf 8707809069770579001418) (lf 810731505810817156)) (node (lf 68723570860061) (lf 1008911876090232860) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 122604673597448) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 891787497708126216) (lf 3473693) (lf 3473693))) (node (node (lf 1564823) (lf 136355549306992) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 1117010367009701934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 138554573168868) (lf 860280997248581652) (lf 138554573168868) (lf 138554573168868)) (node (lf 3293515) (lf 891810592150044722) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 810737552788455440) (lf 945847186716147748) (lf 10134560903)) (node (lf 131403384971431) (lf 1080947480969052184) (lf 131403384971431) (lf 131403384971431)) (node (lf 131956429406352) (lf 8265006138411358617658) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130743) (lf 882810542271004722) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 16644595740) (lf 891810587452309554) (lf 7600842263877932630150)) (node (lf 31339772796951) (lf 8265105198911463276568) (lf 31339772796951) (lf 31339772796951)) (node (lf 794719) (lf 8855446071655795523656) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 1062964968028889170) (lf 2023647) (lf 2023647))) (node (node (lf 13745439023113) (lf 1135014321366990912) (lf 13745439023113) (lf 13745439023113)) (node (lf 1135012671898730676) (lf 16643620892) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15503777959) (lf 945830694914506760) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 747678911399510036) (lf 3309863) (lf 3309863))) (node (node (lf 15100813465) (lf 1116976280135467024) (lf 15100813465) (lf 15100813465)) (node (lf 4899528713) (lf 7084387492795500675124) (lf 4899528713) (lf 4899528713)) (node (lf 8855513644349823500462) (lf 945860935041040404) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293523) (lf 1044938477039059004) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9740205143286557491204) (lf 1080953530431176720) (lf 108856349229092) (lf 9740205143286557491204)) (node (lf 92487031319406406334308386) (lf 8264952076524132401176) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2007251) (lf 9298167921729048674362) (lf 2007251) (lf 2007251)) (node (lf 8389615723) (lf 122609103093816) (lf 8389615723) (lf 8389615723))) (node (node (lf 1187981) (lf 981891932828155950) (lf 945859281344233528) (lf 1187981)) (node (lf 35737953558553) (lf 900815587817930780) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 1135026961187029068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 891789701160681480) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 131952334995532) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 8264952088618760306734) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712081641) (lf 122606687715366) (lf 16712081641) (lf 16712081641)) (node (lf 3424565) (lf 103363488743460) (lf 3424565) (lf 3424565))) (node (node (lf 56628540203047) (lf 1116988374763552784) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044945627757707400) (lf 7896107282434980642868) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974509) (lf 6375800868) (lf 1974509) (lf 1974509)) (node (lf 3408225) (lf 1062960572129968202) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 6567806583544469602324) (lf 1597575)) (node (lf 129205167055019) (lf 7600959357463881646096) (lf 129205167055019) (lf 129205167055019)) (node (lf 182524098199620) (lf 9298239976024551850036) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007157) (lf 860280998456541222) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 963859940656201752) (lf 1062977062656868388) (lf 13624270987)) (node (lf 33538661834773) (lf 864774696439644184) (lf 33538661834773) (lf 33538661834773)) (node (lf 999917328870719638) (lf 9298086860234290741312) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020088513050675347516) (lf 945863680263340100) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29139004497941) (lf 107214598144054) (lf 9002902924058358759484) (lf 29139004497941)) (node (lf 9224227824150619963546) (lf 1135007169977434140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 1135043460572610656) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 1062924286098178056) (lf 3408145) (lf 3408145))) (node (node (lf 221199) (lf 1080983768276009050) (lf 221199) (lf 221199)) (node (lf 11953940559313576148996) (lf 8265042160611307880494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742797) (lf 122609640505426) (lf 7315742797) (lf 7315742797)) (node (lf 3260741) (lf 93467884060714) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 9002857866071852417044) (lf 13221568645)) (node (lf 25841409253391) (lf 1117015862554656784) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101190345) (lf 1135007169977614390) (lf 15101190345) (lf 15101190345)) (node (lf 136905641205941) (lf 122606955462698) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3154239499) (lf 109964249595932) (lf 9003074048749571244070) (lf 3154239499)) (node (lf 103915996995733) (lf 963853888912982040) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696389844702937114) (lf 136352864239688) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 974959) (lf 1062958376529264710) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 927847087293972544) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 109956263641116) (lf 4362575901) (lf 4362575901)) (node (lf 7047274535) (lf 105012487716872) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 7305757404690416893960) (lf 3408159) (lf 3408159))) (node (node (lf 2214830105) (lf 138555109695612) (lf 2214830105) (lf 2214830105)) (node (lf 118210990497927) (lf 1117015864567922734) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211023) (lf 105013293023252) (lf 7584211023) (lf 7584211023)) (node (lf 3457357) (lf 103363488743480) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 846770192460890148) (lf 13355835527)) (node (lf 1974447) (lf 7084333434206809341976) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 900822185156345914) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 945860937054306354) (lf 16577781943) (lf 16577781943))) (node (node (lf 149535729000462) (lf 878300895061114926) (lf 1098976173398360114) (lf 149535729000462)) (node (lf 93696104730989123407757334) (lf 8855419023669752184856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 9298239987019668127816) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 1062977070374420584) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3825410069) (lf 981894683016511560) (lf 3825410069) (lf 3825410069)) (node (lf 138551351550132) (lf 136353803845660) (lf 138551351550132) (lf 138551351550132)) (node (lf 1621357445551800420) (lf 1044957718224109576) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391789) (lf 846758103201841172) (lf 3391789) (lf 3391789))) (node (node (lf 1008911880453030032) (lf 864770297587531792) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729259970569) (lf 1116994974249336884) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161132323242088) (lf 1044916484390510612) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178841) (lf 909834886264209476) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10268778631) (lf 1134996725959720976) (lf 129749620293668) (lf 10268778631)) (node (lf 100617462112403) (lf 7379517368183718068248) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443400341) (lf 900825483691229248) (lf 16443400341) (lf 16443400341)) (node (lf 8255135803) (lf 129757338239032) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 136351120121902) (lf 1044942872669356088) (lf 3422724115)) (node (lf 1405158271937314840) (lf 1080959575597105180) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1876163) (lf 136355548889164) (lf 1876163) (lf 1876163)) (node (lf 17248821441) (lf 666607514057605128) (lf 17248821441) (lf 17248821441))) (node (node (lf 3959644179) (lf 138551552344140) (lf 3959644179) (lf 3959644179)) (node (lf 12953559201) (lf 8264961095818015064110) (lf 12953559201) (lf 12953559201)) (node (lf 7315742795) (lf 12818939960) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 115458116829220) (lf 3522871) (lf 3522871))) (node (node (lf 10847144912192639614982) (lf 810727102864588816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979639883) (lf 981883680853688372) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 107764957872164) (lf 1990771) (lf 1990771)) (node (lf 3514795) (lf 1098993767195508818) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p33069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f626c84bc892f136c24b442b89ba10aa214c4dd085110be26e842e880f0e2c20344038716100a235c38d08d548ee0f5923a8b930db42e4521786d6485a8fbc4e323ed487e0f5921ea4330db490c5249839e478a8d8c6ed236147461c991d0a3b318748ec51b7872646da8c5c387231546b61b291aca37f0e4c8df51a1871246828d4c38f235145fe1c7917e84b30dc412c443d89ca10f2112c1eb044908a60f58228844f07ac11343a7871e0e9a20dc393083510561c9841488270e4c20942eb86de0baa177c36f05dd0bc61b782f086430db4190431b86da0c6a18cc36d063108260f48208845707ac1155147813a451a144c1ed05110a360f6828c88e70e5423943c987220f22252c4e30949128e27184a28943138c25042e986de0ba2176c36f05d90a460f68290851707b4145428f83da0a3a116c1eb04590f2e1c883ca878f0e441e343c387220f0a1e2c3910789105e1c9841688330e4c20c449d89c6127224fc4e3093d0e0e1b58382899313842645233872248ca903c1eb240d46262719188a34f07b48d3519386de464a3d3c0430f4d491e297864a8e7f1cfc0d15245806e0e7a921c10123e14906282864a8ef720cc3bd523f8c4e0e7c3d0882ca47b03fc8f8523b849a027411452398bf220b291bc1d702e548d602c806507ed48ce03285570795034606880cd00550e7e1c3839ea4630dbc32b814505d948be0e18329245b05ec0c9522b838a20040c9873b8f321cea914c089244f074c0b545c98d0a0c6a2e3c5c90b8e1452912c36f028a0ba2911c24b044d3fe620e8ff8a3e30e1c01b812523e20e7a910c395071e122290dd21b16760c9c596521f8726165428a521d808245f218ec36d06391d6e3c5875a8aab0a44015821d030a0c7a2a8c5550aa21b7a13cc1e704f1486e199833f18b54866342831ca42f1bcc1c152158a7a01442b1921380ee484640887198fe61c62907c1d302e548361b581d506a60e0a8b9c5e50ecb45cc3b2520b8176092218fc36d063d48261b68685063d481e2ca80a50455481628e8562a407174c2e78514896b123425a5201887e134a8ffc4a9095633628fec16502ba3d725e9c3df0a3a0e7a53dcc2d14f62f4c17b8bf094f730b453d51fb8d9a1b0c33851f98dc61a6a8fbc147094147d60d281af02d947ce1b6860f0c260c6a1d0c52307411e863f987a08e5f06940d781728bf31fcc39745ed8bf217b436f51f18f461cc63c587308d23140c2828690a3df0dac37f81dd070547b62e083690176091a8f5c6e30cf2168434e85e323d320ec41e881a86f71b941b181d106820dea8f3c5c10b46178a8f2c6e706f1478e26b86e909d147868e086ef0dbd477e1c884e509c60f2a81bc16502ba40da8eec15d02491db641a876ca3b7168c2d28cfc82eb05d42948525226105d68488521212505c60b881a702e9476608b847285bb0d9c16e51d780660e7403991d58e2a1e728d8c3632361474e019839ca3a3026c20a51cf8f1a47364238764a397135c274819123931fdc8e3c83d0e6947160a38172a38745cc3e251c18d061a0428a40b38b1a175a057c0af002202ca8dfc09b082d46f60cf80dea37705f425f51b98b8217928dbc09b083146d629685890b6146ce26b81d1236213a43ca87fd8ffe1ff28d8c1d106f946be0a281d502e546b633f8181060d46ae270836d0d1e1b7a8d4c045074d469e30e81170519469615380ff024d468e28f81f0a343151402983b4a2e301d4406c7490e2b20dc38a40ad81ee02b2383c79d0e0e20348b846738d0a1b7a337c6730d8a19ba8cfc5f7233b1ac42d94399870e0e628cdc03b232146661c383a0a32f07540b7519181e202b2076c0ed01511d668c88758a32b07541aa47098e1220ac31451938cc2054417647af8f5e464641a879aa31f1ebc41a8746a31b05a40b381baa317149c01b83a0a31319840a884a0a30f0e34300810108d546163a5872d902e1cb28c1c1a30fd620f439f51818cca199c36f517f80860e9a8bec099015145ee1c98595014a105a8b8c4f50ac545b604c824b0451042e09b8021021203cc0544109821604240dd51638a7e45c42b18751a2da1d423dbc0d90f6e458a8bcc4e50baa10f28a2c1ed058645128bbc14502d545d63ab87ab8fe61eaa8b9c84710311e9641a87ae8e0b1c143d25171800a000429f81fca2df1e948b6c83510151efe40f87bea2d720d43ac5169828e06ea8afc80b104e457a3eac7090fa9459e29e83b2a2cb1c1c406515f8ac613d431147a78a62457a3b8c7090ee11dbe38387a68ea71d4c41b876ea2c700cc018802f1eaa120c7bc5161906e1d4a8afc38f07de0e9a3dbc02d01651c3638687b6a2bb20d43a8515b81c645663fd8721903e1c822dbc14b029e00aa2d9c5b709f616ca8abc14d029200aa8aac143028200aa8a9c0bb01c145463c288471071453e1b1837aa29b1ba426c80bb039e13a48a5c7fb0e231c4439080de985b452461682f51555452617982f91515451e0f482550449451608686130519450e5638cfb095233c28a0c1e9003e141c10442a1854245048a19089052e4382838c165158d0a8615082ad052a0aa4838514385360ac48325141a2820a868a182a1056e418a8a1d081053a437a8a0d07321a60a9487d513f80ba01840dd439b870e0e6a89ed13d227e00c47aa513f9dd244f601780351dd5) (ReplayFast.packedGroup 6 0x281496881d104c62fc2984c7650bc54b466028c1d18321ba450284e90ff6205c2d292d10bc5497e92f85e2a5bb0cdc96e530784c6281239ec7210e794c163f587c6a6071ebc1cf5301839e4b8297fc0bb22954bf6373834125514bee38e85bf07f64be63e2842ca5ef196436f52f587f64bce2e2842ca5e31a2418e92e38c2e1b7a95dc5c5048d30862b18c15a2ca1d225efc05b011d2dee346831e940b281458a8c0525762f7c2228c0d182a097c5bd4c15838202f406f87210f261c743e285c5085a0fec60a826517e24a4c2668c2097bf4aec9718c05183a16843498b1517be02bc2d9834b1fb14bbe05d85c123954bb60bd832903294a4e1a19292a5d7496406f52bb940a2c540e08c19257630741328bf125d30cfc90552bb838249243fb87fb238e1c848de92bb067e2fc295dc1c124921fec39080df01764aea973c0bb01bd4b9637284e8a5c7134461052e18176037c39087fb24914b7e0bd92dd8cf60c2296dc58b044d45a62719168a5b31b9c96bd14f0d3a4b56404878ea553073495452d3842e0c22968c5c104ba2dea966c06f01c14aee12d8b7a97bf2f7c60e8267140a097c5bd80bb162a09945f881c325764b4460c8323255a037c35b871d0f8a3014966844518192f7e58a832317be281412e826316f62fc460285a5257b17049524bdf962a07041918bdf17e21bac954819f25794b4658a8323038a4b4460e826504ce097c5f88a0516f61bb495652d1962a071419192d1140a098c9058bf097bf4aec12d834f16f64b1c5ef52d1962a4b3e1918710a54b1bac95252cd885a0fec2668c14a597067c95452c98e9e1e8a963c0bb042e037c962d1ed2587473438e52c18cfe0fec25f52bf818a10ba95ed2890f2a1ce40e18194a5772c54610835f04c6096c1328a0516f6307495cc1c10176170437192b78b46472a95ac1c324154ace34784c88e23071492492790ff6067c38852b1828a0bb293ac5bf24e94abe05e842f07b21792956c0bb25514aae02080aaa553453c953d28101bd4a9694492a3a4ca178a946c5a10dc605f433c83fb0d3a4a3425f52a1a38e1cfa94fc73b10854a760c0867f06114a6e0ca925101bd4a660a282eea52f0854123524ba49613a294ad281229d4a4e373914ea523494406d528f8aae0f22946c78b108149e60e29278a50f1b8c9439248a4c319ec42285c1042e20648e6878524c2091a2f3d1cd048d17862f386b70bc14a2e0e284e8a513070c94252878fee1fec404881725054a16375914ea5071a7435c85e2a5031c8c3ca527f83a2482a93ec7610f2549ee376914ea4f349248e48194a4ef05f40ca520b8dda482a93ac0bd085949ce40b85e4a4e305ec0ca526f813602c2936c195239213a2935c5a50bc549a62df83ab085d499e35a914ea4cb1e5c41152638b4a08ea930c19f0611497e274925d8ffa208292dd1bb01c149663e2871ca4af1714124525581c246ec2f2525381c649463908736a49f1f543cf51e9a3d21a72926c1b502e5492e34e923f90121fda911d24922b34564070520ba416453a90ac37924171e543fe84e8a3cf1e843a051e5805604b40b7515b839e456c27451dd80aa015c0dd51d78e161d028ded1bd0329474e8ad9248a397037c2f191bb8e4a208a8d9c527247d46961dc84a2a34719e4412516d817a03828b3c1170c3a0a3a2aac1ed0aa9042e020810aa2bf0f6490a4bd3838a472a425c38723ad212628d915e908f00bc8ee48458dc6479a41ec363236520ee0e080da906f00cc5e9483583d2488a419c369241520c61b191e487430e1c1d0482b870e474a412c4d92375207e1c49166903b07848d140ed807603b23ffc03723491fce0f5916c84eb079c13a437d86c60df2123c369048d086e0f2821a88130e2c20447ef839a454a274c4d709d10ebe1c483ae876b0e241da42df86ce0b7a0ffc1e303fd07ee0f181fa83fb078c0fe41f983c607e2124c3690491090e1b48242880b0e2c20242e186ce0b82122c369048907c60f081f084f7079c13d427783ce09da1bcc36306f10dde1b1837686eb0d8c1ba439d870e0e723ccc037073511a61c6846887630e241d843b387120eca1dbc389076d11961c6846488cf0e3423344bb89b212ea25fc4d9097d10b626e842c8e4f1e6439341078f32041a3cbc7990f2d1dfe3cc877e8ed71e643b547258f321c920d1c7ff03451ce63ff87388f831ffc3e047cb8ffe1f2a3c5c7ff0fdd1c8e3ff8722801b1e2c006474f8f161d3a38dc78b0e351dd63c587748e171fcc38547e58fe61f923ebc7f30fad205e40f881c8f93207c3e44761903e1d82305c8330c151dde41987768fb720cc3ed4809907a20ea3f5c83d0fd51ef641e87bc8f0f20f43c3475f907a1d7a401c84710051c3e423870e8fd3211c3f447c5908e1f123c2c8470f091de64238778900f205c41547e3902e1f8a3c1c8170f051ece41887b28fc320dc3f04781906e1e023a2c8350e891c0e41a87028f9f20d43e746c190921b02402c84b0d81200e42286c08c17209430544f7900a13da3a2c80309ed1d0e40484f68e83201c27b41a38e86068a39ec74103451c9e3a281a28e1f1cf40d141078e4e041a006c70f00191c2e385800c8e071c0c0064735838a135c27487f7107a1cd40bd8193107619ec34d87f5108e1e141538306860b0d94182430786ca0c1a184c3650611)) (q (ReplayFast.packedGroup 6 0xc48af881d02ca0a9472853959d76380c72d8ec30062180c1528627272a20729fbc51f055e1f723bfcac70efe30f29e3c7030e8e07c28a6c48b2285375e28184168eff0bdc64b470b9aea1c2c1d3820b07de50141e684830efe375c6968d5b229a12046b2514d8a7a146c2b1880b101e1f3c4038ed91a7a4f5c6aa848d020218042344ed98a360a9c9fb4dd78e160e9c10583ef090650141e680512736120476c8ddd1bce14f428d856310161c141da848d08ea375a76cc051079a00bc0ae80770e2e1cb43f18ed902ba0dbc1b58e7b096a30b4768884727ae03fc7304ed9805e05749ff8ed927ae399c8c28e1a9b9b0ed427a8468953311a4545c7d50f51212628f87dd984220723bfc3cd1aea4fcc6a584811aea4fcc6e6815d005e3aec36c81b709461b2c1b7836b0cd23b0c28d8adb15162aac327813f109211749eb84971cb61f74153877f278e0b7a424cdcd02ba0dac7618aab06da2a641b88a690a3600bc75a81010c025024311884915de20b441487cf09a21c648b28ae700f6159c8a6846aa8130db41b5869306560d6c743540780622072a02c1b7035605ca76cc05100ee1c4c382853d27fe0ed42468ed8a807203403b5401946e275c2548a3ea7ff146c8af488f89ba03140d1488d81fe079c1b6836f00ee1c4c38b87030e5a2234447826f02494ff61128e3aa7f7089c71d53f982ba01da8c2c0ff05464612385d3f306da0dbc1b8800f0022004c0168045007e010c10485030a0a1534148870aa7ef180c31353f587c2057455c470b86da0dc41168da11ad236446be8d271ade1c2c1ec82a300a2105c40e84270e8e1c1440f470b9b4235a46c88d7d1b2e349c6b78d790712079c15180ff00a2024c40e870b0e994fce1b7837127e3155c0328208a7df00d4157815b23094fb62ba8668a7d7140c00c8208a7d316248db53e7811e4f9600c80aaa7c70dc41b585f727c303dc13553df8e9e07c29e6c16500ed38d62fd84509c4f10c48bd4e1f8a7a0eba6f5c05b079135d66f5836d06d64f346ba8e271c3e08c471a86b106b54f762f985b2a7b70db41b586af06b54f6607c808e9aeb4f3c6ba53d786da0dbc30ec1170c3a0a429eac03f074d4f366f58235045e4f329e9c37106d64f462fd826aa79f0db41b893b2a79b38d470f93cb86da0dc496d53c78c0603fc9e393c984f21db44138626a78f0bdc91cc1252472189a9e2c36d06d60d529e1c61305154f062ca822ca77f0f741cf53bd80724eee40e874d0f424ee61ed839ea76f2c24583832b162d4ed61b6836b06ad4ece04c8224a7630f842b35185824a461440e53af87b214f49d6c05107694eae01a93a9824a4e9e8c281f0a74b0f4429e9204a74700e49b753a18a960f229cfc609020a11a29cec15f02494e6e36586d90ce12f2e5e58a6f05ee2f8a9ccc6cb0db219b29cbc627272b201c3a553938d5a0d5a9c8c13302dd4e3e19e8830a71b0d9433d8802a7171bac9545021807200d4810538983a2073c50a52e38c364b8a9c3c67b0d394e160e08194a70714dc8bf532f96424e0c5eb8647265d4bce06292f2a7070d145905381828e05b2997c34b18b91a5e9978696a47f19e437281c525ca0d2491f537f87b648129bec0310a520ac49bdc07726f320340f853778dde18e433653758dee19b29b9d28106f905e60bc8194860f05ec33d8306a6e3073c5f842df8c9e04fc16f52df8696085c96f536f8a560e7a68bc4a91a2d4db68ab802b04fe0bb29b3c5bf0bc54d460e29350a3b7476c68e85a919f147fe23b84c89a232b9c8ff8d10822b04549b3536b895a296208ac4ad022912960a884a4a6d319e4925536799964d962548ab8822b129c56d4111822a04440dd536388da12721bcc1c9067a1b9c17c8378a5af1b9c33c92d6a6c3080412c532d827e4cb294ec327042e4a729afc57b04254d76149933505414d6e184914f26b31e1c3c75357a6260e7293dc58b04511d860e8927a8ebb085c19382390eba1d848e68793048e1adc8a7535585e6283a9a9c67f26354d460bd867f263b0c2498e8194940b07043718a04a37b0704391873923794d3e05e934d83824d2e8a592e4a69304b4098802a8e7b1cf406f5253a4a6063a9a3c04f03fd4d162c9822aa687047c0df8192a6830714972533f8cf21a7299ed31d03254cee01e808ea4b702ec92d8844a6731f243fd533785d2196c14751ad84de46b299ac10d05114cce0a884a2a663051c251523fa47e1a6a925c6e524954cbe91f84e8a637085c8f6931b06114cb632782dca6571fd427451e5a3ca05cc0b8813122a9479603f808322aa4792994c01b026d4c9e37181c1256d4c9639387cca64701a40705321a4b20382639c67b0cf231ca98fd29f03294c7639c8788a6371e1c3b352878b464a1a98cd16509ed4c5e2369188a62b05fc18353138ac64c468b2879ca5e30db4978530f867e3032986c55307914c2e3c5817d0cf2068c24884bca60f471c0ca52eb828a05ba974d1e910894b46975842c983b085418f4c198fd61fda606d14f032a301639c879497e302f406f4b15a5920e7a502c5a125dd09a65028c05089e30641348bf103a22c5230bc6170cc52c565028c05089e30649748b14980b4c2c5028c1d260e2fc437592d1088e30342df8c050b4a178c4118797250a0cfc58a530ba60e2fc40e18b14a5bb05ec96e52d19832) (ReplayFast.packedGroup 6 0x4b4602c91e78a7e157a8dfc5d906e20dac8a0c0ef04d53b769f18ea69da30db41b8858b1c913b3e0348ece9d7f03dc75f4ecf8ab63b3602c8ec983e6084a75fc37106d609aa6eecd270066362a6cbcd791bba365a75dc53d0ac13ad608081249d5f05949be4d7583e24b241ce40599aea083402c4e938be246d2745c0ff020237c49eb8e0a9d0f47541cf4e7b856207c2732c5f10af535863828d5b8f360e7a6a5c13302d534ee28185b48e170db41b783710433089c9f5822480b3086402c859b8b36147c28e8dfe8b373a8c2958e1080b308646ba859b0e1634ec02c8ea300724fcc75d81f10e9a1e841058d5b07a60e7a02ccd75043234ec2cd870b1ac20e1c01c81f10e9a1e8441b859b0e1634ec01c81f10e9245941b783712626352c02c820909f2140c2af85d90b61352e01c81f10e9a1e849f98d4b07a20e7a6b0cd75043239946b081f09ccb35d49f982191d2614f43a491650abe1d248b28d7527e60864749853d06de0dc42ec856307b2351402c82091cc313e428185b09cb70b4471e82c89c8b39041178e849ac300c46b04e3d86da0dbc6a8c10d052134ee6a88dff1c224fcc70183d10a7a0e1c1b783711c7a34cc02c8209274a202c40887050f420e7c0008d6f1a76381c72280371b6139161b7837100b20824282914103d20db401e812f00560a446f881e7013237bc2c187450c06121470d4e3d870e20dc732879c9aa3166c9cd870b04d134f607f81249843014403b4c15806a056c9bd47dd8a16192a385c293237e1c2c6f88df505260db41b5829b052a386c9c98dfa8e170a4c60a870b053a0a5c74087dd276a39aa3eec6ad1cd51c2e8df8e6706da0dac9e58e3b045e4e4c72a459b8e16166c14991bf0fba308470882a51cc1308614991bf27e630547018e171be2180c69e4c15852646fc15282b11ca11f766ff82a51cad166e9f9859b1d263a8c6ff853d041635141ec80310fb91b4e60a855e8b371c2c9f9859b0c0638f46108e031d7e1b4c1ef8ed118c63abc3a6841d0f4220aa369d3f31d7e4e543698d510b0237747224c219c7a396c6108e169ccb45949d24e5b9c7a180c6108d3d841634cc29e81e7070e4b447038ddd1bde160476787408b371c2c9f9859b1d76384476e803903e21d343d0839f07420f4c20e8da11ab63b244b2c03b01e2026c055459b870e4fcc4b28e031cb63afc0f0803927ae3ad430081f10e8e1d343a587a1100e20dc1d086292626166c3a2496587a234f44b28e17162b00e458a4965a7ae0f4429e838706da0dbc1b88c211c1618044b282090a0614141488021021a08b46d88def006e07942c091e7073d25961e8838706da0dbc1b880490032006c02c82911a66142c41b822d0f3637bc0f28964984300e41e88b15962a07c2385d3f306da0dbc3858e7b1d0e4c641498d3d1842006c02c82910c263aac7618d651c363b940198ecd03e1308698c82931a7a3a2c1b6836f06e208242828291021a03f41498e651b6247c46fa815b1841399601c8b15103934f69f98e571cb637c473280391a7a207298cc36d06e246fc6f88e652632140c11893fa9a7b3b341058d3ca6330db41b783710412006411893fca37f0db41b7837105160a24282801b04113b861b6836f1d564f0c72b4e8b86da0dbc7558dff1d4e395c11a861305160b047424e87a7e63a1c74983d91ac13a1e9f983d107be4c6273dc36d06de38447708edd1cc2184c14582c1046a3a2a385c70b1d4638f67088edd0416356c9f98ebb07a600e471e8ec9083a20ac3d1874f03e20a5c73d4e49813208b271ecddd0462392269dc5030a7646fc21383b28e171c2c69d8e869ac3082c6a24d3b9a76082c6b04d3ba72a34ec6a8c20b1aa134ee6ee820b046234ea369c039070e4c4c0f3836d0e861d3c40e829704621b4c9038e3ca72b0fe43695313a7e60dbc1b8853b0a7a082402c8d4a8da71b4c1b686dd06de0dc498985030b2e082400c8224a633082c6a5531386da0dc41188227041634ea743c70b1843082c699470ba7e60db41b5870b18423a4c7018ebf00720f7c7688eaf083a0e743d1874f103a0a4c14e83551d0d3b469f98ddd04623912610cc211bfe385c9688ed11c0d4b46019853d07b210749ab4ed18a7a0e240f38ddd1bde160476787410c1211dc7054ecf80660f643d0839e9d9b00cc1ec874d0f4220ac20e8ecc984314f41ec80311d9e30841b6836b103a0a4c14e83551d093b3e29e83d907124c4c41b4ecd8a7a0f6402887470e9a1d24382871922ca207c03b80750ac2071c05e85db25a137761b683710b2a0294116470b86da0dc47558ec31c363b941ef853d04623934989882b083a36ac767809b2781086638583a30431318e01882a51039259629e838912c908666ba870b0a2e14c429b853506e20dbc27c820900b20db427d801909fa006c1488049043125963828745103e160c2c08427082e3b3210cc36d06e208b49f982191aca35846a58d5b1a6634ec69e8581071214f41ea81e10c064c642b14219a7e61b640db84a304324e52446cc150ac108661eb86cb0db219a41b68371045a06dc0d5836f199625945d18c63186a12349ff8e111da23924730803108fa08640b68ddd02ba22329ffc3d707120db41b8822d0a7a158c40593ff1cce3b947268271281316043a253ffa7fe11d470553ff87ae14f42b188130e9e))) (q (q (ReplayFast.packedGroup 6 0x7c43a685f90f420e7c1638d3305aa04a407f812502aa166a094cdbf00b1049e295803906d636ec72a82b503e21d342fc87a1073e04a43208647031a049c19b83291965049e0938dba831b39546dd818d024f049c08084771cbd06360db836d0db20dac23b932f1cbe12841a1810103ea31ba094c1b706da1b641b5812908ee397c2508101031a2f640fac4ab0249063619b832917e618e413441298252394205fc2cf045a371c05f8def1ca902fe2958039070e01641b6836106e20dac3ff8de71d1e349407f81f10e8e1d343a785f9024e06340c58d3305b607dc5eb8b71068607d45f080bf09a21c9c5ed8801178f1bb427441f79a660c0c0fb8e4c8fff01641b6836f0ffe370c9e78db706062f1c6dfc2d51b7d1ffe301852b0072016407f87ff03e21d1c3b6827905aa39aa3ffc0ff0c0614ac01c87ff03e1371e6fd8d848fff1d1c3a6874b0eda17e4403827b0ffe0cdc3144d3f88d64f6c16693c48253057c0944bdf8a5600e40f8459b879a0f742798d3e845b08b46dd82bb1ccd09d634a846b00b2395c6c58dc704ea0b54737427584ea37d47424275806a0a8c07f87531d5601640fd93cf1c82166c0f887470eda085c13a459b8a4a166c75386ad27b91d4e294860303e209e43b6874683f72f7c3a381f109e213bc13c875303f52f7e8ae876d17bd380e0e18c0c8e8703dc05742718a564ef2116c2a50546379a0fac52b00720e1c0f181f5278d07de02c81e306da0dc41b5827106522dcc0fb81f50e861c0c2be8091045937ee11782351af24f2c6d34df5845e4f3c7204df185aa0bf26f7c22f279e38ea34ac46b1bfe1a546fa4db184f61dd43a14d558862026c26084149a670db41b7836b18472f1c5e4832916091a566f8805905aa35bc34a85230a4e385c70d8d331da237bc1b6836b18460c0c6fd86ad06b5308e1b6836f178e190461146959be21a546d88d33090a386c6aa84791c153556301805905aa04149e44d3386da0dac149829506aa37ea696d1d500ed1a566f8805905aa35bc07f803705321a54705815f024a1ca43b682790c0611dc70d4bdf83f613d413c4695853200dc07f805905aa182413c87730bf21e84092839f02aa056c1e68d3309e703c4767446b97be35bc6aa846b1c360b049f18dfb279e37bc1198e1688d72f7c2798d6f1aaa37fc235836d06de4e52235d3d71c16180414983870a1613f47248def0d2a385c7018e110c52209c3e7846b097246dc70385831a59380e34a8e1727ae3a2c6d8850b09fa382c3008293070e380c3148e118d263b0a701c827008239246f78d2d0b0649bc7034d2d80b2078c3a2853f1c2217cc2d846958a1639246f786951d1634b234ac50b1c9237bc34a8d2d9b620afc1198dfa8d2b142c9eb8e0b0c020a4c696882d0c521a4c34a4d2d8c0234b234ac36d06d61a541ad8dfa9aab0db41b78ee5051135161f4857a9a5b1f5c3d0846b231612e420e91b71c0d13ce5ef84f30a4e37fa279cbdf27ae0db41b78dff1c36184c148828b058603f47058db1006e147429184f109e601640f1836d06de184c148828b00360a4c7088d6f1c2e37d47688def273a1ca43e7846908d6122c25c93e91c0e024c381804f00a634cc701854b07da0f225efc26d17be14ac29485251b163b847558ea705823b447224bdfa7ae0db41b78bdf1a8a00e469680af1b3635a40808ea31b56184c1488d7f1aaa004c00d81f10e9a17e43d08125073e05540ad83cd011e349a751cd4517be34b40578d6927ae366c01c8ea29d9f00ec9f34e818026359601080aa9aab0db41b78293055e0a2c3098e809a5b2f7c69680f71ad134b602c931301b2351401c8d2d055e07c43a6874b0e32201c76793191aaa016401c80d9055e07c43a687191d9e03bc1b6836f1aca184c9cacee5052135569eb80ef1aaa4e4e3008626a633016401c80d9055e07c43a687191d9e36841088d26a62703dc6bf51bf8a963a72751c2bb237d39962968e649a8b2f7c6968ea31b16371c6a293d2a37f07c471ec601272d351606c826d1c7a00d402c8e6f03e21d3438c8ecf01de3512767c04f02b601c271ec29305763b825efc36d06de38f499a850b057e2f7c6c58e851c9208bc7204bdf86de0db499a829300722f7c9ef882e97bf0dbc1b69335052638f42ff914517be189c6d54bdf97be46fa761c4fd0a1616d2724c36d06e239225efc36f228a00e41b69335052638f42ff81f10e9a1e841cf8627079a01a40208133079e3b3c5ef8ec2a37f0dbc1b69335052638f427e8505228a00e40f8874d0f421b2c36c839f0cda46fa968c5a1239546fe1e6805903e6084c74ec5fb0af53a5e02780769a5b0db41b78e97007234b499a8293277534b674b8e9d1ad20e1c02c853f237e34b41ef88370f3a459490251bf8072016429f83db073e1e748b291bf0ac13a7674b80391d3a4eea8a0c01300364f62772c013004202b2767c0f11ac93a761b6836f06e20dac14982bb056a0a2414580210a16184c1168e4d1d1e08c41ab86b11dc93a5e136836d06de3a5c14993351dc20aec6e34e97a7ae3a741c68d8b00b214fc0f1836d06de0dc47678289266a0a2c07e80211b8e17fc2858035045a207472087470f9e1d1423585810b0612e475393e91d2d3b3e6c58ecf103a00d46e393cf057e3912767cd8b06e20dac3a491651d9e351496885d92281) (ReplayFast.packedGroup 6 0x147c27084e50072395c3a687a1073a10748e88dd49c6736e4914441b89c2139404d841a9b7315fc2c08dd51da236e269dce331a76372a914d22908ee376a914cdb31ada0014914928f8902372a914d22924e711846ea522980720e3428f81e11c1610741ce879b0e8a17fc3048dbd2452363c1188db8a453004c1478231046a36e41858dc4a3bf03dc22b51d389c6138430086031bb6386c6de51b78afe1d128c5c1cf23a53c060f2851928113b8e14683209b1f03dc8be4d2b9a56121c6c74edf820a18246d84ed587b64d5a765c021026d38ce71983d11ba13af608681369d4b4c441cf4e8f8906380273ec2b104d1398e27a86269caf0a4c40e4e5581f2114a725c53f0a7a1c0e6f692331c09118e38184630e8938ce27184e5079a0f7c1e2805b1a6138560e7924a9c17138c272853f0a7a36d49198dd09a770f841ea8d311a7637426f0c4e309ca14fc29e8e2f24663aca6d2d3250859357e27184e50a7e14f4425ce2b24663a52384c4e309ca38e49198ec48da3043414745ab89c613842728d0f1a0e0fec678453b84960822003c613021a0b0c1474005800e00142428de102be39f2230c4e109ca474222fc7050f9e11a423384f507f60eba048c0530a8a0eca003c00508be357c00380911d4a117c6af80331dc6149c26f84e108f23b542698e8f0c021a4c1cf8e0b0f3d117e6d2840781e202ba048c4df09ca36940488d5f01e20fc42294091800a120c003c15d1bc100160028ed508f2117c6f040059cae3b2c00280931c9607ac6d28091000e1c2470a8ea50a46107436885ab080e37840988e8f091a3af41c8934900b6357c42580aa880f001408d8e571d96024c7258da50da216ac0dc84e3035a13940b6848d00763af402d83c5011245f2002c6d1037206b40028de108be3b54203816c88bf385475280371caa1e8c39884e309c20e548ec84771cc646dc77144078b56138c272848d1d7a0fac70340059cae3b2c384857f1c2a3a9420e8e550f361e942038523071616ac23c8ed508c2117c2468e331d7a001401987451abe14ec746c05b23bd39563848e151d4a148c72b8ecb083a3a3c1cc4e15890611d476a86d10b5606e40d6816d091a3af469dc4e309ca462a384c7091dbe1b442d581b9035a38540b684770a663b5424686ab1d7a016c69d91de9c2b1214384cedf09be13847718f011d4a149c914847909a63b5434986b11c2a18047478e8d0072395415b87090f3d48a67718f011d4a149c27184e11bc248a4939839523b2398c07f91f11d1f3a3c1e78ebca4e73c04244522985763852780cedf090611d47808ed4a36f03fc1538124a317016c1f383c49e2306e40d6816e9c67139427185ab091a3af49198e3303c6395c765838b0da21c0c024804f078a02346af4f018da216ac0dc81ad0a6a05b424693d507ce3af2770c3f127a907d60fa87a2909703644254ed189c21394052859508353aae309828e9d1f138c27283cd07ba0f1402d8d5e8da31b443498e5f89be13842694ad389c22b4c1fd8ae095a7139456846d18b56137c2728ad31dbe1b447558ea508ea3b542468ebd07c6397c22946d195a616ac36886c909be2b2474786b30c724532747cac90b561abc7474eab9cae10747654ea7885e3a8e35b84e89c17201c3114ad389c213947058ecb1d462b8c56983fb15913a8e7058ecb0d561b2436b84e51d4619a475383fb15a13a9e27086c90dae19a45704ea38b563a3e36484df0dae19a48a64ced8c8229f21abc30b06ad048e9d381229827138c2708e1a96b70c2c1aa4acb840a145240ac3cd23e116ae27284e30b562b2c2708ad5157e0fec72b8eca8b573a2c7528e7d0d92137c36b84e109a61a4c2d586ab0d623b8c3358e8d055a304a2d5ce571d96137c27184e109ca3b7c2bf8523083a33bc6768da516b616ac40a80f70f42114c1e6839896b706e426f84e50bb21ba4228845716b648a2745c1b9035a120c0b74c138372138c0d6816f0266304a742c0c5257539be2588e678fc21e7272fc0f71b49395e27084e523a2369272ac485073e149c7714b5b89ca13848e88ecb16b60fec08d84e31caa2d3a5adc11b09c613945ad8e5582fa2f4a728c6eb0b7e0734726ce3b06f93926374924924ba1792722c6eb06ed38ee93987929c2307443768679067a4e3c6fdd2d50d3534ae6d28d2b0a3a37ec40887a11c220e7a70dc39523b1385e15d81f09b2b36549198d769c2300e46b94e0b89c213942c484129a57138c27283cd07be0f446958d951c0f016c1e24dfb8a3a138c27293a51b2a48cc6bb853f0ac60f341ef83c500b634aa606c1c10dc60d0c9658c0c9beb1a3c0c3831e9bdf0d0c19b8a8e9bcf01949474dc786a248626e1c6f50ce119ce37886729b7f146c3134dbb80a607f26dbc5f70b65350e6a182a5054e3bfa6a1cf0105763c4269fc54b078d34ce18592068ee71f5c3b94d2580120ed2637c30b04552f862c585b097b317dc2d84b718b2a10623ffc24b0451166e29f804f03f9129629e83d900a20eca167c6850d6509d629f9346845b14f41ec856283ef1f640fac7310249063633084a4825313ec27c8431078e006420b412780623bd205fc69508d609d469f80bf1b8e049c094829d0546370a094c1270a5600e40948dc303e203fc3a685f90f4204941cf8155079a0f742798d428253049c295803900b2)) (q (ReplayFast.packedGroup 6 0x6c04753e3a0023f941e88feea7bf00c477e4dbb8a8a36ea9cec113273920c60e1834310614f6e0be931f267d3cc67868f4f079e3d2a786c3dd07ae449a6a1cd431e1a0a8c798419986160b320cbc19703360662988d3412392066239ac6e50e690e66902931107314f2e68d8aeb0952344a9e4c30b06b530ce6438c3305ee2ada9e3ca0f04d20bd44eb53c584d24f0e62782f515d542661539008a027426480982a720d14f0604b80a8a77b00fc04753bb830a0d729dac5a319314ea62d185a519814e9e0c38320a74b1d442b04f219a863c829cec30d051d4e6e2568cdc9fef0fec7fb5397801e4f92826c2a7209935960208d64a72b4e5478b83cf1e314e561eb83dd21154c660089318a6ff1b1c36a863f0ae219aa9bdc02f1e2d4d96086828ca68f042409b4d659aca04da088c11108e54ce610082eea6670fb402d8d3e90574754415532f8ff6205c2ee532b9fa610747e753259ef210747be53198032023a989c10f05194c3e02d83c6a5eb0284114425784ae089a76fc38d1dbd3b5628e8ed48ea70a943a95185806a461260ac2af1829498619a9260a55b0734956473586621cd2824c547209134ae01a8d2a8d5b14cc356467386da19ca976c53f26fd223e1b4888ea5ab031497a52c183024b02965c1cd25cd4abe1a58710a417073c9054ec1829a3b02949c33f2511049e01c8126860f0cdc183528f83864a4a939c1d7238920de1c38836a41b1bcc90652298a4e4efa90ec6612665477e2a385490dbd37c614b8df0885f13a499c842ea3b30abc1598f20a3a7018c1e250498b0a14b428a4ed98a9e0f1a768c05f03753b0610182ee9d733ae415282a320913ae681582bb21d53ace971828e914307a41c885572381227e44f88a10a29395e0e181cd03922702723c1d103922b9a71bcbbf017628fa719c5bf017a1e543c987230f96205c95780e09c63173428a4e2f838a1bb4987483d8dda20f2716c5a30dc6178a715c0bd0b7e10ba714c0990455388e37786689bc319043374d9582fa348a6bbc1c50325348e0e281949993070c97647f385ee2b9a35ec60304f10ebe24083ae8c0f1f3c2344605891a4e7a1d7c55b075e35da2d5cea526fd135625e86bd0e1d0ebe2d5820b08ee365420d83a90ab60fdc3f983d50a3a00dc1cf879d22ca1e6c3e7870509be138c0ae8d59091a040466481cb15a613540ae84a90aba356469183af08d216fc37486050c0e200c9954d95823606b40dc816d08360ea42ad83f707aa1b2426f84e30dae2acc55a867126c91fce20d83d5075206e427181ad0ab6365408d87f31a920fdc0b6815d1566123423b8ea08fe7365427184e11c463a8430884731c0203f428f80350fe637849d44e239b2a38043f98de10a3e388608093aa9bc3057c7394d958ab635de2428d3a9a73184c3254d2b855e07c2631c30b06b916ae2d58c631a5638aa631cd390a3a106c1ea839f0f3a45942d5841b07aa2b4c26f84e50aba176422845ab88360f5427184e10ab616ac715851d18c60e548ec8e231a720e7c3cf880708f234ec76c84771c7134e601c8dec9a4b00041cf4c639c6235dc20d848d0b5638ac28e83a90ab60fdc69c8e2f07aa2b4c26f84e501e2318c22b85d91a4a202c2ae4c6388360ea42ad85ab07ee03c4715851d07aa2b4c26f84e507321e748b28e328b5734e4717841b0d921b5c2ad84810cd211d463185aa9a7311846bb4d2b88360f5436484e30dae156c2408669199611d4631c48d1c611fce1578e7308360f5415182af0d92138c36b855b1ca619c46098e79091a0fc4665441b88361c0e27184e50e05106e28f84e309c2156c8e98d3b08363ae41ca91d908fe11f46f0870910960a949de441b9b2a3b4469c80310a3e0784569838d1a561c243008c631c5a106c3a28e46883715f420d87f31d65318e69587090c020e348e9855b1a76365428f81e11da234e456984e309c213949198e3727d238bc72b87450afa160c71080990456318c3a687a1106e120c4254c639da234e4018851f03e2318c15b8de1061638a272bced11a7200c428f8e478e8e395c0f84d2ba3a6156c6ca8d3b09c613946958e3724663b041188e4701ee487271bc55b23a634ec6ca80411c6e08c46c78e209097138c272884a9c53138c2728e28a3a73b4469c83e11c4a464628f82af27de002460a4ed19baa3b42446c88d03e11ab635685ae9bab0fac6ea47f38b061fcc7234e17806a385a6f2c03b013246426afc10127392b4e2ad853f0a7a2b4c69d8e251abe12143844de189c613946f04d5f9abe0ac46f2514d8c720d7a744c035024938a674492331c51357e2ad8ad31bca34ec27793bd0906357a72ec08d02e5378672e92331c452b4e0dc81ad023605bc29e853f1c4a057c36b855b0d9219c426f84e315b61384272914d15a637848e88d949d73138c2728e3124663ae2768c20b1c5934e627184e51a9e48cc69c4e578562389627184e51cea48cc7124d9589c613946ca4e4b803202c2705d15d0e25379627184e51c95349622f87051a49375627184e51c0d36e638d87ac9adb013c9bd4d2b9a7636e46954d3b9ada34ec6f28db989be13942fb91de9a7735b493980051a7636cc0f08db91baa37a48e980051c16147c1c584f722ca35b407b80051b66147c70584df09ca38ce22b85d90ab937566d98d6d000a34ec719928f1a76) (q (ReplayFast.packedGroup 6 0x1e34184819b250953663e58768875f0ebc00252a38dd64a8c1bb4e218a563882a6bc3fb0b7e1b8c2d086790bba20843c587cb097e067c21654d5820203fc87254b78dd21b9465853bf805e4efaa59c5eb296d432629594b298e3166486449df8d0a31c236ec1c713bd11be32c846e8bd317a436e42818cb60a02a11c6572845505632c9414a57f171495f42578b1e095a914c03324514f9e33093e688c70e34231530b89b24c2a6d2c4dd1b4936c60f38db0a9a7191c1684ed9886e3b62a68c413014d5336a658fd89f473e8c1188f78a9975334a6554cf8b1a104aa66c233046a3dc2a65cf7704623e82a64c05b1db1531e2a385d6a98b0ee490e4d758a5600e46ba525f8dd2497aa5dd4bb2955530e13e85c8a65f1ba499784e8a19b08c486654c18a3e0f64028843aa94f153c21b85d696c3529c5b054bfa9764a12a5ecef107be3f02a5dd26529353bb61178eeca97307641a99216a96f14d4a1351d780a6475a82ac04f00a24152a5ac51f227552ce291851d213d52c628f85250a5644b2a57c0332365527630091b2a92f42cc11890a68c53180431454939dda08c47755453809e10ea8b8c04f0a4a10ee018917103e102ce21d80b2a87b45540b94f9180a2013c7c850bd80a2013c85e5351806e46ca98ec0351e0d445e29281f0a193148c0ba4b6196c22cda71dd0c9046241d2322c6450a71352ea499116810f1b1c36a949f010d329e3758e3b25112d861998c56810f2d84043943698e30d4418f4b61a93a352c1a8832304ba098c5b084cf222e0d441918c71172e329c59d935118b531c66528c57166e2e540be867f042e4c725b0c25d04ce098c26786d5292e1e5439c878d292649fc3c28b61199206540be8c709a97352ca1e5117a22e514aa4ec44b2939314e1998c5296570cfc1938b2a8163005401180b0a93b099c13184d1293216e436a9493292e1e543fe8bc7293952b610b8e84a87b1b3c363943ca93b527467d85a51a3535de0be8d76a9571bac1be54a989460452a2dc33f06e9497692e85e0a6ff312417b8ae49a9703e407d826704ba16142d8852d26fe352c109537f84ba099c2c285b12892110c223937f28b6098ca4ccaab27e632aaa2dc0f901f65264133825d04c616142d8937f0a5a084ca548d4ba8b6352aa54c599292616e436a949d292d529e19f83271651177e37585dea94b057481a54a38c7619aaa50c53f1091527e31d866ca8331bac2ef929da4ca4a125b0cb2916c24a7457e4acba85a05449f394191595525ea499497293e371c90d8761250a346aa4fd48d0fe60cfc3b0549d8f2a1e4c3fe8817178e346ca4dc6eb0bc5525e1ba837d0dd6525aa4cc26704ba16142d884472891525e19f8b6aa92b0e441c783f6a927445c0e481c314a9524608b8488a91f19e40be84bca91b2c7417b8a588fe71fcc6255467a8ce22aa596d48d06560d0c596548d96de0ca463e4c5195de0bdc628548b8a6634e2a44c28d0a224552a43c1af036a029c8aa54858b1a10cc209526d839e49b2a41c05303fd52062d09386a8ff0cbc1988b3ca1eb43c487c841d21e951f605e80bb176151ee1a48c7693bf07240df89dea8f340d486982a320e551de1348a1905f2275aa3ac2f317014d5650c935504d1516e0a2945aa88b09f4a22831c941f28644eb82f7141d51ce372842e87830f0403354258daa50947184bb789522edaa38c155280151be00a8023015551b61dd8066a8d7069c177546987a23aeaa33c95305ee2492a32c5a12495518e80c82a720dd5186309828ca8bf0a94818545d8192019a627cc4f195d516e0308096a22f07440e281cb14993d067a083db07c23cf27a0d11707ba3d02a2cd21d0229515e2989428a8ab153c1e1544989f25122688ca6d149a0d245564115822a3442a0bd41d282d0c96192833b067a2cbaa29caa7037e2cdaa28c6eb19b94c460e293108dbb14b4a1446db8dba1b3c36d86c723be50a4a24c4fb0bad025e36e86cf0db61b1ca244095812e02540dd544f86b60b1aa26c58f0451512e05081baa89315441045447811a50da6e3c27d1b8e51160d782ec9c97003c72552df83d607b44a293a71251454696f9151270d510e00c83c6a883163c113543f8b461694603543d8c8e1acaa1dc7cb0f2950e600e83c6a86f04cc0b854358a0a142c2eb543385f209a297ac31b25ea0c72237c46f094150c632093749dbf079c76f542f808204daa16c1e903da0baa9c6d38d0cf60cdc41c869aa8570c1c19b817b267950a62a3857aa84f16142d8542587725052718c5d11c611dde2bc8668850b0a1418e42bd8f221ddc15e428184020a02a11c20127cd5086099826885030a04175541f894212740a783c6a83b0e541c8849ca83715e4338541985020bb2a0bc5b709455056237849ca82707144ef5411813a08a29a8c21726a14b069609305a60a4b5294fc67902fa1a6c94f8192a81f0c2c113540d84fa464aa05c6c70daa19a2915d22b09d13c866dc80749a87350c7905409869a0a4416653ff854e0aec836539ba736346a627c2f7189d0bc60d782f0a4e3071490ac33324e1404e37692149d733ae48095379829e0822038d37900e1466601c9198a7fb0b34141835aa7f704240a953f3895a32221d1c3a30c9214e27e2cfcb1f8210747e253ef883a0e829f5c80b22ba36ea9f4c0391fc94f9e0a882eea7cb) (ReplayFast.packedGroup 6 0x11144a0893d004a005c22780ab1fbe0fec26589468bbb409c4738a0510c2177422389408bbb409c4738a0510c216842e086e307260e549468947256624aca408841107e1f2c40b92bf0bba112c1ea8938a04f0974935429da04e0a728acd15909d156fe2df925ea687073c92f52a182760d9c9509342aabf1b8caaf55bda4a236529c3c5a3270d56ce0d28382a92b26c437489b8a5f7168c7e5526b84b649aa776cef31dda3baa7efc38f07220e4c7f48fdf08920f3c49c49538f761efc3e287fb1d4610b24a1c27d0591224e1ca84ad094e254c4499585128549ae12f95ad08aa24f4ad68941129e16fc43092fb292a56cc410926aab6702f439180dea92b070445e52fb817a1b8c4a989570af2525445e8069038256cc07092fb128d56ee1c883952b73051c24f55b78caa5072adac72301b956ce266918b129556b62ea95acab634acc4a355af817a488e0e79222ab5b0e441c980d5087956ae10b95a9a6e24b0c742517981aa45e2ad3c25f045153de2ba94f6ab4b168492f419983320b42992d3251f05424e0a3816ea08f424c88182af208d568e35386a30dbd568631f866eab3f1114987559d8aa619846f5559b838a48aaaccc1c524953df67be80391fbd565e2a986551bd510162138404a993172ca6445878b0a161c36f55958cae4dda3eec4fb0fb9563608b918897a32f44ac682f705ea2fbaac9c2af162952c636a86c70ce14326a5890c92122146484755918c5a18dc28a558f8df25552ac6ca7905e62aa2615c14b09410b3e37982ce97a32f4454482f91855562e11482252b13164c18e5587881e165a58ac52b162956160a38655094130660be8c18ab07169492f55818fd2067c25e4ea7817a3a9a13cc603053609e2abfc16518414f3602793ccaafb1214814557b8aae464c10453d9803200449ec445388a6099c228557988624d122cac0a50b2a08a2abbc09f086a1052870c50509fa15ea262c4c526b504a60948431074e003c0088dd7078d40ce21883c6a04f0a9415b82bb204d0a7614e82a3056a438214ed03f053a40ca72ec1d7028a3972abac657253153860e6833f29c145ce2e0917323d955ce17b94baa8ff05ec19b8194a76f1be4a944c19838a478c60c84bc864b4edc192947f164155c6020926ea5ef138c97b556fa5c60a42ab6c2a104d14b4637192d0a47318040809238aad7126c1e5549b861a0a42627c5a52935038e6278aea81bb03740ce80e2aad30d9c09d8726aacf06bc18e55658dce05f47015563817a4e2a990c0bd264238aaab0c4e9183212faaafc5a329b90a163448284a9031b8ca40555d8b5208eaaadc347250d556692e9248a897089404e944aaaaf18ec33755558cae19c249dc1c1258d226e49e893b0055226644d88990055554ea198ac6aa270414a8955518b121062aa7ca9f184e0bd45f2554d8ad615c428a53fba7f606eaaa5c50f0a0216d2aa4cf83045e3eb2aa3c5090a0215eaaa2c341064e31aaaa1c5a50b5234822d6c50d09fe16b2aa0c4f90791539e28184fb0af54f3e0f594e69f4715dc6e14edd84fe0ba2720c08d02e137fe7d18fe49b1737fc6c593cf1c8208c476e553f88624ccaa9ec53f0ac11db60e481cd13a509e629f82d50ac6202c8ae876d03fe002413c51d783c6475aa9dc4e309ca0f94a965539891a4ebaa9bc52d0be616baa7cc6e70b4653e4951553581761cf2a99c655093954c632b85fb0ce154be31e862f0a2954b62a583c2aa2f00eca8b469990861a6298fd31f0d3554ae0c3868f063954a60ea83829087210c3cb914eaa4f152c6f5537fa6fe32a2208c46d282a4d8c24f86cd0cba06bc2db851508221322a92c1b109914ace0c392b28c33085c30c551988f23b1a343c6870d161452a8ac5272a31160e257951508c9024e26e84d90126160c204552384ce02baa7bc6f529ed3b5e3f1880e9bc73b5c23c8de2a31f463c204552181364aaaa8fc2bb280d547623c8d9caa37493c1cf5519873e493c232c60109b2136c2325517813600aa1d0c4d909b618041d0924f08c954563e787de8f531f8c3d4440389ba13642bf84029c3f137426d8e1e88cf136426d810108cd544e304827880fb01f4907501383a2404aa88c62d0c6e38c2a87c36f0cae1b7a5b8c0a516e14d160329344a27f44fc10453458aae0f1a75ccd4307ae3ae299ec31326894b76971828a9e5f3cbc1e78f2c8c3305ec99e92dc8c2b186430a86deaa1b14d41d3550b837e07044e755098c1e183436f550783820d2c0ca55058d0a0c82a81c1cd2a030d048a754ff8382472a92bc0c524ad53f6296857aa9f7194c3288514a3731bac3f791bb237153e635c8698906717044195373839a4dca92ac1cd017a1bac2df9254a9ef195433454f58aea370a9b9d37301c153c62b494f0a9e7103421e54f18ade470284ccf55054e3dca82dd09920b553be3168e2280f71954251407980f6000403c54ed87865154a75c5530dbd53a60628764a9cf07a412c43c5839a52fa02fc05f078953960e6914ea6bf07343758e33229d1d962e085e30eca0922091c03502454a560f485090a024d7a06dc1cd252a036aa1cc5092871538e2df94bea9c34a5407154df8b7e4a8aa44c1ed02820514a4454dd83820d2c9ed54db867a1b9c6fd8378a6b71644209419b864e085c37585c10336091c0ce819f26b5066e3b391cd0f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb4486833b245510a60e2817d085217743bc93b70922265a214c3fb038a05f437684e90fea1fa426a87c50851135637681c5071e0e544cb86390912046c099922b067613523bcd0270bba4edc4804429897e12ec35c848d0851124e2888029003e13fc012850d0a0e005c44f889907f6124444490270dda13a4ab087f50d721f143f48429091a12ea248c3fb06d24b542e280c50f8e36943f5849109750b760e2817d09b20e3c1ca84a9132e25b431c848902360b7481388f325aa0314aca87cd2ad2248216ec1c502fa1bb419f922a831b0af41c88393072a0634a0e849f2b6e56ec32686c50d9a1b5409c81af034e06d4264843d28ce1e2c16e877d0ef21e3445589a31316235c0df817d111e24048138831137e13444bd89b107f6124a492c3fb23451e2e1c883952b6e063449244938ffa1e2c49542bd871e0e542498293057a56dcadd885924d6144427f838f072a192c244499d8cae19b2489c393072a48bc487892f25662642487c1c302fa064a485c6790dce1a6a1acc393072a4acc1ac45ed8a2213fc2868507113e26444cc867929b50af624982930646144401484ff0a1a141c1c98395057a17b4146828f2566242c4cb889f2b2a195c48792eb03aa0d7a487c991118e05f408d84850cda4dd4370959b1325242e1c8890f090a242c4898fc3055e3d8a485c395091a242c7bf8395055e3d9a487c395121e26742468ffe933b0e447f8490f8722243c48982b11f85244e1c88f7a921f0e54246890b05623dfa485c3951f8d17b62498391072a244c48585ed090a2674158890e933b0e441ca90ed091a43aa489c493132e143428382bd09fe144444f8913090a3ef47d882b11ee5245e07c872e922748c44908367118e0c8c91081710c3e1abc4cc89131326132c0eb899102de136433c817d0272245c81388f301f221b40e09534922f070c373931e9227488414984e70d5e559a485c391072a242c2f682af121f435c24690d88bdb0e441ca906b091a41a215ec4930526144427f815510b2488430f86af0c9617b425584a90526055442c82bd2b86242e1c88395205a123481542bd8526055442c92210a2213fc357864b0c3e00a41c98395051a0a3c959830f057a047c46588db119e19e426f86f729b6242ca8742bd872a0e4c288829300520a3c959815510b2488427f86af0c960a3432b861f06460af4467899d136a25840df929f29ea1b8c4d542bd8526055442c92210a2213fc357864b00520a3432b861f0dee19c415e857912cd0af637b8511052600a4146828f061e137ca87832312160de417c82bc921716e437b850d0a0e409ca9885d7088e10fc43188bf12c623ac445c0bb264d21660148017026d17b62498293064614440148393072a2164146828f06de195caca92b3061e26644c8867929b6177437c9555118e047c0df929f0dc61b944ca899309be17b242cc493071e216483390d521ce0abcabe48598926231c0aa82930052005c1c8811f026e409481582f905ea0f3c2ee892112ba1be42bc95548927222c874849309aa0afc7de888b21d2124c26a82bf071e21647da48df8d6254da42cc3911f6e149cae086010c4e46cc41380030c0d13560148017026e56ec4884493864614440148025002e0e4c1ca90e5057e3af445b828d051e522495989130926129c13489170cae4dd2249c8df02fa136c08d890b26b2022442c81c1121e064c39984930e1e124426a48df86c60da481388de89ab0e441ca8fea89271fa426d848d092613529acc17d246e46bc48b85dd0dda566a872d35921ca0e44ae0848d20d243ac01c949cab830e5458a906aa6b343941c88fb7879e3eda872c38f07220e54872848d21c543a644592209c434d64183488b8a2200a427f86af090a570432590e9051a0a3c18595b712220e44445848d2b8a3decadb8911091a0e447e18f6302be3882ae2c38f07223f72445c657072a222c7bf890b29ea13fc28683951f5216bc1188ffc911756dc48884a70956245c44584ed25d5570616090e9871e3ed487495c1079e571458a900aab8b04047b983cf0a5647c4ae1c15f1f6157061c88fb6a1d30e3c1c8839521ca41ac874902d21b20f3cac955b18cae0baaad4c13309114a460cb81c12521527e00687b90811519e1c19466921f02f4a4f890f2b5a237aab3c393072a134c959835ca93f02ec06288590886243aa41d0270451520639192caa60b09f417582e90d9a559a935c6af0911460e268835e92af195c7d1494b8b8216fc4a3c8ef2b5a25aa415c82b00ed250636686c30cd924e6377949e91cf1514a4148bd804a005c05648938cd6218636686b28bbb460c4a5889310c200a400f8025002e24e4221889b0bba255c45e84cf128d22f68c189411296409c47383fb25aa1f1c3e287eb0fea22f4495c8250d6a4a2a430d02704d6007c00b8029004a226c8c1894b10c225042208893127121868c1894b10c2073c81388e707260e5497395a90e3a085c3e2892b25aa56c28c1c5dd09a2255a8a5c1cf01bd123e24784bc929f073c8a584e8927b170492f45dd8bba22f224ac805091e12548c184bc8bbb17744a581c50dca1a4c1c9839509d2134c3fb92b3238e51fc49545dd927a409c4738393072a177419b892b256649ac4a08445129e28142238860a4d7251c49e902711ce3f7e1fd93052345177649e85dd129e) (ReplayFast.packedGroup 6 0x231422284d1100a0c8c46580d908aa56b446d88d3116617048f5437983ce0304286838f07220af42688379092612347ee841d07b63fbca9b8fec89270e3c1c883951fd60f3c7f0437992b6259cad6844511d628144b141e7899603041c78391057a0fec4af84d10756079c7ee841d07b63fbc2f88fec81870e441c980c3088a11242658379092612ac451889d07560fec7f44493818611241bc84cb088a257c1ac895a8187030c26884cb0b5a0de424984ab12be259c4b188bf0b4220e41fd895b2b5a111c4758a0510c5124e4548885115e228c2d0883907f62274ad684471112281442743798052007c012801712b212ac44c40c3889610fc061813d09a2132c2d6837912fe230c4bc88672a1625c44b586e30cf205f44a580bd091e10a61b18369204e23ba1bcc379118a2624249898e86f30de4438887911020e161fd85a110710de60f3835987f60af61c88393072a3fa42468ff283cf232c4d384b91341030e21f889d003e005c0148025113222a41c984d1099622bc2d688a30b423fda060c2bd0182030a082c5bf265d030eadb897a81830e4415e941d0daa0e4c1ca849f036a10f40d786cd09921e2c1b381392b7656dc0c68385071e030c082949506b222ac0df89b11346262c94583fb0fea3df43f480c0820b0af41ac84d1057a0634061810507220e5424f81390f1656dc0f3842906f112e65028c0d204e23da249c86b140a303481388f0885306fc1b38385071e0e4c1fd8f7d01821fb43e492f3137e24044dc928d0686409a082d5bb2b6e22aa061c391057a507436a8393072a127c0da843d035e1b34264878b06ce04e4add95b7031a0d64061844f0852228c44e884f03820412214c2bd07220e5424f80c3089e06341ac878b06ce04e4adb81bf03ce04141bcc391072a127c0d78393283a1b3426495b7134504161c7839307f63df408241e78722507436a8393072a127c0da843d2b6e262a082c17d09b20e1406087f10e4e02f443e40c3831a0af41ac8391283a1b541c98395093e06d421e81af0d9a13243c58367027256ecadb8385071e22ac0df89b11346262c1fd8f7d01821fb43f487c90fea4bcc27489010dda409a060c17d03ce209425d86b9020a4e7c6d287d90182030c0064359ab6e235a15ec997031a0af41bc899906460d644c984cb118e25b44c884b902fa26041fd928d234626543f8844f0e764e144364359831a0af41bc851109fe14341c78507072a10a41ac8641091204cc44f866f095a15e44ae43598bba07444cc832304da24441ac899109260a6c153938f0f2a231c39c8d76892726444cc85ed1c2248c4179892088530de44cc83230a2213fc28685070852227c0e5849310b22444910861f118e072c3728393072a047c94f899125661cd4497449386e6409c4798323071e0e541a68641125e231c244811b0c3110a61bc838f072a10a43e38910885309b4918892113321b941918393072a09bc49792b31322231c0be923f054e566a1bcc323071e0e4c1ca86af0d6213442678489118e264c4c8896d023607140be932524561bb42ee835312220a9414b8fcc857b265c463818d07220e4c15e85dd06f2266426884cf132626444b682dd0dda2604249927f10da0cec0658911010e10f21bcc26d0a2213fc286850706860c1c4888429124248c444f811f06f2301448944298dce0d0c1c9839504de0bcc497883125661e543c789910e72202433c890f054e1a6a183c64105910af646383730df20af44cc84292b660c1a214c8c70dca1b8c4c9842913290c1e4638373057a266481388f3031a09b4012850d04520d2c18c94cb22a224ba15ec4d1099e264c4c882dd09a906360c68307057a231a39fc6f907050af615e8307100a1fac39f4875835e05ba3f5c38f072a233c25488d7110a4edc3f585dd11b618e42448133067222da41cc39107260e5441c480587220e4c1ca84d10996230c46588db100a221425588bf089210fc46985ad118a16841fd8839a26e1234899480591b61cfc46b87eb871e0e549db85dd067a22dc3e3c6412b511df63fe928a8927133c4c8817d071e0e4c9368bd30236488432386ab12220ad4992442986960e3c1c88fd11f9e11241e7895c860f063415e8393060e124c26884cb12da26644c88429097226041fd8fd2897356b4223844511e621b4502899488530d0c8f785dc860f06341c983950852124c4c98991038a4acc267892f133219ec18386e5066e50ac3c2811b1072488430f869a89270af439f80250a1a0e54249848d1efe0cfc117902704523ea2249c0250a1a0e447bd822f067e520c7d24429831a0af426c817d0852124c4d88993130a12e49db85dd067e1cfa25cd5ad11f60da4453813d095606fc4b084432a6a21d2249c4290972063415e84930ef30cfc93f473f87220e547e8848d1fa912461b1930b0921124e81385dd09aa12a425384931156075490b84d289274edc444889d112e110c2498441260222a226ac5dd204e144427f850d0a0e265c4798981276e227c256895d088621b422093011329124e43e93b7109d12463ca928e891f13640d1873f100a1fac247442982fa12e40c682bd09a60b744d8899312ea10a481385dd11f64edc45381bf092110a61fd833f07220e4c1ca911d091a448216ec17d071e0e540e282dd092610a44bd8639276e12242ee811b0266)) (q (ReplayFast.packedGroup 6 0x1f2c95f40b58326097405a430783da0c1a429c853065a0d1445c4853920e0ccc45a484f909e241c19a891a909f0d1c196893680f7051c03d48398c7219ba3d5d019053241ba1bcc55b042502d60c98379016a097c22b4781864649fa3b8d50506a91d5637395028e1f02f49b946bd8b7e52ea2efc5df24ca3912350c1cd0dd61c3a34fc327067e22e22dcc1eb0b590ff60e694aa816b064c1fe825f0169113e0e694e2816b0974287850128de16c42688379016a096c22740b586f207ac2d2825b0d3e3eb47c1822f016a2634ab18954816b0de405a893f0b7e02f499388ba816b4bf40e680b5297e16e49e7469f90d2217c43f85bf06824a94428444f90ee261c4a689bb017a4bf21fec19304ba064c1fe825f06f211521fec86507fa230422784d112f9113e0c9837912d216fc05e932687fb11244bb437981aa17549e7419387fa064c1bc93e087fb064c1bc826b0d3e23e447688fd0b4a143c28085b1002a111c22580f9287223a41d38f0d1df90de61bc819311ca0ff42fb88ed089e1404011850f03d6005422485fb088a23a41d39439082e37fc99293e3083a08c47d3469f86f2064c93f88e4889f0de40c988e528de113c1fe43798326239419383410672238c48184f711b909be2bc821283271af4470837903da008c0f4801504c6064c0548f8d1f7e0b547d9419384c607a413288fd0d7a23840c9888703da1404011850f002a09bc17a88dd06a6240c2d780a90b463e6416a8fba84df098c13286bd11c21a7c47181ed0eaa237413786a120c51d5613288fd04c61404011850f002a0d4c48185af01524bea35ec1ed03d256c447f419383da07a40c9922511c1064e1bc81930d3e238c35e88dd241a240c458867b02f6098c42995070e7221048fc87808d7b23fc9db869f11c609bc0f68023002a099413186a101523dca350c19303da008c28780150d420abc3aa86bd0d5a02a47de475583da008c0f58231203e4aac7ce46bd83da008c81892ab1f751a860f6850f03d6437c86086ad046243720c9c19306f31a7c47183331161064e45888ff06f2240c30f81ed0d4223740c982bb054e0acc831419386f2240c26888f9038a187c35088dd0d3e238c0bd81e903261ccc3c286bd2aea23848d684cf11e91af634f88e3004e005444381370ea91a860f6835305910de634f88e311fe1a8444381bf0ee2046c1bc873910821af43c0c26511f91dc630f869f11c61d560f681e92b620b3447088dd05ea09bc08f90248d4323fc349861f0d411af637193868d434edc34f835d03da04cc166469f83da07ac34f834d06b11a7e0f681eb06b223741a7890303da23b4058954b0b523f2c7dd82971f05170e0c3878089ef07b40f583510b910ff693f88f8870f173c12c42778d421ad434f417f8d9a1b141a695b306390586243847d2271056630183d30a8a149c0198387009e078c14d82d511ce1d5c3aa91610f561c643d0877109ee02446108075073a1af413b85c307fa02f40b0815902fe3692418c0170c721b34a788e22903307442df8726900b567494c47eb8a7e147c2b143778dce37ec1bb47c7867a2d623c5c1c50386070450b478183da07ac34783208e6b395c1ba47278dd63932387ce3329551b06293839e8d37073c97746198dea4fb22f6c6f50aee19aa27fc5c109fd177637794a28b5b524c77e45118f021d22286c5791bc1141e37b941a89ff07cc12444d58cae0bba25cc1d50de60d3c1c14495869e09aa249c17d091f0cfc701444da00a3fe47f34429839252aa1cad16f04590e4e41386288723402480f82a520450e3e1048212870b07cc92b4379866e48b21acc31906360694361838285bb15dc10942bd890a19b20f3c3432ac9005e45e8016833b1bcca94418d890a19ba065c45108b6030e065843c818315e43374017802e03040ce84ff0a1a16c406080170bee0672014d1c72a0d00961d592be803f1bac2f240178186030426d848b031a09b4014801f004a0e3c00b839512ea12a4253897b11322564918891f0c9e079c31c84cf118612244b881c5023605f4337855b0aea25e44a58e4910ce110c4b582dd06461ba491541e792ea0e3c1c8897f0dca079c4bc857507ee1104226806912d6219c05e81cf22b1079e4ba897f0dca09b4918891f1296134c1c78393072a4acc49688c304de4e34486861f2b51030e06080c3089213442d6819d0852134406080c3089216b40ce897f0896219c4bc894b0dc6132c4b8867903ce136c46181c102fa4c2c24a41e7817a02ec4a3419d871e0e441ca819d057a13547f0419d87220e547fe848d1fdd030e06080c3031a079c268826d12b2136c26588c312f625c44bf923102fa19e448f83670c9e0de4433844f088e25e44b5894b0dc60eac40186c10e661f2493492bf033a0d621bcc13f06ce19e40be81c106f225acad6844511de25e42e080bb0dc6123a1bcc1c1027e0d9c0be84db017a0eac393870f0f9a1ccc95f835991de409c1a1819483cf03040f383590186063426884cb0b5a0de4223849312be259c4b1838512b5124e1c7839109720af424984d5891a3f7215ec41d057912e61c884b9079e3fba25cc38f07220e54895848d224d0de626d826d10f2115444088712b5a1b8c33c887d10aa48c41b485c110b6193c401881910890d66222844f10d6132c1ac887083cf03040f384cb06f2) (q (ReplayFast.packedGroup 6 0x4840e792e101690c66200811d02421ba405880b510d221fc18c885f069e214442e82171d0a1df43b4454388da127a200c11d0242100424ac0b510a24d043fd88171089100609081cf023a1ba405a85a325dd0c663c081218632047409088d90dc602c419180b524c2168c42288b91036170c404933f11910c6605a8401023a0484058832306320d3c46688b9030213344644319816a0c6408e44018242214218cc5d90631048608e8121080221a4439885d02f602d4058832324c2085c43f8e850ece1e1c184867f099a21ba200c121023a0704477811d024202d449d84d11261048608e81210802070405a85c30bb24b9c38e87c5092a26344d292d512f9125605880b5047a1252200c5d9016202d411e849510fd048608e85c3016a170444586e301620c8c05a886f0cf2168c974411d816a047405d86b511ee02c419189130802048448088ba8243073c0588323016a048497387210ff61e4c9a0876112aa24a434292de880302d40588323126223342e181c125ce266c38f817d260d04860e780b1064602d4ade92e6823b1ad447b80b1064602d41b4885110d22134439885d038a137406285c50b8621bc0be88f9069e0d3443f885726821b949b4867928e648fc3fa86592b36169c2ce88030c4222242008121023a150c8eb48f981620c8c48646b591f223dc0588323016a21444348873038a05ec10b8e850ed21d9c3fe878725a61ad427448f991ee02d447c8983119a085c0e08e85123f4b0c97348f9816a02ec47c80b10646099448f8901127d247ead580b49227099447c491190e6243693f885e920712a48d048f991f223423c0c781016123e605a8877017623dc4d4898701620c8c9a789bb11f22534480c6ed255123e605880b5069e56ac49948f791ee23e447fc9bb10ee234447f8933038202d405d80df0e3e471ca3f48ff838202d42e1899f02fa541c47ed25125cd23e647b887711a207044c380b1016a08f4973871d239a3a1410b8495126523de268826511ee02c41ad85c311f123de058832304ca0d6c2e188ff11fa240447488f6920302d405d92fd131923fe05a80bb117625544a281c102fa037c928950691fb02d405d80b10646269437392a891f70f3c7f648f9816a2194428886910fe3f7c43748f781620c8c05a8027003a008c00a889b10ca25f447ac6e7255923ce2d1941891e3498442e48ef816a4b9c9638723126e208442248ed80c63b42475c6e9251523a605e81cd25520fec06f86b725f21c72472d089054e4192471c4631ab52386069802a8cb305f40e29560824b127490e86590519000600080090249159e01c940317bd15960e2958289df159c277856491bb00bc9fc48db8a9e53aa1dbc3b722ea36ea46bc20d04b1005e00b959091a7005caa648cf802e54ba465c0172a2d1a1e00b86868823005c20848c7802e53ea462c0172a21230e00b943c917f005ca4348bd802e2b2a45bc017284922ce00b8e309163005c82448af802e4db2456c017269122ae00b92029153005c8f245c7802e171a2aac0170aa9229e00b91e09147005c8e0489f802e455a44ec01722a916de00b85b68057005c0154515802e145244bd0991f09223e00b91810b2654ba444c1ed03d20aec826488784623e1a442c0ff0c0636c2440c6551b850df60e6837c803f170400f487d80ca55ea43cc5532ad521c6089949a90db147c695407d828601f23b6c1d10ed921ae0a48edc90cf1944a77485b8dda52da429c351298504a61f1812881a3005c11e80b501a11a6e069946c8b9302d410b8906830306049a943078b4a472a09bc6e90d3502c609b84d101610906494817b117504de09b81ed03d602c42e480b5004607a400a8217117224c418388530462216c054885d299a3e3405d82410bee24cc37494fe90b7099c0f681eb0162172445c81ed03d602c42e4885b04c624a242dc0b503da07ac05885c9257a24ca429c307004600540568f76860f07b40f580b10b9202d410b8853060e24d234fc0b5063308f4135413783da07ac05885c9026e24c418c89290d3e49fa18cc1ed03d602c42e480b50046005413180a910ba532c18c8265126504de42d813701ee07ac19982670a02143c2d894cc90b704dc0f681eb0162172442d832710a652e445d485b83d6417c0f690c30162431c14b88b50c8e0b2209bc1ed03d602c42e48023002a02a409b885b10a60c1c46a485b83d63e8218cc5c10dd24c248f6413783d60ccc7d040b1826e07acaa580b129990bc61338976826f0bc409b8341069622ea178c13712aa0bc419f88d885e302d409b895503da07ac4338217126e170c18c82f1134a05dc49388d909b2070c435891b05e6216c3ca837490d707b416486411379219e0f681e903d642a486190c705aa249c42789bc90c719d433c867b25bd216e05a836903da07a40f582f321a642b486382db047e068a427c1ed03d256c2178c1ed03d207ac18d83190d9a0bc209bc263109e0c1c13281370a02008c28781eb002a16bc05494cd06962352427c265026e213c42d8918909f099428981ed0a02008c28781eb002a0a8432586f90706069418c85af0152213ca66485b90ae47bc48a92af1169216617582e910ab1b143e5c1a7070504de4de81ed004e07a40f580150df24edc18383832b6222b448d88d9026e0694493811f06320bd442790348327) (ReplayFast.packedGroup 6 0x12143cc820f10be1abc0d681b902de14bc23b829309c60abc14c8e0f0e0634dc6f985c9091a0f5c439cd390af22aca3cccdb5055e37b20abc29303721b5c0f982ef02ae21a423b8873055e0a5c69d8ddb1b7a184c14684810036372c3cc852b007237441e78d610eb921ce36b81b903e60bbc0ab886908ee0a4c7078db302be0a646f98613051a006c2408e0110e61e6443b487382ae36cc434829310be1abc36b81b903e60bbc14c8df30902380401b81ad02de1b24002867115a630b4a458ed504ca550c70c486990d238741598db290d30abc1588de882af1b5c0dc81f305de1214428847910d221cc707815710f63a3a0abc48510a237cc14981571ae521ee0dc81ad09ca05540b9933310ef38141e7875d0f5212d2439c29305620aa47348e91266a0c2c72782311dce21be35893dc90d31b5c0dc81f305de12144288479052606b4002886f056236bc76d8e69021a055c146815502e63a2c2828ead1d1a0f6c97688691d8921be00284790dae06e40f982ef035a383c6b98df30082043475e828d02aa05cc74585051c023a341ed92ed1c0a21a676b84b490cb0a9c91e486387be2c5242fc85f10c637041548dc490c70abc15a8e6c90bf37e46d982ab1bf921367078eb51b651e6627184e5109907d60af803703ea1e6242ec15f23e1215e1588df290a30a6c14b8e1c909b152c1e5483b891a1d74545939e8f97190433647bb85ea30a22aecad30ab91e1e27184e52a591e061ea84e309ca3a541f08e071a910e6628e83988ecf15b428a475d891a468235dc4e309ca152c35d469f8c02180c34f8e0e8d770fa41e1469f982637ca318cbdf0a564b248cc45c982ba057c6a045c3817a16fc95b44f7806a212225fd553192d12562ad94188837142c27e85b088031c6446e4395809e014420d418f80a2063a195c6010c063a846098e58863305f41fd841f0f761f143f4842d0d7212fa182c0bd25750bb66f78a4b0656293216ec6e30696168c34e417f82fe511417686c30f950b6ea3182bb28bd0b5e7b582bb1f05090631f86310a29065656884a91a0d063e246815d020212c43ef87050f9e37320c3c0cf01a622b20abc10d285d04961ca93ae823b0a4414682c11be9040e092814b093d009e0c3868f1bea0c742ca91a72565007618c80b1064602d400e802710fe215c1a984f710be217442881c302f6040c3c4879524ce4b4a081c7390632009c42b80b1003a21fc1a9885109ee21740bd885f03860c8c0ca4027803a0c6408e80b506d202c40f6802303d207ac00a80bb004e246c0818909069e172448388b5015205ec0e083051f3a35ec0d18f9f02720b5c17489048207040c37586ed1232111448a4103816a02ec05883232551009e05a80bb01620c8c0118015004e0d4c27b80a90482040c95486eb11a223542bb9556820702c4013835309ee008c00a80a904820b7408e8103031e055c3ca418f81620c8c3b09285126211144994157a90202d2081c3190162009c1a984f700460054054824105ba02d405d832306d207b40f5821702f61d747b88f9d1af60c1429287390e46068c0c7883b0206055c9d5424185ba02d405d836903da07a40f582411252085c1828d7b1f3a3e1c0d182db02720ba448e42dd839a070445d4027803a009c0e088d8804f007408e80b5047a02c401389370b860d3413588d9016a02ec200883b00d207a416e89bc8803269446c80b106461c7c8e38d95088a26ca013c01d023a009c0bd88d8804f02d410b80bb01620c8c182802709ae1aec4d9931b088a26ea013c0b506d207b40f481a30272009c1748926804f07a40f5802705ae0b6c8534305816a085c05883230ed21e2416cc2470d724b4a013c0b1064602d41b481ed03d207ac18290a50f12068c16c90c0803b0474013801d004600543b38495088a09942fd869f113610044b9469f81620c8c34f894910c616a470a469f81620c8c47a80b4892b1a4c47f8495063202c434f88b5069a02d493088b88ecf02c419180b510ca1d9c43b85c123d621bc2e188f08ecf04740588323088a21cc93f826510bd1ad62bb866e8b4f52043ca459d9eea3f341528fb08633008c00a80a90632169c7e68023002a02a42d3859d1ee919fe15d90248cb3195433645a78046005405481ed0b4e0ac4310c29b1ee5169e18c81ed1f7a0c6414b946f1f0916760f68023002a0a940548fb08a2719e41bb43198162047418c85130646167493f826512a1167622289ae8a270c64132811d01620c8c05a884f0aee1114289859d1292248c0e682f306ea4a04973459d816a073c20092e70e4218e43fd92e512a910060e780b5017602c419181e90ec21e54391840101c1144e0588323122114060e0929a86330a4c28085130632192c05a823d016209ac1a789b710f602d449a893b11a9125695c80b48633125418c845a892b15e418c80b1016a1abc24a8873135226cc4b98a05119912562ce8877092a21fa2cec0b5017616744dd934d11a1167605a80bb03d2488c200c06904250c6608e843f023a0074011850f0a120c640eb84cb08ee121420c958502e205bc1e48211036a52c421e43198a1e02c4356861f01620c8c013801d0046143c00a84850d5e132c240946f08320c644328977118222644be896f0382047c371929e863307b49928fc5052e0abc7ad4121838251fa08ec319023a)))) (q (q (ReplayFast.packedGroup 6 0x231c3364157800a23b41e340898a3a0e7a002c0890d921b5c00283cf02da1234195815708ee19b423c816b07ea06e426f84e3035a0ffa0abc16b07ea0eb46ed86c90dae1214336815709be138ca108114875b05ac1fa81b909be138c0d6811b075e0eb41ffc16f02290eb63208f1107590ebe044839702361222195c32b080e05aa195c00502da12341958d3b08f2367a195c089000a0f3c0b6848d0656055c1d788651c390ebe0448005079e222a195c477075e383a002c089065600141ed83ff075e38121ffcdd502d50ebe4458088865713940b583f509be39520b6c089079e0cac0b683af01120f3c0ab8b151c110ebe04483cf02ae118458a8d728657055c36484e30dae13946048cc30f9605ac046832a82db02241e784df09c605b41d7914307fe06e40d6939087ff055c2718bfc875f02241e7816d02ae138c5fe86c90dae1f2a0b6c08902ae06e427181ad09c210741fd8cc7181e343c0b6939115a905b627184e109be342c0ab8c0f0d921b5c0e586410cd218642ad81051a1902260b680888657137c27184e5075e34120b6c16b09be13941f88e54811305b40ab86c90dae02243368268811302241e6816d03721b2426f84e3035a1b5c336939102290226364816d0dae138c26f808906561e1a1d6c15711310cae0b6815703721b240d686d70cda50840b74089811205b436484df0dae139419587771a110cae044816d1d5a0cac0b581570d92137c36b84e109ca0fd41f580050cd23a5428d89ad075a34642be83ff08263a6a1d6c3890c4e209c41687450fca0eb4257408982da05ac36486d701120fd4334408982d60fd404443af89c613940ca408982da3ab4195815709c61394002851b0c4e20a48b2855d011206540b584df09c60ebc07c9400875f05ac03495ae811305b4756851b0656055c313882922ca15742ec816b09be13940448456872b15143a2416d82da06e40d6848502dd05b6240815709be138c0b68115090a0f346e58395000a2b4c27b8e00872b0fd40b5416d8c82120423b8ea102d6055c36484df09c61b5c27282690ce24ccc74a848d14e6304425683f510a105ae0b686d702d61b24303866d037206b40b983af02ae137c27181650b92045458a83951d5a120c6f4919111110e560b583af02ae2c54294937d10f600241ca805127560014425953b09063742303c47702d60ebc01881570b9212142408b1502ae3a843038dcb0e2e1cb46af4607a79a55fc42543af875e36cc24283af1b6634dc2e481571c3a1a7c24194af1c010ebe69b85c902360ebc3038477182622d470e46079a6e05ac0b283af0f020014700802f023617240ab8e0f109a040492186bb0e5213c43848606875f34dc01785c902d605940ab84751c1e357c39587150fc24f341d748658d3e4d423c0c1571c0214741ef92431c1e11dc6098e1d10ca37ca0b6cd3702ae22ec30f816d0f022c546a447819a6e14a40ab848308ea34c46ac80350c0204043c08469091a353ca9d88b88f03055c26f84e10f9e209c314869309a505b60dc86c909be138c0d686d7079a1e046a4848302da1e1e08a87870cd11e061cb87809177359c2408d4911761e061e787809177222c69b48b9800a2b4c42448b59be636cc700815d10c9226e018884891332144537487f990612a454e485182ae137c2718bf709522fe23c3c4df09ca38d22e4c4df09ca0f341f08e35000905ae0dc86c909be138c0d686d71a82214408d816b0b920f3408a83d70ce21e1c73a45c990a235046fc85c910fd222e0ab8b1490ff00c40ab887f1ce6222c38b872d08ea3ad473c488b806212d46108e2491130fbc002487f82ae14ac9218e7908ee304c74188651ca521464288dc090f700c46b64851837206b40b98df902ae121424188511ce621de1e68b1490cb149c43248518d92137c27186d70cda045235dc157279a1c4c38b87050e5a1d746af86bb1ba11e061e68781000a1e1c6a783dd1d2920d66dc875c8e0700c4381936e8f030f341ed87808e07475425ac0311d2d0ebe25a870282af055c1d78e83106a39b415b8df8906b055c4288e53075e3a0c6fc82bb1b82043443b829303721b5c43d82ef051a142c41a88df1cfd20d60ab8df9106a08c471f487b841a21da3acc759073d20d60ab83af1d0637e415d8dc110a2394c14981b90dae0c2c99a86d105de142c41a48779cbe055c1d78e83000a146c56984e109c621447298e1b1cf218041c684e50d261ac473f8df903c2360c8e886231cee46dc413485f804208aa1d7c15710a2394c14981b90dae184c43b83af03e60bbc8a2828b10be37e4357830b1c7e21ec29982311cfd21ee36486d70ce234e243bc15710a2394c149852f090a21dc69c86af10bd21de36b93771cbd214642882a302ae37e241dc3d7107521ce1ea883a90a3055c6e0815710a237e2434c00f26512146152848502ae3a0a3ccc9c705e6272a384ce0f091a1c0a0abc79910d21c240ab870308f2383c428829303721b2427181ad0dae19b424684831c020f3c665885702e634dc0b28ada90af00f40468ebc8e131e644348157056238e438484831d5a14ac01c83cf073e1e8c38d957f0416359a428c85110ae39a23ccc157075e14bc23b82930372138c0d684e5090a217c0b786af0f3248cc10788771bb636cc6e88d31052e12340b283d710e636f243bc157075e) (ReplayFast.packedGroup 6 0x74015432b83e60caa6a0c38b293d34ee0df92a09a6f1704ab94d31868253e268cc1cf1d4d22bea1688ae9a1f158475d853f21610ade15a82b72079268e133801d1345343604e80a109c1342e166887105a1341e54e811f1661341623c84c899df0ba417781ed0cbd2a9623a84c895432a945478a5f25822a8261acc8905e630d2665c3d721f91fce3f98caa8f771eec543cccb14ee0bcc5434ccb85ee0be45e74a7f97960bcc17c8a7e920f241c00b9398998f044c0b64cc3830623da650c021030a3b8a602cc05032d320e55384ab19412d7652a84ab16b931c62558cee924b2f945f9892517d5268e2e389a298bb072c54f4c599df2107477e46978dca1a5a502ca05094e12b455f4a05940a2aba4b8c971035931061668351052130a6187828a9827028c20a49af8d0a26ba3b8c77106bd0cae02c832a98231aec4be4c0f93562c241a08b1698130ccc5844bfd864e0cfc5924bf9864e0cfc583431b863e060c453831a817f121405f4bf7953a261455346d38da6207246dc87111b52e061af835b04fa4ac259ec0391ee911c601b8f548297052c2384b2f814e06141ad4adb86da05b2117c22f1e3d01c6018807095ab018c0a383ca84eb14fc9d28274845f08bc7944ad3a18e41cc11890f8959708c47d54ab395663c3c1198f14956708c411a8f2695470b0469c4a8baa925332537c88f06b508be1178f429497433c11790f8940b12a465b49f9913a00ac084816e936f164c11349b3936626dc59083351679271e11a8fbe937f08944a38606937b3f2c7ba82311f3d2656113822509f626524ddc1470cc526c618989b106da1aec4d8831102ad0c964d983249373152433149b7864e0d0459749b585da296a4d9c33f06960ccc62e49b1844e08942819442935f1bc435949ad9d761d463a888e692bb257455c49ab86720d141a38b3c9353186c16441538caa054a4aecc8905ee30d24adc95d12b5269e185828b0a1638a24d2c0210449268e2cb851488e311c424f49a18a5a16c24cfc5270a5631c4851499b86421a244b049998a5e1544325499785e62c722aec5510aba12224cac011074d264e13e835a9273195449c49918136165a4c7c6d50d8e19b24c6c6890d1a234a4c5d58d23252626097802a8ee71dcc9cf4945928a181a4c3c589117d26162538aa28b5f161c2d743138b260c4a4c1d39b15d52606572811f16c925fe08788a68d1f1a3c9d349478032251a189c313044d1cae37c872a92fb00141e4497b91ee02540c446a986561392352c6a50d511c2e38581a92822140c2724979a102418c153900c92ef011c015494da0fe253481d45dd8cae17724bac6ef09c525ce772942e8207469c08147bb97da1eec5534971a5ee197428a496f97f62aec17a8c3692db27f44e282f713f123ee47d8fdd07aa3f8a47dc3db11f525ae4b5908b07aa423a4b5c3db079e42524b4ce0b00ed259e0e589ca92c7146c09249618d1a14524afc16502be3c2a4aed1fd02be3ba2354c6a90359256e8fe8ef092b33d847b5841d1ec90f1e35d83c68cbf197c32d8514845708ac4aac50b052116462c881ac92a31204337494d854643724a5c3e107aa3bda4a4c58b0a29251e0108152928b0c440b6487f90fe3212486cfd7121a3f3a46dc8db02d924fe1a58aac9247059449149379de23f041e98fc290a3018c42849359e660f748784933813a035a498cb3906663162497cb8105ee29a2496d4bd1f9109e628d82789257161c30c85b49253246c36685dc924f1a1448d492382be3c12490d4a51e6524760f9805907fe0b8c2c38514923718ec48cc6ef0d6523fe48c88ff166124661a0833f1695245615793aa9227010c8be4911a1f60aec81a490d87be3bca432d22910ca1e72484c53527a9241e46381ba920b10f422b49018a6a16c247fc34b191523e615990888aef15dc37a91fb12ae0cac10448f781e603940b648f591ea3e0c28c8f8091eb147c292900091e33dbc7bd88731efd23be755828b02922352476c641229923961af93c90599237e053802a83f703fc16a81fa91b7043c0a948d9993a0bdc62048d589aa0bbc2a4857a91a314a470b48cd8b6e127a3d4c7a9095d23263f184ae91771954a0f48b9919e05aa45ac0a3013e138216bc2d72009229e1ff828c91333dec7f782311f49223e0c281830055222e3368651051922262538be890cb4594277485189364c32416c16702d220b2426c0a308311a2e1b7814502d90a7614e88e5201d102e205868b2a4a10f20bfc27d069a05fa425c30b22cd20b604a92aa90530d348f747e581a209623c3c24b0b291e06218923280c3018402e816c8eef01441ec815b005e01da3a2c5272489189e01e86268e5b02840b6472b8cae19aa38bc6410d691c269d48cbd0b52337a36fc6550ce11b5e5f6834f17b51b26364816502ba4032364cf1302be3bfa002c00511d91aee00288da8d3f00144474673800a4b72313c005268d161e00285868c330014ad14615800a4fea303c00528951726002956e8afb00147594095800a02522aec0050c291546002950889ef0014a7644e5800a44fa271c0052a1d1386002918c89bf00148ef4461800a19ca1ffc00525c50ebe00292f0875b00148ee432b800a15420ddc005114d06e6002918082130014084410b800a042a0d6c0050dbd05b600281ba8223001430a811082d7)) (q (ReplayFast.packedGroup 6 0x302616883ae8cc71a8c33143af84d216cc604819d075d3026641841b0b6630241d74e55a6ca0a82604c25b242e0a840d286d11d7a4824008927a875f320c20d85b305421b44086936510ae24742968be1075e482436281af267209aa331c3f708ae10dc1dc8662923b084c488c20104d50ebe5f094271cc2106c00e828f123a0ebc0d8891097af2fe46048bd699070adc134484d909a320caa84e1b84024f9a488ce1b04d50ade15b88f99caa244447c900e92230ab4155901a856f244415b908105724032756c4571d4f0fa421e4ea18da255b274dc0810406053434d4e97839e504a72ac2af05520ac481f48df803a237c1fb4b5d841a48d4104429d853a09a25a1c20d27cd2b5656a8172949f0fc472a47c38f861c9406f43bd877a1272194cb5d06522d0c2548a4e920b241422d4e9587c64872739c01d07c639cc22b490587c62412748c01327c90a261b682889d1f402c9cf90149d1b016c1f58ed89d1733ec2568ac68c2f154c30b42838506022a465c01d1d02232a661c36d19853a0e88d911f07a63d125dbca69176e2efa198c6b924bd0cbe198832f28f5359601980371dfd0396a1780e51ac939fe6f3918927e139e621c83f69cd339a41fb4e77895633c273ac3dd07ae438a6fec43f1bf92d765ae84ad094e294a739c8e1087939b637286e91a41238606788e09cd3161ca5381ac9cbf22cc22a4e59821e1722634c5c125450cde6348b57066e340a46fc457077610e421888de979f2fb45e78b7714ee34dc60b4e3b828e12844b8c6c50d9a1b544b8436986d254d2663d17511cd0cc65b483311651314e60d8b11066e2f6a426c5891099130e261828c90bf0ccc1a58c648b27164c18b885f0b9120ae019804f10552ff65fe8c531665158693f8c9681e7013c29f85608037331c00c801b01e5367e6cf8c0e9c233844656834b166d38461a0833f16d137d60e7934a987b0bcc61e49a9935230f2625cc4b04d137b645186b2989732ac1798c4a986b30d4134472d813a1cb24d4c2f3192d0ebe1d78e10927f24fc4d48a4c927f0cfc49f47998f3225b26a8cd511df60f6c77a4d5187ba0f847f14c258176353a5e5cb3f18fe33040f38cb894ff2f2c53f8a9d05ea3092559cc8b15760bdc61b46998dce1a624d4c34114b5268e32989a2845f2acc11740d3829e034a1e0c9a91535034e06983c08b4f523459d437d8b4e0df2641c09f02d92fde1348ae705f232aa569d2091bea304a543c1c113a5292e71d91008467292c1198ad2930b320c2568984950b29fc5438de9095a129c1798a8490ff21fc5fb84ad190531062fd821298572af495f8a628c8731041684561a4261582319c6330c861452055c2910c3a30aa04ac0950155332e79d82bb1e05316e86a9075054a440a54dc2c91aa20b424dacded19963cd2194cb5d16890bb617689b5155a0ca454d4b2d965a316a72ac48302e1394e23684991b61393e35585b28a23467c8f742ff85fe14440f84e1da68a3872726c4d10b653916087828c9c7f0f847a34ad595aa0fda71cc04511851bf60ea86fd07052146428843c9c6b0a4c1af469f83d61a7a4d1c6cd0ca2268a719c381062606b2718c1a9249938ae2a5897c9c4b13e41d34b5b857e2d6a110c22104b138769f383c323a6154c1774e1b97c2509c12c4e198baa385e06a82589c2b257c11a86c89c232dec28a40d1843e034242ac49d10aa127a4efd217034a277a331c1ad0d76198a707c65f05d501ce0198072846708cc11a905c922703dc4894e0b8b462bba704c58f0b2606e2525ca4b20fd18963128fca9c0b2adc2d18aba9c074ed464a49c787020dfc18982192882451c0d682e712892326087829081e7062400240e581ca03cc084462b91921e7a312c9c71ee913c631584f10c4938069b391c31c55262609a89889bfb48cc1fb410b81ca042a6fdc0991bf3093ca264df38b4a49748f14def8f26205c6ed4ded87ba0f3c79b4de9894e12b45394dc19b8238b26edc5a30bc1370635c91f8922324448394c71821e0a3a39fc1d90e7d28166388a0498b7370462d8337196531c61e68c709b73458ca504391872236e415182bb2189331e66383c8911b147c29f888c81a303441c34dd787e612226eac5a504712a2ea658a8a9ba31c140484dcd8f8e372e5f28b0b0686301a3e3c7c719320d2459947c786761f1a6e2d06d273e426a6e0cb2d1675331e34886ba897705f425d447388e612222a1c54302292cae27c9240821f043c6634931965624c2587c6f72aa92c365878b17161a2c4ca6b8b0a9b7b4c9415789589b73416c8304db5a07241f415190da9b67180c7804db18b22104a56dd4610c26130e089810f15b60a2a239c4c308e536be8b691bb26cd3696a1a85508b2316342c84ba7974e12a45d44d9f935632ee1a5833f17e528165028cba9b2b0434a484d839b0643fc1e791049b070f541ed90fc9ac300e46b04d778d724b626b9c4311bae4c3a6b6c3eb1209359e043861898e328146388ac2848309044c7499385a2264c1664d61806a3d826adc489099611ca432c3db10c935661eb957e9a9f0cfc9544d498892567a69bc1c91a6d2fe619c8bf892ff06dc4bf470b84aa1c2a08ec6130239235e2ea88d698530d2caae48bd8cc222f230dc61b1851102e2e6840a87db0fb4a93487987e22422031c06310f1022e04280810116) (q (ReplayFast.packedGroup 6 0x1d603a9211045929de5868a7703922fb2672d2192a56134a642c531074d31662e094be987b55041d34c0f981e420a5a2cc85067e2d12607d0b528a63cf25e7ced919660d2c59d4b279e3a057480b40b38a9e02ca591cb491912334c0f38ce096431694658499b84ce266c7654b0d839607445364ad595960f842d6499f88ea12724cdc07d04ce2f3c41e8a6d16e6072c49e498799ca3a145d44967aa86340c2d18cfe925f0f5c84a49079a123a145df4327920e2c9c1938b34920f0ccc19f8c5491130a840ae89588ee33e6429f90008e03099c22183f71cc20f2a344d27f17c915ee36386cf0d65105ea0895890c0d0e3e207843c862b1aec1e442db87ba0f6c78e42a198b23bd2115c2db21de428c151904a83ef50241684175933e05d20f4c1f7230d01960f48065005507b67c782791f69028e051841683a707cc02c917723ea1392073c5ad1bfe0f7c56540c98582266a050c0a1021e0c5411540c789ca084a039c07300663a1a03ec0f703da02c403e81b5018e032445680e7244d01f607c81d30e5e1a2c15081710262074c0b981ed016201f41c7826704ba15ec22187710a5a261a2bdc17302e204c42bd80b10a66261a2bdc0b102e204c4099857b0cde15c44c3457b964655b2192c2671c990a860b8848504ba098c0f681710266074c0b981410e5e1a2ca02838f04ce0a84221844b01820c943808b212ad90c960608171026609a44a480c102e21cbc497921926ca141456a855b064a189477482a926490c965eb8f00854309741318171026607b40e9872f0d1601f41c782670d124cd42bd866f1282156c48c82a1064a222422384cb161a2a2c2ca8bd716ea2f944b38c029113098c0b881330d12099c0e981ed00fa4714397868b04ba15ec4a08919064a4cd433782a10ab609741318267111115ee2bd8ea08d13097413181ed02e204cc0e9817302821cbc3459405238a0e3c0aa82670d1219bc4a0898f0ab608347158919063a0a2437b8907181e2226762927f1111241e4d58fbf187a29bc483927f1916168c6434c3da72a0ac4741468982e204cc12e81d30e5e1a2c0f6807d04ce2c8c18e86890cc609a2591c57b26c9217e42f8b4b066a2c8a590ce45286a0a2248bc899079e37fa0f6c0f903da1344a1b826306bd241e7398cd683db50dc0f646338b5a37fc1e9889883db098c1af86b103d91146159826883db05c4098826306aa0d7c12e891706460e3c0e9826701d61a2c228844303da07ac8bd88c304461dc42ad85730ada18cc2eb8907089a3be45908c97187a09a2590d013192d1dc656a8b21042507b6345835506da05b41af877103da391445f850b099e104a228c35506da05b40a191690d160d7c1918edd08a239f4476898f0dde133c4bf843d16e21dc273ec685252a15ec4618ca10b2a088c21e80970ba2084c319855b1e0211367e2844d1cfa4c92780c5611df1131e2638c129df32d4c67c8c9312ce2ea277bcf1707c2423a774cc97067209a212ccde704b23864a2a4bd7a6563f6240cc81919d129be84391191e861c0c85b406780ce29ba196c32d17ad0e3e07c838e9dcf381c987865d23ed0e3e5278171235201f490784f90a62051412e838e9dc72b2c2d683d9113115ee28284fd0af60e3a76ece2b1db7379c1094ed986820cfc5b7495586162554a074ed7a17a10ea16bc23105ad188e28d86229dab3b4484f852121413b4628f851b0a32428a765cbef107a305a444c88917c53b165bb8bed182e259c5884ccf968a32142498cce930f16c45f0898695972b2c7c04eb587c20f5478c4ead8b5208e2565cacb200139e62e085649ce72d145cf8c8512cf1704653476d8eda259a6cac76d1b2a071c50b4a87837e2a1a72bc595151539561188fae9b2b1db44b38aa6820748740814cbb9b2a0a22607ccbb181d385e2548b5e92cf073c4b348a786824b62144c289114d35ce22485b29adb1ac40404d0d9cae2932682c72f1c62029a604c32b04112fe617a8c2e823304640d2816e9643155c1fb4ad397ca404c60049339a1a22b212ac25512652a9637b86708ad3231c33885691171277e38c800900ed25ee2b686328b871b8c2e14949a6ba0ada465d397119524be8bd8ad2923b0fac6b943bd8cba0ef2480c6f70dbd08863739500819b033411042cf869e0b3a385c1b10e15235e06a88d691df07ac4a442f185e2007246fc61311dd1a1e3438d04910b03d44bd47c38d0e2a92153c2a7110912460e184908cc7395415b4615925e2e5a1ddc5bf17610cb61a28bf9065a2c821d7c0111d9506f66fc81ac82ff0d1419c8b3681030ebca2385b309a20ebc604812f026a16cc04092170352069c0d281bd04b6115c057848308360eec30a817f011635b405386d5042a4694a0093cb176e4b149734615803a22c4756417f8b661bcc1b5841b11be198c0bf92da87770ebc04085b3242e06f412d8457083616641fc859513be2a6ca629401176e450c05d87c3084502062d98081236a0eec268845687770fa48bc826a810316cc2688c09075e02040228901296604bc2c48e728103115c60483af077602041f5801d1c2e26221ddc91d08ae30241d783f71cf20ee41dd841b03be09ac1b88615003a2a6c0c28988923b115c60483af003a3a6c48e82c9007a0fac086802b1c2f09ac10591790baa029470b449b893605b2759c5930359) (ReplayFast.packedGroup 6 0x225ea208732872338b42d186e323d10b5e1c882d7112d12562ca8607136e510429981ac81cb125414980e504c60d52072c07d152a2ca424a811f0526277c39f8c5705f239ac81a80e51f7d125603e8a95165206fc4ef826718ea2f6c593873f18ae09745c385c1092a25d463b44958b4612546f04b618b820922593c26317b601f454a835b12eb18ec3778b2718c212ac32c8c6c8bbb17744ba4b278c7603024efc3230e7e2d82497d1a905a107fe3a9800903fd241613381050b65211e29e83d50ac50a9e1538f80872714941c942a7854e120c7b442a7851a04a47f683890a4a0a342cc859f046a2b2c7eb92070b2a0c04185824b1f723e5c1518545054e3b7c801847b1ff50a366ca841d051a14943a18fe3090611d42408f691ff6400c66c88d08e530b04755445f806a23449d589df0e990e4e3e785a907250a366ca841d211e3e0414684071e39025607883f11d9e11d4adc8ee71d1a025421c952312090a362418d95202e3e042408e3309fa428422f909508ea426c080828d27fe211c394892f0f9e122c6e2428d8902428423a909b0c020404497848b231211a43ec8731108e0a4c146828b2626330c740492f87c6010c7258c3c88bf117c23a909a88bf00bc08083a900d22c9c497848d08bd38ce01780691f0245fc23a83cd07c6426c84a8b27091a040422fc45f0e2630826cac7431fe9359e2f7845a99b31d2c40382bb2725008e0118f36832b06c40ca41b38b1e06ca082c6ab0209331e28e946898e300cc78c46c386963ab22c9c6c30b2520b624d882c831f0f5c0c74a87807e3c9a299c6d50a6511c61cb8470819f033ca79476d9b2a139c3b64255838a2a1a02ec05d04a903362e780cc981f099c54248df83a2139c6a5807d1d2d209629788de86370db418d473386d638ca2c9c6cf0b2502466638090832302f40be83fb03221ccc3e287e9085a1ae441247678ae61d9a5aec6e319c12a6e0df81c10386272a542c0c717c1266e1548d74929316142eb456f8c7a15bc33740a999b21bb4644402d805a02a489e4931a3f652c42cb488b859a066430e409581e200fc02d8c3d1e4e051c0eb8094910b1d0c7b6483b82ca457a380c2971e2109665fa82f9155d017e6f38e1900be0962344d1ef08b519f691982ea829b0534174458ba1a63ccc85690f7107643ca24dd5231d7d11ce542887e874b19f41399314864f305c1338a0085971a2460042238446233a14ec07d1c62027406b41d9a28a222a0d9c24f298d06560d781b31289061624d81ac83071bcc0ec417f85960a72085cf3b054a3caa082c10b041a0412085c8390d4e041435182671e8609740f98059065603e41338e69246a1c043308b5c820b03e413381050b16268410941059e9a1ac405880f9064e48240d78183030a517401583a507ee3d3407c86b1064e48240d7945d030a099c20d80b10d4e1a8c2cc855b1162110c2bc810513120b42082c4d104c648240c1818506da0c6c9f3810b00fa352c133826902fe065408293ca821703e40d7945d016200ac1d28473021609a47bb8fdb05623efa193cf451e9a099c20d86b1016222c48da80c30ab613442cc807d04c609742bc8d4b064e22144a4836f1261252603e8a7b1292266a498c57901f603ac638956c910b099c20d86b1099e03e406c83cd05260b4472d8a9b1ace0b24241812f05ca303c4428f76864f2d844988105064d3d361f48f4581f2084a0ecc1d9070539667cc82351f190c7e0b6831f1cb206b2631c29318c60ada7a1c483233a320e1688c829e6f145445580cc9e6b1b5436686c5001e004c0a9499d8df226724b8c9710939048e0d481b502dd01ae004806b02453ca60108011043a1f9203cc86d02b601e2092c48d024907d614c80ff03e939ee1ee8b14901b14a40188e7a80f3203403c4f2780b60f9c0474f1987ba4f32788c7431f793c3e0b280789c47195c7114e658e0a202c3f54ded81621bbc2b585711bd9218636288609cc341e420e907e90a317c47308e648a6706d442840c78bee39342fb8533018e116a76dcdeb1db52ece0e09252909b16fc2e08bb28a87347c9938b668a6717dc2d9852d0a6617dc063866f1ad9031e2fb85350a5a13e407c825d042607cc02c80c708860fdc5ae85b328923c4491940c79b6e13447878db701f203ec22980870a5a084c0f9805904ba14cc337807d09f23c6406393f1035e030c2a1884c9e33021c299852d0cde01f408a8f118cc21862787c5f70b66467403e85350a6614b427c866f01f209741098f0d10d2082423c84d123121c0408a4f0d8cde320a063c25d018d39661728e589e0b073c8a94f038be226820a9c4e302a53c0615083d707ba3f72773cee72b713be624280c09dd30fec93a4edd9b3e49fa2eec6810d06234c2ee4ed98cae141a607cb15223614a46074ecb87d234fa762d42d05d6184c28a41bda67a06f275acf591ed608c47aa44719ac211c2710ce21251d007e94e801e9d43007c932876098bb317464981c9158531760e88c5c9d0f324c56182f918013a0e03e826726fd2f3617b82f917991a76373869c9cfb4e8476d4e3982e2075c71c4e738a960fa481940d780aa035a2aec55d1ab539161ee8e4496bf12ac5af4e45879e3d32701c5f71c993426022950c832307040c84b219c0616a4590492f9d6a24bc78e4b0d842a2a2a085c07d0215)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe415c8da91a7e0e84232839305623602257c3e1095d0ec626d84d707aa0ec2202c3dd2a290ae63a182b90bee0f3426d84d7018e2a142d88d7b0b1212bc6cc87df0f4a024a1d8c7a91c3d0ae669f87430a6a101415c8d8d1b26031c29383cf0762024c2c18d7a8763137426d87b10f4a1dbc3cd8d2507610ae60638405057214d43a18d3f1ad611e42f58e9f08ca1f4c3d980930b06390a2f5c5f5018e17ac69f8743057210146b584791256154c6ce84650c461f4c34987b31d86024c4778d7a8beb17d435385b28bd717aca1346239a7e1d0c30084650faa1f3c3cf88272452188c6948d271b45101620287431b310ae629a84050e860ae469f470789b6135c6bf45838bee2f8215cc5831b1a00dc28d82b90f3e4ee215cc5f7100e16cc349919d1b0e0ae4278458389b6135c6cc8da30a5a17c45f08d7b012636043da815f0fc612ca29acd3f0e86160c383811b0a6a136c770950d0026342470985f11e064f74a73841b0dde565432c81710d9237dc32182b314e5342615d88d10bee1d2c40385b30d2613c2383cd091ad5160e29a8d3f09b6135c7708d090e0e34bc23a8dd907c2160a383cd3f0e8614d4770851b08ea35c46ce87071a51117e28d8e0d05760f840ae845e8e0f3364a8f46c18a4e1b0438391b29aff0f6c6bec62b0d8135e637b86589adf114c26284eb078d35a62fb8a849a4f152c07c85f11a4e53f4acb93749a7f1d0c6d643d389ba136c02883d30761100e20e84029a4f0fd422d49bb844e225c30385030a1605144dd4d0da87e300c2d48c1e998f331c1ed8e44998f331c1eb83d51e91331e71f912499871e5ca724c779bde1d52462c8c5035909be046826e98eb001469f4c6d8b46497a630c4a500a23c824bcce591edd21ce7d88fc91f8e3f0c4398f8a8cff0f8480042a592f20a9444282a31e210a96152867e96bf2d7c52c4095823e0dba005c00b01292f660058bd8892b002c24a48c98016232218fc00b063d06160058184916b002c45a472d80161cb24b8c00b12e1271e00589c6837b002c0de431580160c522aec00b0ab9105e00584168143002c05049bf801626fa499c00b126530f60058eb2985f002c71d401b8016006a2c9c00b0b25308e0058e529823002c715469f80161a7a5eac00b1c11043e005810e8b23002c2c84bcd801636c25e4c00b1b492516005894491b7002c46d4b27801630424fcc00b13f11a9600586a492fb002c4be4999801626621e3c00b078d1aa600586a88aef002c2bb406180160182495c00b125523de00588f68c4f002c3134111801604420abc00b02ad001600580048d77002c35d4673801619ca2c3c00b0b0d186600586188c0f002c30345c9801617222bec00b0af91546005855089ef002c27b44e58016139258fc00b22d1138600584e089bf002c26f43ff80160ffa1d6c00b075906ee00581ba8373002c0dc4109801604220d6c00b035905b6005816c92c305f4717463d87a222622f6c297055e40bc81483d12055173e14b82af205d0a1e1588884841f071c9664007aaea48c414385cf000e2c7c1078170850f0a1c2e7c5ed276e173a143d231050e17b4aba807d003a18f458f854d12c214542c78b7b041e1cba58fc5ed276e55d432b807d1b8624424b0c00b0a9a25840dc45ed8bda1be4aba8657041a19c22f6c65726ee2e022e7c6572aea01f42f68910857b195c37b81d7057a4baa120c5cf048106fe0e581bf16a52c6612d8a62960b096c5ba4a818382070c54f807d142529c653882f315012a6e5e6954e953319c42b888b89363002c39689f891b3002c0b8808313f122a60eb88a890df1bbc31c86588b5f3a2c65f4017801614b433386650ad6161c00b85ae8dbb4fc48c49232819303241ad46d98d564f72365c6cb07ae0f3c79e46cba22a0f7479f469d8a8a00e41b8446ba7d6331a202c0c7164d0dbe3a18f5e862f0c5c4db436d9f0a401411a8fda852b0aa414a82ab20150dae1b5836d17920d0c5ea436d86920cec617436b96322c1419e8b1e86c319e43c788090b461a720dbcac1158a29444e7955f159106ae2f794a682ff01fc041888e80b30b54048400b88d601640f9821306c211ac202800b036e0db436581ab06de1b641b5867108ea1204250816f022a134407c8ee1165a3a4427e8291059a0d7c0bf469596924dac5b3446b8d2a08440058531080a01640db86d906c2120423a83a70942003c9d08d271ad236ac6cd8d910dba18042a283d708d51d4e29482bb08bd1b7607f81011afa4f5c6cd46958f4e002a2bfc8d915a1126e292887a88d7123454c440580160fbc1f88ecc86c3120c00541ff95361b7468640bf80fe020c015400b801602fc24d8da0817f0d8424d80bf0d2a07fc1588daa83ff016429f8d8b08d602fc34a8039103a126c3a38dab1afa457416a81fe86e314749ab4361893635fa164d2ed07b63a920acca7b00fa4d52005c6950016126c02c836d06de0dac05f8dab1b0a11ac6be82a51afe0b2416a8c228017126c6b793d301b2084424d886f1bba362c02c86cb06c206ac1b880bf1b5635fc2358da71a4e35f4158880d22e208c416a81590e8e0f346bc8d970ea636443d2841d0afe002c20289b095332a649d64bd989be19c2594c4c116e107a608081e8964f16245ec407587b2014403a49df96e254ac903439587120e524bac5a529d1) (ReplayFast.packedGroup 6 0x37845858ef90b462532350c4d116b201ec52887af16661bdc3d88af90f662c6c17b84290d4212ac3c78b4d169e20242ea86550cb206b4a18861f0cea37348fc47b3a84612ac5a747b180f6294403787af16661bac05d91b926e6156c0c0c2f7161e2c6a03dc07d13c61bdc0c08b3300f607345a787b1089211147d185fb167e2d34366866f09ee1204663825f00d22be48b68507a4b20092031c07d08aa02342838e410af2030491b848700c60fda3d8cb5500fa278c0c08b33039a13445ac85a30edf1ea41a086b9297d060603e89e3276e099412d832316aa2be43b78b59069e1334592818116a11ebe3b784d116b11ea62d188a68edf47bc12d8af90b8238b440d88090b460c8c371933f09962d4239ec2111f9110be5ab807b8caa3e8c5aa873d16a61dbc400879700fa278c03d83a9085e2d3446086550dd60dcca728bfd0f521bbc34288c50cb11ea60e6822116b11dbe03e89e324922d4a217c1cd0dd602f42df842e8e7b075cac2847921250ff65ac807d13c60ff43c988170e7a156c6ed473d80fa278c1fe878f10122d64337861f1a611c1e5868e848bd3069443a45b983aa4baa2bbc0350576234442485478e9613d44038dbe83671b1c36a87ca802f005c2238576802f16e413381b3002e03dc2a3825d12922a2a2dcc26301ee099c2e68433086e26842dc401784c6005c07b8453086610dc2dc40178d8e1b5413380170cda17a22dcc5cd0a8e1b1c13385b928ae32142988015117116e607c84470b9a151c36386d500fa16e454c94590b5e3c044ae8fc48b7307ac2dc89bd0c66059444a457784ba15da36dc481131d15de07b82670a8e175c2c789491516099c36d826311da263a1c9c25f0bf6099c9cb85770426099c2fb85fb12ae370c32983930cde00744658931119d0c1696183048d5b17bc0d6468b8d160f741ed8f508d1744b41f08f4a85b70b6c77b45b78d9a195418a446d8bf611b433784810b6d17d64a58fed07ae3bea2dbc5fb08da0f346a888fb2b2e370a236c3cd04ce04542fd825f04ca526423695231aa2082c9f384db0fe617d4256833f14b1136e7e083db1f9111be77e8eeb046a3bca236c46d04be099c1e68a870bf611d473f821288db0f3408a899f0bf6099c1e6826508de516436286cd09b6006423644db8d9a1b1413383cd04ca11bca2c85fb09b6003c23644db879a0454133801d08ea2332237c1150296516400e9319007e00ac2db9417119a11bc36286d508fa11ec26d8d0b03be0eb2315c11528b24de4a5445f5a9321fcc50784ad0dda4ab4534405580aa10f21becb9f06fa28822f5ce77158d124663f8cc1143a32dc59f8cb9196a02f42484583997e33ec2538cf08aa3004400c88b5011d14ee0b489b089b709a453d84da8a6b275c2558a368a4339d479744d989b20f741eb90408a2b398483a450f905a3b3a26ec031263910d621a80d689b70a241524287855e0a1a26ccf07079e3c2226bc2e702d912ce0eb868a88cb0fbc109410f88ca15f40108467021d12be46b920722f1083e05d820e891f442c8838f39031e40ea236c21304be3022233c24d04490f0e21b83c2816b08f405a88aa88cb093ca20436999562aac2548ca2808301041b4445f808234ea202c0410e79068e02081a28807010440143d380ae4cea1d8d3fd06bd0e866a7819f091d0e4e1338099272e466c29d8c40857314bc2a8851483d3026c48e415780fa02ba07ac52f0a963512078c293162901063a18040802f1ab4287801729cd0226218805b1add01060448d6b090a0102044c0f51b3203c46c68037008211dc6ce84670faa1e7c0448da30db236a429193bf073e0e84694408987b6022207ac0f11b1a00dc02084031b521b6423b8da31b3a0f6c28e951b08cd03c624080408127131427581ac808303c4020809308ea3672049c0f1012635ac69f84d9230e1f643a788d11ae103c60208475012601043d38d3f09b203c407a8ddf1da600bc0ae81e90576384a07ac0931a7e03d43ef87cf08ca117c6ec40f180821e9c0788ed31aae0ec41f88ee11d6e259427c800b801637aa078c0411a7e11943e887cf0fc2209c0ab83f101e23b3c0aa84db09ae12ca0abcd3f0c02024c02087a71aba34bc6df82bb1a6903d626d84d7095d024e241804189b2136c26b839301ea01040498dc902ae01f40788d4702ba0ae456e846d15ad0ae603e84dd09b2111c2658acc82af02bc1c9409388f201061c980f502ae37240208d3f1d3e11943e987b31b1e390c04995711d31055e69f80f51d3e11943e7882705723aa4290939301ea34fc1598e7081eb160c1c98d3f07a617d407a804108f249bc6a98ec70066101207ac5f51a7e055c07a8d530a6a374a0abc033006e34ba07ac0f51a7e136c26b87071afa0f341ee83cf1aba3534218854b098e055a1e9cd3f0b060e4c2fa83d31aa6548469780370e0e35742f583cd079e3534311c4311ce6131c22984ed000917ae69f84db09ae18ac3a243d39a7e00cc91483dd0a6a1e6ca8a870507a617ac3118dd31aaa3762311d5212a3117d669f82b90bea00cc1ee8535080654546f145f58572358c20180391a6917ae75895211b9d160e2038393857236a46c683931ad600dc2018d9909122ca46bd82311ae114d626d84d7245205741ee8e6e8807100c3d793ee872735c41c9951c87430f3ca9f8d928727)) (q (ReplayFast.packedGroup 6 0x132c0ed825d01d610540b68597032a342c15b8d9f1a1a3f620bbc2d707921bdc1f78531074e003c33685b727aa46a40b88f351282138c00a88b90a16004c00883970ab6111c0ff84d109da132c257843d02da0fe490f81770312342c70c831b05120c8c2a582a50ee6107c2f8454b83fe29fc75c85f112da107e3c493850e6e1efc20f44af8792111c06a93d088d349fc532801f15c90f261f7845b04ba0fbc229845b002e0b5c2b58531074e003c23483c9018612042ca826300fa106c00a801327aa46a43d384af2b2a06ec32886430b5a26f444c83d714fd12be9ea91a9095e0c8c4978d9e895f12bc43f85ad137a226493f895f07ae2ad2234c46905ad12be8ed927f164111a61f785310ad611d44378655074e0054a9984a1025206bc3e184d285af0fbc29883a700223a74a7390e1285215242a582d708d2116c06580fb01d6098c20c936300fa12041d3800f23520b3449788db0d4a264a234c475095e111c1f785311d3a098c07580fb05ae15248708469074e005400888a9090224bc8d482cd001e236c2688992895f0fbc29882d71d3a152c8d484550f6615349e884af090206622a6c7b307de11542988e9d0a9a38649e847cb8dce34823d9c53107de0b5c74e91ef069a1bfc1a984df09961a423d8caeb19ba01bc52142d787de14c474e85492852539c20d83a7002600448d487a709021ec4131825b08b608a48f786ff0afa0b5c13447b187de14c474e854b2852539c20d83a700221e9c3e584d107de14c43d3841b29ce1ecc3d847738ee6281a3d9c3a70022097411487b28f97116c065825d0832165426787b386be2a2a3d8d3d10a620fbc1d3801108b6115474e854b29ce45e426584188f5f2d7c5a4478996122bc458981cd003d1dce50189ff13fa27b42d08c688be3300c5f2801f16e9106e3b983ef0a620e9c00a841b116217c49ee885126ee231c2c484d101951dce1f78531074e005420d88b1001e152c9d08e9d0caa06ec9ee441b8be2106a387c05307ae20d446e457d835a0c3c2be4701a7aa13e46f546df857e4d9236ec6150b4e038c73c87f28d43007c30a467d8c2a038c49e87f287770eeca5f460185621c022a9c9051c9e03042a945b589a235ca1c3c26b041a0e1a2c0d23309321b722a9c5b30a33393c6b64285850a2dec3b344a79d0245f43f243098ee6544a0d1c17b03461e241844469894212740a78eca871b221c7cc400b8a323dd423a88790a3241fc07c803f22fa41742c0821120fa0fc4105904f0a7e078c9c184a71daa02b483d800b071a040430090770e821f5c24684688a3303e4056848108ea3b8425388d10a2e33640578fc688034eac3a680090801129e05684a7079a0fbc1f883e322223cec884805111ba1c4c38295390aa5129e2538f3b080e3f32253c4a7222201a405683e102ba05c428c455388ea443228ccaaf0a32444c2a985a5156d154e13380af1f9914662539111015a242479d81710cde4fd2253c7a71f9907a61eb875c815b1d0c7ae409b87d60222021c09b008602b2005cee109f20fc40f4800a85cb0b94261447f86160a92217c30b1c52269c285828f273a004c0a488f722f909d61a8892681b70d7c47f80af1fae09d4034825f04163efc7c68f770fd6147c409874f1a560dbc21780db17f633841798957186d10be7df8c8917c6255c3378297228a3eca06dc6e7085e278457b80bb01b510be602928e84eb02bc1af88ff1de63f5c2ec847f1fb6146c277842f1fa219bc13a447f815e0d7c47f8ef31fae176423f8fd109de10be028880b10221c1438c9539085e3f5223fc0af06be23fc77985d904be11fc3ee82750a2e14642da8fd884eb129c16982751f1a379c98b8b22894f30d47df447f9de617644ab84ef27e220447c687190f42013c46e836f090e20dc7e7442f91ba0dbc23f847d1fb621947e743cb806600e477542df85be0a1c66542df9e26476477f42d9a3260f2c2a9867c84c3099c00e86350c92171a10bc3f108c90536101814c837f05ec10b82d88303168c03d8a81153e0d2c96c86b9254901ee2178b3304c229440c08b5500f60b7c58d82f708521e543fe84e7037e478a217cb570df20984528807b09522d3c32a84ad0ce215e459f43fd931a47ea16fc07b09ce098452881bf03022d545ab84a9095a2d3c59f921d23124c5ca629595075211745a88b4d16b219e42df92e528e656043fa426196ae001c03d8b5704c22ccc37c81d504b60b7c59f84a7169e1964ac2847f21250b7e046857904de1cbc8fd86a884c301ec0c0807d09ce116c58d842f16ae06045aa8261167e15e441c83fc830309940c08b4d16660b7c130c26100f50b7e2208b3e83032ccc5ab86f500f617ec0c082df0dbe2d3c254895714a22c6c217d44705e62c2a16fc07b167e09862538b4f085e12b4528418184ce278c03d8b330dda1c3c0348b5712ae2c6c599807b23621e443bd85fb0dea1b7c5a78ec905bd01ee5ab8b530d4217ec13389e308922cfc2228b4d00f6294403781c722da1c743e280bd09a22d640c08b3304c22be40128901169d060603d8a510dce06049b946a196ae2d4c350844b0dee1ebc5a786591202111c2b5847711751ebe2258b3f00f612ac52846a196a62d5c5aa89e30d422cfc2bc807b14a21ebc59986f70dbe2c3c5a78b1b05ee10a43c8877b265a09b441c8b590b66) (ReplayFast.packedGroup 6 0x1ece4a1827d090e0b1a01fc25f007e1ecc3b983e3268a11142d747b3841605c41f1847d1cfd1e7e5178c9719f62eb43768c24807f17ec1328267007e084c3b9806900f633ec64b86ed29c228ba3c4c779192d00fe620803f07ce38946a447758b5a26f40ad8eb48ee700544a847578bee393413d84810bee116c03e80150cde16ba2f3c0bb25964aa438e86b70bcd00162188453098e131427684eb000a0f1a373d43315dd1b6e15484de8da302b415a90f88d7b0abc154836e8593147416444ff8176073437594e5003e1e342ad91cd09fe084a1bcc5c10e3a1c8c8e6882116c217940f983788d6332bca198aea8d5707340e38aa88cb7489432d86d08d4f2e5ca3a82688d47453c94287ca8d23553c54d8a708cfb296417c8b3a840f13e428182071c1d190e30093948797195c2b881ba824f0f2c0938f788c5f1824108818c87a7059c1e94619815a00d47ba4609a27a084423889510be11816a0585cd0ba2233a2f9c35f0a3117c66b08f78837f47343c281be8b6f0d340ef45b18c8229fa2ccc1ad23f61a7c33645898c5e22cc0dc40ed8032003c07680ef27820eb22c3c5851ad218922c2c9bd0bee02042d9439d87be00cc291875722ba1e84405839d0b4a54f22a6c63b1bda24a22a5c6e71086242a296d0e1248d14661f893d50a6e120c108851385a23c32095c12b021a55b2271ce3d11a10f261e4922889bf0dbca3c82af05324192258cfd7200208d47c044af80fe27e202ac05b00a9107e2e080bb22a64b0c123441b80fa001c7409460879f057c48a43c98f461c6c638431b879e181492793a2861307542dc812315b50a3e06385f709a2116a0c1c0211e520a3a082c5791c45032e0be8404818f099c08286b10d4e1aac063866f0102060c32c825d01f2156c03e8c0f09a2352c43f8329067e11a407b81651dd9031e26880c70b12099c08294e70d4e161c2c2850301021ac40c183090cc23b6c06540c7818e099c2d8430984ba01f46a582670b3219f2040c5f706360c2435886ab0cde02041e480af1f7e2d2419f868919110f2604086ab063619bc18486b100fa060c26884cf0152526434a8779199d0206355831b0cde17dc358810501010efe60586bd182d0c6e2f9831a8737237c3c58b3686370c6c082831b0a3215e418dc6a70d46137c29683090d623a742f984d108b60c6c03e81830c3219548da887f019620f42db8b451c963efa184c4d10bee0f3422d86b1030601f418483cd29321a5419f83378e863efa184c309002a134435383cd0d621aac32c85f308b601f40c180f90652261419f89348637005c6b343098d5619ba13dc5f70aa508ae2929100812710fc04941b7879a4e844da410b82163c4a0c2cc29237a1d8a001c1850456000c1f185b507d6112c2248485036e02bc4ac41858006132c21f81848457000c265843f045606169ad8c13299e55dc2758184845708ac22580ae8457000c1f583e30b6a0efc21f8ecb09ce0f34115811b00060fac22481b68457046c864848b264a222425887e70e9e34ac7e241f5807235920d1c037006a4dea09cc4772311000e23b844b003a08ac3248971093a1b5436684eb2a660f240da81af243a50540a5844909a2000c5518291063e47bc18d400388ee112c1158649090a1204a9983c909a2132c0018743028e01eca85801d12e20a4c24e86d50d9a04e421f85b509160f3420d8597042a07d47b094d51f6a3f8403d860906124e7c1b387d90eea09ec1808d0319d228bc19b8c73017a068a0fac29308e20e6c3cd87cf01e2107c80a906b03ea41ea20fd39f20de402c291810110ba418a20dc293087e16d4273848b079a45ec6ff8b1508e20e6c3cd87cf1d1e0e6c3cf87e30f361f3c258815f20f64e7c8314003845611dc24284cb087e16d420d917b23a23ad424284810006358401b8f788007122c27385b50902121414983cd000643246ff8b15073e1e6c3e78f7f273e3dca001c00302ba0fd42d64003879a12c43f387e30e621c6c3cf8001000643241fa913d00ee107a001c00323e23a247bc400380060e7ca6a441fa27a34f4777441b88ee112c00e822b0c9225c4149849d0daa1b3424284810b6a139c24583cd0b2e106c1fa80af264a22244ac8b15096253543f387311d11106e1fb90c91bca4c944ac8293079a2c54a6a93ab02be3f12115c477090a1204a9983c9028e112c90e844909a2132c21f85b5079a1f74209822b015e4c944ac8fc5278a0abca1f8b151fc908ae26883c9028e112c30f8449099610fc11543c988ee127a18dc21f04d50b5e31a8766836f0b5c26884cb089602bc4ad81b685af075c9c0422b80f6542c0db822b180e300c5ff955f13fd08ae08f8345045633dc6758a3102fa0b5a115c22b02fa4a7c3718a2d19ce0b5e05e8500845733d451485c319c507de54f8ac90a262b020c4c50309f63a720bbc69109bd00562fd841b07de14c41d38013001e4f548d482d70792139c37b8171002a120426882630db611d4265866d133a19442db81f7051205dc0c4822b1d721c220c4cd0d12be27145248a7d14f2557c53a4177854a3434247401585ae0f2437b83ef0a620e9c00a856b1172142c0c4820d02ed06261f78531074e005400b8e5e82ef0fbc29893d5074e005416b83c90dee15ac45c850b235205c420d80110f4e12044a0866d09c63cd40bb845509a2))) (q (q (ReplayFast.packedGroup 6 0x43c4879831b20e516e631680b503750c76346831c8b573c5c11a8f4a8a6328bc67f8c971ca210fc67440599e463d1c02c8f2c8a23445c3a687190936308485c4507a716170c65944f99c1e29ea0d1c1a32021124e3a18ef0845714ac115428f8d0a0d44147891a88b315c4ad044218c761534082828e881b2a747108a9086e314fc1b8440180b60c521f2c32d0d0a367a04ac3490129070e29883e5237d062e3778ded1125027604e80a50879056e6f5872f12f901ae0568eff18e2401a026d2611529012e77a815b1ef20abc09383cd00961d4c1f98fe70db23f92025cef502b63de415781271b120f347f1807910da147c3a48c1505fe4594026804b00d6070c9d8938b031610121f9c52502ba100488b4299823605c2088d2930f26205c3c7875f0f2a1f04391833f2ac61bac2d28493189e4aa493180dd0bc216ec05b8863280e463c210409b91ca0b42049c58323ee16ba044c26523de144437f81710b720754108820b04b6022404d8829069e024c240800b1da20a62049d1ef03aa16e437f851104ca05c4108820b04b6022404d834f105217a40918b1f0996024c03e81d50bd205bc0918b1f0dfe14441328e4102e2084400e84550b7247bc105825b0112026c4148083117e14cc1898671164e0fcc28388fb17e9026e03e8e4108aa05c42f483ad003a048c46c816f02822c7c24a80a70136103421981110b9213441ae82cd08b2120448b4309890225aa14cc15506e60a646868f831ed600d417f429989f23d5414c82b31ee60c247c244f98b720a1c157829709f23d6a1f9c07d015e134426581d507e605c48498211012636f41344093a3de0d7413281d502de17a4091817100fa02bc37f85b916e2521404d897f02220c8436680930416022447d845982aa1c247dd88f1230a3daa1f9c07d015e1bfc26585b903aa09948cb8e4102e2048c8498fc508aa0504108820b013610cc144811110e50586077808f9caa3e1202ac08f00aa1162077d0a301de08443be911308ea120c89c888502020f3a077d0a302c244c480280ef07e6143c442959322250fce1ed83f282c3428c046816107e7084489d416182c244c401c8175079a16ac29f820b217d058688980f9079a2a1c1f9913522761df4423880b10261c143a7886d110a082c85f875d02c11df629294b48eaf248c490470180fa099c4c1469180fa099c36e877e854f0a9c80046698caa1be4a0d43cb8ad60f2a2cec07b09a230042678bff12c209945f242a586fe09aa14dc2a50b3a0ac414d46639c162baa32dc9d513b2272493089c289671cbc71884b28c9b4cdc94c42ef8cb60bba2c8c50b137216422f8cc4705ee2b8a21acec1115d07b67f381ed1fc503a60748434845b146c11643958ca62f620f1c1e30729142612589c688e311c42f842078a12081a2a7c6eb0f950f9e1f387008787153c1e14467813a119a310c6af1545137601c84dc832b06940ca40a1836202822b7c2f50301054e0a981ac882f105c0b645698ade15a22f6c2930cc502860d280a08bd707ac49945c784fa0ba223fc47f056d15f614482e30af90a6e14d82b3201516764428f1105320a922a5cdeb1bce3102283c30b0922141c1858f751f620a8c2428f5c8a0f0c2c28382af052e12147ad450786163dcc14c84851ea912462ce86010c423e120abc5ed12d502268f78157011213441328fc90b66400468684911f7213e4337896689f345141844491852e3e02044c25b04ca0c8c03e834d06a616cc8008491051a0a9ca1b9447011223ec384449180f613e42d18c67175628b40bd849089f328c46358d0112762eba248c0bb0a01100e6bb94be805337d49a0819f00521fda178d271239223aa0c0c49115920bc454f834105e22a7c0c0927f15850bc658c81811586124456482f1158a098c4e783d58b4604da1b1c34b038a168c63686b92b3106062488ac905e22b140c08363139e0bc4562849115921b8c03d950b0b464bbc58c436387aa01ec27c836306e60bc45628447157a16fc2488ac90dc62a049478ca70f1a156c56386f709962b0433c854b0806187c326866889f312441a08ac88923134456182f1158a124454f86eb00f64a4c3be879489232b1c1788ac50756098c4e7807b04b6298c49d8a93069e1a221eac263153d0eae31c80c085e309942fd82f1158e37844ab869085e30bc45618a9f23621e543fe8a9f05e22b0c3768267139e073427443a78caa53dc37a883110ce18dc2e381ac85e32b1c22485fb088a2abc4808abf153e097c55e83ab14c630ac17887cd00d21dac1c2c38518810bc613389cf088a1fbc2838abc83270f540c941f782ba02b201fc07b007e099412f877304ce1e7a01fc2650bb20bc41338773088a02bc01f844909a2132c4548011090612041d385e90246320c47284fb29a100fe3b985fb0eae00fc2248cbf03ee0c4656583d5113107de0fb82650ee6112465f877f097e097c4ca940d0bd507de0fb87b304ca460a0fbc757137a1ecc12f85d905e20994224899506160c442ca832304ce1dcc1a884912b4e140c27d8ee123521f0c77882cd1796187c517806f03ed12462fd825f0eae26f413287b3089226541a883130df617bc0d68595088a099c3b9801100324c641d3821309f214dc10489930cc211f495985eb09211ece132825f0ee61d5c3128a8b097e1dfc3d984491329) (ReplayFast.packedGroup 6 0x11c93f832102ba22442088aa084ff05242fd820d01a64f9c36c804d009618b410880f50fe61214357847723b6123a119c5fb009a115c297814901a6012c07a941504d645e446b856d243d034e0268323009605242fd862d0ab608cc1b493cb04fe1db49428793102e034c2f0427f809a18b40a485fb2796012c1b483230ab609745db8d4b003d08ce02681490c5a450a0bbd14301a716949e5404d890a0132055c44b0a61013602680ab0a5e05242fd804d01ea551c0c480cf88ee25c2055c4ed00050136240804b009a019e357835e809b052429786210646012c31682110bf603d410686d9009a0d4405595470312383c067825d01f603dc075804700ce05b44a38229064219d41bb891712b9033e0a4852f0bf6551c10686210312383c36c8323009618b410880f503fe033c9ca8f31136a1364290852501fe0f3a067c04b0c5a08442fd81490c3e156c4ae875d067a2ada055c3510292012c10885fb01ea0834225801d27a202bc023806706d6087c16b4067835e06c4033404d8d5e0d6c025c62d042205242978263003a1b64067827f050a01348f786ff03ba121424084cb06ba05dc14986351d3a1d9c0018591009501362fd826308ae12140a4862d009a0fbc055404d84c6007410881490bf603d4297820d09460134069814b116e50543b380af008e23841c7802a809b0a1406786d904c6007429784f9009a0b1c31a829111663a042508a8a809b09fc0a4828504b61b64131862d042217ec3ee8227045e08cc0b2804c89f30a1413f80cf04b61b64131862d042217ec0a4855b054a26fc12d80af0eea2edca0093cb14b22bbc2e08e490f65128e3168149015704540a4852f1d3a15242fd827f0a5a438414280cf01ea4d8c055817707020b1a1acc50b0c1e128a142c27f04b605242fd852f050a0e041a6852d0c9626643088bc908664acc9004285802a09fc12d8263003a084429781490bf608348f7845b08ae13e425091f306b2491c2e18285035e1a6c0578047111d13e636785cd1166128e30992f48943096c2ca821504c617ec8f7845b08ae18b40a480f50ab63a9c0d481b507061b8436284a3176e50048b993ca84ff1abc0a485fb01ea098c06786f3003a485c8f781a908b6115c4bd879f0b2211dc42a418fa3aa3562067c18f019e1abc0c780cf04c602bc25085fb04b61b6400e921723de06a422b897b1cae1e7a0c7c3ef0941033e131801d0a5e05242fd820d019e062422d8e0f0c4247ba067c52f029217ec1068263003a13e410880f5031e47bc42c84570c2634e413f88b31d36033a026c65b176e4f2c980804d15dd033e00e80af019e25da0c7c3cd0a5e05242fd820d04c6007427c86d90c5a084407a86211c1e0bac17487dd0daa0a4c0578047113e033c2738477009602946ff85ad11323ad458a818f1efd012e057895b03023f1405783cd03024c944ac8b150095033e22b80cf09a513e62e18e0f10b20b143ee44a18a5e05242fd820d04c6007407a862d0312383c31091ef28b10dae297856d01910cf619e86630bbe2aaa19ec6b915de2aac3318698865f1684aac41eb9c2a1d5a0dccd390fba13e20a4c5fb0c8212140dc81eb08ee15e4106801d0a5e199c332833d08aa16244c6882504220524364875d0c7218b4197835d07050cbe0d381dd06fe12843ab86db10be37a4197433d8af24f4446b84548373052410886d90c5a19040f581b912e60ae62d68165137907ae2b586650cce07ac5ea8a98837305242b582110af21b6407b80170d3e1dd20cdcaad06c629320a4c62d0af205240cd82630ab6097419e863905722ab44488a5f24c22a3c4c6801703710ae631c81d103760ae419c8cec867b2aa431c8aed03770d0493f419b8292139c2bc845a829315e40a481bb0336098c22d419b8af218b40a481bb15ca2294191856b04221994297855b154e0cf412e801714ca06e433a83fd03362a5219ecae5154e1bac45289d309fe539453287930b72205c6ed8ae885732bb400f8a6a837706ec2bc845504c623b20ddc447003a14bc35786410b120ff41ae4149829219042f2850b0572036431d91ef0ad615e4332862d0a5e156c0dd833d14fa31dc536433d8bca14bc33285790ad60ae406c850b037608343df8bd50c7647bc2cc862d0ab61e640e682f3067a0dac00f85bf14ba235c54141bb8162397c0dd47998c5a47bc15c863b0ab62ab468887991042376a3ccd1bd14991796058856b0cca199c54c433d8dd60bcc2f28a8d10460cf466142b98b3247bc058856b041a15e433286670c5a14bc32087c31d8a0ae400b87988f8719042cc91ef041a15e436c862d17aa1efc3cc80f715151efe5ea852f11aa56c40d78b7b104918ee2cc91ef0ad608342bc862d0c8219942978bd111aa56c476281af104a2f545bd45998ad61b6433286670b3105262b586d90cca199c0a48599846618946fd8598829315ac10685790cca14bc31d88d52b623b140d7814917aa2dec3208eaa8c7718b4572855b0f7e098c12e8aa70f76352c532863b0b8224fc4798ae88f7f18b452a8ae50cca156c4e987bf26ee2ba23dfc7b318ee2a9a3d9c25b257229923cfc5cd1d4d0cbe1978c5286ef18b430f8493136a02b40ae8a9d06ee2aea3aec1f709251d4e07b8fc48d1b0354753462d842212140b8449b9e7a126c88c45c3858634e218dd0f721a6)) (q (ReplayFast.packedGroup 6 0x9470e8ecb003208a4024877f0b090126225822b0312111c0ed802518ea028c76580491c3a3c0c00a806b01ea03dc13180f900fa03641049325054230b40b28070804b112c11581891e06005407a80f7088e03e40128f0122f618ca012c01501ea03dc07c8937089608ac00181891e06005407a825d01ee098c22380f900fa12fc3bf8b43004a18cc1918943044d08ae37b801501ea03dc2258263088e03e403e822b03020a1400189411af213dc069939515360a4c31881651de908ae07c80f701ea1bdc00a81db0896111c03e818f000625046bc84f704563c0212cccc723f613da104c015019d03d6131844b01ee097407a8b9b088e32d42e280c50412099c65e8c7f00fa1c2403d9293067e1e348e681bf1d0a317c10a8585197e0a3c12c420984ce32f463f86eb00fa06040e48d370eca52eca5f8c3103e632fc12c8323260a1084aa240f5864a03d20c7c267018e16ca07ac44b00fa063c55c8209031e03dc22380f901ea059415c917b054108260c7825d01ee112c131844701f2099c00a821303e6082407a8cdd0b4a120c4af40f59f96134407a420980fa099c54e8ab1156e2984a288974831f1dcc07b844701f2063c150917b0b59063e13f80f70896098c03e8267031e0a1461985a51f0501ae0ba806b2191063e13f86f704ba112c131807d04ce03641428a7f18660a4c2d2818f23f643247a2839508760124104418f85261bdc225844701b2000c0c7820d128205d427b8ed6850b2c3c32b800326e909fe07b84470ee63f14119d17b137908ae2658153898a131c20a94852aee05b400c802102a507ae146900083730e347b7418f8c8235e2012c07d0302099c5d68cf1192e33fc67481c90dd6453ca1d802482c74f2c1b4801f176d05761338b6d067e32c20a7c47d015905265f6832718b22dda081cb37023e2fb207ac26712cd034e6c182111369033e7e083dd1de1020604093dc81631eac83f40ab855e0a5c818406d8a3e398c44d405985a20b341a6861c809b01f400e80d513623862025c55308b5011e39f85790bf61a22019c67d04d1000e23b804b0a5e05242fd803300d6013402380b101ea25c424e849f0d8a1b3436a81af034e06d40a7800308ae102c3cf840f16e2262418f82c6809705242fd820d00664f9c02683ef008e012c07a862d020629eca0a924709a211dc24f831b035e3394196403380d600cc02683ef0db20f34023804b0c5a08440a485fb01ea083405583692796500406782930c8e016452c806d006239ec288893f14dd01b637594e080b30a4c019804d07de0f3410881490bf603d4106855b00da057c0b29255162a01641618f0680db00cc02683ef0db20f3410881490bf603d4106855b092608ac728806d03e22c543a390af1ba243f2067c1490c5a01ac05585fb00960da402683ef0db2011c108820d04d2033ca19849302ba02b41d792ab0b0d033e9e58369079a296419d8a6f0b4a450a055c033009a0fbc36c83cd008e012c31682110a5e0524106848509a202ac0678493015a08ac0ae80d30c961f74595860d1d89034e149930510f60bb485640cf81561344242804d00660fbc36c83cd008e02c4025862d042214bc0a4820d03720a4c9828b15136642d43ab849a815711dc26584d1090a013421f804b0c5a01ac0ff8033079a17ec0a4852f019e34e414980ab0efe169c2bf80e3141e02f42df92d1162a32cc18c85f08157013427584cb087e052424284d108ee033c30989b9179a0fbc36c8047009618b410885fb0ab6124c05680ab02ba24fc87a40cf808e012c3168211029217ec07a820d058e29ec6cf858a80d700cc0268047009618b40a485fb041a156c12e844b00d64f2c5db85c106d2352c00f872705521a4413493050c8e2cb2035c04d089603dc12e80470096052410693e70d22161a019c485042200cc24980ad005e057402683ef0db20f340a485fb01ea083483a907f20aa148c696839e806701341f786d9079a011c10881490bf603d4106803300d63c5c808908b20a61c3c23b908c80d71b240358eff1e3e0aac291924308ee3c6a035c1f500d61e8c1cf85232032416484b870f08ee4272035c1f50e621c6c9e6806b0556357c23b90568067420c84290871e2a00cc291818f073d01360a485fb008e012c316821101ea033c026895d14f6191c0698487179e1b2a069c0cf0db2011c10881eb0096052431680cf009a29ec323893f0c5a012c0678149009a25742fd8047042203d40b1404d809a05242fd852f1d3a1524023804b0c5a084407a820d27ce0bac3d7826d09a214b42e19305165a1d5c069816389021b2a069c40d1575033e02681490bf61b642978e9d0a92011c025862d042203d41068493019e0bac268852d0b860a4c982875d015a0bb401790f321f241cc1eb83f2819f18b410881490bf603d4067875d157212044da40cf8c5a084424981490bf6011c02580f50ab6451424389b51572058c66e8c890e4e16fc2e08cc5174645e44ef88d6809b05242978189008e02c431685fb01ea033a023c1490bf603d4297862d009a011caa38189019f033c08a40478292083406993e7009a012c119825d0d2209fc1198443009617ec0a4855b008e325c40c8cfe808f18b4108849304fe08cc22180f704ba034c1f786d9029214bc3108323009617ec07a8fc5090a131c262917b015a) (q (ReplayFast.packedGroup 6 0x452435790f881b304e408a4079867e00ca03ac263004a01f403a8aa7003e040c1338ca9031e324c2d28079004a098c03a82671952324c2d2807d154e007c0c780f912e63bf4043c1651f9501e607b8f6a80eb01f403a818100fa098c03a82671552293403c856480eb01d40e5826304ce4fcc2218caf192e32742d295be80eb01ac131802500fa1bbc31c80c10cb221fa035c263003e01f4012808700ea3a1c035801f04c63b72043c07504c6009403e8267010e317406c883d1642326464a8331249503666498cfd107a33e48ed8402810f021c03a82630f8d021e03a8263003e009404340c7877e2fb2043cdcb15a501d600f826700ea3434131802500fa29dc0438c1b183e097449e8b7c810f01d400f82671a1a097400f8263004a01f453b826701b2021c5f68bef16e617046364087868249fc0a4407584c6063c00f8075018e16a41a38086818f01d4131818f04ce031c59080f71f95031e03a802504ce031c41e8d1c818f0ce403a8263031e007c2d2808786be43e203ac02500fa01d404382f9067249fc574408780fa098c0128267164232b46588aad0396497c1338cb10b82057203ac07505f201aa03ac07500d501e62e0825d14bd01d61a385a904c6009403e826724fe2b9403a8d4b297d01d603e85c104ba2992039c21d037901ae13382631642063c00f835f1b3e03dc7ec401f80f2098c012807d00d6085400f94990e021a5419f92890f1e1d7c6ea85ae803f01cc0358c0f00ea153419181770ab6021c075825d003d01ce0358c0f00ea1534191807d00f20a3c49c802504c6352c43f832906ea20f43ca80e50e72332200fc07900fa00941318d4b00ea007c49c94990d421c0200fc07900fa00941318d4b10fe007c194406b80d6031c03a4071a53a178200fc02500fa099c3bc84691d060bdc00f8b7e80d703dc01780f901b201c40bb820d00d606e42d68dff0572013c1ee807280e301c412e80f7004a098c348858480e301d4043807101d7213c2ee407181ee01e40128453084e01d4043802f01f20364075807081eb4f9c08a40718c8a049c10980712af2379c4508597117903ae03e8b43022901e603e802504c6352c133890500f2156c2bc83e901d603dc12e858501f64874545832302c503ae221917b00f20fa42bc855b120a0f341318293004a01f413380eb01f603d490e93cb0b4a00bc07c80d901ee083400182a1264a42f40ba843a81f701f40128d4b04ce1fcc0718df30efd03ae131825d00f208542bc855b088603ac221917b120a00bc3a940eb804a099c03d8cff02f2206464b40798886241403a802f004a01f413180f701d603ec12e8f4502ee01e48bd814f0ea6161c1a88945043205448a1414f888645ec07c802f024e241486483cd0526009406c80f505424c940f8874d0e323c3a07ac07b0f1233ea03ccf4502ee097407d80eb01ee098c03a802501ea1a441018853029e00940bb8691088624141e68075010e00bc07c80d9151616b45658079264a131c26b86a480f32a2c149807929823ad444c82bf05b105e66498987239e4a4a0bbd55700e9053e5fe856119f501d6131807d004a352c149826702ee053c03a8d1d16ca32a411087950f1e1f043af8179079a066467c4179804a0a4c03e8d4b02ee053c708807504ce34745b28ca908a608843ca92d70f1e1d7c3e08739004a099c2138cf918524b640bc8423084a2f7c33b918e80eb00940a78e1102ee01f46a58075084e066c59b8cad19261b8c9ed81db0bc60e44410881b0cee1ce43e0875f101205e40cb8423047609dc8c788d083b7170412e8b9483370094a5f8c590d7209743d48bc080eb00940a78e1102ee01f46a5829303360f3403a8b37195a326c64986e30b7e178c410881b0f821d7c0cc419b804a114a03ac25d00e9053e0bb814f03361de403e80251a9605dc0a7819b0ede296c5b7864104ba2c0c62c84ad018223fa0cdc26710b601f40128d4b09d2497c3fb86b90b8220240ae82dd04ba2bd20aec25d1731053e0bb814f04ce0a4c0ae8b3919624d043fb8c950ebe1ef40ccc425162a30a20bbc1770332066c0aec1bb02ba49fa0cdc2671641053e256814e833305dc03e8199033606640bb807d095a24fc93f419b895a066a0ccc2670b4606642868966833305dc12e88ff174a322c7508ce10ab637820bbc02504ce476a0a7c02500fa099c49f8a5715ca4ad455440f581ee161200bc0172815030e1668199134a255203acc59077500be07c80d9002a030c48283e3090205dc07a910f1e72441c889851b024a01d4885802f029d03d60618905002a12040bb80f90cde110c012807d04ce098c12e80f51d2a15fc07187f30c2a0314374876503e6119207ac02500fa099c8a193cb06d22edc7238c5906460ce41a0826901ea218436e8dc7243505de07c80c302ee3a541f180fb04ba11d424f83bd035e139423241778ee6009403e826702ed03d65778d171a3d030e00a80c3107203e407d825d0426009403e811508ea39fc24e9189093e19740d784e48187005407c80f704ba084c0128453084e01f413380d90b66120424184750cde44f473f80710f0e030c36a85d10c5501c677188990b5a31845654025804a03e407b80710bea03d2051c4d113260d7c64140718896009422393451e89012619f807a804b097407b844b04c6111c03e822b0312) (ReplayFast.packedGroup 6 0x4f549924091841603d400281452532201436a80910b8e04ac2339207087a114a0a5c1d5137504ae10580f5244a029404882c1100a0b4ca9185fb0bee176456581b9113204ac76889ac812317dc10580f525321b14912880505a60294a918005022a06e444c812b0122109c229412b8bf617dc10580f5100a548c188411586164654087c30b021d0296a91820b0bf6020c07a86fd014a051426a88050216146447d40a5814a121407a86fd010614640bb810b0bee548c545825f0b2a17f42f785fb000a17a447d811504d236f40ae4115858e30f42c9861709321324a6984d2814b17ec28985fb0bee548c54580f504ce00741e981690cde1cb409580be81071d0c07a8177010605a40a585fb0016136a041c00508a6172c07a8267003a02940bc8083022a027444e816e814b05e407a85f7014a004431289bd267a424c02d85fd062902960bb80f5000a099c00e85f7022a06641f3854b0a06066c0d781b5113a063c0528fc483371cb4ad34199a12603d20c7cb1f0b05052e0bc814b299204542fd80ad01ea05542fb85d91f92082c4028f8b0c4a18647ba9185111a3ec414985fd061619ca0a5c11502f2052c00285f70016097c2ca8fc50b05052e08a80f5000a099c00e814b266202fc36a809d08a505e6133850f01ea01fc2f581158bee26f207ac00504ce05dc07a83d32676016c08a8479093d03d60bb826704be082c132800500d205e40c780f50646185450787f31e0a1c843c987612931063e0c7826702f23b3c0bb825f263200142fb8269137a08942ca81950b6e0eb49de8fc50b5d063e13381791d9e05dc12f820b04ca4c6400285f70526063c4de95a7044a11fc35787dc831f0a4c07a8a7a82f305dc133820b1d2200140bc818f05260adc07a9460831f05dc133825f04160994002806904d2063c085811529324f9ca698615141e1fcc78284ad0e422bbc3c9837a831f099c98c85f7233618920bcc177058e031c1344093800a024c0a381770b05024e04981778bf6028a049c16f1bca00fc24481d50bd20014229858301264624adc86cd08621324269926b0c8e17dc2ce815d93521892057c03d0a75028e0518ee10a6e19ba051c0a3000a099c6b384531b86565c0c68123087a02bc26091fb0dea0e543378267003a02bc20588ce815f20e426940a38726082c31780a30bee0472051c5f7000a0e4c12f826512ae220450285951f8a37842394005800a120c0028ee104ce112405793bd002a14dc27e82650cde13b426883ad0146342c2f940af84ce0014057825f1dc214dc27d844504ca007426584d11152120c20985f30bd2048c4c980c3014d00160ae85fb04be00140bb8267089202bc222801d02f2020c0eb829d00fe26c40a391d311f5030e06182d082f305742fd800502ee099c22484452632569c281930f04ce02bc47d415d8bf6097c002817704ce11240ae844504ca1bec00e810b12ae19c433791fb072a19440bc808303ae0a7403f8163136200840b38223052220e4133944f01b505e62d8810a82ef057422482650df617dc1338177021619c433789a30c7e18dc06d417784ce02bc2fb80d79bfe0f6c565400584ce112405785f70bf6082c12f844522f6001406b85510c1204766ff8acb059206e206bc66f12ae099c224844522f602bc132801d0bee035c20a81631d2204743478a8b06b6555c1aa400584ce1124002844522f602bc0ae82650bee245c08541638106075c257415d8892111413286fb04ce01a42fd825f015e058c6c1805b078e17dc0ae83131379058e2fb826702c63f1450e8cb518fe2e6c4de87ef042a0c120b1c5f7046505762fb8624829f053c0a8c0171445053e0be81c12a0e1cdc39092e704b62e820a4ca9d139a2adc5588e05089d042e085825f1745042e085807d015202ec6448d4f1691042e1338a2480fb01f4133825f174628942fb85fb088a052408280bb1c3a099c2ec82d301be1c748e6814f048e085405788990ea2042a0a4c0bb0d6e17140a4414f8176092492b86b7029332046a78b40821702bc47a8ebb159501f65a4895d00fa28946448149021613344ae8c8900fa32fc6698a25067e0e844749451088a33120a4c0a90741042e4ae807d144a32240e68c3519c2042c5a4928f0f2a1c8c5d180bb264650da09cc299032d042e644825f19ba257403e8a25181a2d22082c1c1039a2cc2081c53d0a7e42e207dc1cd0eaa4a048b640f98a0a08149b240f7817602f45ce40eb8a3e1b4a072c87d2465031e26f8295015a0ad414f906280f31d0c7b940758a52138a035c5290ef900be1988696804b316c1ee810a803f341c5f14017802e01d441e801700ea01f4017818104ce009467c84290f2a1ce400f8c01067201ac03d811f121e133c6794017818e01d40358263031e007c012807d00f2036493f87bb020a213c71180170795036619183e5123100be063802f01b212240c7802f01ee3f14594858481b301f400f8973031e00bc7e2825d0b2a1612063c06b0c72031c012807500f220f467d40c780f201d4063883d04ce009468d40c780f203642218075004a039406385a529be31a412e8bb0818f039403c80d9088601d4131801f004a01f413385a5067229dc06340e580f220f403a407980ea098c00f802500fa2fdc03c927e81b3009403a806b031e007c03e85af0e0209a42d2833901b2))))) (q (q (q (ReplayFast.packedGroup 6 0x7e17681911612007c22b871d0fd2132c4924191803e2fcc1768bed00522c2200fc4d117da126c5f1801f05da11045f380bd129d007e37283a717e62f8c26783cd05da2f9458481c117d6128c2208be7017a0fec0c8831912a6007c21181550a46490c25d87ed0fd21f243fa842d0d6e4a2a251cb0917d605f41768bef24f20c8c250c14104d1127e3a18fd8893b2fac5f78bf305da557c584446d85da2fac5f78be517ce3ba43e6872508ae2c22051cbef17da0bb42368b0917da012c17682690c72028c388449b831609a224ccb0917da0bb4236d2af17e50e9e372826903162fca00fca6d074e11b400f43a7895209a41d38be8891f1ae460c418b8c7219bc2fd83cd031511b6a91815509a211b223fc6eb0741062e26880d8828318e4096818a8233050408c44738076466c6c7899088d3485c8f681a51839105e374841688cb0514326445b87a21a7222bc1c117e111562938628889b1b948ad43a78aea0e9a225c3e90c4503a62ea868c813f027c07444478bee26ba221c0ef1ea510ee096844c86c30d0c1b041b7836e331a214cc630535076608681d8870f17ec1c341bf866606fa210c5fd0d590e6e1f082a0871b1344556401b869a0e041bf801a83470e3446f81a307350ec617186a8852b16fc14a41319ad21612012c601004904b6701804b8bee012a032ce41011a04c40968d05042601941fb412f825e0ec220bcbd3033e253a00ec5d3003904ae26792770255024e0499082882b09940cd42418ee60fda0fac25f27e100e601c8f8283470734101408383ea13740d1401d803a090200bc0170105058e00e81628293005c0a4404b802e012a05fc01d017d104e00b93bc854b005c1524055802e01521d3c01d074d104600e860487fb00741fe439b802e0e6a0b5c01d02d5103600b84a6870f005c1c3440b802e4f42201c0170f610fbe00b853487cf005c28741ff802e07fa0bfc01d02fd0f9600e8766805b005c01643d7802e24421e9c01726750f3e00b8a868797007471c4255802e09521e3c01d0ad1017600b805c877f007461743bd803a26221ddc01d0d0d0eb600e89f88727007432f438f803a22e20c3c01d030d0e3600b878a86fb005c39a437b803a234a1bbc01d118d0dd600e88c286d7005ca38433d802e51da19dc017141d0cc600e88b2865b005c9e34329802e38da193c01727110c9600e88ac863f0074451431b803a227a18ac01d113909ae00b826a83bf005c0ef4309802e2752182c01713dd0bf600b89fa85ef005c50342ed802e27f2175c017140100ae00e802a85bb005c50842d9802e276a16bc01713e10b5600b89f48587005c51a42b5802e28ca155c01714290a7e00b89d8853b005c51f4299802e289a14ac017143d0a4600b8a0a851f005c51e427f802e2822133c0171455098e00b8a2e84c3005c501425d802e283212cc0171449092600b89f28467005c4e1422b802e27da114c01713fd089e00b89dc8447005c4e94219802e2912104c0171381081600b89e88407005c4f341e7802e290a0edc017139506b600b8a168337005c50c4199802e27920c7c01713d505e600b845482ef005c22b4169802e284a0aec0171481054600b8a1a829f005c518412b802e28e2091c01713a1045600b8a3a803b005c00e410ba7be07c207ac0b10892111400286f70bf619bc2408259015102c607a8d788157253405580b081ef1d0c2378d691dd9036e00b8d5b08ad030e05480c2811f023c80240a981b604541b9810b04ce02a4222825f144a073407b80df0e422d243c9945a8153097c06d811506e602a4085826706fa045406d8373021620f208ac2651912036e35a85fb04ca18e4320826701b503d600189008187030c06cc01708b5030e0618cd1168e134466f81e7029e321a061c4cb0186133c66f40c382a2335c0148b46815f000c10940a7846a3f92052c41704fa181a051c0d91b3d024e2408483002a144a048c7431fad020e00e83d3015d01d62fd80a301ea01fc04895230bf617dc56585eb0bf6548c0488f810122548c2fd808300ea3da415782688123029c0bb8093014a03d403f825f012217ac06185fd022a0a6c13440a782ee020c07a85fb0416548c09582650216146c04985f70bb206e4188853f01ae157c409880f02521d3c40384830a36099c00e85f7024617a475a80a708a20acc4689393017e0b3408b8f7e8257024ca9185f702c1024e04980a504ca23b2049c25f0256085413280910106001413380690126312c9aa86a7039e02ec782871d0e4247343fd8ea3048d04ae1328083025605dc085412baa4617dc2fd80d7019314dc9ea4093814a097c189819504ca0b1403a8647012501d60528075058a032203ac0750122548c2fb815d02563ad20aec13301e904ae12f80c280eb046c0489523041617dc09581b90192046c1498f9b111601d47ca412b8bee17eca9188f5010634ac3a491650bb2479c2fb85fb2a4623d40418d2b0e9a17e401a80910526029407a8155159604ac69e8fb88257046c14982c11116357c7fd40c9814a0b041499523041617ec04180f502aa03242fb85d911ea3d5c7ad8f690a7e0b5417e855f0f06203a064c0350bee176447a93ab01fe3e247dc853f01d5024e13080830bf6378408585fd035a192405280f52a46099c00e85f700fe0c241e383150d76126421880c90126) (ReplayFast.packedGroup 6 0x1c5c04f814081d7064c3b4403f82c600fc0758441015217ec222825f04ca17dc03a952315aa062c0d68151021205b42238481031904262ca84410bee2654084418b888202a413285f70bf6097c22280eb02c601d4a91818f0316010c1f0949915aa35442378eeb286e2e5c59d899506460c2c24d80bb25220a8c777418f973232b405d81cf22961c7439091cd0ff613a435b929715a9058e075844502c6063c5b4818f02c61104054844503162d9a0c7c1630bf606dc0c788390409063e075818e836f110405480430bee01d41f081b683c7029c7bc41b78dda074406e87210f26453c1ed83230b5611bc489822e82c71de43a180eb088202a42fd844504be010c2fb816302ba01d40c683e115aa11bc4ca835106161abc2418d4305d5063622080750e8602a42fd8d5082c71d0c0758441015217ec222825f04ca17dc0c68e11178201d40b1418d8bf611143a184410152097c2fb818b177e01d419f81638bce053e10a8ad4807f03ac22080a9088a00fc67e818b19f500fe0758163007e053a0b1c26500c61bb403d80eb04be06dc01fc265088217ec054818d0bde17dc620803f02c6379c0fa85570cc2108418f84610a722ff43578f40836f30945d740eb888202a4222825f04ca03ac03181b71a96060411087950e4612b4133820f175106de075803f01d6063413280630d26110405485fb1882058c6f381f50cc22e043a1807b068624320c6c44100e903ae2d4844100ea110405480430bf617dc2ec83e10d163c7c240848308863c2c15d803511a2151c075416d864649fc0b6841481eb0d7c37883550d0a03d4046816918821cbc7208321021a17bc2be40f58892097c191809f031a03d20b4c5fb02d201841fb40f5897e03d204fc09f031b09941af816d8bf620e204fc44904ca077c1af86af0bde0d5423086850e8611042fe825f031a09a40db843b098e0c841d883ff1882027c172816c836f120c10b829b061a0ec20c6c35f0d5e1d0c220917b06be018421d40f580f6018c1be87790f2a1c8c07a406187e2293c378825f062610840ca84490882077c620805d80ba018426b8c0882d30fac220825f062610842c08c4082cf26f404784511d69056e03a8c4081eb099c9658ba88087176407a81671882056c2fd818d051a05a40ad85fb0bee010c153418d8bf617dc0c3c743200105a6abc814281eb03d40ad85fb0bee1d0c15340f5aa46056c2fb85fb03d6059c62085fb07ee03d40fa416782b617ec2fb874300ea11040f5917b1595056e0ad800500d2059c67d807b02d2099403141698dda5384131416782b6059c05485fb0e8617dc060826511da12c20b3c3cd00e9058e2fd803f198d056e2fd815b007e548c6a8415baa46310401f85fb0bee097c2fe85ef1f923e047f1899b1aea02441498297055e2b2c7b483131f72043421082e30511050e1fb8cc701850476238811c827b026414193b28277071c5a58c6506ca4b1c0bd8ba5080a04f409d8ccd1c3630da098c1ff0676038c283857e81eb10c43c09189184613ac2fe8176810300540408fc5137a3dd40018fcd0a521e1c7498f8b1f9618942cf8d331f62124430180f5002a3f0207acbdf08961d1c0f18fc281973f0449685851ad23f2c10a8fc90152030c2ed80cb03e6092c31285a304d614241a78b4b05322e940e0891f0489032e6b48b3d1f920e5c7c580cb1f8a0dc2065cfc91f16030c6b48fcb1eea389c7e185a508b5002e00584930196101c09840cb9f82379452540a3857602b2005c4930906002a03ed2291cce12da026c04d01ea032a026c0cb04ca013493981d702e61114241814323a6028c03e85fb198d032e0bc8133009a49cc0eb8e3102e612cc0a180cb09a2056c00a93a102c61bdc0ec81670006263c21e95710921059e9d0812d02cd058e9d0812d21c24c4c0b1816798062fd4a1f8f3082c714b465f93a10c8606da0adc0cb009a12cc0999273031a120c275848504d232fc66382db004a0f0c65d40cb83ae01340658173028605e4242832526ea19bc3288533081e0dea065c483019504261cd81ea819713ac0eb804d1c62042409984b302f212143a1843b08660a242488268814706dc054404d809a1384002818702f1013603f80a3000a05e40b3803d03ae0132051c1b123de058c09984d127750136105804d04d5018e64b806302b631fc051844904d5018e1768c8f02b631fc0518ed9184e04fc1b3816904be32541d38c8d00c602f42df8181038e032c64c932700f5032e0518169099a01ec0658c90874f10fc051415b81461bdc17683cd03160e9c0eb8773085a056c22e825f1b6e1d0c59088fb04223cc222ec0a3074e0bb40eb83cd0dee10b40ad87730e86102c47d442d8ad6194c33843a785da323c255818085db0bb4051918908ba01ec0b484cb09a2324464c817d291e1fc439d950685db0bb426880a285db325c176807b192205f432a80a30dee05a41d38b8f0176309ca18801f1b9a117c0c0958508ee19621d3c07b0146097c64a816905da3244268955f19310bb626580a3992e05a464980a3018218e403d80291931028e63f8169192e062c64c8c93005201ea00fc2ed0146109c00f8bef017a11b42658bed0dd2253a051cbe704d20e9c21f8b09003e028a1d3c01f17de2f8c0c5849917c6062c00f84cb093906462658b70803f064400f844517cd)) (q (ReplayFast.packedGroup 6 0x84a100c8d704c104ee14f85a304bd010606182991696010423f8c8a801f003c00c807f06e904c611e826080830a6412d8ba50176030c2e08b4b03820c1c14c813119b604ec55d8b4b03820af40588c37199a04fc18f8040827704c466d8155063204ec10091ef069a25bc1428ce0840304ec18c81550532030c6458ce115660be45fd827d169656c494981f304021e345d291cd106504ee18c81550262336c09d8c8b19c22acc17c865728622fea09dc13119b647bc1ae825b02762e9218fc17d09963352183cb5d060e330218ccdb7054e0c5e3a18fca827704c466d82990176030c8f7834d027504c627380d8800b001409840db800a036a0a4c00502910a9600282a4861f00143314055800a0152186c0050d450c2600286aa85db001435842e9800a153a172c00512cd0b8e002840285bb001468642db800a0f5a16bc00521c102ce00280b2856b001473642ab800a2602071c00501c50a9e0028708851f00145e8428d800a550a144c00510b50a0e00293ca84eb00149e1426b800a4f12133c00523b5099600285d684c30014135425f800a0c22123c005162509160028bdc8487001454b422f800a31e2107c00516f1080e0028a6683eb001456741eb800a2baa0f4c0051891079e0028ae483a300145da41b7800a310a0d6c005051d068e00282608333001460b4193800a32a20c7c00515b106360028a888317001452b4179800a2f0a0bbc00503cd05b60028c3a82d300145c44163800a307a0b0c0051a25056e0028bbc82a3001457f4143800a2b7a095c0051a3504960028aa8821300145b540fb800a05e206cc00501b103d60028cfe81e7001467c40eb800a2bb2070c005196103160028d148153001468040a7800a347204fc00518f501d60028d2080c700140bb406186360ba2021c03527ed00fe0268170800b17ec031809f007e029c2ec80630bf600140348143007e010c2fb8743113223d441d81250062058a002c03f0bee0014a9185ac800b01d41e685d9008613bc407880710161c1401f8063000a018413285fb0bee0fc41058743023a2a2c0dc889901ea014c40f8293058a03ec2788160814f17dc3a189bc807f03146f2807507e201a412f8595042a0f340028061007e010c2fd85f70bb213bc409874f01520c8c19f833900f64c945ef80a6815349fc0e6947d01d603843aa85e70e3a473405440c5aa460312075d47d254d031612f80eb00c2001419185fb007e31040f980c524fe51f2075c5fb0bee23d42ec8075079a0014030803f04be010c237858727620594620881103e61c6406280b90f6e01da062c215039a037c97e871d0e4247343fd8243178e02a64838839178101d601f845280c7018c01f80c500c600fc12f807501523102053d325014e2f5a054c58101ca0c5c2104075aa46018c1f1803f04be010c2fb85d9151616b46ff8865011e31042c093f124660394210898b061e1ca2031c3eb00e9001601f80630892001405480c5a68a3102054c5fb00c6027e002844901521d0c2fa406380c600fc15a825f05aa080c03080c502ba4a3c3ca873904ca027c92b81f31d0a085419f8c4100ea02343a182230b0a057c0cb40c580c600fc15a825f05aa0994030809f24ae07cc7428215295a0b742fb952315160d4407a815a813f080c19f81a30ed2473439c878d251e04ac0ae406380c200fc12f80630fea20048e687970ec20c8c19f85f703320b64a91870680c7018437681d109d1018601f826500c2018c64f84d104ca00fc03082ab04be2e4405d8c9b22961c7c8e3845300c6327c2fb8b3524e2315464e814104ea03d2031c265007e097c0308b91055602ec0318c9b064e4d2a031c26500c616a401f80610bf617dc224800519021d0c33f8efc80c30994031825f0086027c38e87c5018a0b5c05e8061172a112405480eb17260fec21583d106322bd2075c25f04ca03140308b95089202a4002809f0e3e1d7c03185fb0bee03ac10a84cd15ea1b0c5cc406184be099406282d700c6027c39087fb0e3e471c38e87c5007e139c2298d190bf617dc12f826505ae073c05e934b1732548c47a83cd0086176475d880b1022457438c8dbb01e6165408489791f323e4c20e80611f1d042612f8265021205045cb4109841609940b440f3951606e4191820b0b5a26f43bb819715e9031604f871d0f8a473413280630b8a0314a56824724ae4b5495f92f3042a0fe401f810908a6099403181510e860f3402185fb0bee176447a8ebb10221e840799325274637fa079c053008614fc1e685d90bf617dc47a8ebb10161c141da88110e320fc42d681e9095203cc25a8163a27a11f47bf415183e609942fd85f718ae3294959874308f211d408e41098bf617dc2248005015203ae3a18ad4813f099412f80430bf617dc2ec809f01d602f422b8bf101ba071c3a188f515ea04241ec80c308922cda084c069008617ec2fb85d9257e04243e682150ed62b5444c9257018603cc1f181268213171408492be81d709940d68743089202a4002825f04ca0b5c06285c5008617ec2fb8ad5042a03ac1234109a9b2091a04fc26500c600fc273845326e2068c132809f011a04243fa92e502a20eac0cd410984be099416b91cd0709027e13281db04be099416b83cd00861764277880b0e0a066c04f87f5239a1f1492b8903257d027e13292e502a2) (q (ReplayFast.packedGroup 6 0xb600f802d0b4a01c405c8a4d154e03f41c640b9805a169400f80b915ce295406c80fd07562ba207ec6e30696032e8de882110824a0a05cc02d0b4a007c0098a5900f61b8ca6e80ca80e316943a1801f06e6073437592ef01fa13446db893f29ca52fc0388fd90f2a16ec1ad872306020374034878f0ebe156c05c814f047103f6375801f005a0e8452a40b9839a1e543c787230ebe037406f87b7016e02e403b87130e2a45ac3a4821b047208dc19c881c81db10fc2bf40db864647ba065c4cb15c101ee57784d115cd00b62d2801f005a4abc3888345001900b627380d900c6007c09b8a4711060f3421381cf0dd249246f9915b2686253c3fc87f70d7e16f42dd81a1016e02e43db87db0f7a1094211851d07f203b48bc83a90772125c529401f84be0824016812302fa060400f822304aa1ba48f187f7238e1ef42d280db1be62f4c69184250a3a04041a2881501b1007e268829f003e097c0ed802d024608241b0928e803f134414f813b04be1b8c104834b005a048c99f883f102e007a016c4cb005a133c14f402d8412088c1b1825e803f211412d8232803700b403d801b003d01ee01684d11b6e0dcc01684d11b3e0d7c16e849e809347ec0018940805b09a402481a3005a01ec0a081630052091a024c07b094250fc01680fd2492073c97f80cb160a007c02482ca81fb08a4065c02d0196003403d84a105ed036e2478564801b1ba40e79249268655648ad87f90fea1fdc40092ff0d7e1ae42df85bd0b76253c3c287e90ebe1ef40cf81a1016e02e43db8423084a0e2c1ef851d01b603b425e84091a821ee438680d30e8209cc1d2800d0c1503b647193030811036e0f081e5046d003628e83df0716036c3a780d3280e08dc0f28303001a03b420487b50f4a201c3cd84550e8a041a076c4bd08c6209c22a40db8f7220bc20484550979034e3ad874f0436501c11b40cb805a168c06581cf01a6492494393432ab200bc3fb92ff066a16ec28d875f0f7a2c14226934b084a02dc3db83df01b6218c11b40db8eb2086a069c02d0196007c1a09286819700b41b1822681570ccc388407b805a0c8c05580cb06c601ec38882f680f701ec1a780d305fa032c05582f10059034e01680ab06461c44065c0ab005a01ec12d820f034602ec0e2802925ce058c38e834f037e0912055c247044e01ec0698b17069e2c1c06592c70155034e191802d250e089a065c02d039e089a055c25b15e101ee191802d24fe007a016c02d033201ec60d85a30dc60bac58881c125de02aa03dc07b0157096c5bb407b85d62c440e0837303324b9c963871d17b61b5c8e6868508d100b600f8b1105d606640888c008043002c249401b84d2004e37f825b03ba47bc1b984d10e86467c1428013003619c48fd82130cde09f43068c090d5200644388485090200b466383f721920a9c4ad80cb1f0602ac17f401b80260a148f7919f0e86134400a8003003611e402c91a70536008200dc1dd0dfe000c9ba86510af203ec009803f0ae205ac4c7894123de1d0c00a8285233e096c05884d109121b7c265807b003221a41a6801b044a01ac48b82a680f701ec1a683bd137e561a03dc49100430b740354013842219bc32081dd0dfe0844337842d050a47bc8cf87430162134424084cb090a0224009843f00160fac0a980211b7a01ec2b78c39187e05b4aaf827e8027134476d801328c2008405582a7009b055c069402185ba23ec7f28b151f05004e009802122820c54026816e815b094c132409987821aca035cfcb200a3e0c7f28efd056239ea01cc03927d2424201bc59b009e25a201ac4cf1966066c2658cab00522cea015cc51196500261f8802b04f63b5400583cd006e423c80b90a1006a1d1442e935107d61e6c00480fd09ea17fc84a870507660ed4213848b01b500de1f8866f006e002c149829b04f623e4244884b0e86059a01bc02b0e863e141f8802b0e8611c41e686c11ef100d680b82b3214100ae1f8802b00160a1c3378269059a09ec03583cd006a2c54821403584d209ec1e68271208a082c80e94a11ac2458c118823d027a4082015c00b04f60f341f8815f006a0a1c3378269059a026401594a1006d02661438b14805700d40358fe3225e44b401d80ed247208c489490d1022e026401540378aee082c85d400b879a01a4005803727461e6c8ae82bd015a09ec11a82a306320a4c36880ab0576110c10590b305160b4c47383068517184c217861b051632848cd4319806e01a443b800a854708d413d8fca846b0a8c39e82a300d2002c01b83cd057a08d418c8211162a0244149842f1b690c66151803704224332151c3eb079a01a4005803727460a8c3ce91650a56082c68742a38b4a0af40568037079a01a40058b1505460a4c118823504f60fac10583190642116c86590d7085e43ca190c319292e42b421790aa806f01a400582bd015a00dc13d83cd20fe148c1cf879d22ca082c108904f20fa14fc90243199f16116c7e142bd80d2002c15e8523011a0f3419093a3162a1e74118829322ca082c10889731f163f24a9e85a508b60fac18c432180d2002c13d83cd07d60fd483b907d0a7a0e6418fc3971eea55c428a4319a19637947e1430787d6441a15ec3cd04f641fc034800b27461e748b2820b042242cc3f5910e81ff03fc42e4299937a0abc75a427da7e2) (ReplayFast.packedGroup 6 0x26e26880d8812f14647e7401184b60042044c2050b821594131401181b200440bc810902ee070405d84d125ce1c7438f81bf0ebe08bc414874300360b948f78323025a08e411d8fcb042a0a64158810c80a308ac580955f17750046020801123de0c8c0448051160217041c8867909962d8a044c22b0b820e4433c84cb022901462d180fc802347bc19184d1178a2dbc03a8219038202ec00880df0e3e471c028806900de04e4577405189a22f1410c81c10176037c38f91c70e8620a400d91ef06460144577819702360222028c11f2521010606c8051002609642688041054e030c07e8b4880a3036402884d10e860a9c09688ff1fb1014604b821104c208f406c84d1054e0c8c02880b10136381c04e8743025a003c56581b9113236ec8ae880b0fd63e0a04ec09b01b2025c10a832300d2134402082a7018608e43b1875f0e46206c06e82951c59026e06c832300a2025c1088261047a1344153812d001e175406a8e190e862a9432886532b2e10f490f851706be0a4c8008f831b723e62028c26101b2134415380c3001e09646448105061a113c3c78cc50ebe014470c409781b2134402080c300fa156c04b809b04b231dc644409b89a20d7c04e86f701620c8c001826109a204b40079437025e06cc2ae809b0f4e38643ba8148813b15c42b586f700060984268800f025e04d41c780d106b5025e03e800301b21344153812d001e025c84390f901ee42dc891804f1d5d025e06c84d111fd01f6007821280a3085411c4045937a0ac4047403f9c3203ea008cbc516de31f449d8218801f0044701809d0416014400884d109ce1d0c0568a8b0b5a00fc1e6800f04c2094459782b900fa37fc1e58070801f00440ee803f04161d0c05682b9041a025c03880e5001e38c46828045075900fe105874300a2187c008820d0cde0ae456a803f157101761de801a80a3082c3a1809d024201740528743013a0484047801109a20a9c7c18485024202743a180511bfe02944de95931d69014605281210e860274047800311ea26f400884d1041616b4059889900a203e415384871f0630547b540f9813a1d0c090820b00b902ce3a1809d0242082c059805d80ba03e2059c0110e860274090808f0416121c6f38775016502963a1809d0242023c001820b15a9027600887430496029413086ff03ba47bc1058313013a0cac00d8491090a074c091c95b00e10486701801080bb004402e85b502410176008824b04c21bfc0ee91ef0626065404e86a91cba0ebc0de843f00b904863a1810d890a023a072c0110e8637f415c80b3a4e601c204bc7430416390404b40a58022092c05291ef04c1029600884d1013a0c2c2848356813b092c130834d0a11025e3ba807080cb078c7e740118022025c032824b04c2142418580e527e20a9421c8437128a0b9c3994065802203641f180ad07d20fac02587430572019403840978e86012c545801100961d0c125826127e2082c312846f235e0432008c04b0e8602b403180d9084e45e4130820d041602cc0908011054a0e041898195069a0d3c19586a90036025c21491af075e1ffc27d83bb09a5025e3a1804b00c6109c0569179041a082c059812101b20044130819506260d3c05691ff09a50046056917904c2004404b843d013a06c40d481b524761c2cac59217070613ec05286f91a71025e0569179024200441ac820b041a0cc429b83f680231d0c05691790c4a048413080eb06da048c21e86c70d9e163c6fc838325ea004400c81d51d7a250c04b4123836206a40da870b014a006c15682b11eed02ce2d688990b0a2b2c05984a50246023a090c0ad04ae119c21e40c7858e031c00d410d82ca01c2085c2cd0536006a056c0ad090a1d0c105812d0f0e03e63ba817100e102ce001812d15aa16b4565853d094a1eb4382871b10161ddc75a84872192158a056c743025a1e1c545808f02420834565820b15aa16b40568293057e02cc44c83890a7a08b444d880b1f063dc46d98f7281671e1c056820d041604b456a8acb025a0a4c0478129024e1b046ff40ad8f0e04b4056820b0b5a08344de82db011e2b2c0908a8b0036124415886df234e142c27e8f7f016622643378a7b077e1e02059c48d12c502b60968787041a2b2c090808f15160e04105825b0b5a042c00d8491021a15f407c858d015a02cc2138899094a048e8b7822c82171e1c106820b06e604b44de8acb1da22a2c149835302460b4c39582fb05ca1e0c7c1874b0215048e3c3812d15160d4c149820d041616b456a825b15964fc444c853d1136048c1728f8282471e1c106825b025a2b2c10585ad27e22264047822d10161c1425284270026018a090c20d041604b43c389bd0b5a1dd43378171005a41c208bc5a302ed044637185a31c0104061f5855881d70adc168801a8173007c1a2871115d2557c56e4071830200b6016810101d601c40f3804b03161de40928111017205040f540b9805a007c03881e70ef2049408080eb069e090c0bd80b90a0104461a283330036090c083c647059d040600f802d00e2079c0e781bb2696049405cc0bb04b6080a038c02d03d600b426880eb0b52007c009826106120494110834125ae1e443ca878f02861dec39c87230ebe2fc411c81f5042a175406a8e1926c207cc058818d031e04fc32782e104da1a3c12181210315)))) (q (q (ReplayFast.packedGroup 6 0x1cc13080471bc201ca03fc05900aa01cc9db826080ab015c1308059012201549db807b94d60014334809c80b301fc5ca800d05aa056c03d8323069e2bf402c8bc080f7025c03f8b95001a1d0c0258afd1fb20d141a5801b014a041c03d409782b616945d44091977e024404b407b812e2f0202bc00d04c100be00d800f028a119417786af1dca015a006c07b09a200bc006809b014202445df40a1801e028204dc4d1003e080c53280ab148d01ee03d800d0136007c1018a6514d64abc523409b80f6003c002826f012e2efa03dc07b00262f12006c09b001a02945e2809b001a02942688bbe814b004c5e0863901820012006c155001a0294002400d801a025a052c579107219a404d809d89522ee204dc02f0cf601ec04d8335013a01cc0e59465000a19a45d3409d80f60b54017833501362bf402cc0591751026e0ad8073000a19a425481d080f7004c0bc802f01b619ec0098005087e21341c8402f971600bc03d8b8c805f2e140b4809d170e0c1404d802e814309bc002407b95e60504191809d170e01ec182409d802613445c68af3170605a4606830481370c140b48b87250e0d24579409780e62f12048c26102f20034115819d259e2c02006cb01045629a40bc800d0036047c20b400d852608ac3498179175a1694006407f86e6098203dc71102d101ce039822a805f00141e685a3039e0cbcad291e326961134943802f0b7616f43fb80b7066a146c2b1875f01a6204a039c029160101be6f0801a80bf05940fb405b85d20ad465540598dc616840654057825a023c75a82b3137901561a78140809b1c4400f40498b4e0cec071802b255e1fca020c20700c20a04011403f8b4600aa012c353003500761a2801a80330e742cd4005800a0064012826101b2134437b835f06b6007422c803e803b003c0128049000a0364268801906be084c058835b0dee0984020812d00be116400e83fd0ce20c4423983768093036400280250ae21bdc268826100320d6c01f820101f500fe039821f06ed00d60ae85a30359009601f8743000a1be4020812d004a37fc01a80490cb2245c1ee83ed0b5901260208743007e009401a812d1bfe001437c866b01ce2b2cacb863c806b04b400180d6804b00fc3a180050df20104007802500060124338821311f619542004025800a19bc1088035003200144ce86f90cda194436f8049072a196401f837f0026010412d819512fa114c9ca8495004a0d3400d403f890600d60028773000a1be4020812d001e00d4001803f00aa006c02b8671023a013420d84f280af015400d803f006a000c00c837f000a1be4020810f0ce20136acb804c80ab00143208034807f004401ac005007e00641a6837f006a0104096800f00aa015c9f38657042230443a1863304b6225a02bc03f00b2122202ac0190216001401f834d06fe00d437c800f035e06c408984d511921724050850b0422096c0d58041025a1d0c319403f800a00d437c8571007e142c0b5403f80320dfc002801b0536003c01f899d098500fe0da84d5234e122201ac66f000900660968019042200d4258800500820f6c33780c9007704b4032403580320844002803b12ca00d400993b72962015201ac0a504c10066020812d00321d0c23783dd00c900663b98004802f0d4400d400581360012008c00f015d00160028017002205cc0eb80d88023006400b80050022010400781af034e05140a381710266006c1af8035090e084c16b85ec806b1b2c6088f408033004404e40178022010401a809b002e0064037819b0682086200ccaab06822bba00bc041006a0b8c04d8019002e0044130823d025a003c85b804f007e02440019087224643e4406874722ba07e40fe82d30a820cec03783c5155500fe02083e1006b001407b801781f600fc00b80050022098411e8427006a122c02b80d909a20b9202bc12d001e3d3c79280530a8a0eda01ac01104c2005c020805b006a015c1f7405b801e38642ea80d516e210f202bc04100ae01c4255816080af073401f8323250a56d43ca403f8022010419182e3007e015c0cd801f058607242df94bf003212b4268829c80af01bc555935f15a100fe0088261002e010400785d501aa386421e803f003e12b40c8829c807f01bc03840198b460c3c0378218802f1d0c0088261000a003c10981890032070c2ad8041002e033a00cc00f27ce017c73e801918de053200bc3a9025a038c19d801700de071c990857f08620a843bf40178676038c1918aab18ee482c03d40058022098411e812d001e025c191801727b213cc0ff8005042a093c12680fb01360d7c1ad82930616087c01f805b079e0f4c23882e51f963e647dd8f8303f63daa01fc43d08320b9401a823924fa0c32002c097002e13cc191821100220984020812d001e386456589bd08a613441af835b015a22641e88dff0826015c2e38005067602f42bf40178e860844020812d007e035c008807f04c2093400b8097002202cc13086af06be0d6c160821d017e11dc08c40b3812e004404d88e4807f025c008803f01360d6a01fc261001e00fc0bf824d06160874270810b017e11ec08c40ad87523874071802b067604442bf40978022098404b80a587ce031c07586130076003c8cd8ee51c9610349ec86d50d9e4a642aa4097825a0844258801100820f6c04b809d979e) (ReplayFast.packedGroup 6 0x984005802d0062002415f82c50a72010401b4009806202140058009058200fc01bc7f3067600dc2d3403180160f342688031057e0b1417280458002427c077807904f24162018c4d121920a4c042800b079a00241608031007200fe140820700c219240114039807e038a018c00100f2424407f9018805b0fc403e4011867600742d340018e8600b4026801500023bd400283cd00610006096801100020114016874300d500c607880388003014c022803100720a4c88b874b0f0600b4024800f0b4a084c0618743000202041f48f9102ca159a024c045006200e414991170e961e0c00787430091014e0298045009a083401c82931aea00c488b874b0f061d0c0004053879a0012024c3dd000300047c78fc11f6a05946f840398036014c01c87430091014e016855b00f900e6000829b000600e2024c4850091014641c835e80931244000c001008b005402640018092006c096804d000600040224049800200141e68293162a1d0c01d40458e860db415886248087485c430946a802300b40084001809a000c00082bf00860dfc1c0810f0e86000415f801b025a0112021c001009a2d6c021800111ae0afc1af84d100c5010e205804c807b15e40024001805a00443a18001000a0f340168b1505be0a1c007805f0e063e2a000c12d00a200141e6802d010605d40f8874d0bf21c640219037096a01dc000820d00790006000901c807b00b481b8175010601440f8874d0e320f3403b874b100e17e402480010079014614380a3208d0136016807c809300b4041912d07e6410a021c02d1de900f60368884805b1d0c0028069004200b400d803d0d7a0aa415884851fb500f6016803d00360014034802110ae1214300403d8e8600140348021005a006c01e838106fe0abc14b827b0532043c7ad403d800a01a4010802d0036019c14340398b9e36d2016c02d09061d0c002806900420f341058211005a0a4c58a803b057e0b140f6402d800a0fc4002808d000a0214038821104f601a401083cd0526082c1f58b15005a040c0219045109208c47b08d8f204100b60af90428053096c026400784b6001a00ec063003a03643a180290072005c00781c1042615e412d8003002a012c00680bb25ce0de403582b504cd007600b80d900721d0c00e80110182016c08d8029082e0e8413380fd195900a63a18039002e036402581c1007a00a4054804901ba456c38f86e1056a134c8e385790822485404f91ab0caa031425480a10059012601480a90ef20384024828d00220302024c25b010e001a01ec039002e03641e6800f0096029c13380f306963bf47cc91bd030a013c42082771d5e3f2a01cc01701b20f34007804b00d200dc06e871f0ebe00f4053834b0e860fc41f583f504ce3e647c1900100723f947f78239011a2234235823f05564a4201ec06300d203743918821006e005c06c8743084e0f34007804b07d60fd413385e11f323e0c3b88fef00a639941d9403780d2005c06e87210ff600dc15a928a806f00dc06c80170cd2096c006800700524c0425480c4806f01a400b8037051200a4a70918b01c100de06c8069011a002c00c80c10c3e005c70880dd0e3e1c8439188090f26208401b92930eaa029a01bccad1b82064a00cc017001e016c02494e127ce0da200bc0d9003200bc191801700d20844004811b1766067c948401d82e2048a00bc07d0e8600bc00e82610032036400780631c3203a469992070922005a017c01d00320364025857b005e1d0c1b6800f12f211bc1098625002a0f24032402f84c208f41e6800f010a0844075840d11ea12c4241897922c60b24032401d8032036402586f3059e007401786b30e8600da017c04b059e0d4c017810b0012459c6eb402f86a6006c1bf86f30e8600f4248810f266a00bc75e401d803a0d4c00d80d904b6009c08f800d0646070447e8196803b006402586f301b2003c35986830d02007201bca8b04b626da00ec3e504250066357874301b2006404680108033012c06c800311ea003c4bc84b1079a014413081df047a00747bb805703de01642378019023e00da02cc2931516098412686270d7a189202bc261047a36e42584019801e25e400184b11fb20dbc00c848700c9015612d800c80a3000c007821301b207041f5825b00a10076323801c80a301a40258a8b042a18e4006841f0506189490e864704d50136130802780e2001c25c920d003602348d78e410e86004499a8490800f01c4003804d0212013401380751c82046c1a59310804f0134013812a809b009c026800d0b820a741948542809b003402683d506c60812026d3010431011ea23801a804f009c009800f005a1d0c04691ef042e02bc023814b0b2a20a421d40278026003c3a18181011a47bc10b80af004e011e096800f0b0a023c0dc85ad079237fa013c14b061620a4248801a801b0034130801309a22f1400684cb001a0984009805102f10036130802700b20034048834f008e028403d404781220284023802706460164523804d0405001e2bc8007011a09f412040478122016400286690952074457d92af0491009e02c805500e6009c13086570df2011c338402780fe016402a869300ae01cc04b801b04c21be41c18027034a026c04a80b90405025600d805700e6001404a83c703b20c7204dc1512ab60b6204bc05900aa)) (q (ReplayFast.packedGroup 5 0x140138017022e0862004c04b003200440048034803300cc18b4017803a012c3a182b9042a45cc0844011800200943798043059e0252006c00100aa00340088017107202240bb40178002015400680010022001401381cb0032170400d85a32b4a00141e6800f0096084c005815f00a6061c00b853f0e860e6410b803a803701bc10c401980de05da00bc05b00620194022401180de0a72006c00100aa007403780d9004e071c00492e10211002600e8b668003003400084d1135638d400880030422083400c83368003012c006800902aa04c4008801500060844106817502e238c400285730af2000400b814519de024c0338386802f01dc00e8997167500460028009011a01f2006c009008e0012004c1310022002400a8003042208340028579001a008c249400d825a01d404380330b46006c26880170cf90026008812d001a0014004800f0426002c03a80870042006c268802f0cf9006e0478cb2801b0044096866f107252c40028009001a006c03d802d0043168c1a3849e803726ac19b400d82620b6cad884d5015e184c0068085063500460988005001e00440108037002a000c0114011801e0014008827b09a2006c0158037002a000c01c402380c2012402892290f3645746dd8022802300140088021079a00ac098800f042602bc02880150092013c03092290f3645740fe84f5295d008e1f480628023012c00d8005005604c400780370ae6000c2b68041009a004403980570046218402f809080af0194039814d00460172026c07f00e1010600a803985ca00ce029804100ae0f240194037801e00ac109401b80360012015c069000a002c026803709a201b419d80e3007200ac3718071038e36bc0764037809a0014005803700db001413d8211041604c4039807901160204036808300460e4c080404d842201ba016c02d05f22fe2016caad05e62a32000c3cd0042018402880011055006607b802d00320f24026401b8a1a006a013c23d004d0006000831e812b026400d409385260bba048c4350035023e14986e6810f0a4c176400d8526060c0064083816a0032011c02300190206066800c80ff0004364407b85260a3a03cc86b003501de149815880eb0a4c19e4073801a0a0400d406d8746006a035c2930659019e10f800c80cb0afc00d4063800241da030c00120e9017e09a801a80b7000480c405980023dd202bc0012121014e000905880a30004827404d80024142024c001210101060008f1e807f00047c140338002428a018c2c5003500b600090888033000404940098012014403e808d0016002419e80692306006401940098a1a01f4042820b011a) (q (ReplayFast.packedGroup 3 0x9c00382f500171d0c02c40078002001402a8027003a003c0038b67163a4f9c70b40078002001402a8027000e00f4334958f107231142548c4c800f0004349800700260b943a1812d007d001e34980050022000402a80bb000e01c40e38005025a000c005934b0b5204ac18b803d05ea0052005c00f0016084c01e80f4801701c400780030422002c17a801505064f9c13a4015800219a4ac781b7095207a2003c00100aa00142d18693000e071c096831702ca496a008c155000f001c00040038002000c006c743025a004c268800985ca00fa001c00100960154006855b002a000c108820d002200f400c8009056a) (ReplayFast.packedGroup 2 0x4096800309a2004c3a180088007002c0028011000e000c00f82f5001a00040018007003e0bd400284a9001e01ac3348290801f0004003800f27ce00541b5400d8002001c14e801504b9001e000800d000d005601e958e802305540148000800f0004002800300aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33069 : (runProg 6 (evenMask 217) (s33069,get4 s33069 0) p33069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h22 h44 h60 h78 h82 h84 h86 h88 h92 h102 h104 h106 h110
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R Z7034 u6 6),(R u1 Z3 1)⟩,⟨(R u84 Z948 84),Z4822,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1886,(R Z5555 u102 102),Z1886,Z1886⟩,⟨(R u49 Z2920 49),(R Z6196 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4048,(R (R Z7237 u82 82) u92 92),(R u84 Z177 84)⟩,⟨Z1265,(R Z4982 u102 102),Z1265,Z1265⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5709,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u127 Z3151 127),(R Z6490 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4364 u60 60),(R Z7650 u92 92),(R u1 Z415 1)⟩,⟨Z1447,(R (R Z5100 u60 60) u78 78),Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R Z5815 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3316,Z6735,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z634 15),Z4628,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1647 88),(R Z5441 u60 60),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2707 49),(R (R Z6055 u6 6) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3582,(R (R Z6914 u6 6) u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,Z7072,(R u65 Z28 65)⟩,⟨Z1065,Z4864,Z1065,Z1065⟩,⟨(R (R Z1947 u6 6) u40 40),(R Z5586 u60 60),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨Z2972,Z6236,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z237 65),Z4100,(R Z7291 u82 82),(R u65 Z237 65)⟩,⟨Z1295,Z5004,Z1295,Z1295⟩,⟨(R Z2238 u108 108),Z5739,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3203 u46 46),Z6548,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z476,Z4448,Z7706,Z476⟩,⟨Z1499,(R Z5127 u78 78),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R Z5872 u60 60),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z6763 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z735 15),Z4700,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1737 u42 42),Z5470,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2767,(R Z6090 u6 6),Z2767,Z2767⟩,⟨Z3639,(R Z6935 u6 6),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,Z7128,(R u65 Z66 65)⟩,⟨Z1142,Z4900,Z1142,Z1142⟩,⟨(R u104 Z2062 104),(R Z5630 u60 60),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z3007 106),Z6310,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4154 u78 78) u102 102),(R Z7411 u92 92),(R u15 Z315 15)⟩,⟨Z1321,(R Z5024 u102 102),Z1321,Z1321⟩,⟨(R u110 Z2326 110),(R Z5760 u102 102),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3247 63),Z6596,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4524,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1515 22),(R Z5149 u78 78),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2607 49),(R Z5984 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3464,Z6836,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z760 15),(R Z4733 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,Z5505,Z1809,Z1809⟩,⟨(R u63 Z2815 63),(R Z6124 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3677,(R (R Z6972 u6 6) u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R Z7201 u82 82),(R u65 Z128 65)⟩,⟨(R u88 Z1217 88),Z4956,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2096,Z5668,Z2096,Z2096⟩,⟨(R u127 Z3063 127),Z6438,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4318,Z7587,(R (R Z378 u24 24) u40 40)⟩,⟨Z1367,(R Z5049 u60 60),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5788 u60 60),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z6706,Z3264,Z3264⟩⟩,⟨⟨Z582,Z4576,Z582,Z582⟩,⟨Z1553,(R Z5183 u78 78),Z1553,Z1553⟩,⟨(R Z2670 u20 20),Z6022,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3531,(R Z6891 u6 6),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z1838 44),Z5531,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6160,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3726,(R Z6995 u6 6),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R Z7038 u82 82),(R u1 Z9 1)⟩,⟨Z969,(R Z4829 u102 102),Z969,Z969⟩,⟨Z1897,Z5560,Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R Z6204 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z185,Z4064,(R Z7247 u82 82),Z185⟩,⟨Z1282,Z4988,Z1282,Z1282⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5715 u60 60),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3163 127),Z6500,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4378,(R Z7659 u92 92),(R u65 Z434 65)⟩,⟨Z1471,(R Z5104 u78 78),Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R Z5833 u60 60),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z6739,Z3324,Z3324⟩⟩,⟨⟨(R Z669 u78 78),Z4640,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5451,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6061 u6 6),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,(R Z6919 u6 6),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,Z7097,(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R Z4871 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1998 u40 40),Z5604,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2990 u42 42),Z6252,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4112,Z7296,(R (R Z294 u78 78) u86 86)⟩,⟨Z1299,Z5009,Z1299,Z1299⟩,⟨(R u44 Z2249 44),Z5747,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u110 Z3219 110),Z6563,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R Z485 u42 42),Z4470,Z7756,(R Z485 u42 42)⟩,⟨Z1503,(R Z5134 u78 78),Z1503,Z1503⟩,⟨(R u49 Z2550 49),(R Z5955 u6 6),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,Z6791,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),Z4710,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z5477 u102 102),Z1765,Z1765⟩,⟨(R u22 Z2773 22),(R Z6095 u6 6),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3647,(R Z6940 u6 6),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z7144,Z88⟩,⟨(R Z1154 u24 24),(R Z4907 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2073 104),Z5647,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u106 Z3011 106),Z6338,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4170 u78 78),(R Z7424 u92 92),(R u79 Z331 79)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5028 u102 102),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2347,Z5775,Z2347,Z2347⟩,⟨(R u127 Z3251 127),Z6618,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4538,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,(R (R Z5155 u60 60) u78 78),Z1519,Z1519⟩,⟨(R u113 Z2622 113),Z5992,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,Z6845,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z764 15),Z4739,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,Z5510,Z1815,Z1815⟩,⟨(R u127 Z2837 127),Z6131,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3684,(R (R Z6979 u6 6) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,Z4018,(R Z7218 u82 82),Z141⟩,⟨(R u88 Z1228 88),(R Z4964 u60 60),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2107 u42 42),(R (R Z5678 u60 60) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3118 u108 108),Z6448,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u104 Z386 104),Z4330,Z7599,(R u104 Z386 104)⟩,⟨(R Z1388 u92 92),Z5053,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z5794 u60 60) u102 102),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3272 63),(R Z6713 u6 6),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z602,(R Z4590 u102 102),Z602,Z602⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5189 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2681,(R Z6030 u6 6),Z2681,Z2681⟩,⟨Z3542,(R Z6898 u6 6),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4766 u60 60) u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1850 104),Z5536,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2886,Z6168,Z2886,Z2886⟩,⟨Z3733,(R Z7001 u6 6),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R Z7043 u82 82),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4845,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1917,Z5573,Z1917,Z1917⟩,⟨(R u113 Z2946 113),(R Z6222 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,Z4078,(R Z7255 u82 82),Z194⟩,⟨Z1287,Z4992,Z1287,Z1287⟩,⟨(R u44 Z2193 44),(R Z5720 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3175,Z6532,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),Z4400,(R Z7686 u92 92),(R u65 Z447 65)⟩,⟨Z1481,(R Z5111 u78 78),Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R Z5858 u60 60),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3335,(R Z6751 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R (R Z693 u6 6) u46 46),Z4676,(R (R Z693 u6 6) u46 46),(R (R Z693 u6 6) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5456,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6066 u6 6),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R Z6923 u6 6),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,Z7105,(R u1 Z38 1)⟩,⟨(R u22 Z1083 22),(R Z4875 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 Z2004 104),(R Z5608 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2995,Z6272,Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4130 u78 78),(R Z7334 u92 92),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1303,Z5013,Z1303,Z1303⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5751,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u110 Z3223 110),Z6571,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u106 Z500 106),Z4498,Z7768,(R u106 Z500 106)⟩,⟨Z1507,(R Z5138 u78 78),Z1507,Z1507⟩,⟨(R u113 Z2570 113),Z5960,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,Z6817,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z748 79),(R Z4716 u60 60),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,Z5484,Z1787,Z1787⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6102 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3663,(R (R Z6959 u6 6) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3978 u78 78),(R Z7177 u82 82),(R u1 Z92 1)⟩,⟨(R u88 Z1161 88),(R (R Z4912 u78 78) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5652 u60 60),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z3045 127),(R Z6402 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4178 u78 78),Z7450,(R u79 Z343 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5034 u60 60),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z5780,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3255 127),Z6662,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4546 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1533,(R (R Z5160 u78 78) u102 102),Z1533,Z1533⟩,⟨(R u113 Z2633 113),Z5998,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,Z6881,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z768 15),Z4746,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1821,Z5518,Z1821,Z1821⟩,⟨(R u127 Z2849 127),Z6136,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3699,(R Z6983 u6 6),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4032,(R Z7226 u82 82),(R Z162 u20 20)⟩,⟨Z1248,(R Z4970 u102 102),Z1248,Z1248⟩,⟨(R u106 Z2113 106),Z5698,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z6455 u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u104 Z392 104),Z4340,(R Z7633 u92 92),(R u104 Z392 104)⟩,⟨Z1393,(R Z5088 u78 78),Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R (R Z5805 u60 60) u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R (R Z6719 u6 6) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4604 u102 102),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5419,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2688 84),(R (R Z6035 u6 6) u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3559,(R (R Z6902 u6 6) u82 82),Z3559,Z3559⟩⟩,⟨⟨(R Z888 u20 20),Z4802,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1857 104),(R Z5540 u60 60),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2897 104),(R Z6182 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3741,(R Z7008 u6 6),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R Z7051 u82 82),(R u65 Z24 65)⟩,⟨Z1037,(R Z4857 u60 60),Z1037,Z1037⟩,⟨(R Z1922 u102 102),(R Z5582 u60 60),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2955 113),(R Z6228 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4086 u102 102),(R Z7264 u82 82),(R u65 Z226 65)⟩,⟨Z1291,(R Z5000 u60 60),Z1291,Z1291⟩,⟨Z2229,(R Z5724 u102 102),Z2229,Z2229⟩,⟨Z3199,Z6539,Z3199,Z3199⟩⟩,⟨⟨Z455,Z4410,Z7695,Z455⟩,⟨Z1494,(R Z5116 u78 78),Z1494,Z1494⟩,⟨(R u49 Z2542 49),(R Z5864 u60 60),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R Z6755 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),Z4692,(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨(R Z1733 u42 42),Z5463,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2753,(R Z6071 u6 6),Z2753,Z2753⟩,⟨Z3620,(R Z6930 u6 6),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R Z7115 u92 92),(R u1 Z45 1)⟩,⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),Z4894,(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨(R u104 Z2010 104),(R Z5620 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z3003 106),Z6292,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4142 u78 78),Z7353,(R u15 Z305 15)⟩,⟨Z1307,(R Z5019 u60 60),Z1307,Z1307⟩,⟨Z2295,(R Z5756 u102 102),Z2295,Z2295⟩,⟨(R u63 Z3238 63),Z6580,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z512,Z4516,Z7842,Z512⟩,⟨(R u22 Z1511 22),(R Z5145 u78 78),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2593 u82 82),Z5968,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3456,(R Z6827 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z753 79),(R Z4724 u60 60),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1796,Z5498,Z1796,Z1796⟩,⟨Z2806,Z6112,Z2806,Z2806⟩,⟨Z3670,(R Z6968 u6 6),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R Z7186 u82 82),(R u65 Z117 65)⟩,⟨Z1181,(R (R Z4919 u60 60) u78 78),Z1181,Z1181⟩,⟨(R u104 Z2081 104),Z5660,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3056 127),Z6412,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,(R Z4186 u78 78),(R Z7572 u92 92),Z353⟩,⟨Z1349,Z5044,Z1349,Z1349⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5784 u60 60),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z6670,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z573,(R Z4556 u102 102),Z573,Z573⟩,⟨(R Z1549 u78 78),(R (R Z5164 u78 78) u102 102),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2645,Z6008,Z2645,Z2645⟩,⟨Z3517,(R Z6886 u6 6),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z792 79),Z4750,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1828,Z5526,Z1828,Z1828⟩,⟨Z2859,Z6147,Z2859,Z2859⟩,⟨Z3706,(R Z6990 u6 6),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4040,(R (R Z7230 u82 82) u92 92),(R Z166 u20 20)⟩,⟨Z1259,Z4976,Z1259,Z1259⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5705 u60 60),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u63 Z3127 63),(R Z6472 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4354,(R Z7641 u92 92),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1406,(R (R Z5093 u78 78) u102 102),Z1406,Z1406⟩,⟨(R u113 Z2525 113),(R Z5811 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R Z6723 u6 6),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4612 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1629,Z5428,Z1629,Z1629⟩,⟨(R u84 Z2693 84),(R Z6042 u6 6),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3572,(R (R Z6907 u6 6) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R Z938 u20 20),Z4813,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,Z5547,Z1871,Z1871⟩,⟨(R u88 Z2903 88),(R (R Z6188 u82 82) u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3760,(R Z7015 u6 6),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R Z7035 u6 6),(R u1 Z5 1)⟩,⟨(R u84 Z951 84),Z4823,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1892,(R Z5556 u102 102),Z1892,Z1892⟩,⟨(R u49 Z2921 49),(R Z6198 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4049 u78 78),(R Z7238 u82 82),(R u84 Z181 84)⟩,⟨Z1267,Z4983,Z1267,Z1267⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5711,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u127 Z3152 127),(R Z6492 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4366,(R Z7651 u92 92),(R u1 Z420 1)⟩,⟨Z1452,(R Z5101 u78 78),Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R (R Z5816 u60 60) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z6736 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z656 79),Z4634,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1655 u92 92),Z5443,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2719 49),(R (R Z6056 u6 6) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,(R (R Z6915 u6 6) u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,Z7081,(R u65 Z29 65)⟩,⟨Z1069,Z4865,Z1069,Z1069⟩,⟨(R (R (R Z1948 u6 6) u40 40) u46 46),(R Z5596 u60 60),(R (R (R Z1948 u6 6) u40 40) u46 46),(R (R (R Z1948 u6 6) u40 40) u46 46)⟩,⟨(R (R Z2986 u42 42) u60 60),Z6244,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z238 65),Z4104,(R Z7292 u82 82),(R u65 Z238 65)⟩,⟨Z1296,Z5006,Z1296,Z1296⟩,⟨(R Z2240 u108 108),(R Z5741 u60 60),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u110 Z3211 110),Z6558,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z480,Z4454,Z7732,Z480⟩,⟨Z1500,(R Z5128 u78 78),Z1500,Z1500⟩,⟨(R u49 Z2547 49),Z5874,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,Z6769,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z741 15),(R Z4704 u60 60),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1752 106),(R Z5471 u60 60),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u22 Z2768 22),(R Z6091 u6 6),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3641,(R Z6936 u6 6),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,Z7134,(R u65 Z68 65)⟩,⟨(R Z1150 u24 24),(R Z4901 u60 60),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2063 104),Z5640,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u106 Z3008 106),Z6311,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4156 u78 78) u102 102),Z7412,(R u15 Z318 15)⟩,⟨Z1324,(R Z5025 u102 102),Z1324,Z1324⟩,⟨(R u110 Z2328 110),Z5762,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3248 127),Z6598,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4532,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1516,(R Z5151 u78 78),Z1516,Z1516⟩,⟨(R u49 Z2608 49),Z5986,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,Z6837,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z761 15),Z4736,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,(R Z5506 u60 60),Z1812,Z1812⟩,⟨(R u63 Z2820 63),Z6126,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3679,(R (R Z6973 u6 6) u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4012,(R (R Z7215 u82 82) u92 92),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4957 u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2102,(R Z5670 u60 60),Z2102,Z2102⟩,⟨Z3068,Z6440,Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z4322,Z7588,(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1382,Z5050,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5791 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z6708,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4580,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5185 u60 60) u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2671 u20 20) u60 60),Z6023,(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,⟨Z3533,(R Z6892 u6 6),Z3533,Z3533⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4759 u78 78) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1845 104),Z5532,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6163,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3729,(R Z6998 u6 6),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R Z7040 u82 82),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4832,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1911,Z5562,Z1911,Z1911⟩,⟨Z2935,(R Z6210 u82 82),Z2935,Z2935⟩⟩,⟨⟨(R u84 Z186 84),Z4068,(R Z7248 u82 82),(R u84 Z186 84)⟩,⟨Z1283,(R Z4989 u60 60),Z1283,Z1283⟩,⟨Z2189,Z5716,Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z6522,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4384,(R Z7676 u92 92),(R u65 Z437 65)⟩,⟨Z1478,(R (R Z5106 u78 78) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2534 113),Z5853,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z6746,Z3325,Z3325⟩⟩,⟨⟨Z677,(R Z4644 u60 60),Z677,Z677⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5452 u60 60),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6062 u6 6),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R (R Z6920 u6 6) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,Z7098,(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),(R Z4872 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1999 u40 40),Z5605,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2991 u42 42) u60 60),Z6256,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4116 u60 60),(R Z7320 u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨Z1300,(R Z5010 u60 60),Z1300,Z1300⟩,⟨(R u44 Z2251 44),(R Z5748 u60 60),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u110 Z3220 110),Z6566,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z488,Z4472,Z7757,Z488⟩,⟨Z1504,(R Z5135 u78 78),Z1504,Z1504⟩,⟨(R u49 Z2551 49),(R Z5956 u6 6),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3413,(R Z6806 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z745 79),Z4712,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,(R Z5478 u102 102),Z1770,Z1770⟩,⟨Z2774,(R Z6098 u6 6),Z2774,Z2774⟩,⟨Z3649,(R Z6943 u6 6),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,Z7172,(R u1 Z89 1)⟩,⟨(R u88 Z1156 88),(R Z4909 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2074 104),(R Z5648 u60 60),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3013,Z6340,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z335 79),(R Z4172 u78 78),(R Z7425 u92 92),(R u79 Z335 79)⟩,⟨(R Z1337 u92 92),Z5030,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z5777 u60 60),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3252 127),Z6620,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4540,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1520 22),(R Z5156 u78 78),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2623 113),Z5994,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,Z6846,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z765 15),Z4740,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,Z5511,Z1817,Z1817⟩,⟨(R u127 Z2840 127),Z6132,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3686,(R (R Z6980 u6 6) u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z146,Z4020,(R Z7221 u82 82),Z146⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4965,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2108 u42 42),(R Z5679 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3119 u92 92),(R Z6450 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4332,Z7604,(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1389 u92 92),(R Z5054 u60 60),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u110 (R u104 Z2494 104) 110),(R Z5795 u102 102),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u63 Z3273 63),(R (R Z6714 u6 6) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4592 u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5190 u60 60) u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u84 Z2682 84),(R Z6031 u6 6),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3543,(R Z6899 u6 6),Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1851 104),Z5537,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 Z2888 104),(R Z6170 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3735,(R Z7003 u6 6),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R Z7044 u82 82),(R u65 Z21 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4850 u102 102),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z1918 u102 102),(R Z5575 u60 60),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6223 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4080,(R Z7256 u82 82),(R u1 Z213 1)⟩,⟨Z1288,(R Z4993 u102 102),Z1288,Z1288⟩,⟨(R u44 Z2198 44),(R Z5721 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3177,Z6534,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),Z4404,(R Z7687 u92 92),(R u65 Z449 65)⟩,⟨Z1482,(R Z5112 u78 78),Z1482,Z1482⟩,⟨(R u113 Z2538 113),(R Z5860 u60 60),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,(R (R Z6752 u82 82) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z694 u46 46),Z4680,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5459,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6067 u6 6),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R Z6924 u6 6),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7106,(R u1 Z39 1)⟩,⟨(R u22 Z1085 22),Z4879,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 Z2006 104),Z5614,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z2997 106),Z6284,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z4132 u78 78),(R Z7341 u92 92),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1304,Z5015,Z1304,Z1304⟩,⟨(R (R u44 (R Z2265 u42 42) 44) u60 60),(R Z5752 u60 60),(R (R u44 (R Z2265 u42 42) 44) u60 60),(R (R u44 (R Z2265 u42 42) 44) u60 60)⟩,⟨Z3225,Z6572,Z3225,Z3225⟩⟩,⟨⟨(R u106 Z501 106),Z4502,Z7774,(R u106 Z501 106)⟩,⟨(R u22 Z1508 22),(R (R Z5139 u78 78) u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2572 113),(R Z5962 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,(R Z6818 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),Z4718,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,(R Z5486 u60 60),Z1788,Z1788⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6104 u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3665,(R Z6960 u6 6),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R Z7178 u82 82),(R u1 Z104 1)⟩,⟨(R u88 Z1162 88),(R Z4915 u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5654 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3049 127),(R Z6404 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4180 u78 78),(R Z7567 u92 92),(R u79 Z344 79)⟩,⟨Z1341,Z5035,Z1341,Z1341⟩,⟨(R u110 (R (R Z2398 u78 78) u102 102) 110),(R Z5781 u60 60),(R u110 (R (R Z2398 u78 78) u102 102) 110),(R u110 (R (R Z2398 u78 78) u102 102) 110)⟩,⟨(R u127 Z3256 127),Z6663,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z562,(R Z4548 u60 60),Z562,Z562⟩,⟨Z1539,(R (R Z5161 u78 78) u102 102),Z1539,Z1539⟩,⟨(R u113 Z2634 113),Z5999,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,Z6883,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z789 79),Z4747,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1822,(R Z5519 u60 60),Z1822,Z1822⟩,⟨(R u127 Z2850 127),Z6139,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3701,(R Z6984 u6 6),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z163,Z4034,(R (R Z7227 u82 82) u92 92),Z163⟩,⟨Z1254,Z4973,Z1254,Z1254⟩,⟨Z2135,(R Z5700 u60 60),Z2135,Z2135⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6456 u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u88 Z393 88),Z4348,(R Z7634 u92 92),(R u88 Z393 88)⟩,⟨Z1395,(R Z5090 u78 78),Z1395,Z1395⟩,⟨(R u49 Z2512 49),(R Z5807 u102 102),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3294 127),(R Z6720 u6 6),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4606 u102 102),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨(R u84 Z2689 84),(R (R Z6036 u6 6) u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3560,(R (R Z6904 u6 6) u82 82),Z3560,Z3560⟩⟩,⟨⟨Z917,Z4807,Z917,Z917⟩,⟨Z1860,Z5541,Z1860,Z1860⟩,⟨(R u88 Z2898 88),(R Z6184 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3756,(R Z7010 u6 6),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R Z7052 u82 82),(R u65 Z25 65)⟩,⟨Z1049,Z4858,Z1049,Z1049⟩,⟨Z1923,Z5583,Z1923,Z1923⟩,⟨(R u113 Z2956 113),(R Z6230 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4088 u102 102),(R Z7280 u82 82),(R u65 Z227 65)⟩,⟨Z1292,Z5001,Z1292,Z1292⟩,⟨Z2235,Z5728,Z2235,Z2235⟩,⟨(R Z3200 u46 46),Z6540,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z459,Z4418,Z7696,Z459⟩,⟨Z1495,(R (R Z5118 u78 78) u102 102),Z1495,Z1495⟩,⟨(R u49 Z2543 49),(R Z5869 u60 60),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R Z6758 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z726 15),Z4694,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1734 u42 42),(R Z5464 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2761,(R Z6078 u6 6),Z2761,Z2761⟩,⟨Z3632,(R Z6931 u6 6),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R Z7116 u92 92),(R u65 Z62 65)⟩,⟨(R (R u22 (R Z1102 u6 6) 22) u24 24),(R Z4896 u60 60),(R (R u22 (R Z1102 u6 6) 22) u24 24),(R (R u22 (R Z1102 u6 6) 22) u24 24)⟩,⟨Z2015,(R Z5622 u102 102),Z2015,Z2015⟩,⟨Z3004,Z6298,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z308 15),(R Z4146 u78 78),Z7361,(R u15 Z308 15)⟩,⟨Z1308,Z5020,Z1308,Z1308⟩,⟨(R Z2317 u46 46),(R Z5757 u102 102),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3239 63),Z6590,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4518 u102 102),Z7852,(R u15 Z518 15)⟩,⟨Z1512,(R (R Z5146 u60 60) u78 78),Z1512,Z1512⟩,⟨Z2594,Z5970,Z2594,Z2594⟩,⟨Z3458,(R Z6828 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z757 79),Z4726,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,(R Z5501 u60 60),Z1798,Z1798⟩,⟨(R u63 Z2808 63),Z6118,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3671,(R Z6969 u6 6),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R Z7189 u82 82),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4920 u78 78),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5661 u60 60),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z3057 127),Z6414,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4188 u78 78),(R Z7575 u92 92),(R (R Z374 u6 6) u24 24)⟩,⟨Z1355,(R Z5045 u60 60),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5785,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z6672,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z579,Z4560,Z579,Z579⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5166 u78 78),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2647,Z6018,Z2647,Z2647⟩,⟨Z3525,(R Z6888 u6 6),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z793 79),(R Z4753 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 Z1832 44),Z5528,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2860,Z6148,Z2860,Z2860⟩,⟨Z3719,(R Z6991 u6 6),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4042 u60 60),(R (R Z7232 u82 82) u92 92),(R Z167 u20 20)⟩,⟨Z1260,(R Z4977 u60 60),Z1260,Z1260⟩,⟨(R u106 Z2170 106),Z5706,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3128 63),(R Z6482 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4356,(R Z7642 u92 92),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1416 u20 20) u60 60),(R Z5096 u78 78),(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨(R u113 Z2526 113),(R (R Z5812 u60 60) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R Z6728 u6 6),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4616 u60 60) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R Z5429 u60 60),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2694,(R Z6043 u6 6),Z2694,Z2694⟩,⟨Z3575,(R (R Z6908 u6 6) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R Z939 u20 20),Z4814,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1873,Z5550,Z1873,Z1873⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6190 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3761,(R Z7024 u6 6),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3767,(R Z7036 u6 6),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),(R Z4824 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1894,(R (R Z5557 u60 60) u102 102),Z1894,Z1894⟩,⟨(R u49 Z2926 49),(R Z6200 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4052 u78 78),(R Z7239 u82 82),(R u84 Z183 84)⟩,⟨Z1268,Z4985,Z1268,Z1268⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5713,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u127 Z3154 127),Z6494,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4370,(R Z7657 u92 92),(R u1 Z426 1)⟩,⟨Z1468,(R Z5102 u78 78),Z1468,Z1468⟩,⟨(R u113 Z2531 113),Z5824,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z6737,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z658 79),Z4636,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,(R Z5445 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2727 113),(R Z6058 u6 6),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,(R (R Z6916 u6 6) u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z7095 u92 92),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R Z4866 u60 60),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z1950 u6 6) u40 40) u46 46),Z5598,(R (R (R Z1950 u6 6) u40 40) u46 46),(R (R (R Z1950 u6 6) u40 40) u46 46)⟩,⟨(R (R Z2988 u42 42) u60 60),(R Z6248 u92 92),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z4106,Z7294,(R u65 Z239 65)⟩,⟨Z1297,Z5007,Z1297,Z1297⟩,⟨Z2241,Z5743,Z2241,Z2241⟩,⟨(R u110 Z3213 110),Z6560,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4464 u60 60),Z7738,(R Z483 u42 42)⟩,⟨Z1501,(R (R Z5129 u78 78) u102 102),Z1501,Z1501⟩,⟨(R u49 Z2548 49),Z5951,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,Z6777,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z742 79),Z4706,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1753 106),Z5472,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u22 Z2769 22),(R Z6092 u6 6),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3642,(R Z6937 u6 6),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,Z7135,(R u65 Z70 65)⟩,⟨(R Z1151 u24 24),(R Z4903 u60 60),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2064 104),Z5642,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3009,Z6314,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z320 15),(R Z4160 u78 78),Z7422,(R u15 Z320 15)⟩,⟨Z1333,(R Z5026 u102 102),Z1333,Z1333⟩,⟨(R u110 Z2329 110),(R Z5766 u60 60),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3249 127),Z6600,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4534,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1517 22),(R Z5153 u78 78),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2610 49),Z5990,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z6838,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z762 15),Z4737,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,(R Z5508 u60 60),Z1813,Z1813⟩,⟨(R u63 Z2826 63),Z6128,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,(R (R Z6974 u6 6) u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4014 u102 102),(R Z7216 u82 82),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4962,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2104 u42 42),Z5671,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3099,Z6442,Z3099,Z3099⟩⟩,⟨⟨(R u88 Z382 88),Z4326,Z7591,(R u88 Z382 88)⟩,⟨Z1383,Z5051,Z1383,Z1383⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5792 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),Z6710,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4581 u60 60),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5187 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2672 u20 20) u60 60),Z6026,(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,⟨Z3536,(R Z6893 u6 6),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1847,(R Z5533 u102 102),Z1847,Z1847⟩,⟨(R (R Z2884 u24 24) u40 40),Z6164,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3730,(R Z6999 u6 6),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R (R Z7041 u82 82) u92 92),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4834,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1912,(R Z5564 u60 60),Z1912,Z1912⟩,⟨(R u113 Z2940 113),(R Z6211 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4071,(R Z7251 u82 82),(R u84 Z187 84)⟩,⟨Z1285,Z4990,Z1285,Z1285⟩,⟨(R u44 Z2191 44),(R Z5717 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3165 127),Z6524,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4388 u102 102),(R Z7677 u92 92),(R u65 Z440 65)⟩,⟨Z1479,(R Z5107 u78 78),Z1479,Z1479⟩,⟨(R u113 Z2535 113),Z5854,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,Z6747,Z3326,Z3326⟩⟩,⟨⟨Z683,Z4646,Z683,Z683⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5453,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6063 u6 6),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z6921 u6 6),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z7101,Z35⟩,⟨Z1075,(R Z4873 u102 102),Z1075,Z1075⟩,⟨(R Z2001 u40 40),(R Z5606 u60 60),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2992,Z6260,Z2992,Z2992⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4118,(R Z7332 u92 92),(R (R Z296 u86 86) u102 102)⟩,⟨Z1301,Z5011,Z1301,Z1301⟩,⟨(R u44 Z2260 44),Z5749,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3221,Z6568,Z3221,Z3221⟩⟩,⟨⟨(R u106 Z489 106),(R Z4480 u102 102),Z7766,(R u106 Z489 106)⟩,⟨(R u22 Z1505 22),(R (R Z5136 u60 60) u78 78),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2568 113),Z5958,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3417,Z6808,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),(R Z4713 u60 60),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,(R (R Z5479 u60 60) u102 102),Z1782,Z1782⟩,⟨(R Z2800 u102 102),(R Z6099 u6 6),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3651,(R Z6944 u6 6),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3895,(R Z7175 u82 82),(R u1 Z90 1)⟩,⟨(R u88 Z1158 88),(R Z4910 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2075 104),Z5649,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3018,Z6346,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4174 u78 78),(R Z7431 u92 92),(R u79 Z340 79)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5031,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u110 Z2377 110),Z5778,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3253 127),Z6622,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4542,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1527,(R (R Z5157 u78 78) u102 102),Z1527,Z1527⟩,⟨(R u113 Z2624 113),Z5995,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,Z6853,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z766 15),Z4741,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,(R Z5512 u102 102),Z1818,Z1818⟩,⟨(R u127 Z2846 127),Z6134,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,(R (R Z6981 u6 6) u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z152,Z4028,(R Z7224 u82 82),Z152⟩,⟨Z1235,Z4968,Z1235,Z1235⟩,⟨(R u106 Z2110 106),Z5694,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6452 u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z390,(R Z4334 u102 102),Z7622,Z390⟩,⟨(R Z1390 u92 92),Z5055,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u110 (R u104 Z2495 104) 110),(R Z5802 u102 102),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u63 Z3274 63),(R Z6716 u6 6),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4600 u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5191 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2683 84),(R Z6032 u6 6),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3553,(R Z6900 u6 6),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4799,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1854,Z5538,Z1854,Z1854⟩,⟨(R u88 Z2892 88),(R Z6172 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3738,(R Z7006 u6 6),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R Z7047 u82 82),(R u65 Z22 65)⟩,⟨Z1023,Z4851,Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z5579 u60 60),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2952 113),(R Z6224 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4082,(R Z7262 u82 82),(R u65 Z221 65)⟩,⟨Z1289,Z4998,Z1289,Z1289⟩,⟨(R u44 Z2199 44),(R Z5722 u102 102),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3195,Z6536,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),Z4406,Z7688,(R u65 Z450 65)⟩,⟨Z1490,(R (R Z5113 u60 60) u78 78),Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z5861,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,(R Z6753 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),Z4684,(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5460,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6068 u6 6),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R Z6926 u6 6),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7107 u92 92),(R u1 Z43 1)⟩,⟨(R u22 Z1094 22),(R Z4881 u60 60),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 Z2007 104),(R Z5615 u60 60),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3001 106),Z6286,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z300,(R Z4134 u78 78),Z7343,Z300⟩,⟨Z1305,Z5017,Z1305,Z1305⟩,⟨(R (R u44 (R Z2266 u42 42) 44) u60 60),(R Z5753 u102 102),(R (R u44 (R Z2266 u42 42) 44) u60 60),(R (R u44 (R Z2266 u42 42) 44) u60 60)⟩,⟨(R u63 Z3232 63),Z6578,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4506 u60 60),Z7796,(R u106 Z505 106)⟩,⟨(R u22 Z1509 22),(R Z5140 u78 78),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2573 113),(R Z5963 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R Z6819 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z751 79),Z4720,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,Z5496,Z1789,Z1789⟩,⟨(R (R Z2804 u86 86) u102 102),Z6108,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3666,(R Z6961 u6 6),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R Z7179 u82 82),(R u65 Z115 65)⟩,⟨Z1167,(R Z4917 u78 78),Z1167,Z1167⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5655,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3050 127),Z6406,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4182 u60 60) u78 78),(R Z7568 u92 92),(R u79 Z346 79)⟩,⟨Z1343,Z5042,Z1343,Z1343⟩,⟨Z2401,Z5782,Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z6664,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z565,Z4550,Z565,Z565⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z5162 u78 78) u102 102),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u113 Z2635 113),Z6006,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3503,(R (R Z6884 u6 6) u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z790 79),Z4748,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u44 Z1826 44),Z5520,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u127 Z2852 127),Z6140,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3703,(R Z6986 u6 6),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4036,(R (R Z7228 u82 82) u92 92),(R Z164 u20 20)⟩,⟨Z1256,Z4974,Z1256,Z1256⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5702,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3124,(R Z6460 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u104 Z394 104),Z4350,(R Z7635 u92 92),(R u104 Z394 104)⟩,⟨Z1397,(R Z5091 u78 78),Z1397,Z1397⟩,⟨(R u49 Z2515 49),(R Z5808 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),(R Z6721 u6 6),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4608 u102 102),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R Z1627 u24 24),(R Z5422 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2690,(R Z6038 u6 6),Z2690,Z2690⟩,⟨Z3561,(R (R (R Z6905 u6 6) u82 82) u92 92),Z3561,Z3561⟩⟩,⟨⟨Z934,Z4809,Z934,Z934⟩,⟨(R u104 Z1863 104),(R Z5542 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 Z2899 104),(R (R Z6186 u82 82) u92 92),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3758,(R Z7013 u6 6),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,Z7058,(R u65 Z26 65)⟩,⟨Z1063,(R Z4859 u102 102),Z1063,Z1063⟩,⟨Z1930,(R Z5584 u60 60),Z1930,Z1930⟩,⟨(R u113 Z2958 113),(R Z6232 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4092,(R Z7281 u82 82),(R u65 Z232 65)⟩,⟨Z1293,Z5002,Z1293,Z1293⟩,⟨(R Z2236 u108 108),(R Z5730 u60 60),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3201 u46 46),Z6546,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z465,Z4426,Z7697,Z465⟩,⟨Z1496,(R (R Z5125 u60 60) u78 78),Z1496,Z1496⟩,⟨(R u49 Z2544 49),Z5870,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z6761 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),Z4696,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1735,Z5465,Z1735,Z1735⟩,⟨(R u22 Z2762 22),(R Z6079 u6 6),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3633,(R Z6933 u6 6),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7117 u92 92),(R u65 Z63 65)⟩,⟨Z1129,Z4898,Z1129,Z1129⟩,⟨Z2029,(R (R Z5623 u60 60) u102 102),Z2029,Z2029⟩,⟨(R u106 Z3005 106),(R Z6302 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4148 u78 78),Z7368,(R u15 Z309 15)⟩,⟨Z1311,(R Z5021 u102 102),Z1311,Z1311⟩,⟨(R Z2318 u46 46),(R Z5758 u102 102),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3240 63),Z6592,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4520 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1513,(R Z5147 u78 78),Z1513,Z1513⟩,⟨(R u49 Z2597 49),Z5978,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,Z6829,Z3460,Z3460⟩⟩,⟨⟨Z758,(R Z4730 u60 60),Z758,Z758⟩,⟨Z1799,Z5503,Z1799,Z1799⟩,⟨(R u63 Z2811 63),Z6120,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3672,(R Z6970 u6 6),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R (R Z7190 u82 82) u92 92),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4953,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,⟨(R u127 Z3061 127),Z6416,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z4314,(R Z7576 u92 92),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1364,Z5047,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5786 u60 60),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z6702,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4568,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5179 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R Z2668 u60 60),Z6019,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3527,(R (R Z6889 u6 6) u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z794 79),(R Z4754 u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 Z1833 44),Z5529,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2880 u40 40),Z6158,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3724,(R Z6992 u6 6),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z172,(R Z4044 u60 60),(R (R Z7235 u82 82) u92 92),Z172⟩,⟨Z1262,Z4978,Z1262,Z1262⟩,⟨(R u106 Z2171 106),(R Z5707 u60 60),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3137 63),(R Z6484 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z406,Z4358,(R Z7643 u92 92),Z406⟩,⟨(R (R Z1418 u20 20) u60 60),(R Z5098 u78 78),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R u113 Z2527 113),(R Z5813 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),(R Z6729 u6 6),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4618 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),Z5430,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,(R Z6050 u6 6),Z2700,Z2700⟩,⟨Z3578,(R (R Z6909 u6 6) u82 82),Z3578,Z3578⟩⟩,⟨⟨(R Z940 u20 20),Z4815,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1874,(R Z5553 u102 102),Z1874,Z1874⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6192 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3762,(R Z7025 u6 6),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R Z7037 u82 82),(R u1 Z8 1)⟩,⟨Z961,Z4825,Z961,Z961⟩,⟨Z1896,(R Z5558 u102 102),Z1896,Z1896⟩,⟨(R u49 Z2929 49),(R Z6202 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4062,(R Z7246 u82 82),(R u84 Z184 84)⟩,⟨Z1274,Z4987,Z1274,Z1274⟩,⟨(R u106 Z2182 106),Z5714,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3162 127),Z6498,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z429,Z4374,(R Z7658 u92 92),Z429⟩,⟨Z1470,(R Z5103 u78 78),Z1470,Z1470⟩,⟨(R u113 Z2532 113),(R Z5826 u60 60),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z6738,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),Z4638,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5450,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6059 u6 6),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,(R Z6917 u6 6),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,Z7096,(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),Z4867,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1977,(R Z5599 u102 102),Z1977,Z1977⟩,⟨(R (R Z2989 u42 42) u60 60),Z6250,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨Z244,Z4108,(R Z7295 u92 92),Z244⟩,⟨Z1298,Z5008,Z1298,Z1298⟩,⟨(R u44 Z2247 44),(R Z5745 u60 60),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u110 Z3217 110),Z6562,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R Z484 u42 42),Z4466,Z7739,(R Z484 u42 42)⟩,⟨(R u22 Z1502 22),(R Z5130 u78 78),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2549 49),(R Z5954 u6 6),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3410,Z6782,Z3410,Z3410⟩⟩,⟨⟨(R u79 Z743 79),Z4708,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1761 u102 102),(R Z5475 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u22 Z2771 22),(R Z6094 u6 6),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3644,(R Z6938 u6 6),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3881,Z7136,(R Z87 u82 82)⟩,⟨(R Z1153 u24 24),(R Z4906 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2065 104),Z5646,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z3010 106),Z6316,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4168 u78 78),(R Z7423 u92 92),(R u79 Z328 79)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5027 u60 60) u102 102),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u110 Z2330 110),Z5774,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3250 127),Z6607,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4536,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1518 22),(R Z5154 u78 78),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2621 113),Z5991,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z6839,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z763 15),Z4738,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,Z5509,Z1814,Z1814⟩,⟨(R u127 Z2834 127),Z6130,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3682,(R (R Z6976 u6 6) u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z139,(R Z4016 u102 102),(R Z7217 u82 82),Z139⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4963,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2105 u42 42),(R Z5677 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3108,Z6446,Z3108,Z3108⟩⟩,⟨⟨(R u88 Z385 88),Z4328,Z7596,(R u88 Z385 88)⟩,⟨Z1387,(R Z5052 u60 60),Z1387,Z1387⟩,⟨Z2454,(R Z5793 u102 102),Z2454,Z2454⟩,⟨(R u63 Z3268 63),Z6712,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z593,Z4588,Z593,Z593⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5188 u60 60) u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2673 u20 20) u60 60),Z6028,(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,⟨Z3538,(R Z6895 u6 6),Z3538,Z3538⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4764 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1848,Z5534,Z1848,Z1848⟩,⟨(R (R Z2885 u24 24) u40 40),Z6166,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3732,(R Z7000 u6 6),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3797,(R Z7042 u82 82),(R u65 Z19 65)⟩,⟨(R u84 Z1006 84),(R Z4836 u60 60),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1913,Z5572,Z1913,Z1913⟩,⟨(R u113 Z2943 113),(R Z6212 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z189,Z4075,(R Z7254 u82 82),Z189⟩,⟨Z1286,Z4991,Z1286,Z1286⟩,⟨(R u44 Z2192 44),(R Z5719 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3166 127),Z6530,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4392,(R Z7685 u92 92),(R u65 Z446 65)⟩,⟨Z1480,(R Z5110 u78 78),Z1480,Z1480⟩,⟨(R u113 Z2536 113),(R Z5855 u60 60),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R Z6749 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z692 u6 6),Z4648,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5455 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6064 u6 6),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R Z6922 u6 6),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,Z7104,(R u1 Z37 1)⟩,⟨(R u22 Z1081 22),(R (R Z4874 u60 60) u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2002 u40 40),Z5607,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z2994 106),Z6264,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4120,(R Z7333 u92 92),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1302,(R Z5012 u102 102),Z1302,Z1302⟩,⟨(R (R u44 (R Z2263 u42 42) 44) u60 60),(R Z5750 u60 60),(R (R u44 (R Z2263 u42 42) 44) u60 60),(R (R u44 (R Z2263 u42 42) 44) u60 60)⟩,⟨(R u110 Z3222 110),Z6570,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u106 Z495 106),Z4492,Z7767,(R u106 Z495 106)⟩,⟨Z1506,(R Z5137 u78 78),Z1506,Z1506⟩,⟨(R u113 Z2569 113),Z5959,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,Z6809,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z747 79),(R Z4714 u60 60),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1786,(R Z5480 u102 102),Z1786,Z1786⟩,⟨(R Z2801 u86 86),(R Z6100 u6 6),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3661,(R Z6945 u6 6),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3976,(R (R Z7176 u82 82) u92 92),(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),(R Z4911 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2076 104),(R Z5650 u60 60),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3037 63),Z6348,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4176 u78 78),(R Z7432 u92 92),(R u79 Z341 79)⟩,⟨(R Z1339 u82 82),Z5033,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5779,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3254 127),Z6626,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4544,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1530,(R (R Z5159 u78 78) u102 102),Z1530,Z1530⟩,⟨(R u113 Z2632 113),Z5996,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,Z6854,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z767 15),(R Z4742 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z1820 44),Z5517,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u127 Z2847 127),Z6135,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R Z6982 u6 6),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z159,Z4030,(R Z7225 u82 82),Z159⟩,⟨Z1236,Z4969,Z1236,Z1236⟩,⟨(R u106 Z2112 106),Z5697,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z6454 u92 92),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4336 u102 102),Z7632,(R u88 Z391 88)⟩,⟨(R Z1392 u92 92),(R Z5056 u60 60),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2509 49),(R Z5803 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z6718 u6 6),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4602 u102 102),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5192 u60 60) u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2687,(R (R Z6034 u6 6) u82 82),Z2687,Z2687⟩,⟨Z3555,(R (R Z6901 u6 6) u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u22 Z881 22),Z4801,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u104 Z1856 104),Z5539,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6174 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3739,(R Z7007 u6 6),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7050 u82 82),(R u65 Z23 65)⟩,⟨(R u22 Z1025 22),Z4855,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1920 u102 102),Z5581,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2953 113),(R Z6226 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4084,(R Z7263 u82 82),(R u65 Z225 65)⟩,⟨Z1290,Z4999,Z1290,Z1290⟩,⟨Z2215,(R (R Z5723 u60 60) u102 102),Z2215,Z2215⟩,⟨(R Z3198 u46 46),Z6538,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z452 65),Z4408,Z7694,(R u65 Z452 65)⟩,⟨Z1491,(R Z5114 u78 78),Z1491,Z1491⟩,⟨Z2541,(R Z5862 u60 60),Z2541,Z2541⟩,⟨Z3355,(R Z6754 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R (R Z696 u6 6) u46 46),(R Z4688 u60 60),(R (R Z696 u6 6) u46 46),(R (R Z696 u6 6) u46 46)⟩,⟨Z1712,(R Z5462 u60 60),Z1712,Z1712⟩,⟨Z2750,(R Z6070 u6 6),Z2750,Z2750⟩,⟨Z3619,(R Z6929 u6 6),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7108 u92 92),(R u1 Z44 1)⟩,⟨(R (R u22 (R Z1099 u6 6) 22) u24 24),(R Z4892 u60 60),(R (R u22 (R Z1099 u6 6) 22) u24 24),(R (R u22 (R Z1099 u6 6) 22) u24 24)⟩,⟨(R u104 Z2009 104),Z5616,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3002,Z6288,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z302 15),(R Z4136 u78 78),Z7351,(R u15 Z302 15)⟩,⟨Z1306,Z5018,Z1306,Z1306⟩,⟨(R (R u44 (R Z2268 u42 42) 44) u60 60),(R Z5755 u102 102),(R (R u44 (R Z2268 u42 42) 44) u60 60),(R (R u44 (R Z2268 u42 42) 44) u60 60)⟩,⟨(R u63 Z3234 63),Z6579,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z506 u78 78),Z4510,Z7806,(R Z506 u78 78)⟩,⟨Z1510,(R Z5144 u78 78),Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z5964 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,(R Z6820 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z752 79),(R Z4722 u60 60),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,(R Z5497 u60 60),Z1791,Z1791⟩,⟨(R (R Z2805 u86 86) u102 102),Z6110,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3668,(R Z6962 u6 6),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R Z7182 u82 82),(R u65 Z116 65)⟩,⟨Z1168,(R Z4918 u78 78),Z1168,Z1168⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5659,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3051 127),Z6410,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,(R (R Z4184 u60 60) u78 78),(R Z7569 u92 92),Z349⟩,⟨Z1344,Z5043,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5783,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z6667,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z567,Z4552,Z567,Z567⟩,⟨(R Z1548 u86 86),(R (R (R Z5163 u60 60) u78 78) u102 102),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2636 113),Z6007,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R Z6885 u6 6),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z791 79),(R Z4749 u60 60),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u44 Z1827 44),Z5521,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2855,Z6146,Z2855,Z2855⟩,⟨Z3704,(R Z6989 u6 6),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4038,(R (R Z7229 u82 82) u92 92),(R Z165 u20 20)⟩,⟨Z1257,Z4975,Z1257,Z1257⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5704,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u63 Z3126 63),(R Z6464 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4352,(R Z7637 u92 92),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1400,(R Z5092 u78 78),Z1400,Z1400⟩,⟨(R u49 Z2524 49),(R Z5810 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),(R Z6722 u6 6),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z618,(R Z4610 u102 102),Z618,Z618⟩,⟨(R Z1628 u24 24),Z5427,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2691 84),(R Z6040 u6 6),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3566,(R (R Z6906 u6 6) u82 82),Z3566,Z3566⟩⟩,⟨⟨Z935,(R Z4811 u60 60),Z935,Z935⟩,⟨(R Z1868 u108 108),Z5545,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6187 u82 82) u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3759,(R Z7014 u6 6),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,Z7069,(R u65 Z27 65)⟩,⟨Z1064,Z4860,Z1064,Z1064⟩,⟨(R (R (R Z1946 u6 6) u40 40) u46 46),Z5585,(R (R (R Z1946 u6 6) u40 40) u46 46),(R (R (R Z1946 u6 6) u40 40) u46 46)⟩,⟨Z2965,Z6234,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),Z4098,(R Z7290 u82 82),(R u65 Z233 65)⟩,⟨Z1294,(R Z5003 u102 102),Z1294,Z1294⟩,⟨(R Z2237 u108 108),Z5731,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3202 u46 46),Z6547,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z471,(R Z4436 u102 102),Z7704,Z471⟩,⟨Z1497,(R Z5126 u78 78),Z1497,Z1497⟩,⟨(R u49 Z2545 49),(R Z5871 u60 60),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3393,(R Z6762 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z732 15),Z4698,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u42 42),Z5469,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u22 Z2763 22),(R Z6080 u6 6),(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3637,(R (R Z6934 u6 6) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,Z7127,(R u65 Z65 65)⟩,⟨Z1141,(R Z4899 u60 60),Z1141,Z1141⟩,⟨(R u104 Z2061 104),(R Z5624 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3006,(R Z6304 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z314 15),(R Z4152 u78 78),Z7397,(R u15 Z314 15)⟩,⟨Z1320,(R Z5023 u102 102),Z1320,Z1320⟩,⟨(R Z2319 u46 46),(R (R Z5759 u60 60) u102 102),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3241 63),Z6594,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4522,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1514 22),(R (R Z5148 u78 78) u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2598 49),(R Z5982 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,Z6830,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z759 15),(R Z4732 u60 60),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1800,(R Z5504 u60 60),Z1800,Z1800⟩,⟨(R u63 Z2814 63),(R Z6122 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3675,(R (R Z6971 u6 6) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R Z7191 u82 82),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4955,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2095,(R Z5663 u102 102),Z2095,Z2095⟩,⟨(R u127 Z3062 127),Z6426,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z4316,(R Z7577 u92 92),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1366,Z5048,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5787,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),Z6704,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4572,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1552 u78 78) u86 86),(R (R Z5181 u60 60) u78 78),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R (R Z2669 u20 20) u60 60),Z6020,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3528,(R Z6890 u6 6),Z3528,Z3528⟩⟩,⟨⟨(R Z810 u78 78),(R Z4757 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1834,(R Z5530 u60 60),Z1834,Z1834⟩,⟨(R Z2881 u24 24),Z6159,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3725,(R Z6993 u6 6),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4046,(R (R Z7236 u82 82) u92 92),(R u84 Z175 84)⟩,⟨Z1264,Z4981,Z1264,Z1264⟩,⟨(R u106 Z2172 106),(R Z5708 u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3140 63),(R Z6488 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4362 u60 60),(R Z7649 u92 92),(R u1 Z414 1)⟩,⟨(R (R Z1420 u20 20) u60 60),(R Z5099 u78 78),(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨(R u113 Z2528 113),(R (R Z5814 u60 60) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3300 127),(R Z6731 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4620 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1646 88),Z5439,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2706 49),(R (R Z6054 u6 6) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,(R (R Z6911 u6 6) u82 82),Z3579,Z3579⟩⟩,⟨⟨(R Z941 u20 20),(R Z4817 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1885,(R Z5554 u102 102),Z1885,Z1885⟩,⟨Z2912,(R Z6194 u82 82),Z2912,Z2912⟩,⟨Z3763,(R Z7026 u6 6),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33069 ok33069)
