import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 882806686598234160) (lf 57349)) (node (lf 90068884478223274941366282) (lf 819749693805658136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139599) (lf 81369229680660) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911055) (lf 8707610881700160389140) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997285959254020) (lf 3260771) (lf 1044932977064804402) (lf 9887652997285959254020)) (node (lf 35737416605737) (lf 9298086840443081441308) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771141) (lf 107764957970500) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147447) (lf 7748542319452104507412) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 774711505823563816) (lf 972880879511273532) (lf 5838675991)) (node (lf 1531963) (lf 9298140892434703007788) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 945837291111350284) (lf 778319) (lf 778319)) (node (lf 70926889558109) (lf 1098976173398310948) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1564815) (lf 6420241635954756255760) (lf 1044946171204436042) (lf 1564815)) (node (lf 1153027620231151776) (lf 8043735284817523802176) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136905372803303) (lf 103360267517964) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326211) (lf 6936777503711955402790) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597575) (lf 3162439) (lf 1062952873400696880) (lf 1597575)) (node (lf 26941055131661) (lf 16643981336) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 108858027065380) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 909808493555744788) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1187857) (lf 3482023) (lf 7305793459875714990136) (lf 1187857)) (node (lf 11289920813158002606098) (lf 9150368779262130241576) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103367511432038939215052822) (lf 1062958370959122502) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077753) (lf 972858889547218964) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 13087653934) (lf 9002902928456405270596) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 8855401021365870575662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 6174310412) (lf 1876131) (lf 1876131)) (node (lf 1153060609606975724) (lf 1062952873400696868) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 303139) (lf 100065222246416) (lf 1062977062656868432) (lf 303139)) (node (lf 1630279) (lf 8855419053356566134862) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1098987168514752524) (lf 7315742795) (lf 7315742795)) (node (lf 3326229) (lf 972868784883367974) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617368583) (lf 3211601) (lf 1098989367538040880) (lf 2617368583)) (node (lf 59926403915789) (lf 1080980466318344216) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043744303020015894674) (lf 945860936248999974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662547) (lf 828743700665794580) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 3219847) (lf 7969903268128231079992) (lf 5570207763)) (node (lf 65424633159703) (lf 95669054717996) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882073) (lf 6376095824) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956283577) (lf 91265639432228) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569877) (lf 1135012670153392192) (lf 1044942872669552708) (lf 51131384569877)) (node (lf 106115557187741) (lf 136352327729216) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693605) (lf 972870983906312204) (lf 7315693605) (lf 7315693605)) (node (lf 2105591) (lf 945866977925742628) (lf 2105591) (lf 2105591))) (node (node (lf 88859811120682653817520134) (lf 8043645186436697161744) (lf 1099008059235991644) (lf 88859811120682653817520134)) (node (lf 7047159879) (lf 9298239996915272777818) (lf 7047159879) (lf 7047159879)) (node (lf 68727060930667) (lf 118753430536204) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195173) (lf 9002812842170206535722) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11275468934) (lf 3539287) (lf 129749620588592) (lf 11275468934)) (node (lf 131403384971431) (lf 102265050841116) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672078421) (lf 118753631862832) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724936103172250566740) (lf 882786896194338836) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182728842672787832836) (lf 10939924496) (lf 9002983986652628320312) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 7084369473998944649260) (lf 66524279136281) (lf 66524279136281)) (node (lf 120410684874907) (lf 127550328922204) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 107756703318052) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 6346382602065745772560) (lf 972886377337913414) (lf 221207)) (node (lf 516143) (lf 138554572243056) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 846777889042399244) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 118753430536228) (lf 17249050873) (lf 17249050873))) (node (node (lf 57727112241189) (lf 9298140877041540218896) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 111063492804620) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091565) (lf 891794094777729044) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408175) (lf 7969903260431649685546) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 90119) (lf 3375425) (lf 945857082320945200) (lf 90119)) (node (lf 129204361732267) (lf 1080958476085461016) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813078204559) (lf 972858889748545556) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 6936741465019331723284) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 3260777) (lf 9002983983354093436978) (lf 5301739535)) (node (lf 62126769446957) (lf 8855419025868775440412) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070630109380) (lf 107758515617860) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130775) (lf 9002920916466635718676) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 783720904101576748) (lf 1098981670956695612) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 105564793733166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2097312) (lf 1062930883167813644) (lf 2097312) (lf 2097312)) (node (lf 68727329235005) (lf 101160438923300) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214830097) (lf 7822194185559232315408) (lf 972892974139195472) (lf 2214830097)) (node (lf 614467) (lf 8043744292016778559552) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 891820483057057804) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244301) (lf 7305739406784581795878) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3490121) (lf 945863679390810160) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 1116992771199516696) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438002440724053245970) (lf 118753631862820) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 81370034864148) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44532435656717) (lf 3195253) (lf 882806688208945208) (lf 44532435656717)) (node (lf 133602945163411) (lf 131952670539816) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441649815) (lf 945866978798223434) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 1044916484390486036) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550643867) (lf 16644595832) (lf 1044942872669454404) (lf 12550643867)) (node (lf 35738222026781) (lf 131953610063926) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 828753594659684364) (lf 1892515) (lf 1892515)) (node (lf 1153060609204256956) (lf 1044942872669356068) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1368227) (lf 116557896908816) (lf 8707836095766389784658) (lf 1368227)) (node (lf 118211393151111) (lf 9298239990318203011150) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 111056849027084) (lf 7181262891) (lf 7181262891)) (node (lf 3473689) (lf 1098969576328790054) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1368199) (lf 3195219) (lf 127550328799280) (lf 1368199)) (node (lf 12617883818) (lf 1080981565829988376) (lf 12617883818) (lf 12617883818)) (node (lf 1744981) (lf 891817740988891178) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 8560117993903508357140) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 3359103) (lf 945857082321141816) (lf 10134659219)) (node (lf 101717107957911) (lf 8855220876281263800364) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901657) (lf 129749620613200) (lf 8120901657) (lf 8120901657)) (node (lf 141303956185305) (lf 828755793682972708) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85837127663781805736280084) (lf 1117012565295038554) (lf 7748542346939895201862) (lf 85837127663781805736280084)) (node (lf 106115557073053) (lf 119860592590926) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906709733) (lf 101158828245004) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 1062960569982205988) (lf 2056431) (lf 2056431))) (node (node (lf 100616656707719) (lf 7822347307946563190800) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047159889) (lf 115461539487826) (lf 7047159889) (lf 7047159889)) (node (lf 110016824881924623630630956) (lf 127550328897548) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3326245) (lf 8560118005998136262698) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2885787659) (lf 3490139) (lf 1099008059235991600) (lf 2885787659)) (node (lf 1071961176664227982) (lf 131951865233436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 129749620613168) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028069) (lf 8560172037099036901396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981046450943836164) (lf 878307490117713936) (lf 9003074058645175894072) (lf 10182981046450943836164)) (node (lf 66524279021593) (lf 7822284272944942678060) (lf 66524279021593) (lf 66524279021593)) (node (lf 137453651968154) (lf 1099005860212703327) (lf 137453651968154) (lf 137453651968154)) (node (lf 16980599019) (lf 118753161773092) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 7822122127965194256400) (lf 1098987168514932806) (lf 188431)) (node (lf 1564847) (lf 8855301946572114755638) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 945857082320945164) (lf 16577781959) (lf 16577781959)) (node (lf 17249018097) (lf 127550328897572) (lf 17249018097) (lf 17249018097))) (node (node (lf 31339370061861) (lf 864776894657298456) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410416439435) (lf 6375997452) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484269) (lf 972858889278357524) (lf 16980484269) (lf 16980484269)) (node (lf 3244337) (lf 1044928579018293290) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 1062950674377408560) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 1080959575597105176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130855776895118) (lf 1098959680724000788) (lf 130855776895118) (lf 130855776895118)) (node (lf 62129722695761) (lf 765693306687799316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956871) (lf 3244397) (lf 7305757431078695960632) (lf 9731956871)) (node (lf 62125695639569) (lf 94569274638376) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098995421161226388) (lf 909835989198389318) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 1044916484390387732) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301653) (lf 837764099630121004) (lf 8707836083671761879100) (lf 31337759301653)) (node (lf 138001394393267) (lf 136351119769646) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 101158828146700) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 1044936275599491108) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4362346513) (lf 95667175669776) (lf 1098993765584617552) (lf 4362346513)) (node (lf 1663171) (lf 7896161339924160348238) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063144) (lf 1044942872669356044) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211535) (lf 7969822193439333613606) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 1062957271447273520) (lf 4630618117)) (node (lf 33538393350181) (lf 1116998268757737496) (lf 33538393350181) (lf 33538393350181)) (node (lf 133605092925651) (lf 129749620613156) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663525096) (lf 801722102901522452) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 82209907429036952849072140) (lf 3342709) (lf 891813886658396216) (lf 82209907429036952849072140)) (node (lf 1089971177395601554) (lf 9150404808059149271080) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108004270019068054) (lf 1044946171204460618) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775554793) (lf 9003074038853966594068) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627467) (lf 981884785264377910) (lf 945863680062013508) (lf 12550627467)) (node (lf 68723570860061) (lf 131953878499386) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 93461709930508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056863) (lf 108857020432420) (lf 1056863) (lf 1056863))) (node (node (lf 10773348923201055662114) (lf 136349106503696) (lf 9003056058540317540434) (lf 10773348923201055662114)) (node (lf 1035941177349128326) (lf 8855419056655101018196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726091) (lf 6174670860) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 9002983976757023670310) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3342675) (lf 1044950569250865200) (lf 13355901063)) (node (lf 15839232173) (lf 92369446043676) (lf 15839232173) (lf 15839232173)) (node (lf 48933972369429) (lf 105015977410608) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 7305757411287486660628) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 3506559) (lf 1062950674377605176) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 102266124582956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 115455097012306) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 909820588183601188) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 846764701413228692) (lf 774698303697911824) (lf 972886377069412422) (lf 846764701413228692)) (node (lf 1135012671898730668) (lf 131955623329876) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15906676933) (lf 118753161773068) (lf 15906676933) (lf 15906676933)) (node (lf 1153058960071049406) (lf 127550328799268) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 6715398561535624495238) (lf 9150512881256066826256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1477237858288402500) (lf 105014500835340) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 13429788193594314358828) (lf 1099005860212703244) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260711) (lf 8707709972986590625834) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13624270987) (lf 3277149) (lf 8707709977384637136946) (lf 13624270987)) (node (lf 26941189365777) (lf 9150422815860589019164) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 1044932977064927282) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 891794095449096212) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85771907383428) (lf 100066497314840) (lf 8560172059089269456956) (lf 85771907383428)) (node (lf 106115288719529) (lf 9150512896649229615148) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718605853) (lf 765693303332175884) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 134148203610148) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319063) (lf 9297861653864642740240) (lf 972888576092667978) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 9150449853951027707962) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 1062950674377408524) (lf 1908841) (lf 1908841)) (node (lf 17248952513) (lf 1099005860212703268) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416524455) (lf 783718697226534936) (lf 12416524455) (lf 12416524455)) (node (lf 1654980) (lf 127556167467020) (lf 1654980) (lf 1654980)) (node (lf 7584210991) (lf 1098959680723779604) (lf 7584210991) (lf 7584210991)) (node (lf 3326259) (lf 8707836073776157229098) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 103359462211632) (lf 1335429)) (node (lf 8633913991695749628042) (lf 14227767320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465169) (lf 12818186276) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 828743699055116308) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892706443) (lf 3285391) (lf 7969840217733447778360) (lf 13892706443)) (node (lf 91882494582086001678942224) (lf 9297933724652820332584) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65426915254355) (lf 972886377539240006) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 945837291782946836) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107210772) (lf 981879287706239020) (lf 9003056046445689634876) (lf 84628054252200188107210772)) (node (lf 138001260109995) (lf 7896071250339426730030) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 111055640756236) (lf 1892581) (lf 1892581)) (node (lf 141304224719085) (lf 891816085010481188) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12953329809) (lf 7895990169053459496976) (lf 1098997064119550032) (lf 12953329809)) (node (lf 15369674949) (lf 8043744299713359953998) (lf 15369674949) (lf 15369674949)) (node (lf 1117024664621449384) (lf 945864778902454284) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3522833) (lf 882796791798988838) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1220741) (lf 3440975) (lf 1044943972181000240) (lf 1220741)) (node (lf 59927477755949) (lf 1080977167783411736) (lf 59927477755949) (lf 59927477755949)) (node (lf 133605361377491) (lf 860288695038050342) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 6936804515414115024916) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 3449251) (lf 8560181064089500958776) (lf 1204243)) (node (lf 31339772698647) (lf 9150512894450206359592) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 115455096930384) (lf 5973401685) (lf 5973401685)) (node (lf 136905775456441) (lf 909818389160312868) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237069837) (lf 981886984287633466) (lf 972885277826285636) (lf 51129237069837)) (node (lf 68723570745373) (lf 116561118134336) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258181) (lf 891806189405683724) (lf 7047258181) (lf 7047258181)) (node (lf 974959) (lf 1044943972181000228) (lf 974959) (lf 974959))) (node (node (lf 1368103) (lf 9150404794865009737744) (lf 8707908156658962727000) (lf 1368103)) (node (lf 5973270597) (lf 8855419057754612645974) (lf 5973270597) (lf 5973270597)) (node (lf 16846250187) (lf 972892974139195404) (lf 16846250187) (lf 16846250187)) (node (lf 3440927) (lf 93463857463338) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92368641507460) (lf 3408215) (lf 1044953867785797680) (lf 92368641507460)) (node (lf 61026184060967) (lf 7822194192156302082076) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135158341) (lf 111063492804656) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 7969840197942238478356) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 774708755769425936) (lf 9002956965054864048184) (lf 14161436819)) (node (lf 35737953558553) (lf 117659287601196) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278171) (lf 118753631895640) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302006923448) (lf 1062942977795899428) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 103364630364308) (lf 864770297587499024) (lf 7969939304621831503942) (lf 103364630364308)) (node (lf 1135012671898615964) (lf 136353804124246) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7047274535) (lf 846774590507466764) (lf 7047274535) (lf 7047274535)) (node (lf 8658067521) (lf 115454895603748) (lf 8658067521) (lf 8658067521))) (node (node (lf 8486322024707295297670) (lf 9298113855443775946768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 103360468844556) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 81367081975828) (lf 15906726061) (lf 15906726061)) (node (lf 3326251) (lf 7453376411968333201450) (lf 3326251) (lf 3326251)))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 9002902918560800620594) (lf 24740957921293)) (node (lf 62125695688745) (lf 7896134290838605381660) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311307530389) (lf 103360469008444) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980628) (lf 8560181044298291658772) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954848892909928580) (lf 774708756574732316) (lf 8707755018878469062716) (lf 954848892909928580)) (node (lf 105565532897448) (lf 9298113870836938735660) (lf 105565532897448) (lf 105565532897448)) (node (lf 1567320846287716380) (lf 846758097832804364) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9298289549712696230074) (lf 97861903990820) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269903) (lf 7084306408210998558736) (lf 8560235117180634153034) (lf 1269903)) (node (lf 141300197728417) (lf 7896134310629814681664) (lf 141300197728417) (lf 141300197728417)) (node (lf 66528037642281) (lf 909830483788398604) (lf 66528037642281) (lf 66528037642281)) (node (lf 3219847) (lf 828753594659766310) (lf 3219847) (lf 3219847))) (node (node (lf 127555698237606) (lf 1080956277062172696) (lf 127555698237606) (lf 127555698237606)) (node (lf 1933508) (lf 860278798225293332) (lf 1933508) (lf 1933508)) (node (lf 16175194319) (lf 747678907372978196) (lf 16175194319) (lf 16175194319)) (node (lf 3277113) (lf 882803388063301680) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90117) (lf 3277117) (lf 891813885987192880) (lf 90117)) (node (lf 90068884532266470469812234) (lf 864785690750451736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 105013293219860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 9002758786880050085908) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997286160605188) (lf 3309923) (lf 1062947375842721842) (lf 9887652997286160605188)) (node (lf 26941055115281) (lf 9298113862040845713436) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307415701) (lf 107758515519556) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 7969903248337021779988) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 783718705078321192) (lf 103360267681852) (lf 5838921751)) (node (lf 67623924949035) (lf 9150666019036560490540) (lf 67623924949035) (lf 67623924949035)) (node (lf 2097368) (lf 972858889278226444) (lf 2097368) (lf 2097368)) (node (lf 70926889492573) (lf 846777889042399268) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 855771900466610318) (lf 94567664025616) (lf 1098989367538188362) (lf 855771900466610318)) (node (lf 1153027620231119008) (lf 8855392024062220468288) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789404841) (lf 1044938474622779404) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 801731998506172454) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3375433) (lf 1098981670956531760) (lf 1204363)) (node (lf 59926672416811) (lf 864791188308672536) (lf 59926672416811) (lf 59926672416811)) (node (lf 50033618231379) (lf 12818448420) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107241) (lf 81369229557780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175854093) (lf 3506545) (lf 882806687403638840) (lf 26939175854093)) (node (lf 11289920815357025861650) (lf 100066832859176) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441748167) (lf 1098987168514957382) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 8560262109091584475156) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107389979) (lf 13087801408) (lf 909834882237677636) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 9150666020136072118318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 127550328438796) (lf 1925351) (lf 1925351)) (node (lf 1153060609606975676) (lf 891820483057057828) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 319523) (lf 102264245534736) (lf 1099005860212703312) (lf 319523)) (node (lf 5839118407) (lf 9150566958536455831630) (lf 5839118407) (lf 5839118407)) (node (lf 7315742763) (lf 111056043720716) (lf 7315742763) (lf 7315742763)) (node (lf 3375385) (lf 91265639776294) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3260753) (lf 115454224498736) (lf 4765048839)) (node (lf 59927477723149) (lf 1117009263874179096) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929188018558074372242) (lf 1044940128051331110) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 7748461254658811691028) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570224147) (lf 3391869) (lf 909828285973217336) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 6715398563727063498796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 127556167467088) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238745) (lf 1044926379994693668) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51131384569869) (lf 963883580894396494) (lf 1098986069003305028) (lf 51131384569869)) (node (lf 139101174472891) (lf 138551351017536) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564549) (lf 1044928579017981964) (lf 7852564549) (lf 7852564549)) (node (lf 2105583) (lf 972888576092618788) (lf 2105583) (lf 2105583))) (node (node (lf 100617059377319) (lf 8855301925681393827856) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973352517) (lf 105015306608690) (lf 5973352517) (lf 5973352517)) (node (lf 68726792478765) (lf 1044953867785797644) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227941) (lf 828755795293700138) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11275468932) (lf 3359067) (lf 134148203970608) (lf 11275468932)) (node (lf 855780147877691534) (lf 105563585773596) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076821) (lf 12818546736) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028083) (lf 7748515297854340235284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980732527781374738436) (lf 13087408144) (lf 1098979471933538360) (lf 83418980732527781374738436)) (node (lf 35737953443865) (lf 7600878308063751618604) (lf 35737953443865) (lf 35737953443865)) (node (lf 137453652033738) (lf 129749620613212) (lf 137453652033738) (lf 137453652033738)) (node (lf 8255332411) (lf 108856349163556) (lf 8255332411) (lf 8255332411))) (node (node (lf 221199) (lf 6420169578360718196752) (lf 8560262136579375169606) (lf 221199)) (node (lf 1581247) (lf 138555109113976) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 891813885987192844) (lf 15638257831) (lf 15638257831)) (node (lf 17249050865) (lf 1044953867785797668) (lf 17249050865) (lf 17249050865))) (node (node (lf 31339370061863) (lf 9150666003643397701648) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893197963) (lf 111057050353676) (lf 13893197963) (lf 13893197963)) (node (lf 16175177901) (lf 909808493555646484) (lf 16175177901) (lf 16175177901)) (node (lf 3506479) (lf 8560199070791429079082) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155655) (lf 3408193) (lf 972878680487821360) (lf 155655)) (node (lf 102815948431499) (lf 1116987273641295896) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532684431) (lf 81370236551188) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 7453250299084138692628) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 3457387) (lf 1098976173398655026) (lf 5301985295)) (node (lf 62125695672337) (lf 9298239962830412316700) (lf 62125695672337) (lf 62125695672337)) (node (lf 972894631594852500) (lf 1044942872669577284) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130743) (lf 945837291111841812) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 11544059948) (lf 7969939299124273365052) (lf 14429642887)) (node (lf 94905178124557991190806554) (lf 116559910174766) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17181638816) (lf 1098959680723648524) (lf 17181638816) (lf 17181638816)) (node (lf 68726792364093) (lf 945857082320945188) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4362346525) (lf 8855211853688846254096) (lf 115454895603792) (lf 4362346525)) (node (lf 680003) (lf 8855401031261475225664) (lf 680003) (lf 680003)) (node (lf 136904835899561) (lf 909834881834975244) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260685) (lf 7453313359374526644262) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3162443) (lf 972885277557686320) (lf 1089541)) (node (lf 33538124898317) (lf 927847081589604376) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020455122562727954) (lf 6376095780) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507124990184) (lf 1044916484390125588) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44533509398541) (lf 3228021) (lf 8560172056890246201400) (lf 44533509398541)) (node (lf 133603213598867) (lf 136350717116456) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 972888576092618815) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 1098959680724238356) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698127515) (lf 16912769148) (lf 1062957271447371844) (lf 14698127515)) (node (lf 68723839311931) (lf 136351656640566) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 846767993437601804) (lf 1990891) (lf 1990891)) (node (lf 1056891) (lf 1062957271447273508) (lf 1056891) (lf 1056891))) (node (node (lf 1400995) (lf 117657408552976) (lf 9002984000946279481426) (lf 1400995)) (node (lf 127007486173319) (lf 9298276019115222040654) (lf 127007486173319) (lf 127007486173319)) (node (lf 109412288176133265261412394) (lf 1098989367538040844) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490073) (lf 8707809049979369701414) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1630343) (lf 3227987) (lf 129749620490288) (lf 1630343)) (node (lf 129754989961386) (lf 1117010363385823256) (lf 129754989961386) (lf 129754989961386)) (node (lf 51133264076883) (lf 105014769614890) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 8707691946493453205524) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 3383707) (lf 972878680488017976) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 9150368781461153497132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 134148203872319) (lf 14564384981) (lf 14564384981)) (node (lf 141303956185273) (lf 846770192460890148) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280076) (lf 1117024659922944112) (lf 7969903275824812474438) (lf 85837127663781805736280076)) (node (lf 139101174472877) (lf 131955220676686) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443580645) (lf 103358119936012) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 115454224498724) (lf 2023663) (lf 2023663))) (node (node (lf 127005875314855) (lf 7896134284241535614992) (lf 127005875314855) (lf 127005875314855)) (node (lf 1477229061658427460) (lf 81370235961356) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 13429734148749317144620) (lf 129749620588556) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162407) (lf 7231970447087142141994) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033271307) (lf 3178845) (lf 828760193340211250) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 136349911810076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 134148203995184) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 8707745989688981749780) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981046451145187332) (lf 981874338628845584) (lf 7305793462074738245692) (lf 10182981046451145187332)) (node (lf 11511056563710617518104) (lf 8855301941074556616748) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1126020317460381850) (lf 1099008059235991647) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980599003) (lf 6174408740) (lf 16980599003) (lf 16980599003))) (node (node (lf 778263) (lf 7895909104260166680592) (lf 9003056051943247773766) (lf 778263)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 972878680487821324) (lf 16577781927) (lf 16577781927)) (node (lf 2105593) (lf 129749620588580) (lf 2105593) (lf 2105593))) (node (node (lf 57727649128485) (lf 963856087935844376) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478159274122) (lf 115455096930316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298240007368016167084) (lf 81370034765844) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162419) (lf 1062942977796210730) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1098979471933243440) (lf 1106053)) (node (lf 8633913991695816810658) (lf 12214255640) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 130855776862350) (lf 1098959680724262932) (lf 130855776862350) (lf 130855776862350)) (node (lf 62129722695729) (lf 8707628896098669903892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745239183) (lf 3260781) (lf 7453331383668640809016) (lf 11745239183)) (node (lf 62126769446929) (lf 7084324435803647606824) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098997070629994644) (lf 909835982755938374) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577781943) (lf 1062930883168305172) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338296188949) (lf 864785697394393132) (lf 9002983988851651575868) (lf 31338296188949)) (node (lf 103916399583387) (lf 138550143057966) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 103358119837708) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 1062950674377408548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805813393) (lf 7084333429808762830864) (lf 118753430536272) (lf 10805813393)) (node (lf 1728707) (lf 8043735292514105196622) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 1062957271447273484) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375377) (lf 828753597075750950) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 1098986069003108400) (lf 2483200005)) (node (lf 26941055082509) (lf 954876376337989656) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211795902611) (lf 134148203995172) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990771) (lf 7748434233061047418900) (lf 1990771) (lf 1990771))) (node (node (lf 10035389090458612408334) (lf 3252619) (lf 7748524324844804292664) (lf 10035389090458612408334)) (node (lf 1089973376418857106) (lf 7600923341861002149928) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108004270018969750) (lf 1098989367538212938) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775554777) (lf 828753594659684388) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698111115) (lf 1080963977066709046) (lf 8560235113882099269700) (lf 14698111115)) (node (lf 35738221912093) (lf 136351925076026) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 828755793682972684) (lf 1876069) (lf 1876069)) (node (lf 1007735) (lf 945864778902454308) (lf 1007735) (lf 1007735))) (node (node (lf 88255274378863047984037892) (lf 138548129792016) (lf 1044953867785830488) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 9150566961834990714964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 127550328799244) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 828755793683021866) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 1062964968028782640) (lf 13356032135)) (node (lf 1433647) (lf 6420241642551826022428) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 103360468844592) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867123) (lf 7453331363877431509012) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 3539327) (lf 1098979471933440056) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 105564659515436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221012) (lf 1044950569250971730) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445854497302812360888) (lf 93463857414180) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87971467575444) (lf 783705503086870544) (lf 1044943972181082182) (lf 87971467575444)) (node (lf 1135012671898730652) (lf 136353669906516) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443547845) (lf 6174408716) (lf 16443547845) (lf 16443547845)) (node (lf 2105473) (lf 129749620490276) (lf 2105473) (lf 2105473))) (node (node (lf 8486322024707362447522) (lf 8043735258429244735504) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663051) (lf 105014769303564) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 1099008059235991564) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309863) (lf 7305793452179133595690) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11476885643) (lf 3293533) (lf 882803388868755506) (lf 11476885643)) (node (lf 62125695688749) (lf 7822284264148849655836) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632852) (lf 101160438980664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863588) (lf 7748524305053594992660) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 954848892909928580) (lf 102265520603160) (lf 891816085681651772) (lf 954848892909928580)) (node (lf 136902151184567) (lf 8043735273822407524396) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556701) (lf 81367081844748) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 828760191729549348) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319055) (lf 6346436645261274316816) (lf 1098989367538090058) (lf 1319055)) (node (lf 96718788228421268288176160) (lf 8043744288718243676218) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274537) (lf 1098979471933243404) (lf 7047274537) (lf 7047274537)) (node (lf 2105537) (lf 1099008059235991588) (lf 2105537) (lf 2105537))) (node (node (lf 128105521160359) (lf 11274616856) (lf 128105521160359) (lf 128105521160359)) (node (lf 15839346884) (lf 127550328922124) (lf 15839346884) (lf 15839346884)) (node (lf 7449731119) (lf 747678905225494548) (lf 7449731119) (lf 7449731119)) (node (lf 3359031) (lf 9002983978956046925866) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 972880879511109680) (lf 1138823)) (node (lf 1417261) (lf 14362001432) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 107758515421220) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225344864161882050265136) (lf 846758097833033748) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11745222791) (lf 3375473) (lf 846777891189915704) (lf 11745222791)) (node (lf 91882494649641645356941328) (lf 95668786282536) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 48934106587159) (lf 108858027245638) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440393785) (lf 8560235087493820203028) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330573028833030774806) (lf 1080958479508570156) (lf 891820483728162884) (lf 10330573028833030774806)) (node (lf 7010609527555859234970) (lf 8855301942174068244526) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 5369004044) (lf 1925349) (lf 1925349)) (node (lf 141304224719037) (lf 103359462211620) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319057) (lf 8855220860888101011472) (lf 127550328897616) (lf 1319057)) (node (lf 14295801989) (lf 8855401038958056620110) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 972886377069330444) (lf 1925227) (lf 1925227)) (node (lf 3178773) (lf 9002902911963730853926) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1613957) (lf 3457359) (lf 1062958370958917680) (lf 1613957)) (node (lf 59926672416781) (lf 1135020364117164056) (lf 59926672416781) (lf 59926672416781)) (node (lf 120410953375891) (lf 882810541465698342) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 7231952420594004721684) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 3506553) (lf 8707755016679445807160) (lf 1543675923)) (node (lf 65424767508519) (lf 9150548923247225389096) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603545) (lf 118753162035263) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775325369) (lf 91264834125860) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129505521677) (lf 1080966176089964602) (lf 8560262135479863541828) (lf 51129505521677)) (node (lf 11658900734477227884572) (lf 117660629778496) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047258149) (lf 909820588183601164) (lf 7047258149) (lf 7047258149)) (node (lf 974943) (lf 1062958370958917668) (lf 974943) (lf 974943))) (node (node (lf 56628540203047) (lf 7600923328666862616592) (lf 9003074076237361938520) (lf 56628540203047)) (node (lf 7047012421) (lf 9150566962934502342742) (lf 7047012421) (lf 7047012421)) (node (lf 16846250155) (lf 115454895603724) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 972870983906361386) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9664774276) (lf 3424599) (lf 1062968266563715120) (lf 9664774276)) (node (lf 91277957943850287122169870) (lf 9297933718055750565916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 111057050353712) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681428) (lf 846758099980615700) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7748434236364146507923) (lf 878296495001272336) (lf 972878680756518968) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 131952938975276) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 1044953867785855064) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854496202495295672) (lf 97859890708516) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 103364831715476) (lf 954842291477086224) (lf 945864779573641286) (lf 103364831715476)) (node (lf 532543) (lf 131956025983066) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 97861903990796) (lf 6912794663) (lf 6912794663)) (node (lf 8658034801) (lf 1044950569250865188) (lf 8658034801) (lf 8658034801))) (node (node (lf 1384489) (lf 8043744265628499492880) (lf 1384489) (lf 1384489)) (node (lf 12175328519691862294538) (lf 107758515421196) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091621) (lf 801722100888141844) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375405) (lf 9002902914162754109482) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9887580933094851559428) (lf 3162467) (lf 9002920932959310135346) (lf 9887580933094851559428)) (node (lf 35737416622097) (lf 8043708243428550230044) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470319301) (lf 891820491177246788) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982748884) (lf 8707754996888236507156) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116558702747780) (lf 10940022812) (lf 9002902924058358759484) (lf 116558702747780)) (node (lf 136352328261814) (lf 8043744281021662281772) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839492372788973043740) (lf 891794094777597964) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 945853783786012708) (lf 2072701) (lf 2072701))) (node (node (lf 1564827) (lf 7600815242275805528080) (lf 9002956974950468698186) (lf 1564827)) (node (lf 869299194305118368) (lf 8043708263219759530048) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7584161833) (lf 103359462211596) (lf 7584161833) (lf 7584161833)) (node (lf 3252619) (lf 846767993437683750) (lf 3252619) (lf 3252619))) (node (node (lf 1400875) (lf 1116985074618007576) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 882786897200971796) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 7748380189865518874644) (lf 16175194287) (lf 16175194287)) (node (lf 3326265) (lf 97861903990832) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 155653) (lf 3309885) (lf 909828284765110320) (lf 155653)) (node (lf 102816082665643) (lf 954857684640038936) (lf 102816082665643) (lf 102816082665643)) (node (lf 100949364644900102929432590) (lf 81370236452884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 765693303735009300) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 3342691) (lf 1098976173398556722) (lf 1171471)) (node (lf 62125695672361) (lf 8043744272225569259548) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704738771093) (lf 945863680263340100) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130803) (lf 909808494763917332) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 864783498371137576) (lf 1044938474622943292) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 9298239971626505338924) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1769632) (lf 81370034634764) (lf 1769632) (lf 1769632)) (node (lf 68727329366109) (lf 891813885987192868) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1318945) (lf 6715389541134645952528) (lf 8707908148962381332554) (lf 1318945)) (node (lf 565315) (lf 9150539929242110165056) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 1062952873400696844) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178765) (lf 9002812839971183280166) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3424585) (lf 891820483057057840) (lf 1597579)) (node (lf 33538124898341) (lf 981884780365135896) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020456222141603906) (lf 6375997476) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419347177) (lf 945837291111579668) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44531361898509) (lf 3539313) (lf 7748515317645549535288) (lf 44531361898509)) (node (lf 102816619585683) (lf 105564391079976) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 111063492853834) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 8707836061681529323540) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 16107462768) (lf 945863679390908484) (lf 10537361555)) (node (lf 1548349) (lf 105565330604086) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 129749620129804) (lf 1990887) (lf 1990887)) (node (lf 1153060609606910140) (lf 107757508788260) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 352291) (lf 105562780467216) (lf 1099008059235991632) (lf 352291)) (node (lf 98531217821735768159698950) (lf 9298140911126400680014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960523) (lf 945866977925742604) (lf 7449960523) (lf 7449960523)) (node (lf 3408153) (lf 1044926379995037734) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1171591) (lf 3293521) (lf 118753162035248) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 1135023662652096536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8929206032956583854226) (lf 1098983323579875366) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 7969822183543728963604) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 3416479) (lf 8560199078488010473528) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 7084333445201925619756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 127550328922192) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238713) (lf 1062940778772611108) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85835946946058649289785356) (lf 1080981569252753494) (lf 8707908145663846449220) (lf 85835946946058649289785356)) (node (lf 103916399599773) (lf 116562057658446) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564517) (lf 1062942977795899404) (lf 7852564517) (lf 7852564517)) (node (lf 2105535) (lf 111056849027108) (lf 2105535) (lf 2105535))) (node (node (lf 96218610196615) (lf 9150449830861283524624) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047094341) (lf 105015709261880) (lf 7047094341) (lf 7047094341)) (node (lf 68727060930605) (lf 1062968266563715084) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260709) (lf 7969822195638356869162) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1138699) (lf 3391835) (lf 1062977062656868400) (lf 1138699)) (node (lf 1071961176664260774) (lf 116558702215196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 6376095792) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320661) (lf 7969876226739257507860) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981046451145187346) (lf 837759150552727568) (lf 8707908139066776682552) (lf 10182981046451145187346)) (node (lf 66524816023593) (lf 9150404810258172526636) (lf 66524816023593) (lf 66524816023593)) (node (lf 120410617757850) (lf 134148203995228) (lf 120410617757850) (lf 120410617757850)) (node (lf 8255135803) (lf 5369102372) (lf 8255135803) (lf 8255135803))) (node (node (lf 516123) (lf 85771570872336) (lf 8707836089169320017990) (lf 516123)) (node (lf 1564859) (lf 7822284278442500816950) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 909828284765110284) (lf 16040911047) (lf 16040911047)) (node (lf 2105597) (lf 1062968266563715108) (lf 2105597) (lf 2105597))) (node (node (lf 57727649128487) (lf 10469212184) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772377291) (lf 5369225228) (lf 15772377291) (lf 15772377291)) (node (lf 16980484325) (lf 81369229459476) (lf 16980484325) (lf 16980484325)) (node (lf 3178801) (lf 9002920928561263624234) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 101161244229680) (lf 155659)) (node (lf 129205167038635) (lf 11677319192) (lf 129205167038635) (lf 129205167038635)) (node (lf 130855776895174) (lf 1044916484390510612) (lf 130855776895174) (lf 130855776895174)) (node (lf 62129856716849) (lf 765693305882492948) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723237347941498886) (lf 3178861) (lf 9003056040948131495986) (lf 81605370723237347941498886)) (node (lf 35737416572945) (lf 9298275991627431346204) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098997070630109332) (lf 1062957271447494724) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577880279) (lf 972858889278717972) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 13087637548) (lf 972880879779774524) (lf 14429905047)) (node (lf 103916399648939) (lf 117659421818926) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 93461307228172) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 972878680487821348) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214797329) (lf 9150359758868735950864) (lf 1044950569250865232) (lf 2214797329)) (node (lf 1614019) (lf 9150666030031676768320) (lf 1614019) (lf 1614019)) (node (lf 136905372803241) (lf 107757508788236) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293453) (lf 828753596270444582) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 107758314094640) (lf 1409392645)) (node (lf 59927477723179) (lf 981890277923356696) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020456222074355730) (lf 127556167467044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541484) (lf 1062930883168043028) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035389081661512728588) (lf 3277173) (lf 9002893914660080746552) (lf 10035389081661512728588)) (node (lf 837769598262853778) (lf 138549740404776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108004270019068102) (lf 972888576562495562) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 113643749955258445145505848) (lf 8707908119275567382548) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627475) (lf 837769597188259894) (lf 1098986069003206724) (lf 12550627475)) (node (lf 33539064438813) (lf 105565599039546) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 91264834125836) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 1098986069003108388) (lf 1056887) (lf 1056887))) (node (node (lf 1466531) (lf 119856431841296) (lf 1044950569250947154) (lf 1466531)) (node (lf 1035945575865442498) (lf 8043744303011894837332) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040960235) (lf 115454224498700) (lf 16040960235) (lf 16040960235)) (node (lf 3522841) (lf 972868785151868966) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 134148203872304) (lf 11208351879)) (node (lf 15839109290) (lf 1080983764853276696) (lf 15839109290) (lf 15839109290)) (node (lf 48933972369477) (lf 1044940128319766570) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 9002839851673342902292) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 3441023) (lf 101161244426296) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 9297942734051098345516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 134148203995216) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956054201) (lf 882798990016725028) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103914386186389) (lf 702640708586242064) (lf 9002920943954426413126) (lf 103914386186389)) (node (lf 139100905906333) (lf 136353267253326) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241477) (lf 108856349163532) (lf 15638241477) (lf 15638241477)) (node (lf 2023615) (lf 118753162035236) (lf 2023615) (lf 2023615))) (node (node (lf 100617059360903) (lf 8043708236831480463376) (lf 100617059360903) (lf 100617059360903)) (node (lf 1477237858288320580) (lf 12818087948) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 13429788193594314407980) (lf 134148203970572) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211559) (lf 846770193803214890) (lf 3211559) (lf 3211559)))) (node (node (node (lf 5033517067) (lf 3195229) (lf 7969822200036403380274) (lf 5033517067)) (node (lf 26941189365801) (lf 138548935098396) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995510293) (lf 882803389875388466) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205973) (lf 9002893894868871446548) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670547) (lf 94568939094040) (lf 882808886426894396) (lf 117108525670547)) (node (lf 11511308769138242404392) (lf 9150449846254446313516) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725718605909) (lf 81366276538380) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 127550328537124) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614215221262) (lf 8043483056850111528976) (lf 9003074066341757288518) (lf 86441664369572614215221262)) (node (lf 35738222010417) (lf 7896134305132256542774) (lf 35738222010417) (lf 35738222010417)) (node (lf 15503777959) (lf 101161244229644) (lf 15503777959) (lf 15503777959)) (node (lf 17249018049) (lf 134148203970596) (lf 17249018049) (lf 17249018049))) (node (node (lf 57728185999397) (lf 1080949679992307736) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906463941) (lf 118753631862796) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 1044916484390027284) (lf 1957999) (lf 1957999)) (node (lf 3277107) (lf 1098971775352045610) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 882808885621522480) (lf 1138821)) (node (lf 8633859947400709554314) (lf 12885426200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071970524325265550) (lf 105014500835364) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129722499121) (lf 9002776801278559600660) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892722831) (lf 3309933) (lf 846777890384609336) (lf 13892722831)) (node (lf 91880723694654925561987088) (lf 7822194198753371848744) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761367) (lf 108864469598278) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1098959680724140052) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846101) (lf 963864889196724268) (lf 1044938474623041596) (lf 48932092846101)) (node (lf 138001394393259) (lf 7084369475098456277038) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 107756703219724) (lf 942187) (lf 942187)) (node (lf 139105067245757) (lf 1098979471933243428) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12953329821) (lf 7600842263873569800208) (lf 1044953867785797712) (lf 12953329821)) (node (lf 1613893) (lf 8855392031758801862734) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 909835981346619404) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440913) (lf 8560118003799113007142) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 108857020432432) (lf 4630683653)) (node (lf 59926672416805) (lf 963883575726948376) (lf 59926672416805) (lf 59926672416805)) (node (lf 133605361361107) (lf 105014500917286) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255348851) (lf 7969795161945964691476) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035389090458612408332) (lf 3375481) (lf 7969885253729721565240) (lf 10035389090458612408332)) (node (lf 1499191) (lf 8855301938875533361192) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 115454224498751) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775554745) (lf 846767993437601828) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 864793393975787578) (lf 8707809066472044118084) (lf 14698373275)) (node (lf 68723839311917) (lf 138550948364346) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315726437) (lf 846770192460890124) (lf 7315726437) (lf 7315726437)) (node (lf 1007727) (lf 972886377069330468) (lf 1007727) (lf 1007727))) (node (node (lf 10773348921001831055364) (lf 7084369458605781860368) (lf 1062968266563747928) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 9298140914424935563348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 129749620490252) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 846770192460939306) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11342585991) (lf 3539285) (lf 1098993765584617520) (lf 11342585991)) (node (lf 26941189349415) (lf 94568469331996) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045651) (lf 107758515421232) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 846758099175309332) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 10939293720) (lf 7969939296925250109496) (lf 12013756563)) (node (lf 1515577) (lf 113261241024556) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1062964968028889170) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812229816) (lf 972870983906312228) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 846764701413228692) (lf 9663873040) (lf 1062958370958999622) (lf 846764701413228692)) (node (lf 9298023808194401632412) (lf 138552693194836) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008067021611204) (lf 127550328537100) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067577) (lf 134148203872292) (lf 8658067577) (lf 8658067577))) (node (node (lf 8486285992611741450374) (lf 8855391997673941401616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519692063694914) (lf 93464864047116) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177963) (lf 747678904554389524) (lf 16175177963) (lf 16175177963)) (node (lf 3326247) (lf 7453367404769078444074) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13624500363) (lf 3342685) (lf 9002893911361545863218) (lf 13624500363)) (node (lf 35737416622121) (lf 9150449837458353291292) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307530437) (lf 101161445752888) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982863572) (lf 7969885233938512265236) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 116558702747794) (lf 113260637044760) (lf 891816086486958140) (lf 116558702747794)) (node (lf 136901614297257) (lf 8855392013067104190508) (lf 136901614297257) (lf 136901614297257)) (node (lf 1567320846287716436) (lf 801722100888010764) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16846250171) (lf 846774590507466788) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564833) (lf 6420223621556246741008) (lf 7969939306820854759498) (lf 1564833)) (node (lf 96718788228421268019740704) (lf 9298276008120105762874) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7584161893) (lf 882808885621522444) (lf 7584161893) (lf 7584161893)) (node (lf 3162371) (lf 6789167522324991524902) (lf 3162371) (lf 3162371))) (node (node (lf 15637749927) (lf 819747494782369816) (lf 15637749927) (lf 15637749927)) (node (lf 1933514) (lf 129749620613132) (lf 1933514) (lf 1933514)) (node (lf 16175194347) (lf 6936723450620822208532) (lf 16175194347) (lf 16175194347)) (node (lf 3424567) (lf 1044928579018391594) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 103360267518000) (lf 1204359)) (node (lf 26941055131685) (lf 14630469656) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965201) (lf 108856349286436) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991998988336) (lf 882786895388868628) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13892706439) (lf 3441009) (lf 8560136028093227171896) (lf 13892706439)) (node (lf 1466419) (lf 7084333443002902364200) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 1044943972181205062) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926621122617) (lf 8707809040083765051412) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1269787) (lf 1116987276527599660) (lf 7969885260326791331908) (lf 1269787)) (node (lf 9224227824150620029098) (lf 9150449847353957941294) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 115454224138252) (lf 1990885) (lf 1990885)) (node (lf 141304224653501) (lf 972880879511109668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1581217) (lf 9150368766067990708240) (lf 129749620588624) (lf 1581217)) (node (lf 15369543813) (lf 9150548944137946316878) (lf 15369543813) (lf 15369543813)) (node (lf 7449976939) (lf 108857825738764) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 7969903258232626429990) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 1098987168514752560) (lf 13221666949)) (node (lf 33538124849165) (lf 963886874261880856) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605092909203) (lf 105014501179430) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 7305739396888977145876) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812111379) (lf 3539321) (lf 9002902921859335503928) (lf 1812111379)) (node (lf 30239992635415) (lf 9150666016837537234984) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 118753631862864) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283625) (lf 945847186716147748) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537050976269) (lf 1116994973108994106) (lf 8707836088069808390212) (lf 33537050976269)) (node (lf 11658900736126696652828) (lf 119859653066816) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7852630117) (lf 93463857414156) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 1098987168514752548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88858040197222780681601030) (lf 7822284257551779889168) (lf 1062977062656868444) (lf 88858040197222780681601030)) (node (lf 5973352519) (lf 9298140915524447191126) (lf 5973352519) (lf 5973352519)) (node (lf 15772246187) (lf 1044950569250865164) (lf 15772246187) (lf 15772246187)) (node (lf 3522847) (lf 1062942977795948586) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92368641507460) (lf 3473751) (lf 1098997064119550000) (lf 92368641507460)) (node (lf 91277957943850287122137102) (lf 95667980976156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 12818448432) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 8560136008302017871892) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220629) (lf 783715955024183312) (lf 8560262128882793775160) (lf 1220629)) (node (lf 31339772715033) (lf 136350985551916) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357895706) (lf 1062968266563772504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 101158828245028) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 1080943082922508304) (lf 8707809067571555745862) (lf 270351)) (node (lf 516155) (lf 136354072559706) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 972875381952888844) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 1062964968028782628) (lf 8658034753) (lf 8658034753))) (node (node (lf 26940786663461) (lf 8855401004873196158992) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 108864469516300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 828743699055018004) (lf 16175177957) (lf 16175177957)) (node (lf 3457325) (lf 909820588586516522) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9887652990688889487364) (lf 3195235) (lf 945853783786258482) (lf 9887652990688889487364)) (node (lf 62126769446959) (lf 8855364982673246896156) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 891820484734795844) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 9002902902068126203924) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 837759151358033948) (lf 909830484191166524) (lf 1237015)) (node (lf 136351858475176) (lf 8855401020266358947884) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 909808493555515404) (lf 778331) (lf 778331)) (node (lf 68727732084845) (lf 972875381952888868) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237135) (lf 8855193839290336739344) (lf 972888576361168970) (lf 1237135)) (node (lf 1153027620231151800) (lf 8855365002464456196160) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121032745) (lf 945859281344233484) (lf 8121032745) (lf 8121032745)) (node (lf 3285391) (lf 91264834207782) (lf 3285391) (lf 3285391))) (node (node (lf 32438747504683) (lf 783720896249823256) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139655) (lf 909808493555867668) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 7969741118750436147220) (lf 16040943823) (lf 16040943823)) (node (lf 3359035) (lf 1098976173398310960) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 101160438923312) (lf 286725)) (node (lf 96218878664843) (lf 963864884028997656) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532717255) (lf 945837291984273428) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 6789167512429386874900) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 3211625) (lf 9002956961756329164850) (lf 3154255887)) (node (lf 35737416605713) (lf 9150548916650155622428) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470204565) (lf 972885278027612228) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 8560199058696801173524) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 1080956280485314600) (lf 1062952873400860732) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 100067235512366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181638816) (lf 1044916484389896204) (lf 17181638816) (lf 17181638816)) (node (lf 68727329366077) (lf 909828284765110308) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2214830105) (lf 7084324422609508073488) (lf 9003056054142271029322) (lf 2214830105)) (node (lf 581699) (lf 9298113881832055013440) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 1098981670956531724) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195149) (lf 6936804525309719674918) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3457353) (lf 107757508788272) (lf 1335443)) (node (lf 24741897609229) (lf 1080963973643681816) (lf 24741897609229) (lf 24741897609229)) (node (lf 102157552558725185994768402) (lf 115455096930340) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731837160) (lf 972858889278455828) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 26940249612301) (lf 3178869) (lf 7969876246530466807864) (lf 26940249612301)) (node (lf 133603213631667) (lf 116559507521576) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415303) (lf 111057050402890) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943288) (lf 9002983966861419020308) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537361547) (lf 16644333688) (lf 972885277557784644) (lf 10537361547)) (node (lf 35738222026797) (lf 116560447045686) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 134148203511820) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703804) (lf 972885277557686308) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 417827) (lf 113259361976336) (lf 972892974407680082) (lf 417827)) (node (lf 127008023109831) (lf 9150666037728258162766) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 972888576092618764) (lf 8255266891) (lf 8255266891)) (node (lf 3424537) (lf 1062940778772955174) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1237127) (lf 3162451) (lf 6174670896) (lf 1237127)) (node (lf 130304812884139) (lf 981902372551442456) (lf 130304812884139) (lf 130304812884139)) (node (lf 8929206034056095482002) (lf 105014769352746) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 828743701471100948) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 3539325) (lf 9002920936257845018680) (lf 5570453523)) (node (lf 101717107957927) (lf 7822203208151649861676) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865689) (lf 129755190755408) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905641107641) (lf 93461709930532) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127537679366701088780) (lf 1080983768276009050) (lf 9003056050843736145988) (lf 85837127537679366701088780)) (node (lf 139100906021037) (lf 117661569302606) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778560549) (lf 1098971775351734284) (lf 6778560549) (lf 6778560549)) (node (lf 2056439) (lf 1044946171204288548) (lf 2056439) (lf 2056439))) (node (node (lf 127005338443943) (lf 9298023783451228373008) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159877) (lf 107764958093380) (lf 7047159877) (lf 7047159877)) (node (lf 13429788193594314408036) (lf 1098997064119549964) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309861) (lf 828755796099006506) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1812045835) (lf 3473755) (lf 1099005860212703280) (lf 1812045835)) (node (lf 1071961176664260750) (lf 117658213859356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 127556167467056) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 882786896999645204) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981044251920580612) (lf 864780748316999696) (lf 9003056044246666379320) (lf 10182981044251920580612)) (node (lf 66524816023577) (lf 9297978762848117375020) (lf 66524816023577) (lf 66524816023577)) (node (lf 137453652033690) (lf 1062977062656868447) (lf 137453652033690) (lf 137453652033690)) (node (lf 16980599027) (lf 115454224236580) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 7084252365015470014480) (lf 1062958370959097926) (lf 778267)) (node (lf 1564855) (lf 8043645207327418089526) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 101160438923276) (lf 16040911015) (lf 16040911015)) (node (lf 17249050817) (lf 1098997064119549988) (lf 17249050817) (lf 17249050817))) (node (node (lf 57728185999399) (lf 819740897712504856) (lf 57728185999399) (lf 57728185999399)) (node (lf 14698504331) (lf 12818448396) (lf 14698504331) (lf 14698504331)) (node (lf 15906676909) (lf 945837291111481364) (lf 15906676909) (lf 15906676909)) (node (lf 3211569) (lf 93464663031850) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 1044936275599491120) (lf 286739)) (node (lf 102816082649227) (lf 864786790262095896) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813011087502) (lf 1062930883168428052) (lf 113813011087502) (lf 113813011087502)) (node (lf 70926084186217) (lf 7969759133148945661972) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956875) (lf 3195245) (lf 9003074055346641010738) (lf 9731956875)) (node (lf 62126769446953) (lf 6420241649148895789096) (lf 62126769446953) (lf 62126769446953)) (node (lf 9002984002601856041108) (lf 1098986069003329604) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880247) (lf 81370035126292) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 819749701120606252) (lf 8560262131081817030716) (lf 963870385950048390)) (node (lf 103916399648923) (lf 131953073193006) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 3221520396) (lf 942181) (lf 942181)) (node (lf 114852675792889672658288700) (lf 101161244229668) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346521) (lf 9297933711458680799248) (lf 1062964968028782672) (lf 4362346521)) (node (lf 1630403) (lf 9298276011418640646208) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 972885277557686284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326221) (lf 7748461264554416341030) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 1044942872669356080) (lf 2483134469)) (node (lf 59926403964941) (lf 1080969471201902616) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953392339) (lf 127550328922148) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541480) (lf 1098959680723877908) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035389090457605750796) (lf 3309941) (lf 7453376419664914595896) (lf 10035389090457605750796)) (node (lf 1089973376620322978) (lf 7084369471799921393704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 972895731106496662) (lf 111057050501194) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 113643749955257345633878072) (lf 9003056024455457079316) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698111123) (lf 963870386754863158) (lf 7969939303522319876164) (lf 14698111123)) (node (lf 68723570860077) (lf 116560715481146) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990819) (lf 972868784883023884) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 909835981346619428) (lf 1056879) (lf 1056879))) (node (node (lf 10773096719422698307588) (lf 131951059927056) (lf 1098993765584699474) (lf 10773096719422698307588)) (node (lf 963883583311200390) (lf 9150548947436481200212) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846266603) (lf 118753162035212) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 8707836071577133973542) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 115454895603760) (lf 13355835527)) (node (lf 129754989961386) (lf 6346436651858344083484) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327403610195) (lf 101159298072624) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 7231970434992514236436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 3473791) (lf 1044936275599687736) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 100067101294636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 972892974609006674) (lf 16711885015) (lf 16711885015)) (node (lf 136904835801273) (lf 891806189405683748) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103914654638229) (lf 756683904919994384) (lf 945864778902536262) (lf 103914654638229)) (node (lf 864795044787617948) (lf 119860995244116) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443613413) (lf 5369102348) (lf 16443613413) (lf 16443613413)) (node (lf 1958079) (lf 6174670884) (lf 1958079) (lf 1958079))) (node (node (lf 127005875364007) (lf 8855364976076177129488) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477237858288402502) (lf 6375637004) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 13429788191944845590572) (lf 1062977062656868364) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227943) (lf 8560136020396645777450) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11476787339) (lf 3244381) (lf 8560118010396182773810) (lf 11476787339)) (node (lf 35737416622125) (lf 9150404801462079504412) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045589) (lf 972875382422962226) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 7453376399873705295892) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525670533) (lf 1597464) (lf 7969876248729490063420) (lf 117108525670533)) (node (lf 11511308769138242289688) (lf 8043708252224643252268) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 51133398294557) (lf 747678904554258444) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315739) (lf 129749620228132) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319067) (lf 9150287701274697891856) (lf 945866977925791818) (lf 1319067)) (node (lf 96716463925156082222497824) (lf 9150666024534118629430) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9076870068535266164902) (lf 1044936275599491084) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2105585) (lf 1062977062656868388) (lf 2105585) (lf 2105585))) (node (node (lf 57728186064937) (lf 1116978477548142616) (lf 57728186064937) (lf 57728186064937)) (node (lf 15839346884) (lf 6376095756) (lf 15839346884) (lf 15839346884)) (node (lf 7584211023) (lf 1062930883167944724) (lf 7584211023) (lf 7584211023)) (node (lf 3309875) (lf 972870984175124522) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 891816085010481200) (lf 1204357)) (node (lf 8633913990596238000266) (lf 13825064984) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965263) (lf 105014769303588) (lf 7583965263) (lf 7583965263)) (node (lf 62129454063665) (lf 801722100888240148) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745222795) (lf 3342701) (lf 7748479288848530505784) (lf 11745222795)) (node (lf 91882494649641645491191848) (lf 8855211866882985787432) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 48934106587207) (lf 945864779774967878) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 7969939277134040809492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330573015638421454868) (lf 963877534184423468) (lf 8707908141265799938108) (lf 10330573015638421454868)) (node (lf 102816351084699) (lf 7600923345159537033262) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 108856349065228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067180221) (lf 882808885621522468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319069) (lf 7822203192758487072784) (lf 1062968266563715152) (lf 1319069)) (node (lf 11953940565910645915652) (lf 9150539936938691559502) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664621465768) (lf 108857020432396) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490065) (lf 8560136018197622521894) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 972886377069330480) (lf 4630814725)) (node (lf 33538393350157) (lf 981897974504865816) (lf 33538393350157) (lf 33538393350157)) (node (lf 120410819158163) (lf 860285396503117862) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679251) (lf 9002812830075578630164) (lf 7852679251) (lf 7852679251))) (node (node (lf 10738606222) (lf 3424633) (lf 891813887463702584) (lf 10738606222)) (node (lf 31339772796967) (lf 9150449844055423057960) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 115461539381328) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 891803990382395428) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1286173) (lf 963872585778118714) (lf 9002956971651933814852) (lf 1286173)) (node (lf 68723839311901) (lf 113262583201856) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 882798990016725004) (lf 7852597349) (lf 7852597349)) (node (lf 1007711) (lf 108857825738788) (lf 1007711) (lf 1007711))) (node (node (lf 10773348923200854310916) (lf 7896026197850478526480) (lf 1098997064119582808) (lf 10773348923200854310916)) (node (lf 5436399685) (lf 9150666041026793046100) (lf 5436399685) (lf 5436399685)) (node (lf 16040943787) (lf 134148203872268) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 909820588183650346) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11342585989) (lf 3359063) (lf 118753430536240) (lf 11342585989)) (node (lf 26941189316623) (lf 6715389547731715719196) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995624981) (lf 108864469516336) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 7748479269057321205780) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161240211) (lf 734172510832263184) (lf 945857082992246840) (lf 14161240211)) (node (lf 35737953558569) (lf 116559775957036) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 1098993765584724050) (lf 51133398278219) (lf 51133398278219)) (node (lf 9187586568371679461560) (lf 1044928579017981988) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103364831715482) (lf 819734300642705424) (lf 1098987168514834502) (lf 103364831715482)) (node (lf 1135011022429847708) (lf 131955757547606) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892455) (lf 129749620228108) (lf 1892455) (lf 1892455)) (node (lf 8658067569) (lf 972892974139195428) (lf 8658067569) (lf 8658067569))) (node (node (lf 8486322021408760414342) (lf 9150539902853831098384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175256455500754599946) (lf 12818186252) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484331) (lf 765693303332306964) (lf 16980484331) (lf 16980484331)) (node (lf 3162411) (lf 882798990822244394) (lf 3162411) (lf 3162411)))) (node (node (node (lf 909820593553129611) (lf 3318163) (lf 891810588123512882) (lf 909820593553129611)) (node (lf 26941189333009) (lf 9298023790048298139676) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704738771155) (lf 105015977574460) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117027414004498644) (lf 891794096254402580) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558232961156) (lf 131952334995480) (lf 8560181066288524214332) (lf 116558232961156)) (node (lf 136902151184553) (lf 9150539918246993887276) (lf 136902151184553) (lf 136902151184553)) (node (lf 1567303803656110108) (lf 828743699054886924) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16846119099) (lf 891810587452260388) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 92368640737296) (lf 945866978596896842) (lf 1269911)) (node (lf 141300197728441) (lf 7822347334334842257472) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121098345) (lf 891816085010481164) (lf 8121098345) (lf 8121098345)) (node (lf 3187075) (lf 7231889380094826070054) (lf 3187075) (lf 3187075))) (node (node (lf 15637881001) (lf 864783491727163416) (lf 15637881001) (lf 15637881001)) (node (lf 15839346884) (lf 134148203995148) (lf 15839346884) (lf 15839346884)) (node (lf 16175194343) (lf 7453232284685629177876) (lf 16175194343) (lf 16175194343)) (node (lf 3211577) (lf 846774590507466800) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1044938474622779440) (lf 1335431)) (node (lf 33538393350187) (lf 16107044888) (lf 33538393350187) (lf 33538393350187)) (node (lf 1513271052884099088) (lf 108864469516324) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 111225898279995991730552880) (lf 891794094777827348) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892968591) (lf 3457393) (lf 9002857885863061717048) (lf 13892968591)) (node (lf 11289920815357227327522) (lf 8855220874082240544808) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 103367511432038939215151126) (lf 1062958376529264710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077785) (lf 9002956945263654748180) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959660571) (lf 11678277678) (lf 8560181070686570725444) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 8855364992568851546158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 118753161674764) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 1044938474622779428) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1335331) (lf 9297942718657935556624) (lf 134148203970640) (lf 1335331)) (node (lf 1026937276495052932) (lf 9298122896727891165262) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255283307) (lf 1044943972181000204) (lf 8255283307) (lf 8255283307)) (node (lf 3293461) (lf 945847186716491814) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3539279) (lf 111056043720752) (lf 1105927)) (node (lf 59927477723173) (lf 981901273039798296) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056162730178) (lf 91265841102886) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846332147) (lf 7453313349478921994260) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 3187075) (lf 909828285167910968) (lf 3422724115)) (node (lf 65424633258023) (lf 9298275998224501112872) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 12818546768) (lf 5973401625) (lf 5973401625)) (node (lf 141303956283609) (lf 972868784883023908) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51129237020685) (lf 1080969474624847936) (lf 9002983993249698086980) (lf 51129237020685)) (node (lf 106115557187757) (lf 131954281152576) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693637) (lf 945849385739436044) (lf 7315693637) (lf 7315693637)) (node (lf 2105595) (lf 111056043720740) (lf 2105595) (lf 2105595))) (node (node (lf 88859811084653856798556166) (lf 7896071233846752313360) (lf 1099005860212703324) (lf 88859811084653856798556166)) (node (lf 7047094343) (lf 9150666044325327929434) (lf 7047094343) (lf 7047094343)) (node (lf 1941613) (lf 1098993765584617484) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 6936777505910978658346) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11275387012) (lf 3490135) (lf 127550328897584) (lf 11275387012)) (node (lf 96218744414351) (lf 100066027552796) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076869) (lf 6375997488) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724936101522781798484) (lf 8707709960891962720276) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 878297594512916496) (lf 8707836081472738623544) (lf 46731190542357)) (node (lf 66524279136297) (lf 138550008840236) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855819) (lf 1098997064119607384) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 103358119936036) (lf 8389615707) (lf 8389615707))) (node (node (lf 778273) (lf 1116971880478343184) (lf 9002956972751445442630) (lf 778273)) (node (lf 516151) (lf 136355548954736) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 1098976173398310924) (lf 16577798375) (lf 16577798375)) (node (lf 8657969217) (lf 1098993765584617508) (lf 8657969217) (lf 8657969217))) (node (node (lf 31338833174565) (lf 9150566924451595370512) (lf 31338833174565) (lf 31338833174565)) (node (lf 14698537163) (lf 108858027065356) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 846758097832935444) (lf 16980517101) (lf 16980517101)) (node (lf 3359023) (lf 7748542331546732412970) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9887652997286160605194) (lf 3228003) (lf 97862709542962) (lf 9887652997286160605194)) (node (lf 62125695688721) (lf 9150512887853136592924) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470319253) (lf 909834883244310596) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147479) (lf 909808493958610964) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 864780749122306076) (lf 945859281344397372) (lf 3691192343)) (node (lf 136352328261800) (lf 9150548925446248644652) (lf 136352328261800) (lf 136352328261800)) (node (lf 778327) (lf 81369229328396) (lf 778327) (lf 778327)) (node (lf 68727732084829) (lf 1062947375842476068) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1564823) (lf 9150341744470226436112) (lf 9002983996548232970314) (lf 1564823)) (node (lf 9445602264933595545760) (lf 9298086860234290741312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108807751488355205487820840) (lf 972880879511109644) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3318163) (lf 1062940778772693030) (lf 3318163) (lf 3318163))) (node (node (lf 58827831894059) (lf 11543085080) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028331806795) (lf 909808494965243924) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943791) (lf 747678908178284564) (lf 16040943791) (lf 16040943791)) (node (lf 3391803) (lf 846777889042399280) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p31011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110a947c03900bd4a36168810900bd4a2e1c785610761074e0d4856303a50976043825c86430d94190528986ca1bb419052878252055a942c5bd00ea085a941c193016d09a61b48268845b08b46a28d35044636126a2d1c3043e3512116cd311a9608b46ab528184ca2cae30185ff0a610e0e3b983829427284c9408b2505ce2caa940c2d905c22d02509ca2114260b6c50a527f8e8e1cfc36c527d86ca18fc3218322a4f700c429f4203834a01b410152798cea1904245453f8a7e0e5a40ec87710391e7e43b879ea4ef0ba432e52758a9e1c7c33947a1900e1e82939c1970e7e1422938c5230a4a1be2937c5490ac64932936c09508210dfe1b18773033a0dfa935c7730a1149a63b9819d0701499e2f8836104fe021c12d5265812602da931c767070149862f885c50c39497e3ac8370a4bb1fac3cd525ba49a1d843a852558ee64952365c6b90d961d4292cc06d04011fae45f87eaa4af09e41478992a4ab0674285525381b2111a161c35f0585494601491eb05520b3a3efc8cb0fbd1ec646287b0a49f187c44dc89b106d493637486e70a6107560d481d4a4970d8c1c152498dd61c92923c5f104f2187a394c09f0e514916377843509cd490e3728123060d48fe1b286f5246f17d43a8523186ca1bdc3a8522f833a0e0a916c64d01b20ac20adc63d0a621a1c33b415982b205bc0ad52238a2e488c2e7522788e202fc074477f8a7606d236dc5fb0c590096299802521ba153478690a7034200dc36d81b7004a43747868549245d1b6e3e3877f103a009486e854d214e0e1478680370a9648b487046d78db61d0436b522191221f0a3bec85711961e8a3bdc7050b9d00963bd90df0aa2429c012877c8ef71dec786506d8a3e14641d8477b8b7e1df43bd85710aaa488483652258a2e488e44688bf10f548862d09222a0db1df48608d6b00ea3f142d19225034214cc91392210f8520ae30985ca8efb1dec87092310a42147c7869237214e00ec014906d10561df2836c6370c72435406c906c8efb3c3491f8e4500661dec87081a10a6606d43e2877d115a48dc853855121be436c920c70508de197a91fcf0d0ef6438491885210a3e48dc853803b0052033483686390a66154486f9241019e435491f845521b549066b583e9834200bc1f4523f8f8a1df4456865f0e0a436a91ec2412477184491cc5a10b9548de7868037070a06843bd90e10a6648dc01c8e452472487291bcf0d006e0684918877b21c214cc290851f005248dc91cc81d0efe1f1c41581b4a46f0e1490e83971c8a116406790d4a46b168c11785caa4670eec85343138626060a448c8b3112148c602590b5077e432a917d22521bd1dee2a9877b214d48a644685ca905707ac805477b878a432a1f4c241036d06ce34a810d059d009601290c100ea3f146b581b3044e3c320d9c02521820fa440e877f0f8e20643bd87891ad620ac2998065036601f2012c82b004a35ac78692290466402a914cd6b10321dec3c4853300ca48a403e482b806e3c323bbc3c521b900961c285330a320194012801b245e43842a7854b21be437478685a10776489485a83b107f60f6441587770f7e22348e7857b0b9548be1c2922d8a6648b41cb43e9870a14cc6b58031072e0fa485a83bb21ba152c870922d88d6436a1f4c4490a3a1464012802300360ec41f490cb088a0f1486a90dd08b2152c870522b905622fc40b52218ef622449105229903a1dfc3e38f0d0142006c00a9229239d06ce6b5803100ea3f140d2922b03663c32915c0a100360054914c1db00b9489e786802f036d488e2a890df1e1a48942a690dd0a66146403283892196184491185cb23ee0f62912c2411ad5488e012801b07f60ff41d890b4a443172c309900aa43f006c00a805aa43b150c01a8471072d486e31286230ea1486632586f70565485e22e80c101d148562a281b6a4271a5408684b0a42303a4907c7c50f3b22643ce520d905622fc3c2520b8d621af43a85209827e020a903c1010cfe481608d92038d5a48063d58879117547fe2428062a3fb17e4316463182e605c4134874b05a10b162fd826881f70d7c07f8681058a1ab43f988cb116903d637584e680c703ec00b80f480c3018c00980608ba31adc36487508b9b174428685cc8c5718ac3a186308fab032c06481828e531814208426786d2099a393c7270e7e1ca23c1c7830fa9226e465889aa3f7229c443c8bf105520863bb88208faf22fc3eb4007800e000c2d182008ff71e0c3fd484d8efa21323bcc779110d1fb63be87eca3f320bc459884aa3ef20ac45f888ca3eb1d5c30f47cd91821f32131c36904c520ce3bf8832a3e7120c8f847cb917e1f2a8f8c38d073d47be067847901f147b6083810b005147ae084810500510e061b18380a3d304ac27351e7810e09ec05951e58c5a152431751e387be10421b9c35b06e5478606682b08cf7015402b80288ceb19ec28e8674a3bf477469882411f79477611a8233043a35128edcd0f1dde08bc76351d99eca3ba411d8d1ea3af3dcc778823b1a4d475630b861521c900860d480210a4e07628e9c17302f2055a8e8c3c921e1473e0d081b2a39b06a429282a703b1472e3a2873f02520c7a8e4c0cd005214b41595117a22e1854308901ea22f408430b9116a38f09f4149899ca38b113422f8e98a38708b411c823f1d8d) (ReplayFast.packedGroup 6 0x4b94407889f033615ec30f92470bde2c445a6809f016d4bf697b8a6b16822aac14792e5102220a420b8b4d24da0f4c1ef8b5d25f7048427886df09b94be62a0824107d248842e752f7883a26c296acb630eae2b741a885c50dee187427485ef25a94bd64d88b4d25e7025405b52f1831a2882977c35925db067428452eb833a49aa974c1350dee13a2973c0df0291188618481fb04cd186e310872f0c354b960c592e38ebe0dca970c79710214b7e0498266a5bb04fc71552db8112100a96cc54b0b294b5e8fe8b4ca5ab0f7c5a652d38bde0e8c20252d190262292967c0610f63066c28447a58f621e92966c169022d4b063d58810a5630e8c1e752a3832e142294dc42309b54a5e40a80b316220214044820504ce18145a647998f3202ca946c8370f254a062fd8266a4df1814133526189960eca92fc0b30f32187a92cc84d1035495e42392c08fb31b7c26d47bb8fb21eea928c045008e060a2c8c5490b2149060b68882816302c430e87998f3222921c1c363070548de2fc8626a45f022405952279dc2150c778521588b23872904c5e30db5481e06c864d0565479e1b39250a3930d9c9464d4586d24a024fdc4c1240d27d695792a291a708dc6a248d18eae4982467c02d241103ee17080fa919b14f4920477b8a7a1dea465c1ad2391232614092b0918b1ba491b48c3847e4a5a12ec36104b923061b4929a917f27d44fd48b98522495a459c1a924dd22b61ad925e8a7f0e1429f48a18b524962318c1750c6121e63b7922e90ef00cc90a477f83421dfa434c035244d06be0d081ae86eb0d6c1ba425b86c2096a100c1a504010f761c483dc902b06448f341c1834607020dfc1a3037d06f60d181bc87b30e241ec41b5834206d20d8c1a1036106de0d081b68547069c151429f834e0a7a1b8c35b06e10dbe1ad836e872f0e141cb4429871610a21d2c387074910961c58424885b0e2c21644278716109a26ec4fd09b9100e28084028f6f20543db4813902a204a3d6c8150f591e6640a879882db21e40b647b390f21eca41ec879107920a643c88688f2f21e43cb480790f220a23d5c8790f55004640380108f93201c3e4478f900e1e3a3f8c8070fe121ce43b8872908b21dc422478d90ee1e32427c877109d16ae45085aa913f228444f483b914220ea413c8a1104d1f7645087dc90b722e442d48259172209244cc8c511852196462886490a7231442947ff918a1ffa43fc8cb10fd1e06465878090c7232c43148579196215a41bc8cb106d1ff646587fc8fe7232c3f9488b913222b2438c89910e1200e44c88028ff322643fc486f916621ba417c8b3105d1fa645987e88f1322cc3c4408d91820232420c8c110811fde46087f68fcf23043f347bd917e1ef23bac8bf0ee9211e45f88468e7b233c39e488591a61cf2441c8d10e792206466873c90ff232439e45ab911616aa28bc8810a2d21f643f851690f721f428b47bd90f6145a3ddc8850a2d1ee6441851682db1eec0b647b78f7a05b23c8c7b902d91e063db816c811b1e4404640118f0200423bac77500210c2e1ae830a860b0d74182430786ba0c1a184c35d0611136e27e84da893f13fc24f449d89fe1272250c4ff09411016280840487af0e241eb43db87120f6a1eac38907a910ae1c5842aa38b119c8e252a786ca4a9a1cfc38d073d0e0e0ce8382a53b06a494e4a31835628c2949c36525254a7e1c9929e840716a410152cb83324992929c64d24a548761c2921c87d315041f452c9832e141a836c04b20d948660d69218a4870d7492142c586d20b12963c54d23e509961b4826484d70da413542118356084210ac1ab0429084e0d5821287d70e441f551e1835a4782166c36705990b461b382d085a70d9c169443f872610fa191c36506450c761b2831c86370d9418d41d78352075a0ecc1a903b1085e0d58216855b06b415642b1835a0ac2223c393088d11061c9844083a306a40e843b3871e0eca165c36705950b3e1b382ce855f06b415742b3835a0aca10cc1ab04310ed61c783b487630e3c1d843ad871e0eb21d7c38f075d11161c9844486fb0d8c1be437b86c60dea8f1c5f923c54a160d59284a45b06b491641b386ce06ca962c54b0ce54b0e06f8b52a583229c32e47a791721e9a95fc0cf01f14af6292867290bf21e442f47f591721fd295cd2b90cb94aee2fd8628a573207445752b78f3e22ba2b5c56b0ac61b4a95ac5d30bb614c2959c09b012e00a26a9ce29203a04f46a952b185060a144e152afa55e113c23484651cc54abe957845d08b23992957ce9708e244ba221c39308854ab61b4809305894aae22e9130a55315242ca47b5902a1ed2953c6ed06390e7e01d839e955f158c2ca4a238bee17d429848b7917222da4faca23155e27dc16d89f4955f0b9c1708aae94470ba416f82e514454a962b18590a54739b489f8451226d4a86755914308b646ba514c7410e8e1c82221c64d088527ee51489fa96d740cc717845b20a9110e06c8442956335f467c845b1ae928c61c885bd0a610c7e1b2831e8fb3201c3ec4a2994520b8c16c8ab094532adc16e8b6a93f728a44fd82d714614a7e067844480b300e4079801d00b14a7602481d68acf15ac2b38750a537081418e42a1834e0a8294cc27f16394a5e11c82431a1d4a561c980cf08854a4e376831ea46f1d8c91b52918726)) (q (ReplayFast.packedGroup 6 0x2aae0e1826914d705f416849b18ada014c1d94929867e4bc2493c205107f027c9374085810a26c4987808513624c3456e4085a6be2d7c04292ed02e64d545a0828d04f62aac58885fb058a1dbc0fa862e810b02145ac8a6a810b2d7c9af89b123c62d3404a8a6b032614243a184130e8a0214494892702b2012c41f928ea3c7105c56e4b6386ca4cf25aec03924a200a2535ca6b26aa2d048f1819b0a121d945b183370ede2d7c3a18085203a2b742788b5d082e2d341ef926ca62b1e9c4068374a3c7478c4d880851252249c9af8b5f0ec6177c39287270e92189c2a5924d0b0601828f1cb63136229ac9aa8b41066e4d7c5af876f0a1205cc9b08add09e22d748f19314a6c3021480e535f883a2b729aec48723e14d6e0958156a633033407b4b33811e02da56ecb3315ba021497ed1d325052b76599808514d64bf498c926316824d7456e833304de0a041448b1115562d7c04985fb0ec60b1431781c303e64d6a9aec08526664bf29a9c51b0a5619da98cca6b010a40646a78143208d4bf697e8b62a623082c9a952fd94d62ccc04292fd26222b7493487b116821dbc1448b5ea6234d545a08337010a2ccc988931916bd4d6e5099094a5fb29ac042935b066e4bf29adc08520314d663d9881096672ccc9aa8b411362021456e828720320ccc535833507a22d8a9abd04b047e3b92904d0191a9e08f47724b33a6aa2d044d8935724122d041e88197010a40645b1832b250e2cca9abd355168226c49ab9209852609ec5af8b110ede48229abca6b26aa2d040429019066e2d8c0429332a6ab021493452f1a61608141c0816f02e64bc298bc749262d4d4e1528028a6a30494093867aa69f04940938028a69b03fc08d534b880a0f0430f52638332498a9a4c73909414d1e2bd925ea68b04940768154a6871d043a38724a6831d943768724a67f1a343a844038be6100a99ec6f1063e4cee3238750a6731dc41c053378be6096a99ac7790f814cce2f48250a6631d0c134532f8096016a996c7750f7e06da944c205262e05e4944532b866e1d641b95329904a0f3a988c5e304a14c2e102873f0e860c840bc9316a5fb49a45a052f7840a092a978d3170e920c82976c76f0a114b962d98212a5ab154c8f852cf846634f236dc75916a5021604286db16b31dbc9514b5386e6234638888999132202a40ac85b0941021636d819716be021440a930b136120fe936809507c61f5433d4815810a10745af40858db602141e8c7652545021636d819716be20544d887b124d61cfc5a09265162209f45af8325010a4bf441f40858db6065c5af83d11252249c02b80b7208e015404281790126023c04a802902a62c445a680cf0be2139c821840309ae2d7240acb5f0db62054145829315ba0d245a04815a5e22d7c5b187570db6065c1928815043617149678b4106a24b8c1b28129101a202c407885b1132227c284850511a2187496a8743096e2c4439c87350bde2d743888b4d09da027c5a984130306132c1d080fd09422d62967c6db259b065c935481596be1b6c1928add06920d145a08b3325c6204440487970ffa1b6c0cb85090e862d8c3708325102a02cc5888163810a058c310486381de054a36dc863264e1b6a961c75f2621288613182690bfe085a36dc86313621d9436d8a2116be177c9674a21a5ee1b6e43187650db62b744d88a21050e4bb45a04a21a5862d7c43183d10bbe28823cac7a70f294b0e4d888630eca0c9496192cd16814b0e43191ff8eca4bb236dd2e50db64bd44d846db90c64b942f08763259e218c97285e10ec60d2c5a091ff04f61b6c58851ffa5ca218c2f083d114431d8c5358929124e18ac31685030b121d245118721144247fc33392c31c454b969728863264f1d943d8532586e24c8e960811aa64347ac168531f81161012972cb5f10c60d2c5a0832513621d9420e92cd94d60a4c97288110f2e20343d3818b14d6411c28184b7144202d4059813f25994c4e1d1868302061282977c5e30c5522960e18a1290c72d8c535886326262d7c3b792ef0ede0c942f191fd0c5a1b6c5a685ed1622022c4528b410eb2062c97a89b104f64c7c1b9531396c6218c535832525d62d041a9931913620a4c9728811107a411c2788b5d0dee04d498984e9169a0f4c96dc5ef25b54c663ab819b016e0214049809516222d342f8827d26324b942df931f902220f420183d307e94c7668d8d3d043a353a98dc6f1025a0aac19153198be209f49885317840a099a988d2e525a21872431d3111362218c5af876f259e178c977531588322d32431d31125ed1ebe43187aea6270f7c09a84e8a6234c34987d2f516bd4c360cd930a918f1ed4463530b816e025420b8b4ca613048c372830889bb048c26e530784320932982c09325054c0e02481d487a30f44980c06125eb1dbc3d852d7a5c20dca967c41925ad4a5e2b0840c914b1dbc976461b8bde100a1e8d2cf0ea62d7c55583250ee62d041479297032e4bd42bd8505096e22944d8819106e620344078825113e0f4430d92ff872a491e2df83f8914b0a3c2bd9247114a4bf640992e3031e2882923c61f248e17bc5888b4d013e4a0a97ad297032e2d7c20b841d25e94a5e5af8aab259e1dcc5a0828f0eca2d8c3a18753064a29ac1ac835303164b94408879725fa4bfc94b89b0a5ff29ac5a08aab051e) (ReplayFast.packedGroup 6 0x327e5e88bf1183e00bc9eb8bdd077e2f9a633cbd117e24f5c64f83bf198d313608a80e697e3313460f81d3005e2fc2626d41317a207440ed81d3183e06bc5f881d3282a31340348c1f005e504c6618c66a82b504c5e8836706d201240ec852303a6074463381db183e0d9410c806517e200bc0d78cc38f8e1e3403e80ab1985504e0e98bd118ce307c10d821d04223132616c271050e2c6a611c53517a2184c2e5821b044608ec1088bd2983f074c6168bd127ae307c1df8c22a82301249b1540f8f0a221c1ec540d84fe0a4c50741d397a20d9c1b481f503a5502e5e8821b0422502c623822717ad502e5e8821b042208cc10e8bd2a813190494854078a9612048f854058182039aa01c62d0b1d5006361858ea7ff1c2419e47bb84a209242d98218840716a43dd820295c30b841738ae0a7a7260c560827b15a508461b2836706d2084c9e98210a7fb2a3c13d8a92a7f71de42bf53f98202035c9fbd20102314fd640d863927e7222c32e42d785ae2a8a9f8c6a101094fbe2958672a7db004c00e80f6a7d74cd42bf53e980d201f29f3c36506d24f962de807504314f8e9d688cca7c316a41ec4cb787fa32fc26b8cb6980732fc09f8c02a7bf030431b8428a7bb15140da53db8466473a4abc95705b625629ecc84f0f8d273e3a787450c5e06042098bf117ba2f845eb83fd0c2e273a9ebc36706d24f562b6805303b14f4e291801b03b14f4625193cf80960eca9e6c06d0b520f6a9e5c06b01014f2640e8396a78f1f1c3c680808cb31f144458658a58f00f49635277835e2da63c4807c95cb2e341708b688fdf2bb416c8ae485bf0d941b492e485bb18e405f82dd05421fbc3f5879f114e49dc07342dd85ba0b7c60ac0e7256e19725e8cbd118294f1659f827b161d20ae29a882aa7870ca459a53c180d202029d4c02301ed1e263c487c2986f00f461b4bf986ce0d8c36382fa97a32fe49d481f717a1310e2a58676987b00e49ae4c3594c629841958a6c97a330d4621874f03021d140ba8bd1187a02dc31780ab0c2e26ba9dfc7c10ef21f0c448853b046a184c9dec5cb277714442bf53b98066039c90781b4988b128c94a4c418d46021261cc63b018e10a25fccc3917f2311462053af807211fc9aec0cf01ed31161b3836314261b0c3a281750a0d31060fc93a89877154c240839e986f154c9ae4bf986ce0d8c61c8a130e8a1d3462286d50da64ee45fc8c37005600dc9638c3a986f30e4622836706c6284c3a2874d0da64ee45fc93a9275e30dc31c85450d32076c0da87c51116197422493ab007230ec07b8459019e31029dcc36706c6284c9d493af186e18e42a2869903b600cc0da87c5111619742248471275630ea9d7d3a903b60d941b38363055e48b49af864318822fe4622845d006615140da87c511164ebc34c82fb142630e29dbc1b70cba4eb644587c4a7530d9c9d68363164a2a8c1b493a8a76b00f48f853a9a7522c1a9d6c36706c60be49d653b38aa60e7a9d8c6390cb94ebe1b28367055e18cc321865d18894eb61b182d718714eae2a6839e85af4eac16b82dd14294eae4f982d915494ea613a8c3483a30d9c1b4804903a14e162609384a74f0d74370887ea74714941d893a2a74b06ac0d48264a74710f425a533b8ed21634314464b8c964cea56ec02925662b729d0c033035d4e7e333866f1655082613382690412071c298539d8e8212ca9cdc5f1083a09fc30f539982e61042201c08b08054e5e0c98156a72b04d437b84e6a7271dac36a5391811e0244014538f8ed64b229c6c7650a114b869708374a7171d942f483470e494e2634982d287031dac283434986920e029c3c19927070bdc9c15385820219fc24f53838eda492a9c0d381048208ec77653819aaa08d46914f139e26352411a8d109e27090411d8edc9ae335c41198f12a6ff3dbc83282331b9d47660a081431a0537168ec8dc5048208d46a84dc5a0b608cc6e2537d821a12d206bc67f0d51034e06b80d303054dee01d805ea6f308ec7b55377807203ca9bac0150036017a9b9c3650252060a4e8c9d1083210745d349d193c6105c4e853718e7e1bc437a91e50a61218e431812500514cce302809f082530661138c189f6b3b7c6a582271f694bc608192f0a6130c9c0fe93088fbb0f8c1f847db8b66085226ec6e509b909160fe8327048a1f6c3ee87df101e096c3978372869b0d3499947e18c8619da2ccc6e50fc1165e2cb85190b31073604d81cd04d14dbe21784b0a6cb4d9409782aca6db153c339530f8c0a4c3a9b2d22d26ca0aba9b5c5bb042d4da636f8710a6cf0acc90c864d09cd4d9632584e6a6c700e402d4105820a0b2a9b0c345250d049609280ed02a505360a69250a6bf03341565355821a12ca9a4c447092120de41b8857269210129a5d2b304d10f9e1f3842f0e8e139a99ec393072213920b1c5ed02c54c3e04f82688fc307f493387e106114c363219274a5e31a0c16143e7885e139425883e723d94bb63949285107d4a362f787930f2e20dc451934aa4df00e402d8b4d803a03c23d2c3df169905163d2814481631d5c0c485c500f202c240ac8151071478e081868324812d7e94680b2969b1cfc3a184e902f210423ffc2f124961d043a18aaa8297231c0a547e18ffe1f825a0c7a70f212c46463870e95bb081c1334a6b83860994131874b14d5))) (q (q (ReplayFast.packedGroup 6 0x184ca6f5329a65220e2a82c3a325621284411c8571045280616d8a00a9d71d6ca754a938336142a4a8ca0305262542547ca9304fa0a3c5474a93952609e45625503810a2b4c17389feaa030a4c56954ff8332492aa7ec293131953ee560827f130553e6a7c827f04fa261aa7ccac505262602a7bcad30526260aa7ac1c305a153ce34086ac810718547a8407f8106000c03f54f180964a2aa77c28705062ad2a76d4ed130e0a3c4b954ed85220a4c5495443a8861ab2a75c6810c321ab444ec8b7113953a60498262a9cf227c30c54e5967e0214a71c2e7143d538613d8ac8a9bf185c7a9415183260542a6ec0952909536e02583b0960b1c145824239a9b608e411b8d24a9b7344c11d8f20a9b303a4a6bc00d0101535605f9482a9a70a3457554d180360852a67c0730429524e0f28ebaa8d71074a4952b788ba4ada0e8c54103a14fe6268838084070e24101537189824fe256ed3a515b908265958208848b09bc122528d8e924dc28f3c417251914b629691e697a314dc5e8523d8a8248f29dfc53d28d54c8e25e9322a77700bc9dd538183d64efa9bfd38126fd4d360c6934c939f00bc4e754cd806606d2a65c4571845509e0d09426a97f00c41cb523b8a6a48ea969c41725a5528611794bea85f1dc49254109821252829c5c553285d311623c8c44a6b71bb49c5532b83164caa93dc19726b50e161c2927aa4d7066493548a1834a228243cc36310f121de0d08876a99313449c754c782de05e405b54c5877e0f14791490184ee09c448054c386a253061ac812906452c7e2a3846d163d52fe03485a3040103e63ea80f8a97b00e407b53558d2a4d52a5dc55d0abe1d421a4c195069152e634082c2a96f0d141029432a96b065c28254b38076016aa58c74b0e92193c51145278a4e147c2c754af80a20ebaa56c17702e2054aa55c43909cd4e8e00e8107274552a62da83eaa94f07dc03054a58aca0ec2a51c04f030552860e482d08123064c0488182a93f0eec1e28f30a2d745ac1dd83b7234545ae8b583c522ad06fe2ac81bea93b192c159549b812a060aa4cc18b0322063c4a6549790de212aa4aca631672037c50a5493811220443cb80b2a92317f4298548f87be52363d2850902de05cc27487490821522e044841b0bde1012a44c7430e921c82a43c7610da152160cd80b68c4304740bc8620a90718e4150548188962eb2611c0c1184551fe024805aa8fb190c3395211806648440da542589ae50940e9547ba41e51caa3cc57d0cb931360608451189951de22e865ca8a300eca285475a75a06d2a39c03301cd51c644885c6a8df07b40da546d80924deaa35c7050cad51a622a865ea8cf09543e75465804603e2a31c6370cb951862ef8358a8bf0334078545d805e14ec11981eb239d516e29d91cea8b318ec15b82a0a8af16cc10b545589ae0e240e98831106621343dc800f0855514e01c945183e250daa27c04b251d513601e944b8aa247c2a24c5b30bd531de26b8c76a88f190ca22c0cd0565510e45b8880a56f18dc95b9216a88311d41cf4211845e08429bed37d103d50fe03a85bd07d51c3644c870ca87b0c341a74be7806e2f9aa1dc2d305f550e601e848301ed4ade95b865ea66f022c99b54378092017a929c39324a550d602583aea64704043ae82e726460dd2a19c6f7026a0c825a9c7590dbe2d4aa18c1a903f150be23d839ea85b1dac3d8542b8f3e213c07384c1085150a602181bea84f090443b54258a2a10aa9ddc23d2775508e07494218f3a1e2aa0ed41d01d1507e1869284a83b10aca0dc8470f355066425886f09ed505e38285cd112e1f241f45415847a06da9ddc13d242206da99ad335239d17269dd85c8a82701ac03e53c980d64f22a05c4d508494f262d083d8a6fb1e840734cc78852197424a869909a5330e34a937c8417082c098831a8f9f06fc14c87e90f9d32de0ee91ce994b1f1c40e8c9f806e151c1cb4869854621a4198865e992b1d74648c37118a21aa2640c5450c7206d415087eb0f7d31de0638c7698f7151c58fc037163d31de31d842a98cf153c33c4c6380ca086258fcb1f036d31661958ad298af1b1c33a4c51902622f2625c88b112531269e488ae9847135c2154c1f8ac24f42601c7cb037d2fc62d185ca97bb00dc5ee4be7963e473a5f0c255052d2f7658f81b497a31a8432e4b1fa7921f1a4e7c241239d08462d1877a83a701ac26b83da83a306c403bd2210b9500866408c9f183e2fc429d8bd127ae00840e891cf00ee1f0c62b88911846168c2d08c4927ce32420e8cbd103b6074203bcbf10042320464f8c1f0a76473c3e18891077e317461185a30b42312c9f38ca48043319c63d8bf103a62f449eb874f03021d140ba836906c60fb420980b70c5e00845ee8be717c2273c5eb861707fa2df413d8b1e8043060463d83ed1902327c60f8bf10a762f449eb836706d200840d4817b03a2012401d81db03b2473c29187bf0f8e221c3c6821100ee00a4628806927d24f0462c8c95194a300c2d480cf07b632dc1ec4c5980d22f449eb80ab18ae330c62c4c5197e22f449eb8c49077e312a108cc81193e2f441b283690422091c10c806500fa020463b80ab18c6050c6284c77997e050c63b4c7b97e22f449eb8c7b17e22f449eb83c507763252661c5a907fa0f62640d40b183d31ee63d83bf1901) (ReplayFast.packedGroup 6 0x4643d187f30f0252e408e8121053a0c8c580821500ea13a23dac1870eaa11cc4c28ae308323a523d6c75508e703fc3408972872749a41ab93fd0cea5604ad4832507060b5435787490e960bf45278a951532061c3aa84f326e20e4c46d82a70c9e108423988550f6a1eb4aa248db8bee17d43578d2511b6240451155a9a9ee2b6a48bc17109610e4e1c9838f1986245aad3ca5506522b42a67c31d299e0c7aad2c1310429568e33395418e921d0c5634791aa821e42acfc17d016d26363a4874b054e567c1694909931a2bb2480c90112112b1e2ef8720952b2a5456355a1899e4d52acfc177064556760c992f2ab37199c39055998aee1ab2a7bc7430f6253da9fed3fd15bd565e2d685eaab2b06a40d682ccaa8b551408c4853898e4e14239885310b156462ae858eaaff2b1c13e8ae8aabf557c56954918c025242a7bc6af2afd537e260818d0ef910c626584308d5f1abcac84e6b9d3a113473546afaa8e1aba07cc74f01f11abe35794df29ee564e0ce9382a9bf551ca6f5543aa86282c2628af6aa871324ac9539fa73e5222a6fd4df2a862542a6fd4df096e4952ac9c4c31409550e04284c929bf537ca7b485790ae1282a6fc6af0ffe02142bb875b13fe0e0c16a898324062b3a081c8b70206194406b490d921a242c29844318862042e25884ad02160ec2570c393071e12b23f7cae10fdd1ffe17887ff0c63070c31852cb85b653ca357d5912596537a081c68302061d243a5885b0fea1aba42bc67f10ae22d435652cba59617ecaa144058832022420255439522550c56d55918bf62b6aac2c1ab035253a2978d58113fd1cb68f684b28d5f127c9788421053a193a355c6af0e5a1aaa46dc8db11b214c2529c2a70c9d26364c6827b1595293e5298a4e952b262413b8a949533561454c549f8966527c256558f80de0852ac6d195224e0eec8a8440582061012463c6df02421c3c0a4c8c7029156260809324a9c319545535493866a0b9c456440587461a0c20253f7a19e42c41dd90a2a2d703049085121a2d6451c1df91209a4b349497a94e0a3bb47749fb53fd8caa2b5a9fbcf5103ba3e928eec1eb29253496a709589050316241404987a3ba3492337c66f291126064a9826f12b125ce9fb86a885070c3410942818bba18aa136c28312e62604140826d132526064c38275130125ce141897312ea09bc4bc4283a7fa0a0c146827715894ff69fe828704e22a72ac5c10d05a55626a708ac10bf65622560d4e10bf62b02ac4d589050609b44c8558992ee09c454d4ac193062a4413b8ac094a7258413b8a52ab0f468c0f58f54ab0b263c13b8accab0729a406f8b50ab03295406f8ad6aaff53ecabec27305162642abdc1c303f155e652f80df164d55de6d986a11b6d34ceabb8d11043a34caabbc23304423b22a75c2211a2922762bb94ea8c33186444e86aeaaeb012c2075573883a105c4d35571876e3ca2a70d2eb29c155be07f8144aadb05bc2734815aada28ba202c815080955b6143895caad7108c24f4bb7899213145db4b6f85ce0b645b75537846208dc68f54e1a9c254dcaa39514aad32a5c7a855678326526aa9bd4e115b51df608084a10efa046a403c4170eb615dc25e8619100e4ac2a70d4e12a8e0a24a7b54e1aa8e54dca7b549f820e1112751ce651cea0eec7514ac9a2d644b254bd49f1e4912862648101074619fc2504145830e051408c40fb8aee132407d498b985a53e44c594e115d52a3e54b9511151e2bac13a8ac893fb280c4fe827d1411559601b8396aac71a0417086acaac303540c14aff897e2bfaaafc27d15811bf637e887eaabb2b1417389fca403046c90086a8aab704341685559899e1b6207dc75b01f5555e01b81b4aaab00eca3f4c0398061efaaa9d4bd2aa3007402d4807900e228a003c5a30b96223444b87d70f92001c8e754298ab650a2aa7d4f715b5142e0b8850aaa2f0354a8b554d8fce1f048e7554b83160cdc456480b90ca202a54bd511151e2a5aaa4c02f0f124fa29b4c02f00fe1e263c491ce829704840a59368aa8f1d0c3d8553faa7e54f2aa2c1610291550e1488982aa7b54f455455418fea52e2a9fcadb050626baa9eca91051625daa76c47118f5534e46494ed152e534c4c5553b8762026c1315539aa2a0a24a9bc28b134954d6144828b137954ce144828b138954c6096867a9d8707bc0f18ec2aa5f1d74992552d810a255417089a0aa47021459482e1143d30b66168289051609cc4c95513aa260a241398b08a3ab47548688613219d28f625e84c314793496a918d24a64b063c992552b84aa375aa8ec7430a113cae795823b1a2953bea8e828b04e60a144ba48c9a9de2324144828b12f154a60499484aa4f3d4c11d8d1aaa2354441448273050a2a72a88d511156a09bc54f41d580a60752901c68124064d32692ced904423492a92c9af08322d2aa91c23b04463432a90c18f2a3f0dc462886acaa3b54744be826d133554761388283153d546e4d78271161d546602884a90765545e18782b2aa2b2cfc14389aeaa272cfc1378b0e985b30b44e1826f13355446140826d163553bea7788c912f95436309912a9d5b3ab4a86550fa32a184c8cb4ead8c2e1854756550d9d26184c748550b8156347aa84c049008e0b4aa6fca91051e2b4a7b7c3b91e61020ea6f80831edd541e2248062a9bf)) (q (ReplayFast.packedGroup 6 0xb544778a130a622cdc15381b308322cec25083a310ba20ec4c048e3850a17dc140930702060214045896311c617e42fa874b166e248c5908531083210c40318675292a2ce432a8e94960f09440454281810a238c0818285011609ec14085e3028a258c21c8b071242288a583c5f90bee1d2c58584311619238e0818b4304f62c4a081c085050a551c9739307134a30b44da808b160e0d4c47181030bc6258a583c08b11c62c1c992c1ab04912c1e2fa85f70bf205144d38501030e22b4404853102061d542fc85f70bda1d2c4d489a308624e9c33f89aa8207061c456880d028a1d542fb85f50a6222dc42d85f90e9626a421889ab0982040c58382a713414c1e1408284a5cf551c4d94c2d985a2692965c04303810a163d68284a533065c943523385e20e0a8e3c4f325cd3fc620e85770cfe0404a824b21966e537c59d4b0789824e1406b84210ca252c2337c66f160e288a142c08b050a3fc45db8b20a37b063c0c38966850b4bac14249b785aa0e0a142cbb72a8e0214590838305e2495425b8955011649a419f85ed07060b544d782850aee495426589b6a373433c34f90d2a243432c8cc86a123293fc61a592689ae317a439249b981b211124dac085134a0b9c4aa495f88ee19da45dc68105b6293a3d5c18f0eba03fc96588bb0f56046a4abc95f12ae0b9c17089b492bf27144af82d9137130b64d9833712c930460b78508976f4f14149827f16110a164d0896513520a144d949b7810a26bc3ad89b7116a26844d589b313461a0427f93a69647481c9094b21aa8e27764c889af04fa2692486c6231219266659089dd13312c86590827f04f62e2a590cb1905262c824eec9bf04fa2772508ca11176e2e3413d8b22976f471c94c4a11976e278a4a9ca11281a256413e8952936f1ab4a79867f136d2846517895d04f628425dbd1c713892ebe06784888917481ca23848a96df34bc12a8d40963b05c41684b078e921d0cacd4b018b4207424f3c9e905b6279a573cde9005e340a572d0b524664372571d0cb214e0edc85a4acd81a25582098c1312a612b2616781f105a52b0630a91bc95331d741b846198aee1d6c30c43b58aca0ed254ad1070c26441252dc6430561295e46f8b3e949f1d74a8f4a4b96de2b92521c75d2a4128f621984b09443543c30b86152371283e7d782551fe127062ad9454897312e425f84c9098a2eba25cca3d148612e4525499f856650ea4cec54b2b21265e2a69590932b005498349938aca0eb2296c1090a591cb6570872c91df248c04282e711dd260659b931f1611258e0d5824c921b1524ac848e996c20cdc53448df94d20ca4598474f86460d4a189c74f121a563c18948dd809e0ec2463c5b704292316039818290c34e14210939490a7064ca6381528117551c04547a382e2567a21cc2e70f4505161738a208117022c08c814525d609be4c08271050e283a045c145118a4bac08c8d250e921d0c616898f0bf217dc46e836104e209bc4dd89c711d2239c045875514462d644b38339030e21844de80df09e6195446389c10a1205bc27384390842214c4df4861830e26ec28087430e9610c428489bf02de1284080924510c21edc09089c091bb0464616898f1a4a267446f899311ba267c511818f05ce524c406885b16b2258c4ca89971443131c1ab4995985a17e44ca85f70e9610c42508998933b288408c48c5828a04648ff88c5133a28861438b08933b23140a2899091b70dc440688b70bbe55043158651099215c435548c5823205148ff8c2d1a4a09c413788e711d2288c4628b5912cd2316ad181370bee1d2c3a788c50bf21d243a185df0a065224392938d09a6190c320834f02de05c419188db0969263e4c7899d050e2c724c7c27104de27124c2c171059d25861708b06921b16dc109490189a6140a470c01b013628820a2d5470bf623840a29515023123863a187b102320a2c14489a5028b1d0c3d88144868712f450d4145828a17ec50f814502320a2c4aa4145810a1eb43a187b107060b5493485fb028a181408c88e10686495426589af1696537c5ab434385aa0c945db890106862cc44d78a691652560c08f80792add240616a8b2914d22d845a882858eaa0a12470c7ff2a7d11ce11a82331a1105163a187b102890a160c384c701be195423941458e864a8c142838305aa49a41928119051618142f689010686238c4d089a711c225944d180ff0992105c44e811f0b7e08ec9cf814501be26a2480c28507060b5408c828b0c0a17b44d089a71366132420b85c511390a1608c85fb0ffe0a1242acf131ae11abe3a487430e450a16a9e82852a7d0466ad492f50d5e046442a959327a50f2e20c818d0795236ea6883b090ab2b0497a95a8893b1c7c33c43cb87460404262931f10721e9c412885b022e0f2c22d849c8fe715742c947b5803e0ec23d9d121159104664ff811901091eb63a192a2823304645ac95a8823304643a187b10d5e4f4a3d1c10109921d7419b9324872705c4284435781be063c19b84f3115a203440887a70f66551208cc11929ee2b6c2fb85f90bea0e0c16a8d250e861d2c3d8890d15aa260c21894df15b104668ff95a909924bd4934835727fa19d4ac080632b520e0c16a86af07260bc408c896114b6295c0c687ac8233304460985f90bea1d240c387b5131e2b34573808701fe) (q (ReplayFast.packedGroup 6 0xfb464755fb98d62fdc6198233006e151c1e283c3076e33a466f8ca3289e15849e781db0946473c66b87c7103a0e5c2298ce48c7718ec1504cb78ece0df23c8c5a107b502f62a38cb6817702f405d80bf0f2157e63318669292157de1b3868b0ea1480e2649202abeb1324ab155f180a657c2af9d3990a0916062c385810a61370e3b785f90a1205cc2094d8f9b1e366c1dd8dc2abe315b41d855ef8d2212ca1a1c4c906854dae18a936aabdb17ec16295e3abc609929dbc545276d57ae13282670136075aaf4c6550109579e32486450ea1579634687510c9212d214bc23328ba07ac3e187e9052d578e04b8216abc34a2c2b088dd00a60b12aa6d54d052d577e31f863d0ea12abe0f98aaeabbb1bb419155db8a92163a9a6c6870d0a14c20b4c37502d220343d3811aa62b064416c9315269918762f7841b0c394b860c892e0abb30c9493455d7a1aa438422c90a6abab19fc26086acaba71a2426686d0aba3504c90693c8a5c34b8405955cf85262652ae6c5f92b971dbc31755c98eda53fa08dc18d0235571e3b087208c3f1ce430f4a9f8cc6521a4bec689096525d64ba8a9f12fa09ec55a505da0ba418c22f9032ab8b16c41f54993875a264c5dbc5690ea12a76a5d858e91c727741f5851b0b62238a1a4c773069127761fa944b07e125e65db89dc92eb25e4149827d12e925e654e827f12f1570e4d882690c0a264a55bd3a500524acc024826892ff2adc4bf8293157955ce2bb8aa89f2b07740f48f94aa4b55cca9255c183220dcaadfc1910ebe51ac1b955a3a30e46fc26b91b0951b1d6c5465141ab463a42899d14108ae44ca45dc577117556f62928676ab77152c2c78525188556e6320843ea81b0f4433a498993125034149828715e926264c489bcaa6b278c1438b02931327541448988a81b2ba4a9a8b82a7fb2bb4a998b8ca387470ca0693fc8f6b14a43da48078bde201a96bd2d7016956de29288dcaa3f547c816906308e238a2814c46d205156d628c85230bd5316602e80450096104a202c5ef0809013e1d9804f08212b465688c5915bd413e816904f08b638a23fac5e90e4d0c162d785ea8587203440487f50ffa0c141615337a22e406241ec6290b0e16049264403a66e100c41e87e2ab67160c2c4924cab631634ad7c7690c5d56b62a3845b01d703049dc40e581d6001407255ab8ac2164aad4c55d2801569609f81431c354b7696e8d54ab4739841dd8e70ab030e3cac0559f9dda3b94771c3bf1dc54fde85183c7219d279e9fb89e721560edc85c4aa1954209f455b51db930e476a8dec18d2379566e37584e8a63f17cc98f53a38d1a4e8a4e7c541139d556e34a955a83ab15b40ea542b818250aa1f3d33d07cd4d1e20e9346a5cf188c97355818aca14c2a87c8ef0d461a9483351df802e007402f4b07845e2c1a8edd1db2a1e477c1138d56aadf012c02f55618aba15342c951c3a7fa11942338e2e845f470c1178d13045234d2117c241045d5456a8a911b078244a2a8ac3c70772454a8eed1dd2a29552600c801f00bd551e88783c521dd551602594a4aa7f0ee41e383c322a554f64fa92af08ce113474f4fcf9e3e360c1138fce81f300e407c50f7876e0f1487b553183624eb433052c182364b041b755278aca101ca6d552182ee139a40cc4f510de20627e6c2271f99539ea738225047a34da9e2c13f01d2003403d4b6b806a00dc6f24923a78a248c5b5551faa3e38bc2358e1caa3f11bc2369032aa2b3b9482481e11ef927c64fc89f704fa27c2968d2d11329543e8ed822923bd08be11782431d95541696892e2a647063c99152d1a5a226029f0c06d27c153de2288463235d53ce2348461089e3a62a73cecd04563452a5cc5431ee1524e71d8e4d08b2390aa23c54520d1489e91385450a8e40caa1dd43b08e2116c86c543ba15a1174852540da0ba11c471353fda06640ac2348e1ca78b2dac22e847120514dc644593078c6e197a973c55d242b15242c950398a8214d47b149b98c9a26e27e8c069044e49da7dec54103692dd6a9382351b6a08cca934b219dca09046a749219642248481783b720712c86813903507764122589c22b23863ef23f7c7ef140528063f78a0114152c3687282411e21279e9fb83c5077e42822f0c9e70bc12c1e6c28fd1044e3c8243cc75d10f20dd24f3c2e713cd289e16d82e7144d2a362bb861e94e33a6422c8e6694df354482c8ee91f76297629d88da932b1d7c1ba49818ebe1872491d2151c4924861df83c520490c2e3fe830a91df402c82c86a120b9236e11395488e234a9cad292928cdf081409483450641136e36f812109e2136a0a4c1490e21178653782d913dd1286250832b066e29c2250ca8d06522dd21a5c70529cd0c1e2a7947c860b05841834285853a0c12081c28516b20a1404581030bc212841a5825089430a14081808b0bc2236c2fa84a1132a4c1c04585e112c619bc490827b1245236eaa389550942551c0818285136a236a337c66f11c747c41fc48dba37a02144b289a3134a0ca43ae88da8943022c14281030bc20d1c5834103a5d6040c2508a0d04f6285243ccc510d551286aa3810312a90a06264934c82070a14045810310f2178c0fb862a8207040caa3896514c609ec52e4103850a022c2f193070502040c04282850bf217dc2fa808b0bda258c583835311c6) (ReplayFast.packedGroup 6 0x11bc22a8bfb190a0efc63e8c450a4a4f42427c039265d15ce03683c90ae5210e0558c608ae70f14643406d801e238c27e83c90ae60fb40368bed19b232b45d38831109a21c41cf844909ee212409f8ccf08fa3022036c00f0a66003c471839f09fa120c23a806d109621245f58cd11952301c5d3813f106221c427b406d8a0213f427f882f10de210c5f78be3179613dc1eb806d028201945ea8bd9048e1f6ca2b872925d2132c5cc484390de20bc27e8ba7195e31ac5ff45738792238c27e8cdd0ae62fd467187b9090611d46078cd5027e506442447b9801e0e7a2b9c00f0a6711241cf451f8ed6140a1eec5af0b62138a1cec5b10a610e1642788ae80db140427e806d0b520f72007c8e30a320e142a68551001e339c1df83c9194233749e88cd50aa230c42a68ce70a660e64671863709fa115442488511096211c3e4886f114e13dc609813700c6303a007c5510a9a146427e800f073a336c1de8c9d29b60e641fa83df19c21c142308bb507ab1d94281439d8a9a003c617851d0a66140427f8399073a2fcc6708241005e328c3828cd307aa1efc3e387c310421e344398891179e173c2e6846f0a221074606807d188a00241d28c9c87ab509c9ae8c0c801f14cc1df83c90a3e210c6518caf0c6e0e2c27e84ff0b420f5441a883110661f24426842d001e00143dc85731f7a30aa421c6110a66146446688431852309c3828c20985332b49e88c92984f16841ea91f70b8d308664d8c55279d210e65483d5110e223491e8bea8a3f0f241df851f10852f7e23a8c9690871464466851d0a660e641ce8842919b308461493d1184d210e30888cd29b60f7c4218639279e31546598ccf137231ba466cbdf19360904a0b48438c22012c9e78c5519662fb46678241005e4a7c4218c0911162332659c7050096184427e84a317d6090401785cd1086225c43887c909f221dc09b8063180d315666884a319b1147e30883bf0a42147c299851909fa13fc31b839d19462fbc6158c9b048200bc02594db10860f8c4268c550051302e22483c90c6e212442888470f92229c6518c1319b2120c6054c138066304a646c6890da1315605c842c9867517462a4385870a238a5d3c50109fa2e9a5e7c4fd1865212627e84ff0c6e10921c2c5330a3213f427f838510920f141e183b719b632749e784a319a6116431b8425109a206c1cb803117e521261c2851909fa13fc64583bf079231f4643804b279e128c64286371092018402d81db005600e45fd8c1b08ba10949ec877e90930e1464583bf18fa0f246438519279e128c642863729b6012ca8c8501014202545e78c550c2e32344248841083d323627e84ff085a109405c80c108924ddc5fd4c13a8f21dfa5e7c637178e148428f84fd09fe04dc0c98183269e00ac01c8bfb08ba1094a0d9216870b15241c28c8d183632cc3e387c3108a22446098bcf083a17343828c88979f14045e7841e996715246468c1b07d22f6a651c4fd09fe18dc22a8ca3292e1092651c4fd0e0a115427a4c13846a31525e7c61518a914fe28c93d0870b14cc1e183b718260e1464c8c2929e200dc29f8ccf179e0e5c647c46b19b12f3e02585210a3e205c40f88870f920f546568bcf181200e406783e300512fde0cd805a979f509c5f6453f89fa13fc29f4385870a2f3c610453f88b218dc5fb853e979f00dc27e8bcf0a7e206c4388c9b18671c1427a4bcf88d6326a1c2c519279e128c1c28c27179e11ac6684bcf806e14649e784a3009614fc40f87c917d6273ca1381db251e301a1c2c53309fa13fc22c8637084a213440d8397070a00dc5e74c138a9214cc28c84fd09fe32846188cdd279e00dc2518cd508b218dc1cb8bf7a4b210921eac50109fa16841ea4ba983da53325d3c06b07ad238e4718c13174e323c01a83c507860edc6748cdf194615849e784a319ae116c5d4884d10360e5c2a38c32974f2fdc4718c1300762e9c675802d19664eac8f88ce90a3214cc61983bf079218441208ca319be012c9e784a319ae210c4268ba908ae3392421c5010f8a210c8e7841f03b6028402e4cb391c6304c6598843246d520609f9419175148de4718c1300762e9c67585012bfd32ce22484fd10e23394635c13f09ed2ea627e84ff0182109a5d3c50109fa15448f88bf707da11246728cb3027e01ac27b83d7110e21aa471c8e319662e9c3c28bf700d631ac6198233015600bc03e4ba78a0213f444383d700d62fda51cc0cf0051238eab795fd11c60f7c6758ce52bf6323c01e9237258e33a43089237096e4bac06e873b0a02057c0b5873117522d649518b7d14721dac5d382e712e52ea695f80f30196139c07a873f0e92189c53e8b9509e62ea291bc503296a141439f92bf2ad9238eab78ce52bf6323c01e84fd09fe238c66f8503296a14143a092bf02e2335c258948091c757ec647956f2bfa33ac01e850109fa4b1c6748611246e2e845ac946511c548deafe8ceb2bf6323c9638ce90c2213f427f9601246e2ee2b00d5fb191e4b1c674803d2c020ea4a6e805aac030efc651556fabfa33acb00956eac07104c5cc556fabf6323c2418cdf2bfa33ac5fb956f2c05581e3b78502aadf57ec647803d0a0255bc0ed8c3318d6273c05596058f8e211420f5603877a328aaffd6012bfe107ab00c61518d557fe0558c6aa46f1dbc91b55fdabf6))))) (q (q (q (ReplayFast.packedGroup 6 0x18f4645486d88260ea41e28c850a121ee60cd8c8900b6115c01c8bfa8c7b334c2298ce08a1705d428443e581a60f94007863d0a16577a31ec00f0c820e4c436450b8c82190c31984fd09fe00845e48bc3018e10b45fc8851178a1fc4a2c43e581a610442fc800f0a3a56a400786410c8618cc1f283c5187631b427e84ff18fe32145ed80c7085a47e45d343e589fa13fc6588c7119a6031c216884b105e2e9c5f940d3801e523c1f2874b01a6190428584b081a71d2c57085fd0892003ca4f83a901a6154c8f880192b01034e007863d01a652421f2c449001e1044209817f074e0ea4259863d01a60e441f2463d80322a4c02d44b38722154c8f8801907c90e761c8854f073905feaef86410c7a05fc25843e7801e154c069c54b00db01b464383c9191501b61e283c319b5003e0698503001e034c03689cb0e82149c53f876f11c61404282819b0f722e5420e89c8801f034c03689cb0e82149c53f800f23e2004c00c850502e212cc1f383b08a4f149c9b749cb81a6140427f8a7f0a0614143b7819b173610744e54a7fa91e01b253cc7430a051ee63dc846508c232223dccc8f190d0f9e03680d3001e1a442b087b9073e00ec9b7817707cd293e5278c87076e3262527c3bd078631f251dc7430bf21fccac881f70da913ae0bc840909d52876170920293bf581c2c7491787021a2448b48d191a20dc23d4c4b10a4f05c4282406d81a6003c28084fd09fe1ea429385030a0a1d0c3b5876f02e2066c036858f0ac257bcb01406d81a601b466d87b9077a0e6c9978c9c8f73034c03687b88a4f034c29388f5833614123dcccdb0786322a293c0d311c613f4281876b0ede1d9429347a981a605cc28245278a4e10745d88bbf0caa2f02293c9d313be19544f043e587c214c2069c3e50a0213fc069852709a228743d487b9291e2e423d4c7a90a0213fca478b9e8f73149c3b58a1d2546134406983e5096e01b400788e30a0213fc3dc816f02e205cc0ce84e909ca2f3c3a3874908861b3c20882cf146a29e45bc8b6d05b20d5a3dcc5270ed614223d4c7651725149e06987a907ca523497580d3096e01b428084ff173a293c5bc40d387ca12dc036800f11c6140426584cf158e1ee451d8bcf178e034c53f85270b1e148c47a8b7e94ff238c2678ac7001e01b425b83e509961ee451d8bcf178e034c2808b590ede14240b7933d09d2139437984a311ea29fc5d584f3073e32241db8c9a978f10442068173074e14243b7858e9477238c007806d07ca132c2678ac714762f3a069c50109fa034a51dd591121a157430485fb0b2a040c62d8c690a7a309c3828c648f734e349758bcf02e628ec5e387b908212f1e28084fd174628dc5e58b7a97273044acd4b778dde1bcc2984ac7899e132c036850125d62fac563948f172d2b1e03684b70996133c9758beb0a02523c56349438bf2104241ec54508aa1c2498343e580da003c471850109fe28741ef83e5107a250c5ce84d1179e2e424a1c06d143a0f7c27f83e50a022dda41ec50109fe0f9450e83df00da20f44a18b9d16ef4bac5bc84b7149f2f2c51a494389fe1404a1689cb083a2f1c5cd483d89fe140450e83df07ca250c1c8806d001e238c52784d10ed650b45c892a3139629e420e84f317362e7caa0883c949f13fc28092eb16f212dc39d815f173a28ec51a8b9f05ce1c2452743e5943a0f7c00788e30a020f945bb84cb099e28ec5cb8b7fabd22eaa5bbc3e5143a0f7c036800f11c633845bb8501099e2f3c5cb43e5943a0f7c25b806d001e238c28083e519c22ddc9758bcf158d2dde0368449085e2f7c66943e5943a0f7c1f28391096e01b428084cb25d623d4563cb77179628ca47ac00f0d3228ec975806d11c6140432a88f517962dfa51dd38d0eca1bac0ba8ac7153923d62808a3b11ea4e343b286eb0a6605d43a895411539287625b84fd17aa2874975808500da13f45c982e716792fae26584b709fa2ecc51f8bcb17012f8e64e83b719152f7e03688e319462124673884d07da206c6458bf30a8652fa5ecc09508252f5626787a8979f3384235846f19164ed4606483d8ed2177c41e8720978f33842c680608f5312dc03688e30a0213f40af816b09fe2e649758b89178e2ee45ac8dc30bf21dbc54283a10a1205d45238bcf177613445d680df022e1ea441383cd08b211ac66895e7087d2f3e25b8bca978f13fc27e92eb171212dc0368bc71776291c5e5c2e717252f1e27e84ff285a10744ed437f86fe2e225dad5910b1e15842094b938e76057c0b58731240921b63a5840709691ee62fc95908cbf140427e84cb1725171e00c802701e515ce00a94648a67157c346853081a72e8c32a8ba480db15cc069806d11c614dc29985c708ea33446058c2a8b8f1ee40694533801e14cc471853700da18443828bcf10e221cc44988af0b8e145432f484380764cba069c8430ae6238c03683c50c2214dc5e38c8919461c146428c2701a631fa421c57311c601b41e2800f077e31f464d8ca317be0e7a2b9c3c917da238c03683c5190e18440078501073e112466c8bcf10da2104421841e80db01b42b983c517b631fc5d38bb5106923361df8c7c8ae70f14471806d0ae623345ed83bf18fa2f1c0698c85109221445dac7c91866306a069c04b09464f44a1a852507be102422380d3002e2fda466c3c51912) (ReplayFast.packedGroup 6 0x2e3689486152289278e7b186a11ecd27161468aa892ff25fc4f18291051e27124f1c9e3051a2e325d8d3fd2a6a54cca7e4a95a22e2a525d6d0a5089e42b2100c22304aa168c0df800904012eae34582d2974b1da402c4b9184d20b1458dcd252b2d270e2d98b90933702ac9f448b9848e1f6a13bc8b9133609dc13a89c29337266c1468b1a974718e41514ba1973e3acc0f28f10973f07ac7ca4b9d9e221a7c78a4b9b8bf6040a5ccc0cb11d52e4e228942a9723515c109806f04d12e260558233005e01ac93b4b81a40e06ca5bfd22d1ff52dee2fc83b496f341348228465204d2dce0498268928702544a14b1381fe2c92469c5df0ec64aea116c325045a234c58948c3864a230c11882389187230c777823d1aad2db634a958a8b0f161c9a64b678a4a14742c74b5f838609a2588c191066601e496b4afb8cfe12f4acc414b89e2052a570d19503ee432a563c293135108a693c8672800f08a42a081dd04aa18540034aad84aa5282542c46b297d29fe347875094fb1dbc2f1862c94f71124031951e949f0a4c20d9504949b043434a81b305a6070c17f4a478c6e030460a4a3f825e10dc27247d58faa03da51cc54528291ab60fa890d04d1057606093bb0a1e507205ac039147102be057815d0169187e3ad880d101e22dc44f861f0d591ede1af80ff0f6d28d60448b5f29151dc63b8837c945b57c49aa4a2bab6a1642512c77129fd280628c85250cf1231603788c493b71a2c36c49cba876524a4ced4e1155918ee063863a92e743c487683bf21d524062c2858b0a6123ae3a3831e91c70fc4ae283f8919b14a4290858e8fdf28ac20b8a2e8e1f1c3c3f748998a8e14ec85545398a7252e2436d0a721aa116c72247b98a46146c2c7473b8b1a1da417a86d88e6f150403b89ce8e63008c00a80f08e1f0dac500470d8d864b62354c6a91d4a44f422d91a88d5339ac233845122691a9ead28cf30282352a32fc1f528d9189e2a29475260d131e33594868753030422e816b8c6e10aa0b3c1671c6e1164719416788e2116c843415f825e036a069cc03239d01b633686650a610166511862e801f13fc398816b02be13f4280873b001e194402c806d02ce2e6432f84cf146e2e8c1d48a7b01a60b9c9758b7a875314040b3805909fa01b427f8b99099e132ca06800e82cf131c313806d099e4bac0b383a88c4f01b426384cf25d6059c00786eb271a05bca5580f5094619dc6218553119913ae20e8a7c898f016428084ff168d059e03684b700b2003c328873b0a02057c0b5873109fe132c2688b9d16f2059c51a43e58ac20eb2036c00f00da0f941bfc3d50aa61414281816f0ed60dfc320847b0ce10f96280805909fa49545bd800f0ca21cdc0af87310a0a52d4281819b146e29ec3b5876f0eca27345d18ba1174a0a4c173833706ea0f94386437f89ce1cfc28140d381be131c4b9406d80b201b4a788a4e80b3034c3d2805881a701643a0800f09fa189c34c837f05aa1dbc3b986a70e1e034c35484eb00da556c3d4c1f50b2d1c3e26580d28d4f01643b286270d320ea21f3c19906f50dfe02c84fd09fe1dbc1bf8bb9083a53744ed437f8d4e01643b2876f0c4e1a641bf8741001e0f9c33884cb0d52293c03683a70b1d1aa6265847b0f510f9e00786510e7613f40af816b0e620f9c25b920114991a9e02c87730eca189c34c837f001e194439d84fd02be05ac39886a7096e132c3548671117a153c2a588130e1e4804516470f82be1cc41f283750c2e339a1f2c00f0ca21cec0af87310c2218541f246a780b21d04570837f0e8613f41f3841d2be614141f081730336238c47585308c4f01643b5808489d713ac17382db144913ae51682e116cd0dfe02c87650ed6003c27586510c860dfc3b984b70c4e132c33a46278e7613f40af873109fe2ef45c48bbb0d4e034c64844eb80b21dbc3b5837f09d6189a353c4fd09fe0c9419b832b150a472c5b9463d8e1e226454c462789fe13f428e8525148e13fc27e8bb91776163c264857719b513ae02c800f0c821d043d4437f801e190402c87430e7e0f7c20684eb082101661bf8503099e132c25b92eb00b2003c328873b09fa057c0b58731291e2e0451f816717650dfe28184b725d6016400786510e7613f40af816b0e6213fca478b89148e2eb42688bbb02cf0b9c90040d389fa13fc5c482e7148d016602c80d30d3211244804059a91e016207cc561279d0166069844909fa13fc5dd8a47098a03e49648a93150a276c06f841d0c4e30245dc858d00b103e627e80d309fe291c00786510e6e059c0af87310d8e1b0c31389db25464c9c5428bbd01f20c9419b837e8c4f034c00786510e6e13f40b3815f0e6213fc20e8bb9254617e43138a850bbe2ef42f180f906722bea069c0d3096705cc28443e586ea314435343a98cea003a069d48f01a503e62798b11238d034e47180d30892003c27e83e50966104420785fd0bf20e3c25183a9099e18f407c89492b02153c1f7463d8aa647c400c853081f3003c267899d089213f431e83c50aee321452687b9254603e454480df17f512ce1c883e511c6034c224800f096621b422284a3004e104ca48854b119921b6007844907ca238c259886c91c718041d3841290db034c267886d001e17e4203899d119b2f8c1e288cc90db034c22483e5099e003c4368c430c7b)) (q (ReplayFast.packedGroup 6 0x2bec49b42bf923e09ec0d681a9057e0b06ae0836f0eba0b54601894a857f06b40d588ff254e24ec48f88090ffa4c24992891a833f247c485827b11f2062404381ad035623fc95383610352067c16084fd02420afc49d893312961b943ae82db0d02570440882c302da0af47bd42bf824213f448f827b0312021c0d681ab11fe4a9c1b092e3102205b415f892d01fe23ca15fc91f04f617c497188090fbe097493387fd0ebe13f404383612612490c15f890f083a2602160c19f121623e416081bb123e062447c827b25c620243ef92670ebe17c447f8765035a06ac953836106ea252449c89310d0207f443f89190dba35c21bac8ff0eca14bc29086eb0e460f54284816f12be03d2160c91f04f6062447f81ad03564a9c49d89331296047c3ae82db06e9067e0cf85bf123e242c13d88f905821b8e2f8841d25850b0647c88ff0bd2323c48d419f921623fc0ff819f0dc6251a0cfc90b0582047c47c81bb033d1b8e160811f09fa067c49242c191fe07fc0d681ab254e24ec49c84fd0242067a0ffc765249106ee48f827b18a5067e0c488f9123e09ec9718811010e0d840b68913123e09ec2f8818911f24b8c40487df04ba021c12d88130ebe06b40d588ff254e1bec1b0819f11e623c446a81fd03fe0b040dd82bf110a3bd483886e31255244e47f80ff020224bc26783d492174c940d681ab11fe4a9c49a890b122523e693488f906520cb4992891291f306b40d588ff254e49a449a932511f124ae2a0922286070c0c657490b865a323a47fc8ff191e242a47fc92b1216086c93481ad03560cd419c894117f623fa1bac91f010e0dd4408836111ee03fc0b6800f25c12606407889f035631544c042c190121f7c4088361010e064412e82c102d9242e992890a98231cfc6084caf923e06b40d481ab1f7e3fdc12a8f8098f3003c63c4cad85ee2fd262ac5bf049d0afe18182bd057e4902473d5dd069d239604492e091af239c472832911ad23f60c88c5491f323f447c8329122123f6193833311f932a65b684d2994313247f84941922625041978934993b13442814a4f8322293a64dc1732a39247e48f8c99ab0a006600f801900b5325e7e68d7a991f06ac6478c911927344c1108eca992308741198d34991f06ac7da4c8b8dd61c8a41bc3a3106d322617b8060990f0a941914c858ac607d494e4c7f894626c263ec4cd12f931c635986bf0ea1088e111946698df11b422d90d697c71d2c3a186d097ab1a1c2b749f5a55e27d45ea8be298db05cc0bc815280bb00ec02e4c6b871a1bc437a858098d31194227913098cb118422f844b226d1a9e3538d5298c30cc45a149759af6440c09f8e5484ef09dc4ba4c5b96aa0cdc532415d827a0572147d49906dd0a36147828c8cdb0e34332866d04113156a3595ce98a31d7c98a4c3383ea164a3fbc7f70f8130c634582d0833b06749254c2f8e8e1c8a50ec75b0aee2872140c0ff05c22d041404c2b9b1a36b422c8db6985334cc7d98edd044e35225afc09316bd0a461489346984f1e4c0564c2185ce552a60dc76f0c5930562289130949f17bc5274c138896398a5d6cbad08ca113486c4c0f8792447a606c251049a0cfc10c4c0b8d161b52604cc091a8208cc7dd4c09843a089c6a84c078a8e555a151c3010545300e34582cc97ff1b5c0424893a6e2224a5fdc12906352fe6ac683b7078a458a5fbc1a1005e01ac9964be78a8e2f9a54dc88703a52a3e54d8a8e97eb1db41be4bf3846a2c0239dc68b0e752fbe3a3873f0da92fb62ad92ca97c73a9c22d91aa96230a1c5884bd5896e54f22bcc75b0112106c2f782910af2497a5cfc19527050e463a58264871b0e341c883f0956b46b422d8ea88d57469c89c8459236d1926324843e8c3315dc0c782e70d56186445e870b102622b2550d5371e39188619586e10c412a6e19b8c34951f4f0c61a438f93624c3ca1a405980b2012c547838e898f1bac2638444951f018453ed4dd2be127c6aa39100871f4c3ca5282690126018202cc05900c10bf62b48695279d0166a6e89f100960ec42b485250a3250d45ea808b2a92477c5f181d5071e01644e283630ee649a41c1875105fa2db418882b293e3012caa48be317aa0e841c78a9b17da2e7ca6e83b1294a1464292805913e22a842648a7d15662fbc55a40598ede016253eca7d151d2fb65ea81d517d92fbe2bb841726524c7a54dcbd503aa2a6c5f6c36323be012c3b992690706537419f9435294a0bf4a4e8b6c95372a6c5cfcbe317aa075417f8b9e97d7449c8cc84711d192af674a845b23212a865508abc97c72f542cb8561120e16543b791e4974315a434493ce973f2e7c7618ba097bf012c9bd4bdb8a2a10925ead4dd07022f3e2679434920f17e4aa24905951e2a921c0c19b0701240e483890304fa2412547caa904fa2a6a2d6c5ad0b5e1d424e2ca8f29a6022c5b9494f979e2712147c94f05220a3c4ac49c5967e27144d74bcf979e26941488aa4979f0a3c14989769797179c2ec85309793542c7a64bc7ab06287a4fcce8d0156340a146c28d13f12f163b086d8978716b42d992de97833c741198d7e977f146c9f74bbda6d60ddc3a84bbb96da27de06c921292bb2ca450f82d9167d0a364ae828d145d253e4a789f7052627e251ec68914792ee63a587430db12ece33186690a612e365c686172a19) (ReplayFast.packedGroup 6 0x364e2dc83ea9ae301ac09f802d0102508407244e9950a13a2449c53d0e0a224c48d4c6b8b420e2429e8637244a48e23cdc36518d61d42074c0c1027e00b4667879b01d1354e01692b6853f0adc14f4cb1a40e4ba4929487d8a7a16841c484d70c6e21f428b882f109a32c26a8cf4b077a3d5a62ccf4f027e346a411cd111e1e04fc6ee47f38a9a1fcc01d8c588fe717e43f943cd87464c4c41183cc9a8b57bc4be8ce68ca7144c329857e9a8314142818171273934d685181151cc134cea8a958c9a635514490431da9820c72675c2f514d531665ec8c5899d316f40d587410e96157c511940299cf15342ca4ce58a9256aa671c7650a0d30fe31b8c3e990b00b409f921694e329c46428e9f08d6398a642c45308aa39b2538ca711d5529fe0ea93d505ea06ca49cc563190a189449c8a7f0a610a4604485ef05210a0e123828285bb151401993b105ba22c43e494cc91671524459830499c315040d84cdf94461b5266ecefd056e3afa66dc05107613366006800500f932363b584cf19191916292864505a62b249814cd78b66091c1098bab25d13356910923896d300bc5b44c4998921972669c5d50c59334659d83a3166d32e62a78cb8969b004c5a64ccf910e211ca124ccda43a205c3f580bf0c7253542a1921d194e206c17093f299930adc31d4cc5807203c2660c5630b2532f615a82b0997316cc38f82470bd532ce01793b699631e44657c00d02d5329e90e803526f932966528c06991f150c95c9564990f1b3c17f4c8384fa541263ac3650eca1bb42b24b5d831a2d72634c5d50bba14c2631c5d70bca288a62fd42917da094c170895298ab07e40304c53a4ae30e261fc0c108b610a2619c6890da9309e2609588984b3a848e28e66901713c44054c0591e219e25fdc3b91b3d12762a7849c97d3152c33c4bcb8a9217aa028c05129452ede09a86f7272a110c18f4bb3832628f40a94bab80ea16f410a409d813a00a2405c1210fb2202caa5405d809601725d4d3ad03610006000800b01cd2e96060842a96ef1d2c3a186d296bb02240808837184d2a36265850702e24dba3ccc18d0f322a32595c03d019e11f407b4afb8ac606a42a58add8d7a482caef85bb0a612ade2b18c328acb15945db41bf8f9606fc3ba825318c50e361c68ba4953f0e345d94a97871a2f2a547c38d2695161e1c68586816b0e3405a4901871a2402036c38d00d92a161c68b768a670e342994a43871a2ada51ec38d269d28e61c695b294470e349a64981871a4c824afc38d2bf116061c6858092970e349884131871a04c24a4c38d26a1251e1c69490928b0e349cf4941871a52c249fc38d15b924f61c6939084130e341044863871a218a49dc38d165524e61c6928c926f0e345ae4935871a4ad2499c38d144524c61c68d4491670e34459492f871a496a0adc38d02b524b61c6924c92570e348f54925871a47b233dc38d0cf500a61c680288a630e34298491d923a0874967491d9da6088468d4917922e475a48dc7050b99246611982351b25245e11982351ba508461088c4b277d245601989138c724eda488c18f2581243e27388e2921706b40d48baa91fb0a4c47e4903852656fa47fc46118d123ee1b58a8e81fb03f448148f9868e4a2247bc75b15f5149e265852691e71bac390468d8a7651ba05ec037017908be297822e84071a3410148f18ed63272476c12d190d23662668a3c91af00bc51c48d58a862a1229cc5470a71221629d8ba890ff133c48b48578d0a2a7a409c00f18091f8e0078c5e8fbf003c641477d801e3312397c00f19811b960078c3e8bc3003c63a4599801e3092296c00f17d114860078cc88863003c6534375801e32e21b7c00f19990d860078cbc86270e34129891f25650c0e01693c4858712fc42b42c1897e1df215fc2d52a1d09e60178fd084eb0dac2f0425d830e471a12dc5b7062509161738a42845f1a3c29642038a4a10c20ffd4c5152d07f6173952e834b069410141bb88d253da0cfc1230b31047669882251a1d03d607a83d111fd03d647d932501e903f648f827504f224fa07ac0f5035a06ac47f92a724d203f446c88d7191d03f699388fe81eb49a447c81ad035623fc9539325023a4c9407a890b11f206ec09084fd123e09ec0c48087035a06ac47f92a706c2067c3c0816d01fa20243f18801121e57041b792430e5e0adc12e419f835a06a40cf890f16da245408088ec833f03fc47640f581ea242c47c932511fe067c0dd89190bbe07fa0ddc189123e021c0d58079045e09120cfc8ff035a06ac953811d991e244207ec91f04f6021c1b081ad03521e040b688090fc657041b7872f0eba0b5412d8c03127a07f448e40f5923e242c13d88f90312021c47f81ad03564a9c1b081a9033e2db415f80f51276251408f84ff01fa1e0440482c081fb06b40d48b6d128a040447b40f5835a06a45b6891f04f6062404388ff0eca06ac95383610a5e009c3af92e3101a20240dd88b70fbe499c07e8781023a047c49c86eb01ea1c8c948847707a903f648f85f1035a06a45b681ab11fe4a9c1b080fd05960b4c16a867d0d1621fc181893d035a06ac47f92a705850afe0d681a9033e2db448f890b04f623e40c4808711fe06ac953836109fa048415f85f10ebe4b8c4068811101222dc0b680fd05960b4c16a867d0d1621fc372893d0587))) (q (q (ReplayFast.packedGroup 6 0x2ac01785ab996606c413c80d30c4e1a7434d87bf04b21bfc39e85ab0f79244e26b89131cfa342c1fe8cf5949214344fc49138a8a29240d88cfb0f7e0ff44894caf9d56341474285451491244e44388470b4b32bc1eb42238a9a0fb41118e731bc239f473b8e7b08e62b9a111c3870b4a37ac6ea8df11bce37bc67681a30086156c31b86150a7a1c14055823b1236488c111888d112a375c449c8470f1a01d466c82568b4b0e1c23985a50aae156c2c78dff1c0637ec7008609112516965cd847312263a64682802f0b49244e23989131d3e3a746808c018c2a2fde4e78b01a442246a489cb9b160200bc4894b9b8a8215147584b0188e6342c6848ae78c2a224a489c4730b4a342c68487050c4d16968e787c70f1a1efc42381a1015601f466c806504ae1ef431b8eb10c2a1cda12bc5150b3610ac26a83ea81874eac3e784750b863bd40fa81db29e239c46fc8de5070e010c2ad80c31cfe0fb45cd40c3a75611d474584811d2a18dc2a28e8f1802204c2248cff005e08cc5fb9455276e034c58080c5018616942d3869d0d36095c05392408f9f170c77a81f503b64eac22487cf12262b9c6fc8de51d1a3a2c021855b092e3a3c5cd83ed19fe39fc017823309ae2f6e62091cf0f7e221c4238bdb03a5310626b850d0a1e074c8fc842497e7221c4238791001a109a5cdce930a8208d41fa8cff005e034c12982551c663832573d3ab1dea17d447881f700760e0c281805b0e821dbc0848a4a949302ac3c4c02f0f123d5a4fcc0ab00d6503c7ab49138f9e17d42e18ef503b653c49d58e711ce6378473b891307da33ec73780ab005e08cc7ab87850f1a221c3e38e1f03a5244ea788e711cea23c473d8615122612f426485031a821dbc524491393a22e6c60d47cfa75653c49c587cf1cea39f44788c408f9f4e2c2e18ef503ea076c4898ea71bd23a846fe85450086156c4fc8d0315ce1f3c11991cf01a64da43df87c704a6050c3e5878d1cb22fb47ab82b71d0638d418693e497e318545f9491392260ef46f249138b86244c11983bd19fd244e9d5938b0842170c77a81f503b60ef42248df91cce3a3c67f80430ab61514351802f239e034c65989130f8a1f0c12982550a2a38c444588911c1a19843bd87091d2633bc72a45f58b863bd42fa8de519fe08cc9d581db0142379467f88f5160300bc224848108ea3a547478e8b0a8a189c9b491cf09e21efc3e388470f1a33640b54aef924a12ba2fac03b0bea501c47a480587fa135c57747cf9a06236c70745f58142170c77a81db275617d440287cf0a8a11cc1fa81b10f7e1f0c448884716022fc468488db1c252fc630a8bf112363842580c449035601d4a1f867b09aa02e421b816b1d323a7451bc61512351f3e05085c31dea07d40ed93ab29e237bc6f08dd50c2a010c2ad82231bae33b40d580a103b608ec1fa87cf00ea50fc2de82530cf62c0410c48058bea3bd405085c303ea076ca7893ab07da531c51b8deb1bc233b46ea8de300d620cc3e9880517da50a415b82531bb633d412a8dd70b660a0c6ef836d02864ffa67ac2370442377c6eb8cef8b660a0a419c3fd10660f5c1de84d71bd211d46f34a378a8a3e541198231043a33ec6778d0519fa33c467c83fd146e06d40018cf50fa620cc1eb83bd09ae340c23a8d0099eb16cc5f69429056e094c1418cf49f2b15140d887bf0f8e1f2c3c68f951cde33f46fb8e85005e236c9b4807d2852382c0a1806504a622e47294f958a8a06c43e3878d1eae33bc67d8a379a0a1f1444587bf110e1f2c2a2844907fa4f846788bed28520adc67a8a370b66094c14186610e1233e251bcd050d46340c23a84e51a020b8426b8a369eaf00bca0945f58142170c77a81db29e237c473e85f507da342c744802f04660ff4035807d0f0a1e3444387c707b2387e28691ce8beb3bd40fa8e0329e239f42ad80431be202842e181db27563ac430a8007046a38543e781ab04a617d403a943f27ca19ec580c437272917d677a81db0b863ac430a8df1046a2c0474445c39dea07d40fb94f1275600ec2fa85c30fdf120c47a45c383b63e547ab84490a9a37cc70f8e191bb238bc0d1855b070e151447a92f5264e49aca1684750b1e389431b80850fde2fb43e887cb0f9a222c3df93070362086cada887b0b8638b23f7c2e105b61fba7abd407090e3d5a2facef503ee076ca7893ab0bea3e562248ee5200e40d47118483090e11f4822904d20861a8c2a284970c6e197445388b1108e1f242148f81800a06d266fc06d19bd16de00c81f503ee4eac01d805b243e00740228a4304c61d2c2ae89970b6e134403693929ef700640fa88f12b22016c00e8a8e8beb17d477a81f729e24eac01d925511e2140c02d87410ede04245258f63a0160ef48014a4b93a2255c20e8a27149628ba7abce27077a387a2fac0191dea07dc9d5854d00764b1c70c92eb11e2016c90f85f50b1e157c0848a128beb23c49758e190b061dbc2fa85311dfb08bc5094ef580c24eac97a8cd391e2165a2fac5f519a5351692283ea98fb4eac2a68c7d1a8a165423a855f09693b2e313802f1b5d3b0e784900703ba3e32752c2c52ac209a2735c8f500c1399e8c8847d1d29398e0f181e91d75247698e891d1dca089c7dc4e33a7ca374e9ca943e9b3f371c1de8da080ff030409e802d284601fa0d2c6370349) (ReplayFast.packedGroup 6 0x8d42d085cf0e0a1514139918b037b1a8ca3141398a8a09cc8aa86a3046a0a0c9d68ce08267031404693ab018611f424384830b863bd40fa81db089253c409981d3027245448a781bd1b2d04e62a281391b5e36b46d886a3092e18dc26b865d070a109209cc545005e08cc03581b50f7e1f1c3e287cb110e1e344458ba71eae020405180a7067a462c8c48cb51f3e04e4351942917da32cc330825905760ae431a870124810cf62a2802f036a1efc42387cb046618dc31393b70eaa1a8c7d08cbb232650a45f684d702721bfc12c91e30849074e2248e67233e46646db915709ae125c017823317b504ce0998d9f04660f74055816b0a1a3d5c1fe878522be2a6c8b4416b846633d2099c4490a8a0f7409986a31b3637046dc83fd09ae05ac41a88510b4905ae69785450f061fc43e49429199206c41298b6f1aba08c46778bc0826711240998d99077a36e2099c5450c6e197445388b1108e1f240da800502d6135c6e083bd1b39031604693ab018611f424185c31dea076c22494f1018a15140e98133067a452c8a486a30c6e197445887c9036a00bc6ca433d8a8a0fb40e881b10f8a222c14186a322c24564573916485071974330863722b61c148ae41d3811a03142a293ab018611f424185c31dea076c22481d307da07440d887c5111609cc351865d0cc218dc8c58705231d09ce8cb91892326088e3828eca84234eb498341d3a75611246d19171037a45ba099c387011a03142a281a12756030c23e84830b863bd40fa81db0892003c09981d3077a45f48ba8cab1f3a369c31b80430ab600bc11980ab0b55074e2a283ed03a206c43df87cb108e074c1de8faf141e50a20e9d43f09aa4e549f2825328523ebc7d58637092e10920e8c21b23b6374c94241bd8c6e1a8c1198cb28267151430a823519c207443df87c50f8614542cd85a30f96222c448865d12361a8c7d6917d1fde50a403a943f04a64e5410c40c5811a4eac061847d090e170c77a81f503b61124a7880c522be3e6c8a683ed122e36848ab916d0156273c00386150f7e1f1c0998fda818b4eac061847d090e120c06291ab077a399a062c08d2756030c24384830b863bd40fa81db089203148bf8fb107da245c6e39199237602ac4e780070c2a1efc3e38ff30267224c39b40c5811a4eac061847d090e170c77a81f503b60ef406291a5046a15048b98db71f5200bc021855b01a6094c12a8e331fd903161f69172811b4eac0618487090653c411194f12756030c24180c529e24eac22480c3090611f404685c302663cd468b8f331e5e1a8c31b83ed1e623cec30a823b277e312c48d4133a756030c241847d1aa24eac22480c3090602342e181331e860fb47a68f651b8a2b9a099c6372756112477a808d0b8607d40ed86a3092e0ef40de81331a363d4c10893bf1da6229ca1f8847281504ce31b8eb91a323d2411d93bf114e22bc45587cb108e1e344489429085204cc48d41bd87da3cfa046d3ab0186120ca78808d1a3e345c1de8d1a811b030c2fa93ab08fa120c2e18ef503ea076c22494f1011a06f41398f351e763ccc35185a10c6e4efc8fd81d284e70e241398f5d1d7a168411d853d0e0a068c2ad877b2446223431986390f963bec5f680cd197909ce31b82731eca3afc2d0853d138109ce31b84d700d61a8c24b8c41084a314c428884b108e1e0c41788a7279a1e4432b8ed91d8a3bfc3848bed1e420ad413941bd87123d8479b8f591d823dac24b86370346156c2d0823b0a7a1ef443d851718d61e143e6884d285204cc214408d818617d49d5847d0906170c77a81f503b61124a78808d018b3d3c7b083bd1e6d02362cc869b1e6a3adc60e8f311e6602ac26b808d08020ffc062825304aa3b3c2d981bd18ee05ac77b82831e3208dc1b681430e12336419e88030f1506f62d9885110961fc44378cc909ea3bdc38482831e31031631b86a3018a212c423882f114e074c286865c818b18dc26b8c1d18ee10940b58ef70936126406281bd106a21d40e984f509ee169c380813b248106f600587830f1e06f466c82b5046e088478c8ecf04e70c349af408d8c6e135c055806b07ae20d4418882d0f1e21344388841084a05ac27a84f7083e126c24c800b19b2031438086ff02761834139808d24811a6e6a8869b1d760ef475f469b89ae010c2ad869b0a1a31040e98497106a20c45e487830f1e21340e0942902d63374129825519b23b546778aa08d37156c021806b09ae18dca2a859b0b521a6c7a68bc91daa0ff41eb883510621e0c3c7884d038250a40b58cdd04a633641418aa08d3718dc351849718a6109442888470f06229ca14865704a60ef43848ed31df20a0c78d45f5a756121c24194f104473cf47b383bd1ea904ce13f8cd88187170c77a81f503b64eac22494f10f9e120423a80c311e2088c0998e9f1bce3a042a28d0107bb08cc5244133a9e24eac2248ef503b607d42e187cf090211d406185f511e2088c00c803b0d3637ac6f08dd51be2378c1fe81a30ab6135c43e8def121a33b4055806b139a20cc51f84e525d20f743e98a8f02660864a9594288d3753c49d584491dea076c0fa85c30f9e120423a80c311e2088c40983f50b7e243434d821b0466087467d8d0519fa33c41fe84d713864e545a4469b83420e2c65789131cde3a246fb8bfd19fa151431b80430ab6)) (q (ReplayFast.packedGroup 6 0xb5432f800301ba4eac2a6803b049a09444b18283287e33a403a8981057204e42408475272a007c9f2812f151e1d24327893a825f04bc0af924502fa082215cc30d26c904e60c2824d050650fc4b1865f000603749d5854d00760ae423d8139272a15749f28269151e05f40af42b9850615340c2824d19d250fc9d5800f05aa00ec03a865f12c626049f385bd04a2000c06e848d086a138421b84df146200a4a5d925106f239ac4808a12850706141fa4273805a1e7c3c694d884b304546b841bd80fe011c02d41afa78e06ba0c2c5e3001e0b5432f93ab0a9a00ec1c188f10b1e14a42af8185243e260450941858a9a23c416a838302bb1e8c509807f98620b442af858e80231c2c38491a4801f003c0fb8061001e07dc73586cf25ea165a007c00f03b600440618e6b003f53c49bd804718fa197c0228ea500364eac2b8803b072a12dc23a83f5003e148c2af83eb23924e549f2824d159e2b541e68ad8802353c400781db26f6011c63e865f008a3a9400e801b00064eac224854d07da06140ed8259037a16cc10a82191172178c97485930a4a111c1398033002201fc8028d491ffe402426b815c80ff07746948f8d1f0e01fc7c742739dba34447848f031e1601fe055807e837b06f476e8d111e123c1c764802d07fa09cc4cd41bd806606f40ee8f8b1a523e347ba83fd0b5227e20ded007200a35240de8fb307fa4f04139d20d27c109667828f8903ba400a0c2c21b0fb630a2008cf9303ba4032007c00f07da00449d5865f0ae206120e9c11904d2306c4c541d1899635020c2c0c315aa0e0c4788ad313fe02143ae84c905861eac56c955b159d030e42a80c28023034c00783ed2756258c1268075287e004433d8135a98e10dc27380c58e7e1ec2008d3ab001e0fb4126943f0a9a034c32f803b002205e409a93e5058a3dea008d3ab01a6003c224800300220fb4126943f09aa031447893e70a9a33a42de807512c600eca788571248a14c42c1855d13a20e0c2db852700b6086492893952462061423a87531ec6254c4fd8998837b403409f8d4881a74dec022948500c1031678490cd1ace434405d813f0e0a1f1c43984fa801f0044001800f1e1200cc05d87c70f1a42fc80390cd1ace01ac09f82330101003e008865f00064eac22494f1018a003c78390c3200a02ec3e3879f0f1a3594055830281771514a66400f87fa0e1c06e800f1d6634444118edd0346010c2ad802d00d602ac03d87851042221c3ba83a507ae030405f849509aa3c2c9298ef2801f0ff400784490a8a00cc0da87bf0f8e1f143e588870f3e1e3444580d300d62e241ec900d1ef2313c28a8303027e2fb432e80a5015202ec90840d3908e11246b683bd1ad611d46b48637184503168578f0520062e246b140118cbe000c9d5854d007600441f680c5280e034c47889de827306aca1f85bd14624e54036924527ca163c0bc82c481a700eca03852301a60fac00d813391ea016a069c03b280e0dfa062cf1521a6438c8098d73122e43a4055808d827e15049b4401fa6f6007c00d83ed2756153467385930ed218b4a548933248a531c030401180064eac22494f100760234869940708f63e348588f09217e433486590c90346010c1c3803309ae125c060842710a200440358d6681873c4c808408da9e200ec04690032026501c1de900a811b53c401d808d218e42bca0383bd2181023600193ab089253c401d80c3280e11ec0468f05216642dc6b180330466030403580ab00fa333c3c2408d87fa02340b58132818742f478a80d31ae5000e01d93ab29e23bd40fb800301860312069c3fd02d5031606280d30906121c87083bd2179034e71e8e4d280e0ef472240c59c82121c86940c38006170c77a81f503ee076c9d5844929e215c406180c5217e39048588f09090611f42a28ae1219a432424b863709ae109442887c91ace00bc9ed40c583b611241f68d671c823e348588f0916ea434401789cf090611f4021855b0a8a034c3df8ae12192095442384970c6e3f0c21284d5287d030e00185c31dea07dc0ed94f12756030c06281391c7e37741f6847319ee30047254139890611f409c81bd077a42bc1f681d11ac6300485d41bda1820fb40e88d6b1802437a09cc1331e09030e0018ef503ee53c49d580c31e0a37742418133877a3c32062ce47090642dc1de90da81873bd40ed85c30a8a0f7400181f701864b1c67b40c39dea076c2e1854507ba000c0fb94f11ac602361de8d6a8007170c77a81db27561124a7880c30906121c23e808d018a04cc09c80030a8a2fc40de81d30c6e135c12c91650d460a0c45388b1108e1f247c0842a84b3135c1e983fd169213940b7850483a746a41de915c837b459c1de91b4800753c40019169077a46da001c1db0006457c1de91aa8007135c0de8615046a150491c888d112e221c3e487910006473a0ded16d077a46ea09cc133018a02349d580c3090e170c77a81db29e204e48d2848722ae121c2418449037a000c002919f03a6135c3c88831109a109c24b919883a7121c73341bd8a8208d48e787bf0892467c7339199092e135c5f941398266031404693ab018611f424185c31dea076c22494f1027215140de81b50362001411a854504e6463c35184970c6e495c21441bd8a8a1f1444581d304e606f48c741d38f8622443e2888b0a8a) (q (ReplayFast.packedGroup 6 0x197c031823a8b7316e43a847539b8a1324144447392323caa11dc47319da08ec6f746b58d6a1b043a84701a5d654a4a9c46ff93860992367c5b30a611b2e76b82211a451a766048d1f04423b5234dc07328ad197e1ff828b178d18d638b871d0ea117d617d86bb0d9a1d4206dd38b01b5145e28b85f522321a8c88745f58d421a9488945dd92e643dc88283bb21e5025604a88dc8ba3288c36945cfaaee359a2c0c37b06fa15760b993308a2f427c84e869f213114362b7892c89eb1a2c369449b8ec618a4692808b1266198c5bb428989360a2440a449b92b20a2c517449792ae0b9c170827116290b1600e8a4282ab05e40b9815484c3152455b42378e8e1cfc369421f843e0cd41998a82843f2e1c19c8a72841f083ca9484f4841f125c1308237041e13d410f8d150473000c162930e843f083c13082371a36125c11c821f09ea0da407a821b093617ec2e8850c893703d424d850da61e53c41db8d16892f083c13082371a46346c1e283bf1a2a210c68b4261841e125c27a8261261e3c6ca7880031e320edc78b4497841e157478f4261841e087c11c84f506d203d410d8261092e174424dc5490b66160224bc20f1e3e083c78d83c5009252cc78b423183b60182107c231046a08cc1078d84858b07d400180590fe5083e27a84970bf614342d98233046203d410d85dd255a57b4162930f1a56083c0bc817303ba4ce42e785490c4a126c5b185310abe158491895c50a2e25ec1438ab28bbb13d424b850d0b9e17ec1b480f5043617462a485b303ea24e49ba82168b9f13d424b85b78bf6572a2c0c5810bd5169e062831e8b030da413085630b01125e27a9529092d0aae15585308b03163c511892e892f08cc11884f5092e4c3c2c085a7000635d22d3c231046634ac0ee84f5261e094ca788d7728521f2c3df8c068b0313d424b930f0a1a16cc11982310436360c2c08d750aa217ac6bd938d02e60efc13495451aed160611882331b0613d424b930f0a1a16cc10d83bb243e35dca2b906d29b631d42f544978a1a16cc119823109ea0da407a821b04c2125c6c185491166158c2f5858f0d9617445118afb0ec21b5224bc233046213d424b8d7507da35ec39495f1077e35da24bc4f50b02071c1ca853b03d608cc11883bb078e35dc24b941127a22ac45ee4581846608c41dd80591aed149e38c95de8a1b08c464844f58a1a08e427a85a70a1a086c10f87db0b02149c9ba44f58b4e13d410d85cf0b6e15240fb94a70b26498cada45cf8a1a08e22dbc5a709ea07dca8845a78a1a08e42d3850d043613ec10f45ab89ae2a2210fcc93043e08dc68645a78a1a169c78f82371a45169e286821b0b4e087c11b84e11a19169e286855d9e360f141df8f1710863c62286c231046a08cc6c284f50a1a08c410d8c910fb6005400d81f700bd149e31187db0b66270c039849a8a1b08c41198d83043632445d58d791af6149c286894303d608c41198d7b046a36141e283bf079235d46bb84970aa20e7ca1a8c3b0946120c6c08d871afa33e431b94cb27b202ea286c1eb046a08c41198d851922086c1e283c91aea125c2a8839f1876512422484750906361c37d8d7d19f200cc31344f5843614342d3855d04721f6c2d98015003601cc10984f50a92017c2e185aa89eb169c11c84f51e3e16dc0fc821b0a1a16cc10984f50b4e3c6c07a83c5077e3c5c78c85510ada26c49ea8531054e06ca2dbc50d0436169c11c93750fb5169e11982350a1a13d410d8d850fb616cc00a801b00e6084c2d3805f0b6e170e311849a8b6f157411a84f50466361410d850d0b4e15242d5d3272891169e11a84f50466361427a821b0a1a1f6c00a801b1b06017c0fc85b3042635ec07a83c5077e35d46bb85510ada26c49ea8531239a06ca2d2c77106fa1db42c745818ac603d43ed85b30a92006c03982130a624734378831e8abb086c293850d09c208e22adc46d17b9149e10d84f50a1a08d4119921f0fb6361228bcd791aee0ff46bd450d8a1a13d4649450d992213d6118821f046e343410d84f5118613ee3ed806f290913d610d88c309c3487c3ed449b81ea160c2a4862516c614c224ccd230d42349a24bd537178110d60668028871b17742ea858107191006022957487ff26a44aa80df12c90e1e3b082bb925a1c820aed55f15b5000e9d588f1000504be5428d9280074bac001401f810a2584506400fa8f64e82001c65f001e000c0ae801f05aa153401d921f025e284a00fc2d5144a1e8c509801f05a1057600782d50cbe153415d815d0576153400782d50cbe00ec0de8a1286ff2dd4590904a86f3412c77290471a9e273c09f833d84e61f1a15dc9b7001d0ae669093791dd5000e00782d50572177c15d95db00060d8c3b38cb705071c5ca5d4003857600ec2a6865f001e0b5414182b90bbe06f42eb8ef500064eac7bd921f0e1e292c10a891c857723c49d542b980064eac2a682b92b6a23c42c742b9801e3bd414192eb003200ec2c6818505aa487c77e42839dea000c00782d505064e1c51294ff03320decaed871d2b690a0e3d1800f05aa197c15c81ad05960a0a15cc7a3001e0b5432f854d05060b4403f855f0d1e31a20c0c175030202da141d42d142506162c18c6882bf0fd403a824c8273011c3d1805a825f006449582d1037a007e3a0874b0c59000e0c2821b001e) (ReplayFast.packedGroup 6 0x405a137c04d24110476026826f023a08f41158ec6823b013408e4271a0b20f14815410f84360b7c087426f809a3ed2136c04d1ffe352411e8edc847701344618edf1a960904810420fa0560edc81b410f809a311c60c8bd682170f24817408b8a82511a026c21b041e042c24d808b021e08eca7788c9050609b413782f325ce0132137c26d0476126c087821b041e042c0458283119253bc3b6924b02e64b9c133426d8476126c087821b041e042c045828311921db4a7783690a9200642d994491446231a11dc10f0216022c107821b04760d8cac9873a8477043c4a0421d8b6210420bdc693059d043e975810b0936022c087817b0c4621449b1417b8216043c11c810f0116042c107821b02f608742d9823b0e2e1e4211dc3690c4a15242fd94bb255105ee087810b02f6087641f95e1057105ee08585830b1a043c1b4808b0c4618942a4849b0032086c2d9853102f608743c584d30a1205c4af2421d8216126c00c808b021e160c2a485b30a6218941b486232bce577c41789f5050d05ee1b486230c4a1524af0809f25da17dcae1410f8936042c10d826d0b1a263c0458019041e09bc264823b021e4b1c10e817b0b06188c31285df18d2192c2848b5902de1f3c43e417b97560fc2087c21b0116083c087817b02ea0d940a982c4821f09c424d821b04da042c04586230c4a0064107810f0c962d6428487cf02de0c8c162c5df06a9043e24d821b04da042c087808a85130e4c16542718936086c136810b04de16344c784c90476160c04586230c4a152400c8571041e0c9416f85b325ca563c18a8bab0a621aec20895df2bce4cfc33e868f09a6091424b8491072a177c1448271162a2c5c1e68b18851326fc4dd89c70eaa0b0a11dc08b0936086c270869c821f00640c2408b8116126c030408b81161ae424d810f05ee54e2087c3830936086c35c808b0476042c26889890d86245c437823908e611ac087423b8706371442a810b0116162c2c2886f0d72126c00c821b05120454262823b13121dac90f803919be016c2ff82c483e72bec36a408b92861dcc085886f06d2083c10d898701160e0c0f98269012e4daca5d8bbd0ffe1d4c35c849b0f722a7410b851d0682197c34b4753a4aa086c35c849b0ea62ec24a1c6b91283126ca9c49398d260b4a437c6b9093621ba48cc471194d1e2eaef878a922704a41a84195832a50ba009c01325151f3e2c485830e8e28e435d83548d73042c2c6821b0116306a24dc10b041e086c3e792f50936152414186b92a220da448c46b98a920d8cae4876d0d7216b448985ea92332f0c2f5871d12271c5ca5d85928507152451592a50e3a27141b182831455241e298931b1279231e38b92e70ea1215e2a4856a85070a0c2c847cf821607dc3e748338a961c5454e47cf87061f3a417d5df2bce123a3e7c10b0436126c0fa87cf01264c9c5c847cfa5ea544a39dc5492bb656d438e87171539126ea94810b0436261c5d594dd09351bd63a587430da91bc637886f512011c064fb81b28d971584af746bb86ca1d4491f87ce8c5331a42fbc815267d129637883228937000c1f9438d9e4e0edc79a42b9905e20cc1db891c8217042c030810b0e024bd4975951084b7428c350912c8467288c368410b8216244c380821b0466261c3148235a43e231a119c10b0e02086c270891d0d96126c1e2804b296620ca10ec21b05be0872087c2b9046a08cc6e5410b92261dbc489821b0216022c317410b84360e34489810b10ae177c4c3933b03563494499410b8e02244c02a838d0436083c39d938706b2064c97984a5130e4cec0d5874b1a4a17dc5f1825b118e24cc01186410216043a252c913041e4e1c380821b06b2064c483849b16661f6a1c6c9130c56244c2ef838c843b129410e82211799129660b823317a50e361c686bb0d8e0bd49c389130ed20154380820f04360d441ac8193123248fc1b281ab062a0854186958f0ea2008c9b98d2509492466489849b120f241cad8449b8d9620bc1df891c871b244c3b480550e02083c10d943103f207641c6871f09350e3610d891328621c0402a876903f207643599387041e0d44098923f071a563ca42438d930e49f41c6456b8b5a17aa0ecc56b0da61a2c0ec43158b760c52489c701122621ba417c82f043a08cc69c41ff83fe55a4ab88f389227244c1c18913041e0ddc3d849138e02544a143cb39050e26a224bc26f092e263a469c54f177e17aa459c5e50bae1a4a314c76f0c51129608784a5128120ce419821d046634da18ac3150425224eaf392908d971b2c10e82331a8521f6191835490f70f8c20848759702484a437d57d2a351d9e02883b28623064c0a941d78e8e0c44169404d841e086c43787670e2e0da41328267009a075a437d5b5163657aa428c01b0589212e02883ae908300f48f9425f84be0b4a2fdc5fb04a6247c1b4876914461d420ebc56703ad156e2a3855a906753ac766482f9a2e0884767482d88da29c2411ca7108e24a8240ac5af0f9f1bc429847018e02234c3e742c580260b123e7d2eb0f9d1fc699f86910a611f3e3e787008fa726944aa82d913411f3e107821b16b20d623e6c7cd1b120f046c847cd878e2fea3d5cac905f51e4618a83508f17579c24847838f0611b423790ac8f0742a423890e28ee311ac72346938d261a3c298465f8996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244a1b904d1c4647742378378858f01fc0698bdf0fe6412481a83c12089073e03f83ed13f1042eaf48ade80ff018493583f92602034c163810b0a9201843d182d500fd042e4fc82c72602042c07e80d300c20604a6387a300b227d403085b105ca0b54026937501220c448a082d7152224144f98a511862179c99980df039e1a5c55342c7821601340699301058e0be4030864d0b2e0604a6387a321463c24361809113f50be6085805901a6289485890a30772432a163c10b00b2279c17f82f906721b1c03094c70f4607fc1b382b500b2013406987b30122450443b87bf0f8e1f2c3f5881d29aa4874839912922360b1c0f58bed1f310ce64e0810b81a6242c1bf83391dca042c17280610f46531c62e90270b261b0c048904d29da388a2c9c0d312160dfc19c8ee5260224742a58592923b409c5bc8c7a92170ce4069810b05aa01843d193010a9201fa19cc10b00c21e8ca6380a101a63b9482481ed204e151c6a7833920960dfc4e793690f8e04dc40e91df193e331471180df13e50ce606990271dca151c82481ed1a9e236c7dc8c5d26020ce48268cb904de40649b4813d0122388a19ccca508d6411a085c0d3204e3b942a3900705fe0be434580610f46242ca638d4f00624c04085864d0d8a41345bc8397103e1f242c9854920964dd48ef8339284e388a2c9d5ab041d042e06980610f46401c17f94c7204e042c0698ee50d3231744fc86c7209a02447118471191e31ec31c821b04de2474a0f8ffa81a7034c2c989c380c24c04a1685968e4b1c7c65b45938b260e0c39243478bd20934128834727c91c960308725285a0b92392c72500b2164c4f3472580c253744e1872505ca2f3c49047258b261c924e1d25500c228b41c09301138528b60308a2d07020b92516c59320160f0c800459380c249ac2c94a2b9c3a0f1471545b997560cfc9f245b58b6a16e2512c2ff07020182154c2a905a5258610d896094471b1c1de459385fe50b4030433986ce0ce203fc5930ac601fc1e682d6941f3c2485189fba1a653b472049f981a60fc24fbc06d16ed27d60f781e91ea102468ef809100c11b3636687b093bf0edc73c49cda3be261a048d28f0122331219cd45306720b4a4e3d435279e180493642e585ca27cc55281d585ce0212085c06107022a4c92a82ff0e821e8c0ea82d1117e042c80541d580c2521404981d5041d27169828943840a0d4a138c10b04e10ce601c894328bd042e19c810b204d0ce61e183c72091066619c83331685033e0678cc480bf0664928805e8eef1ddc78449c380b2165c1de49c180b20ef2138c271208926fe1b3868b0b590b3e91382ce8e6b1cd485583b921711cd61e083c721411b6e39a86da9377440c6d8813d1d1d266e6e0813d1d41263e2388ccc930f24f4a4249818a2a20aa167c2cf18f60e5c77893f51db525ee143901892e7388c237904c92c7408c70d8471202925865d591da92af114c8d5494b8aa20e7a4a1c193126d250629d9368926b1dac2688a9281fb326407e4925a0ba2494815846b20ad0e4e3b0839292632f5454b492588ca11848164635878240d2087c10f0c6a047248bc51d0bd523be8d991390776458215fc2bf11de403c34f9012922b0e741f84907928e104a473c93b04d123663ae88d88ea71a4c3a948e58eb223923cdc53b03d62142329c5370ca51da63b4879a91b30b9c61345f388322d721e5c5f3079519b664c866c85171b9c145487d809a2f82326c1f7190d138627095a6830b21f40c246458c9a1912468d3a5151d232602694f890570134415420999320822463cc9912610a5602682948537013414d4299809a0a623f9c7f30005230e20d92da817b013405e4107820e236243ed2f5003100860dc80208c33132430c44c789fe478a145c747098d02c614580b090df117452348558e9628ea428c04d2a9920be2248bc6844308844cd473784821cda3f8c1ad129504660268118841b04bc487412d825a0832228c7f11c76114485247f1889a119c72142cfa0663fe477089151c390b161628f4c85970b3caca892a82f705ec0d482ca8f2309343c882188f9f115c41691368f23093418682508eef07ac867463d8eaa18f23a9d59513011b56af384b086432a7c36a420d81ea08341904725a01e0f1480042ab83160aaa157c2ad27460aba155c75911a1083610682ab063d1b666308b2c8da72494258407380e6086235dd2a110464aac53846b98d122f122edc5db0ec624d4496933e8d3b1fc43a8467d95be19f45694473920e06b41914393944608cc3898750841f11cc1c9820e879b3b0c73183cc8d2f351429846919dbe31ec80a468fabbe310a33ec33714a919c63a487248bff17fc7818eb503ce3c7a2ffc5ff03da077c7cb465fa20243cc1dc90ec8acf239c1ac40218042159a2ffcf8703c242722fdc0f502ae056401c8a3c81d3115c07445f794c60cd4536432d865a298a270c3270666298224dd5df0ce10ef669983bd17f244741df913a877b54fc1de8c0e85cb0b94042449787861dda248c6910add0b9617482e5142911ce81a9027077241121e6cee51efa077c803439387860ef4812438d8da630ec36c4365890219d21b1cdb51ea608f488343419a3608fc6bd43158a32149433842df871a0ef41e18f22858b3dbc79242b9945a2db2116c22d160d0a1e80f8283877e) (ReplayFast.packedGroup 6 0x98c01580cb02aa4a0a065c26301ea17a40bf85dd0db204c402a805703e2092406587f1063e1d1c10540cb877a1b3417d402b84c600ac97e8063019624d417d40cb85ea015c078806328be008c065841311d61eea131d2eb005605fc110c9791241053e1a1814f041b286c50f8807142d053e0fe8b3b167e201c59b414d8aee4b7204bc14f029900ae29c81f103b605fc10d85bf05aa094c495824704ca53a413185ed008a4d8c04b836b19120bc449486d100b60ab401583bd124207fc3d984b7239e214404287bf0f861fac3f48295083a450439a889d29a9025e0f8892b048e53a4131804526c605cc0bc815303e224ac12394e904c601149b1809702f209943018749261e3264129853903b605fc2f4821b06a60c8c49e82f5245a1b4402d82b100561474106892103fe1ecc8e787bf0f8e1e3440e87b50816362c89182211fa924f60f8892b048e09942f483530c06326417d898d152d24ae0bf85e90492081c102892b260a24f24a6c03909a203da49ec3bd03e24c3c368815923a600e407b826908f21d248f488e2925749a4450c6d90bb91ed690e9141078a277a368c0172aa114e64fd85391e5a14dc7944413819203b4540440b8fae1f2c4508fd328523dda187c247061e0d4a167c09d082508ce6628353019603240eb832282ff05fcaa28233081652120bfc23302fe012c16794dd12ad0b3e0bf805f03e208cc5b980570bd20b3c25384a9099653743da926b290a24f404794c705f60b4c49582a50f760c441a942cfa9ba50d2119c17f00be086c2f385d90da21b1c64482f5099e1a64025805b007200ac00b8019071e4f3c29282b104664a444bc8923059d1b460bf804b0bd21b441bc92610ce921ee34080ff24011b8e4b58967129a4c8c4b746d1809605fc02d8039002e017c0ed821b0da2128c265887b12461b8c4d48a83883a2d4243dc17f0096016c00b80390da2129c254887b133f4bac4bc487b80be07c4463930f048e0814a6d92690a4a267a371d02717ce3b92368c4d3286a4f3ca47852526911b060b58e8882ff05fca9383f08303081c189417f82fe0e040bf805f03e2015c09c94c7030249540cd948529ba0bec425808f0f6a2eec33d45738ae64afc36942298052027443d417f809617a411486d10d8223c45008c6702fe0eca368cba10ed61b42114c04b0bd21b8c2a7805b007208a2371d2550096016c01c85e905f62a0c24985bf12f2470ca5a86e295070e3c463820516462932540c2fb28be2b2253bc6590361212ea4d884a91f723ec4b84a4b8912292c2234a758ed64a8a463c83f118d29ce84683c520e9231e46395f10a3254ea538ca4d05f529b62659348861f205418782a70645299e2a483790b1d29860a0814319fd294638987191539292e5d7849286270c4c131423389a208ca524c19726c108ce3b58232948f065c039c157250e01ca521d04f08ae40a251dcb51158e2ce2463c83f2be2231cadb82628417082c5164939860e0e465df893905f50aa61c882a8861f05dc18782d2925728ec07b892b019a0b4a154c8c704c605f4154831293d7298c533932313c923f626484bd13d523ee5458a7711fa2a0236cc8fb0db230d204ec099013912464a38490947f1d046174491874e124251dc01527511646a5d8590947324b439146e39352299459c8b0b16a2316c3714a2d92560b4a324c6eb0c91289609e8dc8940f187c48249fb8a72151429d914692af133c1d746ab92ae1aaa4edd21923d1255e632895708d6276a4abcc6512ae44fa47fc74113f51aae35588ff228611348d749fb8e8e1d2c34e49f982b24a1ca2249f38062346a3a6c7470e961d3434e49db88aa44ba4ecc5650a6126764ce808493a701346a549cda146116486449c5890a310a16dcac505b62b0a4e0c5cd244233824b4d4710f851e0e34495588ee325a44e984f113b11b5602695028b7736b422d8cfe83a701340e94319863216ea03bc5a300ed1b2e3c18e3b0ee2393213ac27514c514ce5d695d6836f1b2c29885330da901de2a08077036d12862a693b487cb150458091ce809f013c1f2433189420cc24caca3116c64a123fbc2ef0fee06d24a1d4b506b116ee2dd86f8923b2c346b74569abe215a248bc3b32b865342485c1ab15b9181e3a894bb0c0d226ea5d85308cc31a4c1684569aab60eb4a57856905a109ae302809f04d5196e34982cc8af306342bc414982420522287c6610a1e196a30ec61d1136522a482c18f1329193635e86b1125e577c5f443318c9a2dc41988b8e90ef471443b8463182521de8e28c1518491f3e7328e9708a63a8239ad07720e60eec840450d9cba0efc72843638a56245a1a0d54707864742139c13f04e50b26ae394890a19090e1b183410482090c78d418385920c3c0c146bb95d20cdc52c4697818e00bc640464d894229d21dac605076918d631a90488b271844830457d8c2238b21b3c2bf010904161b38acd02090de628c92bc86731aec538846f0f9d0c5e3b589da85f31cd457242c38eb60b0a16bc2d715fe282a16bc4bd0992281a163c54f0b5a1c4c2f541cf849a250c12840fd9c3a114c7124091aa2e0acc18b824e80ff02142be957280bf0184a63818100fe00ec02f8061012201fc01d930101fa2732069cb7329122712048c2c701a601fc82381cf00c21e8ca638c5d06fe00ec5ef87f31876)) (q (ReplayFast.packedGroup 6 0x2e7435286a31ee1226e01c95528ec751fc0fc43678dae0d9a2e9c15913362952293c7630a961c4c2e986230a4e226a0b4c293083a05a2471c1212535220608c933b13150dc6408837090db4bd443680df12e921960fa930e90b320343d3811b820212fc08d427f810e17c413f84c6906f15a4ad0475d85ce281a0b4c18d09921d74173816925c11f66044922f106e1e4a0b2c67f0dbe108c9c2885910b6219444081650fb1181e23c935c8b6b16d430348cd8ff20bb23dcc24728910c863b08c630bae0c822afc54514ed12d62388ca48877429c5f38f0c886f12fc95843eba85a521404794dd29e2000c02f805500ae4bd4466802925ea1ee4a42808f0f4653741fc95db0abe0fac25a843b11c50faea42808f29ba531c0cd89fb07e2066c1f58505086e134a4fdc5090e7e243a4fac00307f127a602b89868ce31d0c33849df885e2a3428387472ad9276608c8d3093ab12fc54349bd970a2d945c189bd143a28624e6c7650bca28e24e4d2eb05f5266e4e491d91335272672c8d7f027e443249ecadb082e2b522c9c6170b2507460e891928e3b154401542638e3a1c5c49e42338466098a4e2cf55234a09046db49bb899626e24c6c613053125ee30b8ac08633192c18c875092eb013497a89fc92d715640e0486d809a25aa230c6c32b75112e225846123210576026815c88a311444364973952a4cda4b7d017202a0ee480d46798dae2f1433c469b84761a6c08e496d8aca0eca4b5d57f15e9259e8548c6f1c8d255e361859692871464ade467d833219f2163c7470e7e0b1a32bc5370cad1bf629d85370a6a3dca045c08b1dde14d4776461f8aee187a32bc69f0cad182e30586fc91d71ccc31e46d3a04e23ac8224433804610cc3694909809a242249fc3d524aa250a2fbc1c3261d06660cc85f6927b175c34e43698232262c1b48750927301349e94931a082418c26b9054925716b44ec492996f618ba47dd4e71e2d126e2a7849a91db52644f448eb88ce388a473c45721491dde47389f50eed239e8248ee503da401a465c5e3005522861e09016825b008c096821890ef13b44b644eb8aba021207bc4eb0109032607b935d019120ce2f180ca8403030422b921083cb0794100482d8d862712411c4b710ed1e0e3b287228d9f326447346bb8d76208a2f9c4bf0be510d63b58782835b06b421a41bf83561b3a0d1c1a3037d1e660f18c5e88e705e4239471b8e3620ca263c41d0f310b7e1af84c6858b0b7c1624823872a208a35dc39510590df611781cb152d0aae7e582271ae9087e57c8a5915e62ba410f84f10555087e10f86ba86f70df41bd874327312276357959690c71eec0a1814119ed1bfe13486ff02f24a4a13ac70f04ea013435341af805e06ba428ca3d02ad049e0938156855b0ab44dd480b809a53ec56d48078946272a3ddce39213604fc6b040c9819212d23dac01f2a4609fca9646e382321bfc4c546cd823209944c544e18d9a1b8c64b432d89c22cb41968ad28f671d94645474d809a553a39ac1c32ab51b8e11e82251a791b3668d8ed304563c6a301c9cd21a5155e2ab80848bdb1d043a645dd82f6284a2aed12123721a8c35291a284b7096c894455796120b9c50644eb94c60b9c4f24413a9c62cfa207c40d1936103a119c23308de115474540cb819600ac2a8876b0a0613441cf42a98a760f720ebd101220a1a7c88441d1a33e1a7c8cd414f92e6411a065c2ff0bb200ac1f681d7003215440f882fb0d26032c154814f068a52b416992070076016c20081a5aa4a388c823903f1a9e03a4821414f8552091c19280cb005615442ec82fb0bd20fb410d85bf06a607dc18080190d2600ec02d839f2a12100402582a70a6207442ab8cb12b3e06940a789d0834b4124826903f1f72410c29d81a48553032c01581d705aa07dc0ac85e907da154401d805b073e10040258412819700ac2a882fb03e2032c123803b055225e2065c5e900560fb40eb85510b7e056401d81f700b60e7c12484010096032c2ae89d103a2053a106d119077e43ea0a7c4eb029e083420c8101168d15768828975010a15dc53444eb934e105c4d744138d4e23ec4bd841303a21b8c20c84ea8a5f275420b89c88827413438490468817108440543438a7604fc8b5431186220c8e01680331a350c466f2802f19fd0c3e3b28a38855b29844ba42959bca3d2c22e8f5484c708cc8c5845d1d1d08ce74a919108ae467a105cea1236e11748d341ffa03e0f2480c41d7805615441cf8483296a49ba0e2c1c5127d05fe281855d0a0905568c9919908aa4622015c02b026307dc02f402b80be4bac015817f0bd204c42978a2326d904c6098802b02fe17a4511854f03e21e8c49c41318056153c0f8817f0bd20064098921f077a1b1ca3e854f05f62efc49c86750d2654240bb817110c504c600c802b0a9e07c40bf85e9077a1b1c17d8bbf28fa24e49b683790d2605dc31f830f063e2282065c6d9040a25e2015d2eb04c6531c065831104c600ac123805703e205fc2f48353077a1b343d194c705f6075c4768323035a261a065c2630056015402b853903e205fc10d80cb25060d1404788cb077a07fc09886cd19520bea098c1370142076c224936917ce36346c883bf1b11032e131802b298e091c02b81f102fe17a41a980f128be0c8c98d802704661d2449882fa8057) (ReplayFast.packedGroup 6 0x4bbc3008411013210341d5926d0e5202a4291897900b6303401d802a81531804936840d0ada158462a405d8376082a014ce9500520c3c736402980ba00a2052d3e1241a089a014cd0b1be200ec757802903b60784a1b8e0280533a540148e891d5e37c429d83dd1c5d00a61f68eb11d563abc6f8829f1d5e3a543088df1048200bc01d89cf077e1cdc3df87c70f8639f428a85a30b3e16743e588470f1a2114448804b1c2a17341e481ab00ea1c0c7538029017202941cf8519279e4f4424a8e9f085a13b421440a58a2a144422484751d3e095c214842b07f6125427884d9083e26c404080a50152380c00482df03810c3e1e2805d1d5d0a7e0f58e2e80bb37c402f81f500ba39b47178e03017a1f1c40e8e9507860edc64f8ea71cfa307c35d405d9d2a0fac001805d07f6076c0fa81f71be238bc9878e031c9a01341878eb117360a7c0d8430f87da1b04685429f8f8622443df87eb1c5e01346f885bf0a82185400392390b96385474485150b360f8c5d593e50f220c0414f81668513133c4be421f9112222c32b418582b2281a0bad43f07e104be8168ca51dd5004e2c685830a92188c31296070b7e4bd400c850916b24bac0b78175025e134c2ed849b0512178c00985b1132a14c434e95e70dba2a141f6811d030a2ba45028af705ce087a0c2c0630671004e31186250a1205cc20892f5003215240b7858309d205c40ba858d2c0e04bc26985db030a15242d788150df2579400989dc851318942848175025e16342c192eb16b2178c311862525ea0064b0384d30bb615243148354830b175434e412f825e160c2f186250a1205cc31183b30822000c1f8412f830a04bc144960709961894284817502de4bac5ac858d0b06152431192f50032577c5b1830f0db240746c08085015626cc4d58955134a10e44b2412f8bc64bd400c858d0c4a14240ba812f0e8e12943259607099605cc0b792eb16b2160c2a486230cfa17540c286930b86579c92285f51426425c3878fff009a1e2c4ca928112711e2e027841121262014848464b90ae1e0a252d2eb16b2178ca3043b3ac0e132c312850902ea05cc0b792eb16b2152431192f5003216c429892450c96177c1aa84a5175650fc48b9332825f189428481750b06152431192f5003216b4298812f0f161894284862302e60fb42088002825f152497a80190b06189428481750c461d44b0384cb16b24b1c5a687310766370c09783f08e1f0d4c50986d921290ec60ac8a5485134bd4a5385e300be0ec48238cbf0c46189497a83830e1e0a2432581848e1f070c49c43b1a19a411c026862300be56c41c1870e80a7153c029856d0766129c1d893d703521afc2d685310c7e190c99f860514fd1216242806307a2315a3a2d50717cd142e3a2850a8fab120c031409594a2120c1cf8519032600e43d8942d0e821d1426987d5012a0322528c6d12871215e2a7852714a11ade2a495b50d6e163a197c32f08da119c82b432f9c4e117c7144327865e2d0c56f832716690cbe37d8ad1065e0cd459646c9871e4cca35bc6c90d6e215a546d095220a1a848844227805e089c9f4439397720e4a501c1870316280a179c76d05e6302a460d31711812a2e31b94769513536c1de48ff91fe12b22c3c6250a924bd400c921b2976161c2ca42a985523b42530c6110b99242636b93f085530fac1548fe31faa0f147ee47e78a965002154cfdd07d63f8c1548fe518760f247f042a99f6e34ec7ee83eb1fc651743df83c9077e211c7f08fd90552271c705849509463f7c22e93de860b11e494a42a9807a120c8f885191fba0efc7ec94db2b3a018a14cc03d09064c620eec54f060a565c35a88d282cf07740b38a6083bb059c84690850fce0a6483a803b03b90a660b3890883bb3c0414c8f8502ce42340f08bdf03f20aa484781dd139e357a0eed08502ce42345ef8f01053207e4154908f1ffa185c02680a11f0a15640f0853b0f7e1f0c3e087d70f961fa4448877903ca0a6c91d857f1f820dac83d8699035601d417d82fd1459059e0b383eb0072077483a854d258e09ce0018855265e006401c86d1059d07760b383eb007242141db932f20f1059e8428e3703ba11249d5907508ce059c8448c1f076e41e20eecffd05323e14780804d03ba09cc5f3907484e709cc1f5884284e73c0484290791ffa0edc83a82730a82423c14c8f851e020774842800307da0fec6af816b20f509ce7808ffd009a0a647c281dd1c6e00cc8e787c71abe09cc8454a878a82013466a80bc950300e48f7429985323ff484280ab1abd0a6602f87f3211a421414c87e7877e41e214cc1f10fe642347fe8a81211e184c0248f0103d614ec026856d076606cc9ea825305321f9c3e081b095033c047fe87f3211a07ac29d8a8120ea42146af83ed07ba41ea540c7f3121342341e290848fe707d402f42db85b6242202ec05d0fe529ce90780e485530aa4a538a6194c24232154d08514e6357c1f6907b07d642347fe805f03b60aa47804a73a10a0fac5394a7783e2017a530d085077e0f1483c884320e929664e787370f8214449fd4a23a40e2db2157d20719860aba0adc75118e24d4c0ad4a1b943202141738b38833f2b5c4d48b0b169e2d440cf8b2e942f07e402f4a0d83b6017a32cc5450cb206d23f0c6c70fc1281e08e86a714a927f61138fc893f7))) (q (q (ReplayFast.packedGroup 6 0xe7c8ff82fb07360d1c993805b00c2210c022804903f2188e0018dc3176914be311852e8f9f27544f7450b967226a45a88a1918a22c9a105c05d041600a422a8e96880b2cdc59f8b25080a2cea1a3c5e507ea17943b285530e421c9c3e791ff0dda0f441a788f3068e50fc28593328f9f47fc2f285530e4e1d9439086ed07a209341a7450ba64e210a11ec50b04791ede28595668727142c1c946b78a161ada3c5c50b10ad025e28580968ecf142c462415b8a16056a0eec50b03b9149e28585268b0f142c2c347518a1623fa2dac50b0b69098e28582628e8f142c4b641838a16060a18cc50b06311cee285892a8e6f142c42545918a1616420dbc50b036d1a3e285868e8937142c24d471d8a16224a1d9c50b076515ae285856a858f142c163471b8a161c6a387c50b0ecd1c0e285873a8d6b142c35a46f98a16336a028c50b00a1159628585648dbb142c63845ad8a1616b2367c50b267d1b06285949c8d77142caf346b18a16577a34ec50b13251a4e285949a8c9b142ca5d464b8a1624da317c50b125d18a62858750885f4dbc217952082a328f40a845a5941615dc504458989024b52286c18d01650ec6af186ce83e74cd42bf41818a161dac21a84cf03e5005600a818085970d1497b41638ffa058a152c2e71531081e228843a820b22d42bb95f48127024c64c8a6b03860414103867a8303008c0c041c5838a2342140c18d0501005e00b82a505950c6e17a883685b708ec35383b084ab1b6418d867c84731194233802883c3142c2a486bd0d6216142d68a9f0ad5007e12a8e5d1bbe007c72781e11cbe33e40018ef507f6386c12881db03ea08e44e78df50f7e1f5c4438aad279218a212ace55003e393c28683bf1086394200fc2550fe6007c12ace5d078a39520f2c7d70f96079200fc131003e39441db8e54803f37d470d8e3903c6377c05e87bf0f9618bc28681e11cbe03e402c85612ab6007c12a8e0905b6169432588c917562a1c72942db8b12162c3da401f9c36016471c82db0b16007a16dc5611c72169470d8059009a14340f0864b11020b6a325c1e104a118be6fa8253261e50a4a788e508a1b0d5428646299c122eac729450d9caa386c31492f503c2397c026861507d639741e48e59187600a40f08e5f1cb61c9c58241e183c2154472a83ed0c5e23d41cf84cb07d6271c286462f83c20fb472a94b3009610047288003077e3972316c3fb02d5160e47884cb121a013a0f0c1e10bc607843b78e1b02324bd4187806083c339547278e1b009a07841e183b71cb239446728c1f03b6160c6ef462987d60782312c03d28bd085628582148c47106420e8b94823704045a0811a88bb18dc22e80c1198d0c6e102831b02f223022fac9fb13c63c322edc8850f8a222c350846f0e0a143a2eac6a10051174e3e2888b1515171e9da851d1889170e23e84a084df09bc8de88ec8b5307dc77a45a783b63bd22d0c0950fa916763208c448b37128ca04458d87d6016a2c1ce4f1cb6395c2298be68ae70f0481d45698d8e0d9227dd4d701c50d7e1af8681288513be24a8c3e88af11c4277414188ae050409f8d8288af289488a41bb8f6e22f4ab1405d80ba06ec2378457235504f60a0813d1b9913be2a180bf0c7221a2270c77112e213bc4f04225844a1382054cdd9141a30ec0148e292882389427d8e2b026202a40178cf28153000c77a85450c6e0e7c22481b50c4e1f14382888b1c5a19741f680130d3202a42c744fb987600a42a294411c4a18dc1cf8e29089233cc01781b50c4e1efc3e287050e12211c4458e2d1c3619741f684fb1c4215a463b8e168ad337cc2ac85450c6e00ec2b48e2d07da3884a2a85a91c0a00841868cef048e238402d45698e0a273c12087c311222984711453f8a7e510227dc6a114ee3862275c7c511161f1c019863717262a2a274c4ef11c510ce00b8432894f1dbc8fe44a58996277a010d2f500410e46a3e83908937152c32641bd87d606f206ac5c70ae5024606a8090821f043c8ed442d81ea2142027c561009d107e41187ce8767152c48543ab899623d21aad2f506aa09421d3c56926a90d560108248861f18bc009862c85bf0d145db4215918a0852155c9bb24a509be0c381890316256211ec5e5153a52ec190422b8dae13aa0ecc04d0ba50086a94802081f7129c1c740c59dca01ce6529026804313ec02f8057298e091c03985b300421cc4a2f85a7043100861f580c5142e06e402a80570f46091c1f380730b6600842f380fb02f61fc411540fb810a284c0ba89e514be03ec5344021804203141f58a170ed60762062c71d00560e7c49a80c50b66017c02a824700ae531c115831f0fe22722115c05f0356086401189e883270ab41378a5482eb218c3dd8d6d027a391a039c3d1260a064c2d980730f72154411588b90fba05d2115ccd724f5008611580c5004108ae2a7932728920fac115812d987623d2010c54f025a06fc01093270ed64db2096d5290a4a32e402f854f264e16cca248057035604b44c3422b8056285a112c22511f60f1411542258556539c112823d078a350a155cfcf078a0aaa115cd231dae08ac7e7429f93fa3c4212bd5f103f1089e2d093c92ba2221c20e922883c3393c1e28e5c81733c245f390a28133180493687290132202c300840d0ac20e9c1d5876f12510266300840d0ac2) (ReplayFast.packedGroup 6 0x4f8c05d44e39086023ca4244e196d2273a26ccd6d1ad235cc1d48d108897139460884e28823164c82f4309a086413477283a91c45041e42f84fc81c71dc427084f310ed03862ca80130b1d029e00c803b0da20c22051c44b2316113c8cf409d8a7a143c32e87050c6e462a027c40d0822013c083809c810315344cb92970b1d019eb038cd280630fe4ac38db7005e27148d1945b234a4e043e3878d0f7e1f2c665919f01c200ec0538029027e233c04080a101460024033805b006201244b58fa8814f13248cc80a7012b025403140e19b6e467c4e2802f2346561ca2d87c70f3e1e340718029027e020400680e081c727148d28db7233e561c01791a328b6184c3e188910b9a4e0431583f901c6130c2799199012a27b2071d587014e46948d1861301c5029e8d184490906029c2ae43098a9a3bd40018013013a2ed2071c62b1481029e82691a50c2636dc4e7804d05aa00bc05391990782455c025805f03e23ea42ac81eb0992038c014811b91ea4d8a071cdb7234a273c3e3904d009a00bc8cf878d0f3e04fc27d40a78f8622443e3878d0f3e1efc423848308ea2604014919101820134665919f046604fc4678ba50852038c05180a709b2046a0f9c11f02da200418441eb83d614ec0f944a78182129a2d3c02d027e129a1e1ce4119ee0f0c71d85a70e5e38622d3c5a71c960f0c71d8ef50006377470c81db07f602ac30a9605139d0f0e70c804d072a0f0c1db81db00b238f2314c7190c51169e2d38e491c32017c0ed862d1c760f1472045a79c32169c026805f03b60f0c72045a78b4e18b21e1ce3b07860f141db8e451c9238f42b08c1f0e1a37744e58be68c5b0fb47208cf71c7e1cbc001862d1bb91cbe506872f1c9239041df88431c791cbe72480a10e5e392c0108cf71c0e29746ee472f9c820f247228c3b005233dc723872f112e1f244e78ddc8e1b1f9c009870c900b018c01447f3809a2b6a3ebc5e30fad1fc680f88a120351f8e8ce8707233d1f7e080956a8fb304040c684188faf004c315441988321f620fecb3f03fa287a3c2c8f113a11e0622a94628efb185c30a8dce8e7b07a49d0472f809a28da0c2c35903091b96302954480fb02843a9807c8d77122435d8a4a8d37004c4e14463865e3874231902a8c4f150405d870512d10ea601983a8870b0e14a6544a7999e1e149e543a981761f1c3cf87bf108e189c1d484f1242d004e00984a713e903c601c9363012e03c2187c76f061d182e98080130bc330ec1fc45b192f208143a6459b834a0fe22ccc13f1c45164697a80191265149e129891f12750a0638987190a4e1642018c0310501046e018811a86bf00c41af45878062510a0ddc0310375059601881648a5b00c4305452180624e9a0b6c03102d91406018878089ff00c439e44fd8062220a27bc04d26ad137e6528ee4808f011c9b144a582521a6a07eca4301fa413a0e4c1c9145911fe6d986131b6910c62a586b10a6110be23b859a86eb013463d436f8a9e1c642eb85650a610cf62528741067904de1f5884e806310bc409836f006213f427f84310a42137c09b8c790e3e11fc2cc8375193e205c42384250c6649d424ec8f118cd04de26f872f06de14b427e8143026d11fe23f86410939137e397836f08a60dd4217881308f3112461e4431a5fe0dba217c52d06de13f4397846d027e04de09b84f686df14b401887df186e204c9d9803109fa112423d872f29020dd21b0c87309ed0cf639f842e83df077c652413790e2206c3eb40318a5a00c41b785210e5e16641208137102611bc09f833d284d04de09b83750e0a1b9459587de826f328c397403188f21f7c26f88130a0213f40f7852d00d60f5c41a878f06de150c3f9845900620d841ba87e3009a4f2c09b8a8086c307bc23c836f0a5a1f7c1b0854308ca1fca0f7c1ef0861137e23c81ef06de14b421887df0a8611c43f9447983de0dbc2a8852d0bc210c20f7c1ef06de14b423c83ed0fbd11e623c877d0e5e235440f87c90b3251743f144798b6213f43f88bcb2c0e004c3f1872f0b0e013446a846b102e206c4238871109213dc1ba813f09be204c23c8af28fe31bec39786e589fa2354235881883df0dbc0f7852d07da10c42a885e189fa0e7c2248ba70e5e20c44268871109213dc1ba813f08fa204a0f7c7e30fe2232c3ef85e103de1df42a488050bc6076c0f18cc10dc907be3f887df119617843f181ef100b086c5f385988fe72e9c91594be8fe30dbc3ef846b0e5d1f76267876b18651f5e64f85988f2b21ac27b478b8a1a1e5408b475380d201ac154472196722cbc1958b548d3b1a849f5868c875f01441d6869d025249c2028c051075d188e1f5957a8b071c7c07a878a8a1319ac9d944b3800601240fc4217a43e085a0d2c1a50eca30ec281420b8232099c4c5405d84160174a7980288763071c1d8440f9a4e04fc7b64347aaaa07e215dc4b3120d06961a3839f0fae4c9c3b288f10576140c23a84830a12210c3b285e9264e006445985df07da47fc207858306d206922c1d327003222cc1a38749125a15bc0e5805e8a131d9428481730a060fb41a385830c450aee99380190fae0e6c51487650e421bb41a382bb29121ba403081cb0ea604c499394890eca0d1c00c82bb145201840e588430add1d4e3a982cd00461b023ebc7d711e20d1c1cf47d7868e)) (q (ReplayFast.packedGroup 6 0x111c3b494330b62352a021c54b01c100d602f80018002053c82693b30069000677281db0002412429d80dd1c46053c826803508f6410c8238449021245aa000c14f209a00d42a980dd1c46010c82280bf200e045407381db002600ec00193ab07d607d49c584491dca00647be90430002030432193b9128e150403b804e81cf3bd401a40bf8b5200d606e8e23008641141388035022a017c0fb9006806b3b940a7904d04e2152c06e8e23204e00d402186d3208a06f480381b90f3a039c62680bf20863fec916820f05fa03e425582d1013307d404c41bd826209c20dcc7c5180e076c04c83cc829f28340a780dd0382388a0a7c043208a053c2d490490d3e017c06e8e231dca02142a28043208a11a40ed82f501761f14275888b20864ec45bf414f80763b942a280dd1c4600cc021904508d2194480383670d46045477a854d05ba21bc00981f5037a06e206ec043208a037482482a1029e1a7c18a414f8542053c7fd803d01ba010c82286350096138c0d6414f85420374506814f1dca412418a853b276222c43e493dd005e353a150c0dd04e3010c138414f81ba010c1388043208a11e4821844f062903760219045029e410c1508449089a0372150c1310086581c1d2854b0612409c77282a119490e967728309204e053c8218043208a413431b8131200e1a8c6474273986e09ca184c309062b30dc826430980861944139c54d007a0fac139414f8b86010c1f5814e8543076c66083cc829f213c10740dd8942409a062c7bf0f8a211c445845c80ef0fb482540738d861c340d283148087283402180c50086409c03983b51c461124238904d0d8e134c03983b51c4604c4021902708b6410c251892080870ed461d814f00e628341da8e231dca30ec82680bb0f8622443df87cb104204c4824853b006629dc7be855901ba510423a853f0aa240d4825804317da50a415a837f05421a642698495074a15dc03b92390805037650683b518760c22039c3b500e630ec06e8ef52756076c224847506130c2482340dd80e630ec8268ee50a8a0ed471190072092221435087c511162a2c82194410aa2412c2ed904680e70ed4711902701ba01ca1dac039076a0fac1db904d0b42409c1f384590c0e410a1f3cee500be168481381db19490ede242858900e6409a1dac03900b64fb42248483204e017c0ed84de80e73b942a383950eee01cc50b804912424d8c2b695f12a3202846a794c711b61edc7dc802106fe1d12039c77700e6388a150c77f0f8a222c9d88a8b037107068138471018906e65bf904281bb037402f90272086116c0ed80c481bb0374305847708c103765068ee5204e12d4826407381ba3b948139049078e4114039845b20864f4449040dd924215b450b40019ff60adc0dc82d5017e076c0fc8ee5006632048268001275630ec23d9045208618ec92e8c4c80030adc05f80dd204e301c3df87c70f961fac3cf8bed0c760a8481a90430a26307c0e090450da6045400043718e2618a218cc54901c10b3600393f7092e0f24855428d80c64bc4a8183c2840f0cb400f41f38cea57a4014413787ce2fd42c087b4817b25fc264828c804b1004a594007800e009485340998d363302003d0cb000e125a012c8f52196001c86e83bf108642d2003d0cb07d6006400390a727563bd4001803b03b6004c8058f0d009a00941f690df1ad6436c2a08615015600bc1f2936921c204fc61b83c2804b013c04c80810bfa01b437a4007a0160fac00390df2c0e09847c8805f03b63c3405e87bf0f9600940f9800721be581c865805f03b63c34026839507d600641db90b50ac203e4a78804b2bb62a5c21d813721c21bd429994ed087a0f0c01c8228826f190409b8206804b3e44129930f285253c485a4007804a001c0fa96071981001e8658615072a0fac00c80251f223c345718007150e158407c94f100b23f1486080e1080e4c3c00993e514621bc4367876d12f1013e0278080850b259c63788e684d7158c07041818d1206020f9c383131505b61ff949505262f1a09dc13b0ef6167c0f94123899e4e3a084c5991a9d0346291851b01c1024e3ff8b3f06b61cd45ab81c3143e063c08080d114d2024c4d7810915b64c3c0918a6b169607ec10280891662237c08f81f302da1cac1b84109943e1cd45ab87ff167e01340849323010904260688a69012626bc03c8a1f0e6a2d5c3458aab0c0a17cc5a5409381a229a439a8b570ffe2cfc0e18b5f14d6024c2fb874b02322b6c5a58109059a0ccc1da943d0746405a068c623143e1cd45ab87ff167e0a1456d874d01a2040425f8911066a0d32068c7ff050a1d344d7873516ae287c0808b3f031e070c20983d1010a1a2c6018c3101a212fc20c8b4b0ed6181413595f706321bdc360428582460a121a6c3d116c10a163ff8b3f143e063c39a8b57069a024c5358b61135e0814598832b10b222b2091c9af0bee2d2c04487ff167e0644535820516621cd45ab81fb038618b41e88b610656104c14280850246300c6188b5b240e03444ed462d935e17dc5a580890ffe2cfc0c88a6b040a2cc439a8b5703f6070c53488df023e0a1659f835b143e104c080808502da300c4008284812718c4049427b84f657022e6c0a1009a202c02f8adb13fe1ffc50e8ace8b2b19340704593aaba2b2a2c7c8fd0f9d13f6268939289f7) (q (ReplayFast.packedGroup 6 0xb8443d42d7899652d20aac4e90e660b5a051c0a302a90c564bc803486132cfc1958b3085fb34846e68d051b7607b403b42f380c60ffc00f89a513060ccc4b2405d8d56513402e42dd8e36011a150c6a11ea9075e53a81d6817f0a8405f42db88aa0ea216bc4bb0fbd0b4625f87d885930fac44d40978a52025a160c4750b8d01ce24080728047013439e40178046005a152c18f05490ab601d858c854354a44ba4027804e10ca143d26b19110a0e265833c84eb28a4164427194da124a0b2c4ed02c9098e307852c824f049c3984261aa5221b212fc5e504c5097607a89cc812f1464248401d80be006c9b1804903f2017c00d926f07a24d8c024801d012e011436882490b66017c4a686ad148d00760fc80130d6d006e127936300360074a5e8b4d0892025c46583d10032065c5ac92692532192c3a68327094a1a42127c483129508ee6f281ed1d2108b61b195b5122908361068ea91cd2114c74d420da26611b455a420b8d620e720ffc6db2a0907ae02685cd1305079e995833726b2097203dd42300f5078e2a28541234907663e68d8e83af23c403141d38ed613d20e0c17d04bd06f62ac81ea83272cf45a184db14c505fe009806082eb05d401b802f1b1905d64f98f24829f4a8c031414187c2105209cc585093504ce4bd8410823719f41ac800082171acc35f856a80f702843a9807a82134bc440240bf809a2544504408186f2010a036c10b15ad011e5b392c4800302fc000848702b2007c61d819300060204128823b021229540a083c9029d00060c98003017e0004241806d108611f40408061008e076c25782510c5605d2036c0010fde02fa000c06d000223d2036c00100da0b540c98003010202fc224803b01ea49a43158973023652d409c8e6b0f0a07c4281921f108609bc0bf87410e5a04cc4a988d9133104e60c980030002070208dc01f12e63c6c884910503ae00d4019804d03d6144c9db400180da064c001808128a2017c08d94b310860114934800104a2074a099cb8b145e0b045be411b8326017c05f800301024bd426584d1286a25cc000804d04a22c0c57e8a0911b249a4575406d8326000c03680cf868e0182036c139032601b405f84cb286a134423a84831876000c04087b10e7e033c0ac92f5003e445ca6384e7287e08b41278a5516061eec0a086a10419033e00f91091af60ab488390ff22061c1429e8d5280db147c04080bf00da121c39381930006145c23e803b01ea046c00d804b0092033c57785ff15722afc55d83a321f643e438290f48237046c03640cf832612ca036c03b00da012c099406d80be02fc22480810326000c073847b03b601b400f91111e3a442c4cd903922d501b605f81590102064c00180e70aa611ec0de801f0b1e050400f806d02b2163c09f80ce837b03d425681bd0ea107060ff901a837b4d0c5df4193a9ba03d405f819300761344241805f01021b4442182cf2666040c12882da8373150452c419391ea03d401d86d1108629e41674175847625cc57e8175222235fc886911317ee3c720bac4bf141104e61fa8081827202041f6803b08020d5402d41398102178c2f48551017e00ec001817511e24bac47a81510272012407a8a170722032a0bac0bf010211241f6821b090611d40c9835502e9064e00f91031af643f415690ff005a129a0bac081017e120c0ac84751876000c2ec85e307da154401d80f511e24bac22594b3019604e402486611426427484d909702ea424c7ff86170b5502062a880bf0102120c0c981b9034a512408ec14f023a24f20dcc193000602fc04084832b960464aa28287029d064e0408c3b0aa2064c2fc889c83270fb493688430819054647a94b2810303d405f960702a20fb42a8803b1dea000c027808103c221520a8d6070aa24bac1ea88f50a0a5124421817304161fc20a7c159032504de02680348213076480d40eb810a287c59f88d916ad039e28b8bfe817f00eca25823b01ce02fc01d944b27564bd400f80f500be25cc02a825115ea282406f815114a9039e01d93ab10860184a2589730c56000402680e68003407c141800081cf094456d40cfa21a0f0487a40bf80c6017c05f803b2aa502fe07a8949272d01de2e980ba80db01b46c18d611a2607b429d8077186e4ecc9c5801f089235f408a80ea80ef360c6b086a5096e2ffa036c69b019e01b4130825080db01dc03689c31a2635846a58d2b03c60fac3618bf50b0a361c2a28979017e094c98787bf29b61f2ca148d7680ef033c1288d131ac2352c69581e307d601dc18c8d870ac215146bb8085017e1efc3e58bed0f320ad409b406d80da35fa067c9c31a9607d400983eb0e9a160440540779386004c5b3806d1afe352c0268d13187620b46c08d75163e007a036c9c31a96013468981f500260fac6b084b700da01dc2a580e716ce19cc021858305ae0f4465b93430ac212b49aa80cf04e9039e08c801317ea16141d986cc80db270c12882490b66352c68981f500260fac07a80770bd2299c5fa8585120201b432093ab147635f42268d7481bb182c4ab400b8fd61f2c15b81e72906002c4b54077896e361c6b086a3010a1b5c69581df0a8a02fc3e2888b00ee19742248465275635d203bcd870c6e01dc6be40bf93a606c203bc6d707d61bd46c380f50c6618e46ac922d240e0364345955b05e6) (ReplayFast.packedGroup 6 0x222c0bc9177218646043508a8a82f30b6c0bc9149077e45ba0ccc0292306461c1a1917a830b3cfc79783bf1e8d01ee2a8839f0892510412783ed108600b601080a1005a09e4154402d9bc63d147a0802d027e030403d418381963a420bcd1871d0e0b6c8bc4169819a06b43b38312829f07b45f3414d94c6279416c8a5e825f14ac31f8643299d0376a3e8bbf01b904a628185050e822c72093c95f0c5d038633986d90c7e0c7a040c6c50102152c070837912862abc00d80730eca49549a0850705f605c49c481a50915020636282dd0d8a152c00982ff06ee0f34040411d850a0f0a06ec65b142501ce06e804700e60fe2087c5ef249e186a086c2770069042606085a681df0a1c1c140ed80c62f1c1e140cb9ea2468c8c682db2335025e00995cc8037006c5ac801b0bc6006c2ef809700be006c00995cd13b20c3a04bc01b00be004c97a85510ede0c3c2db811925d6140c42082350309023e65c874e80e31b64000406d8342069c77c406184722faa015cde519fe3a4452e8e0c8037006c030819b264e49ac010805f0f621d0439f87430056154402b83eb03e20e7c3d19485298e0eac39b856f00da17641aa847306a501b600d802b033614142a887b10e860fb4936884100c24c9c935802106b20472015c01b03361414993802b0d6e56d4a6e94c70df208ba030c05f0f6252d439f885300ae093c30394dd290a531c047890e8037006c02f854f00c200ac2f492eb0ad2147c282850328fa0bec0b887411591018603081a50bae47fc00d805f0a9e00641ea938d0d8e05c403687e109a617b43d5406d858e017c02380190cce0dbc0f5406183ba006e00d8551073e006c0d292eb1066018400d81a525d620cc1ac801b034a4bac419867d000101860cb94b50906042200dc02b003647fc04b92550d6e01c402f82f709a61dcc951806100c601b42518178812f006c0388773029e01c402f801b143200ac8ff92550d6e0bc417b92cd00da013404b8a2b0069025e5e383ff2af228740424051864a1014391401b80e201441e8802b00be07dc031801b00320f5425b82fb0da2318c64680970672262428540978eca192438e844106d2523c698405180360bec28f801b05f600acada84cf0d6e4f3c0f5401b80e200ac02f85bf05ea006c0288097024e032c44d81588197018c179806d003e01345e3949512c6293c5198169172d025e028801b01da12dc065810d00be0bd4038802b05aa16fc3b283d10bca0ea43d9872300c60bcc0e593890dda101400f82ab0dc62f1ca4a8339051e293c297861f172d014600d80cb0d2a017c17a802b00321c0c02887650e2e097c1b48d3080a300ac065810d00e20d441ac819726e6226c636401b81da032c086805f05ea00ac00c80ef012e088400d810f06a20d640cb927300a24dca00dc0cb01da0064015805f05ea03bc04b810d0d2a01c412e8363024e07c400d86d1243e2b24987801f05664a643ed822525e1049e33e9299064d043e086869507a217942eb871704be0d3c2988605054e191432740ef8a921adc1d28b670eca0aea04bc5250396025a076c0cb021a1a5402f82f500e200ac9aa9213074a03b4a4789b9159103b61ea95b51511032e02f82f500e200ac269893f00e2017c17a84b909a600ac09883d5296a01b40cc89f080e300ac00c92eb11e2032cada8363024e043c49f82fb06a20d641f884cb060a04a40cb92a301da03bc9ca870f0e7e1d0c167890f287e01c40c1831c824f00ac47880cb06c6043c00c926f11e24bac02f8197254603bc216812705f61d044fc81c8821f23c401580cb2b6a0c641b184930996043ca4783ad0441043e3688270819747fc065810f0e060c9422483d100be076c0d28213243e515c3ed830d14e203c43a68085025e03ac0a689ea8427043c38b91ff01961d9400c82fb116617941e8834f034a1c0c9c6816f0ace0a9c39d81ea821f11248ff80cb07a21e0c51f86af034a179412e86e70dda16bc02f81db076210144c582131dbe40540878be6881b0b6c6d6440980961d1a202c32d0dda19f20f9c6fb03e508de37486e7120208da200c06307fe0f0a197c41b245d010e21886bd008504260a9891302b101b6036810883c30cbc231902c82f301344914047802605e402386bd0d86140a0bcc0130b0617a438f80f503c101461f8807102e605e420480510946243a1ded3011551079e09081e6844308bc1de8401266601841104401880a07ae1de9333080617e402f806103d607c449095af0daa279a0f5c3bd2666100c2fc95af03d6285a1dec92108020ef2202c7d700bd100602f8401061d100e030822f131624821dec3bd124201841178978877b017c030822f077a12dc20181f1038624844f38a1312ba1f4c14984350809100e02f8061045e24840fc84030e99018603089b713cd0186117806105ee07aa200c7d7023107ae0f58920845f2484975942d03d608bc50989e6845f017c1c1805713ce2484a4281f92862023c0e5822f07f22a5c36a41eb880254a40f5440380560fe20f5c3f9080600ac04281eb0e99100e2db840180be040c187899f24d60fe4015815c87cf14ac1538218879b1c542ca43b78182135c667879481e31b4407843b59eaa00c401a43b38c261fca1c8c04d15da164c1b68390875303d451c43a58ac20c621c8c5f119050d1e2fb8a12867b))))) (q (q (q (ReplayFast.packedGroup 6 0x30dc020c0410ab901b625b851f010901062a6826a8013002425b88f501e1002e04180348013008c004800b016a285a005c00b186e4662005c0b5003612141da40098046283400485a11656006c7a69197231219448c980a3044500263288023016a002414c822a801319440118a0d016a2cac1158483001201b48408f8320d63be46ad907d0a6e1a842ac802f071618dc32c869d036a1efca2687bd0b82420a004c651016a08ac2418b2b064a069c31c800b18e63e347848d67219e43242ac8545005e0e2c06381b519021efc3e18841289a0af43f587bd1122146c8688ba30b4609041808fc30346002402090cd027606ba005c651016a08ac595815d0d4204640428c0301d234b4017800a82bb3d447d28db3231a0adc34b4119816a1a840428c031d7603a615b81f91545033630980348017120ca268545036a1efc3f587cb00163e9415b8cc917da46341609152801718e42a281b50f7e1a8400586591f4e1c147d140b587d603c2037c23b0785008e01a806f0046016204dc0390359008e04d806f00462194a78409b816a00d404d802300de01640098978816b26dc06690a303ee008e01192ef225201bc01a80b501d22e3400d88c7071e016437281f9003615dc0c0808481d302fc01180b500de44a46c688c7071e03340ed8253006a428c39a8f25052e0db487682472256289c0dc40cd80de016401a40b581d2033405a81f1070502d6066836b006a02d45c6912b03b644a47cc81191fae05742dc83f282bb0944011411990fa07943f240b58036428c06681db225201bc01a8f2503f24f544d882b5036603a41b580b502323634a2e88cd0f89046600d8699261a096a05ac01b00de07e49ea8023136206ccaf881cb01360064656824906f6487c1f3839d0169033604d803504ee28345548179171901be02f80230fae033403780e981360c52066c9b7214607dc110406f80de02fe00d83f880df3c9401a90a303d205d4129911b009a088402f806f239e1efc3e5942903ea3e62037c5410a8a01ba04dc3eb29ba0884af8805b07f1008e01a804d02ba295404d80e92256006c85191290046046456d80bf2a5205f45018577072102fe08c8023017e026c01a80e92256006c8519129003a449c35280cc823300d402f8119061d033692a8bb0804702fc04d8035004607ac01c8049035204642b689b129b608a40668a7f2a524d8a05fc035009a057452a809b01d244ac00d8023023239840be81852b5e02fc06f8d35224e07ac4d884cd04c226220c2c04d2256006ca8190a282fb026c074912b02f3006c1c1415d96b200d40ae8169805a1d320aec3d1013603a4895801b00be06545cf88d3016b096c042409b80be07d4011406fa25a011c8954023806a017c08c815d02f20994134817302fa026c03781f7261e094c1f580191e4a3e640ed8035214653c488d94290fa21f2c3f687bf0046398401c8169016a41cc664912482f300d402f815d00260fac405415d80be03a4895813d803607e2074c5bf006a44a431583b2819f18446ab407b8a0614143a0898480e3006c126406b86a601c202dc01b142d00fe4d88220805b4bd4a94815c800b0fb42a8801b049e0e7ca208449005a01ec002806b027a00bc0748545007e0f0c0da87bf110e211c02d8e9b1d223aa431b84d7084a0f5c24a83fd02f239e202dc545036a1f043bc87c511161efc4438bd10d42145428986370afe0f6420b8e8a807f04f4074824f0aa251041cf8449005a0fb403d800500d60e2401d801b01761efc3e387c50f82221c3cf878d11161de401f805b06060284067405b8a8a46b48c590d717a21a8428a85130afe105c1ec403f81761f1444587bf005e068400d863705b603043ba803f00b6028401082791f8e2f447fa40e9849e1544a20839f089200b41f6807b000a00a40c2919f01d246420c2c24f0aa251041cf8449005a0fb403d8005027a0614ad1853b07ba24c20c2c24f00520fb42a8839f00f61124a20801b030a46bc86c91b1027e22141b087c6830b093c014806b07da15441cf807b0892006c0c291bf21c622143df8887108e0f6c28a8ba4830b093c0748028827b00b4127855128820e7c22483ed00f6001409e8f6d00523d7c20783b6827b01ac1f68551073e01ec2249441049e04f46f58de51bce37b431b84d7030a20c44268425092a05e41df8de0830b093c6f585512882379c26b8de507ae4f341fe8dd71bc20084421413d87da15441cf807b0892510400d813d1ed23c3c7a78f590d4214dc31b80c11516229c42383bf08523cdc24a8179938e210a09ec0e90aa251041f6839f00f63d6c7a583bf1e66210c26589c6800b006c0028d231a2233b424c8d211a4e347429b8a8b0c6e0e12002c01b000a37340148d731b7e374426b80c10a76221490887bf027a221c4238001279a31dc6a38167004216cc123830d042d001600d854502f2341c1e18d051a021a8431b84d70f02229c45888470f9210ac002877e82f3151400d84d902f2372435082fc82f302ec3e087790f8a222c3df88870aa20b6c6d68dbd0d422f4428786fb0e12194c0008609082e1ee49f08d3e80f7000c1f58024805b1544a20824f07da00b46d58da91a32369416d8cfc805b15441cf84492882093c1f6801b00f600b40bc8025000505e60c2819902f239bc73f83bf1d0d05e62a280bb0f8a) (ReplayFast.packedGroup 6 0x2401a8a17005a31fc9b185ba816b00246db80b51386076c68d8ca508d636c205ac0b500be00241ca81751a36006c6d981f1006a0dfc696847f037902d66d980811b5e359c68d8037801236dc2a180370d1a0eec3e387c51b2e207444580b527a21494622921d19fd02d66db8009072a36b461594628103002405a8db7018a359c040800e818b002468d8035009a07a42628be6816b346c0048465014b0dd401a400f878e36ca004cd8d018a36bc0048cff001e04546b385a9014a02d46d9400f818a36bc0078db71b1a033434f86a31b6616a46b340cd819a36d40048cff001e36dc5068d1b017603146d784690f8a222c28787051b6103360048cff018a36bc0078db7141a346c05d87c70f3e11a4a39800d01ca1f1444587bf110e15146c683230b7e006c6b386a30fee143c32e818b0eb20cdc28a83ed02960f6c6d1400f9b1a002467f8d1b019a03540078449275503366d98d8d019a03166c68c3b1a3636dc5068d8d0a8a03a46d680f3258e33fc05d80db018903a66db80f101d103ce6db80e981d236ca078cd8d08ea4eaa074cd8d01d200ec6da40e981d228340048cff01761f144458db10e0a13ec28785150aee189a074c00919fe11bc6d840db941a363423a840d1b6103560608dad27163632007cd8d141a003c61d8daf022a359c04080d4801f04dc00740d59b66363461d80cd9b5e029405ac3c11b2d0296421802d0069028e0c5832906e5025e03b862a811b013c2eb822101071c7c07a87130e32011c3268a9f050101de03b960700be004c01d822080fb04fc2378a73017501de02f801300ee006c12b4077812e017a01dc05f03b6020a012c6dd0a3d00160d2800500360e0c3b785e32546046a002c05b00320fb400280252a49001600d804f0aa22834002822b00762154001405b809e23d45068004809f252c240804f008e019a027c94b0902013c00d839b0ec639aa027c551073e120447a403b87da4eac001803b009d00f6747919f1e9e462c018c54500ed00b6a94802d06aa50b4016805f00ae0fac03e9431014600c402d83ed011a08bc1f1803d27a900c6051807d0062017c081802d24d60fe41f5805f28621e8c97a81f9049a057c9f285bd0cf60d1418694e501da0e640bd93d517b204d4a1f40a380be040c93683f5011b066c1f58a0d00b657c41108505010730ec002407d805a49ac3d1801b14ee0934032c01b00ca4f941fa4031941a00b4935800b0f460fac30b8615082e00c400d8a770efa0934041816b230a4f94032c30d05f60b4c3a087b0806300b400584170c2e0fac50680a1006247546b780211f923c4446d80a511320fb48624031805a002c20b926b0aae09f4a6e8b36805b49ac016402baab6110c601400b8146283400480230142086c01d83eb0016006c010855128960fb4015844900ca00c46d982791fd100c610d80a300460024005801b0aa20fb450683eb01420084015803b2896112403283110062516a032cd1b1e9e3cfc78481091e96510412c8f4c8063028c1f580090046002c01083ed0aa2006c188821b0f7e1f1c443878d00fa36c46d18d671a7a4f3426b8dad271651044848db680170fac0518a0d0012028410d800b1b6a3d4c8d08e93128204fc8ce400b87d6028c50680090142086c1fa808d001636c47a78a5d139e13847f387bf0f86003403285bd0fd61fa44488035131a20ac12985150f224f94151907e8017086c0518009141a008c1f580310016346c0508de5119e1e3c44b87870ef231641f5808d0a6a00ec97a92351552172c48d8ed300aa14447aa81ab176615fc61d89ed09923d32018c21b01460024506802307d602341fa83110142516c3e187e9016a00ac0d585bd00ea00d402f94c70f46184c4c6867b07ca094c018879101b502d610d80a30012283401183eb011a0c44a2d87c70f1a028446780cd07ca04b46db408d814236cc7a8919b011a3a42051c395017e0fac50b8a7d072a0882036c0a11e12359c86890bf04821e22034c3530db2007a01ec01b06f9004625c800680130024011803d141a30dc0088483289600040368023141a00240008011090630dc01e944b07ea090c05a80a3234a46747a988d702861f140d7880300d20cec7f5830104a24a12051c011090600f4a25824300024b1c0518f51018f00d431582510765028e61b803d0906512c05a92c7076a273c3e2888b0f8e21cc4e092f90a2a210428e92c7186e157c06380cd0145031e24192c7253e135406385772335031e0a184f8816b4b1c68d8db5138211fc01a4041a3ce0cba008cc37002209cc1154011808230dc00d8011089211f4000813100da02d47d48fa11f4e3e947cf869f0a7a18dc32b88a911561de44488035009a184c2e440b5986e006c008844908fa0004098803509ee0ed403680c70dfa02d47a69189042206c2063cf510146078c5d440b58ab21bf434f95311e96020c31b821f0afd028e8d1919b107a4632008c00103ae30dc250803d014600440d2931909724954a5a833101e62e6406a4011986e1284051801b0e4e074400884c309922912051c01b23323d348cb823f0e0e2704510803480db00443f14041a8a630dc02040098046002461b94530b420106051844908fa01040369199231218dc6d78035009a32cc7a640418d320102051cc370b42514c250822a80db01b434c84b728a6)) (q (ReplayFast.packedGroup 6 0x13f2050c0a1019a050202dc309069a295a02bc57d0069002e005805a8033006402b410d801604320bac00b2a49037600c80dc824f0064093416d801610020b5c019046d057e00c820a803b002c00e4139803204e20aec00b02d902f600580bc814f002c053415b801616c20a8c00b033d053e005826e8297006411e414780320e4a0a1c00b296504ee00c815a826b0064378413380320c82096c00b1379048600c8274823b00641c3411b8032318a08cc00b06d1044e00586d08223002c51d4109803206da071c00b01c5040e0058c2c81f7002c3e940f580321742079c00b07fd03c600c8a9681d3002c4a740e58032240206dc01912bd0356005897881a7002c4da40cf80162842066c019128d032600c8944818f002c4d440c58016268a061c00b1365030600589a4817f002c4d040b7801626aa05ac00b12a902b600589768153002c4c140a1803214c204bc00b1321022e00589a680eb002c4d7407180162592036c00b13590066005801880d7048497d87af028d019620584b080b7275c264895a80b31dac10193f902e60824336858b2ba5010e02181d880af17f430089f680ab002c421402f809600b6005936280430a54a028f4a8017002c00d83f90042002c00d83f48043008400580710b7a01d4016800b10a6017c010807100ea16f40f8835524d61e8c0178205285a0192017c05500be0084005807103e2006c9358219005e01aa016c05500be0084005807103e2006c1aa926b005a034c10c402fa9122dca016c02106aa0d143ea88f48017017c0ed80550042002c10d802d07d6015c02d80592022403c6a48edd2026184401783e52019016602b805b07d6285c02f81db00aa0084005821b005a028404580591dda343c7788eef0d421844036888d112a223c423878d0ef233642bf959f0792144c4d88ee9092a128c773842908aa3baa036c61112363baa02cc055005a0fac50b80210016016403683bf14fa40f2036c05900aa00b41f5808b00ae017c0ed80210016086c05086a103621f143e187c1111622443bc806d1aae4da4830813f0f0238b4595905280db18449de405980aa00b41f5808b00ae017c0ed80210436028483290671aaa4da41f487c50f86222c448905f25ba1c143bd8b2b0a2a51a4828405787d6015a02ac05507d604b402bca1714fa0fac1104055825a02fa010c0210036066c932806d005a066c02f92650f4601640ed83eb0142015428d8399042a015c1c0954314dd015e3d194c703361a4c02c8055073202dc28c88dd264e017c02b926b02364a8c53a8c6d0e8203242694055a5ea2b6c010802d006a016402f805500360fac1cf81510906025c4298a54812f120c0548133027e033c96e4021a85a008402cc3eb25ea537411794db264e56d41fc402180b200ec0cd926507060084a81806d92c20fd202cd327070652d408d4021a5ea017c1c1819b0042016456d85770aea49940ed802d25ea02842d28aed1596063c2f880971e12359c96885bf00da236c5d58fc2812f15dc20b92f315e1008602f81db033649941f592f50142433c7888d6f00422b6c20b88f5005e30ec01d90e721ca14f411388db218a2eac7e440219ade0a7c010891c80b330a401080c28003016400f800121e23c7c02f81db194a11b488a4059812e000402c4097805a407a040c1db0ab50166427822080873a8c09f88ee806f1b2ca04811c80272af422c84711d15003e97a817f012d0026004800f0d3636ca007c0090ae2025a004c01300120e5400780371ace006c6da80431b6600d406383b307e6002c12685b912a5010e01b81311acd00de01b83eb00b100de004804305aa36cc1e380371b5d01664db800f0026254c01a40379ace346c6d985cf006d010e6d880430436283468d8009072a2f9c22f846d08a636bc67f8dad00e616741104043816a04dc56d800f00120e5402180350032006c46487250459010e09b8adb0012346c00983eb1b660f1c2d2857b1b5e1b1c06a8be6801f01646d78009001e0ee46cb400f80b236bc004800f00b236bc129891f1a3600242b094f107d61ca430283e1008636dc23282311949016602f825300b2365c0ed80091a36151c1ca8175006a0134056405980b200241ca8013071e13342518a1918561b1c06a4059806a094c0048d1b0a8e0e540ba804d00b2365c04081db015b473c3df87cb285234b4004839503ea0882040c009072a165c110405980b201340048d1b0a8e0e540ba801303b6473c3df8847005a03ec1c784950952128c6d680db29ea02040fc804926c656b467f40819b5a00241ca807316ce36dc6158c3f187233fc8f08d5a802700240568081072a13246d7801313860884a2780cc815b00240408d1b01b6359c1748ca48027004c0048d1b0a8e0e540ba808101b6359c17481b50f861fa43df884705ce2f940398db301ca00d4024802d0da24d8c2bb8221085e33fc14d879b018a26c46d681110226021c0568495018245ac3c9842702421402072c01300e6036c50b40138012346c2a3839502ea020406d8d6705d206d43df87cb05c21a646db85cf0d46004c6d787a91a5a2fb46528d97183e30aa06dc01b016b00241ca83f8810302046d780b501b61b1c04240db826e02046d780b501aa359c68d800900e6053c6d940d5801201cc6d983bb018a365a066c00919fe11b46d840c58096) (ReplayFast.packedGroup 6 0x6941fb404594ca028c597403f8cd2049a01ec44903e500c6001838c805b01dc3814029831a1e2a011c5770585008600d82ca80331d540b240178aee12f4958400d82f2283400680210436005c000801b0032153c03983650cea112426580b9007e037200cc019001a005c01d8077004600d41a380d48047005c03b80230042005c01d80010036027c302930f124e1ca499982670d920fb463f82470996180c39090948033283400680170076000400d8019261e4ccc4d884cb05ca19d44ce90d2803301dc00b810c801b0064010801700361dac2ec85e703ae003407a402381aa00d200cc0170076000403b801b00e600c400c860502f20434011805312960882011c00100e604f2010c00100ee00842a7810b11a5008603b80010d6e0d8c00b803b0036008434c948f09a2133c0eb843f0051008603b80010d6e56d400b801b00460084110804b27a200b40224021807600042a8884118da0082011c07700021adc00b801b010a4bac011401780360e0c01e8001002e01cc002822109a2133c50093ce807b005c00083790cea132c0234017807601dc00b8a7500c200442a48bb5007a31b2008c00100ee019c00280110442017402b806f0996013a030c19714ea001401d832500c2088402585fa80df001400080770036134c403805a80cf539420e80d280c301dc2a491d31769011e0028319279e088200bc07700ba00ec000801b0b7e053c02b804709a2018c02d8049078601a416c82e3002e10745b08a6912ba2aa4a4784f3066e024c5ad80d516a5005e00084cf0ed6134401d801b017e02b44df868b03a6523c00b80e5026a1104529405b96a21074063404780ee015c02e80010036016c0ea84cb01da1074023405d8182107459f405b80ae013c081841d11d1015e50f841d0169013e04282a503aa203445b80eb083a23dc05b4049905e1074079403b807601dc0ba404781a605b201dc001007a003401d805f0036095c110403d803a0002011c67d06b22a32008c02f0441002e5a880c7168a240c59c400182f201dc01e81690022006c00080230fba4e4c34380f90a921a140df8bef007a05e40058133271e0014a61867d12dd008e01e817900221524000800b00ee0c64ac880d10e06026400195b500460f443b287b30dfe1c440b8816900a2249408486bb02a100f6008803d074a000c107800b0022152401e8077074a02642f480032b22165c0bc80d50d5a4c3c1328175048e474c12a865e807b000400d93930d0a1a1c07840118022000400d86d700ee02140bc80d5057d004600080050a7205e400d86d7001601dc04285f500220afc026816901d2056cabd824703b607e407381b10092016c3df87c70f8a15dc3f5879f1116284c01690ab21ce41bc22b83c28023006c0028011118e0be2008c00100361b5c042817900ee004400d81f90002006c36b81791149004607482be800305e400883d100022d34016400180221c7c01e804f0e261c641e8854f00ee006c2eb814b059a002c00d8147010a01dc0239293065a081c00086a500fe3c7487780812219011e0bb85dc807b17a4008c077007a153c3398b670c7e0044005801b296a1414509816f011e038484a8005068100f603b803d008e48540338a00807b006c5dc80318ed61ac424e40118016006c03d400b8022044c15886470a4a296c03b801b07064e4c18c800b03f222fc018400b8022044c15885250036191c52d9393063248b400d83831426001c03b8049028600b4228848f06ce2d440058293025900c600380bd06cd00461ea801b00620c5c18394b5002200f406c8005198a124a01ec4890c4a1232008c50324aa006c018831700220e9c380887524261e9415384448023006c221805d002100c600d854900621a2c3b593930b5a190c0418c0480630c6400d85630251004650d8010804701dc6718bca804301dc2f595970439004e75680571c55003602f8003001a011c1fc400d8262000c0118031001a270c0ed81f5006a00846528c070892004c3df87c5183e1f2c3fc806100de01f401e942880fb455c2388e7080df556c01584d2807b094c009800f245a03541b5803d056e0bac1768b2904fe02fa030cfa908e237e201ec16708e238c2010c00d138607d40ed80310006008c5b58f551bca3aec2a1921d131e205c40f881b1df21f2c3d0888b007a3cc45f682b5245a3d2c01082e1151500f60018023243a205c4238c1f01f213bc7a5400d8006008c03080a50006008c0188f55001a3d32018c003026e283a006c4650a861a8c1ca84b716d600c41cb881f0ff61f2401e806f022a0032037c0a51bc900362a18b6b072e205c44383951232003405286330a2a0b14a7883fb07b23cfc1f080e500bd00f625b800f0b2e1ea40ed8035036a3794162811529e20bbc987836b019d00c62a18c48805300a40188f4f1eaa3d2c7a88537151622bc3cf8c85001100c601480310eee032a018ca0d0a7600a4119803d014e00cc3bf87c511161f1c40e853b00620274864918f001252fc03e8023022a00ec8c4402980523a3c7488e8b1bca01bc29b878111621f24188877e808b0214022814101423a42022c0451ea105060428a0d030614ec05386a121920b6c86640a7a322467c100813f001102862ea83c2808b0a8478440039dea000c2a685a92756015415680a7008a161405086850cca))) (q (q (ReplayFast.packedGroup 6 0x56a039c00f03f901be0078bb480c3003c08c405d801e05a202cc00f0825015e007895c80a7003c074404f801e0352025c00f14ad011e0078a68808b003c5944043801e2cc2020c00f161d00fe0078b4a806f003c03a4033801e287a018c00f16ad00be0078b608057003c5ad4029801e0572013c0271dde00a402f81db005611242418ca5206100ae013802b05924192015c027005200bc81d8095077640c2014d05b005240c40158055207500ae82d80292062000c1e090648053009c0149069005611349d790528057003c0189011005241a4777802b0a9600cc0ef8ab71efd00ce6528eee805300a48088031826200ae1e39064805300a47bf846503de3bba014c3c700be07d483240279c5a017c013905b0052419401580550ae500ae716805f004e416c0149065078e40c2014c1db00063bbc0159030804f00a400180268053017c0ed8e2d20ca3bbc0198029103e1f243bf4029a0ca00d40148055077e40ea015c4671949009e014881f0f9238b48188eef004e01cc8348a0d017500a68188e2d243a41a40398027a0ca0f1401a40199446484a00bc18f0dbe1d6419b80df02910026060801914c601141fd803b001e002403c8ad3002e009c0e780d4804f005c5a180c1001e2cfc02285ef0836022401391f511461e5c01f4027801e2cfc00b8b430eae030400c8a63031201140448041001e2cfc2bb8085008a030400c8a630312005c5a1875705222a94013841b01120fec50a9495006e00a418d8b12802f006453180c1001201e45698031010a01140078b3f0eb6005c0138b39098615dc1fd803b083602240d2935b07ee0f4c461810f1072035441283cf07420abc50a8a4d143a2c92004c0c1001e2cfc022841b0011009e02283fb0076003c59f85ef018202240158b43142a00c40428ca1143a09fc2638b3b164a2c240b484cb04061a5415c80c911f2009c159402b818200645318189001e2cfc0228089005613c459e828316764b4c41c87a7142a04042f984bf027e045a015c0c1001e2cfc022841b011200ac0218b3b25a620e44128a1505a2184c21b401781820114044800f167e2cec9698839104a106c00b4043808a003c59f80c10032298c0c4875705222a9420d80890bde02c456984cb008e021450a800f167e15dc06084c9143a09fc02191b2808f030400c8a630312003c59f804508360fec9fc805902e2035414483a1146900ae022800f167e030400c8a6303121d5c1488aa5083602242f780b115a60fec01d802b099646d4023808500b2285406a91e70a19011e2648a14805701141fd803b001e2cfc0608cd10c3a459c1c780d48033006459c94c900322ce450a804507f600ec0078b3f0bde03040448085032e09fc50e8ca1098e2c245928b3b02d229341018a49012251140a940198182003c59f8045142a00ac2bc80850032048c59d402b954a006459d8449142a003c59f80c107a22d0c0158b3d09da048c04286752bd215dc13f8a1d237e010e5848b2502621cd2015c0191676048c0958019167628540078b3f008a17bc0608089010a09fc50e84c716122c940b494b7149a044c9b3401981822854022800f00562a9400c816905a100ae0078b3f07a22d0c3ab80c1142a0634148804480330f445a18019167a125422482df165a1b841ae800f167e1d5c50a84bb020201142f78043084200ac083849e8057112450a8045018219fc3418085164a0bd401581c307962c22021c00f167e0f445a187570256285402285ef018213948f483d30dde1bcc461883b09fe19fc3418085164a039402180d505a1010e17a957a80330064042804507f61354211849508920f440cb876b16860ebc27683a322b6044c2204019942a003c59f80450bde00640214045801e017459b8045018200c4006800f167e285402385710af62a943b588f116721314951949500962c2406a8087005200dc07f843505ea2c92025cb43001e2cfca4a806300d2249c56983590cfa17148834047818228540078b3f00622d0c3ab8047104e227c9cd8b09266623c41d08b39098a0f3a023c0c100622174433876b291e4a8c4788b3d0326298c59c842102aa21fc59d4045966e003c59f80850182285413f8a1d16122c942fb805e80870f445a1403f8a1a2852018c03107a900de59d9495020200a2018c00f00620f4400584d1034a00d453d8a828063003c02680312a021fca018c0d5004a00c402f800b006e32341c781a50016155409081c7023900de005805f0b0a162c08e4031848e20fc01d4025804a002c00d8726804b017c005876102d61c8a005c00b004a1acc1b885e0804b1d240058c3b00e60094110400b8cc619a43b08001006e1d2c3a480cd0a4e16440058bb9006216d41f7400b806e198c33485910a4e002c33583d100c60a1c28480d503c100de334866b073e003c1e8866b007e00dc031800b0d6a044c145841f041a00043548bc70c26078201fc66b0272017a01bc6690cd60e7c33486630cd619e434586b924fe002c1e8802500c6044c01b940910464954021814c804b1d842b294db174200fa005c66b01de0f445328b3900160ccc1948ad726b62cba005c00f008a19ac077800b01b60092022c66b01de0f4438a86ed0e261bac53280c7165e2d3c59c8329001e018c5a88111003e1d7c02288110f2e20a4023813f083a02ba023c4dd07a6) (ReplayFast.packedGroup 5 0x48cc05f8019012e067400182d5016a02a41a4833f00e20314370811f0aee1324afa835f0376058c45a4019810a003c91980bf0d0249a401b800501861d5c2f88003016a02a419f80c50a42041200bc861016d0056aec800e8027003c008834900e2061c05a4011800602a2007c037001600140618009002202a402e85c5066a07fc0c7800e80230044004800500e2021401b800b018602d40698c2100260bec0488071009e014c0e18005018600240a280c7087202dc265801926aa01d44634013800a030c0a280c7099210e400384cb016d00460048085016a034c0088053009e004c2648015017e02d40c7803700720c9445d4015816a00dc2fb81c3011600542658023016d004e05a818f010a00dc00580050186031c33a95e921a6008406286e1065618f2008c0d3016a0024042803700160244482400b883a002c042808f016a00143b580ef01864a8c00488f1291e01c407180c700da005c30a81e680171a643ad841d000a030c00580b70cfe023c2bb84bd291e01b436f92eb016a0024033932306b618342c3400b883a00140618699001a004c063801b011e02d42bb948f00da13b400e92cd001600240698615031e004200ec04900c600f200dc41d000a030c00980c7296a49540388009028a02d2009c00501861a6497584cb0506002406994b500da140c28280710e8205c40324011810a001406184b7099621e4af480c6801f064405a4005834a0fe400283d5034a47fc3b283d1007617a438b948f001e018c008811b099e0184001805b15ad00462f4801b0021003e00285e907aa06943b284d1099600b41108717081100169c6817307aa069401280050996166c01d85e9001e00ec02f86c9027a26c40414005804a0f548ff876507a2018c00e801f000a19c439393410d1e004c0254005804a17942f48051065a1014002812f0ced00761e8801d0fea000c978401d804a06943b2894307f20fc401d808d080e057a008c0030519003e2a4806e801719d4af491c0800b153c01d86050275000e002800d00060134923802680070134013800300aa4dfc01a800b04823b8a005c3bf1a9900162cd800507aa0074005871f00360e0c1e8804d0d4e03dc1364005809a00141e8803514f6003c0268035000200ec3b2801b07060f4410d84d1271a05cc02885e500de0042048c4c90c3d016e07e95b92a3d00e60cb93450f5a071401c8158802b005496487410e86073413282690382026c636400f801e016a033c00f00cd01260078048811f003c0ba4089801e2d42041c00f0805020600787f280ff003c184407d801e2b6a03dc00f01d501e60078bc680ef003c0494075801e)) (q (ReplayFast.packedGroup 4 0x13c4055806a801f00140178a75008e0cdc000875903220dac020804f010e09ec40887970166023c478948f001b00140178033008e00ac0f3808880070004002802f11ca00fa000c05f000629d40004003800a030c0388003001a031c079806309e638a2001c0010ed6327400080ef009e000c002802900c605b403480fb00ea33aa001c003001b23c4000400385aa00040778009016a1dac00280c3018e13141ab92a300e1000605a8003010a00dc00280c30eae003400092550012034c1ad800f002201c408184f3184213c4063880d101201b445b8283016e130433f95d501ae098c8884011801e000c00692550012000400280c32592004419a832b0e1602a4062930b009e009a008c00d25921d0c39f8197001e49540048085000a030c15288090ffa004402e804f0cde031431081568023003492a80d3010a00dc0058090801f0034a5a80850006003492a8009064a0a94406885b000a030c038835309e613c4063806d0506005a006c003010a00140618037001a003c03884f309e2031c03684cb291e02dc04589b70045003e1a48010801b021401b8577000a003425b80030016030c004875d00ba013c00783250656092c10280c4801f15dc3ab8245054a1ce4407834b0c31000e02f80150026003c3b98085006e0014061875724d2) (q (ReplayFast.packedGroup 3 0xcd403f8a4900f900464758c94800f001401784ed291e00aa001c00d010a00cc264800106d60164002802f0eb228341de8191011e00fc00194df0102013c018800f008e001c04495e9067a011403b8a4d00420a74157804300fe231c3708073054a07ec0b0830b1011001e0cb84cb04064d840038125056629c2007c03306d60164002802f028a0cdcaa5808900e62044265828301fe20a4015804509b61084909400d8ed600140178759141a0ef4000803314ea011c007800d162201f464e836b00c601e40448069098a08141ab8ceb00ad00360078a75008e001401780010322023c39483d307be23c4015800d00f2) (ReplayFast.packedGroup 2 0x125d60022000c00100060a4c005803480070dac002802f001a02140198003000e00c403d84390026011a003c03309920dac02c8005005e003c0238013000e195400a4007800a00bc00081910022001c00ac2d70111004e002802f06d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31011 : (runProg 6 (evenMask 217) (s31011,get4 s31011 0) p31011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h68 h70 h76 h82 h88 h90 h100 h102 h104 h110 h112
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R Z7502 u88 88),(R u1 Z3 1)⟩,⟨Z1046,(R Z4939 u76 76),Z1046,Z1046⟩,⟨Z1981,(R Z6141 u104 104),Z1981,Z1981⟩,⟨(R u127 Z2849 127),Z7066,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3771,(R Z7615 u104 104),(R Z272 u38 38)⟩,⟨Z1193,Z5171,Z1193,Z1193⟩,⟨Z2176,(R Z6542 u104 104),Z2176,Z2176⟩,⟨(R u63 Z3025 63),Z7146,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4190,(R Z7713 u104 104),(R u15 Z519 15)⟩,⟨Z1447,Z5411,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6895 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3189,(R Z7226 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z754 79),Z4784,(R Z7812 u110 110),(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),Z5733,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2678,(R (R Z6988 u70 70) u110 110),Z2678,Z2678⟩,⟨Z3327,Z7321,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7520 u88 88),(R u65 Z27 65)⟩,⟨Z1079,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1079,Z1079⟩,⟨Z2083,(R Z6199 u82 82),Z2083,Z2083⟩,⟨Z2885,(R Z7087 u88 88),Z2885,Z2885⟩⟩,⟨⟨Z353,Z3830,Z7643,Z353⟩,⟨(R Z1259 u26 26),Z5220,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2214,Z6595,Z2214,Z2214⟩,⟨Z3086,(R Z7163 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4316 u26 26) u90 90),Z7740,(R u15 Z622 15)⟩,⟨Z1497,Z5496,Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3224 u110 110),(R Z7246 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4813 u26 26) u90 90),(R Z7830 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z7008 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3420,(R Z7378 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R Z7545 u88 88),(R u1 Z100 1)⟩,⟨Z1095,(R Z5039 u76 76),Z1095,Z1095⟩,⟨Z2131,Z6270,Z2131,Z2131⟩,⟨(R u113 Z2946 113),(R Z7111 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,Z7662,(R u1 Z415 1)⟩,⟨Z1361,(R (R Z5313 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2252,(R (R Z6639 u104 104) u110 110),Z2252,Z2252⟩,⟨Z3110,(R (R Z7184 u82 82) u110 110),Z3110,Z3110⟩⟩,⟨⟨Z690,Z4550,(R Z7763 u110 110),Z690⟩,⟨Z1529,(R (R Z5540 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u49 Z2548 49),(R Z6941 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3249 127),(R Z7266 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z941,Z4854,(R Z7851 u110 110),Z941⟩,⟨(R u36 Z1826 36),Z5867,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2755,(R (R Z7027 u70 70) u110 110),Z2755,Z2755⟩,⟨Z3489,Z7422,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3724,(R (R Z7562 u88 88) u110 110),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1168,(R (R Z5103 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2148,(R Z6383 u88 88),Z2148,Z2148⟩,⟨(R Z2991 u26 26),(R Z7130 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z3994 u26 26) u90 90),Z7681,(R Z480 u26 26)⟩,⟨Z1404,Z5341,Z1404,Z1404⟩,⟨Z2339,(R Z6691 u110 110),Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R (R Z7205 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4752,(R Z7787 u110 110),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5585 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6971 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3291 127),(R (R Z7283 u82 82) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z974,Z4897,Z974,Z974⟩,⟨(R u102 Z1900 102),(R Z6070 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2794,(R Z7044 u82 82),Z2794,Z2794⟩,⟨Z3538,Z7463,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R Z7506 u88 88),(R u1 Z8 1)⟩,⟨Z1053,(R Z4949 u76 76),Z1053,Z1053⟩,⟨Z2016,Z6151,Z2016,Z2016⟩,⟨Z2859,Z7071,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z3797,Z7626,(R u15 Z309 15)⟩,⟨Z1197,Z5184,Z1197,Z1197⟩,⟨(R Z2183 u110 110),(R Z6555 u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 Z3050 127),Z7151,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4254,(R Z7717 u104 104),(R u79 Z555 79)⟩,⟨Z1471,(R (R Z5420 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R Z6899 u70 70),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨Z3196,(R (R Z7231 u82 82) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z760 15),Z4792,(R Z7818 u104 104),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5738,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2686,(R Z6992 u70 70),Z2686,Z2686⟩,⟨Z3375,Z7334,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3658,(R Z7525 u88 88),(R u65 Z34 65)⟩,⟨Z1083,(R Z4989 u76 76),Z1083,Z1083⟩,⟨Z2107,(R Z6215 u82 82),Z2107,Z2107⟩,⟨(R Z2907 u88 88),(R (R Z7091 u88 88) u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z368,Z3843,(R Z7648 u110 110),Z368⟩,⟨Z1277,(R (R Z5232 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2224,Z6607,Z2224,Z2224⟩,⟨Z3094,(R Z7167 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4416 u26 26) u90 90),(R Z7751 u104 104),(R u79 Z647 79)⟩,⟨Z1503,(R (R Z5518 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R Z6920 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3229 u110 110),(R Z7254 u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4819 u26 26) u90 90),Z7835,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1809,Z5836,Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R (R Z7012 u70 70) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3436,(R Z7382 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3699,(R (R Z7549 u88 88) u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5044 u76 76),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2136,Z6314,Z2136,Z2136⟩,⟨(R u113 Z2955 113),Z7115,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R Z7667 u104 104),(R u65 Z434 65)⟩,⟨Z1370,Z5324,Z1370,Z1370⟩,⟨(R u36 Z2262 36),(R Z6647 u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3114,(R Z7190 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z694,Z4702,Z7770,Z694⟩,⟨Z1540,(R (R Z5561 u26 26) u90 90),Z1540,Z1540⟩,⟨(R u113 Z2568 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),(R Z7270 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z951,Z4876,Z951,Z951⟩,⟨(R u36 Z1835 36),Z5931,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2775,(R (R Z7031 u70 70) u110 110),Z2775,Z2775⟩,⟨Z3496,Z7431,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3739,(R Z7566 u88 88),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),(R (R Z5112 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2152,(R Z6395 u88 88),Z2152,Z2152⟩,⟨Z3002,Z7134,Z3002,Z3002⟩⟩,⟨⟨(R Z484 u26 26),Z4008,Z7687,(R Z484 u26 26)⟩,⟨Z1414,Z5366,Z1414,Z1414⟩,⟨(R (R Z2345 u110 110) u111 111),Z6707,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u127 Z3152 127),(R (R Z7210 u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4761,(R Z7793 u110 110),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5605,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6976 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3295 127),(R (R Z7287 u82 82) u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z981,(R Z4910 u76 76),Z981,Z981⟩,⟨Z1912,(R (R Z6075 u70 70) u104 104),Z1912,Z1912⟩,⟨(R u102 Z2799 102),(R Z7048 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3547,(R Z7471 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7510 u88 88),(R u1 Z18 1)⟩,⟨Z1070,(R Z4963 u76 76),Z1070,Z1070⟩,⟨(R (R Z2027 u104 104) u111 111),Z6165,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2871,(R Z7078 u110 110),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z331 79),Z3813,Z7634,(R u79 Z331 79)⟩,⟨Z1201,(R (R Z5194 u26 26) u90 90),Z1201,Z1201⟩,⟨(R Z2187 u110 110),Z6570,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3061 127),(R Z7155 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z568,Z4266,Z7725,Z568⟩,⟨Z1480,(R (R Z5429 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u49 Z2514 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3201,(R Z7235 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4799 u26 26) u90 90),(R Z7822 u104 104),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5817,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2695,(R Z6998 u70 70),Z2695,Z2695⟩,⟨Z3384,Z7338,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R Z7529 u88 88),(R u1 Z42 1)⟩,⟨Z1087,(R Z5010 u76 76),Z1087,Z1087⟩,⟨Z2112,(R Z6227 u82 82),Z2112,Z2112⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7100 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z377,Z3849,(R Z7653 u104 104),Z377⟩,⟨(R Z1285 u90 90),Z5245,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2238 u111 111),Z6619,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3099,Z7172,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z658 79),Z4450,(R Z7755 u110 110),(R u79 Z658 79)⟩,⟨Z1510,(R (R Z5529 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u113 Z2540 113),(R (R Z6932 u70 70) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3235 63),(R (R Z7258 u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z4824 u26 26) u90 90),Z7841,(R Z886 u26 26)⟩,⟨(R Z1814 u100 100),Z5844,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2732 113),(R (R (R Z7018 u70 70) u104 104) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3452,Z7391,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,(R Z7554 u88 88),(R u65 Z129 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z5059 u26 26) u90 90),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2140,(R Z6358 u88 88),Z2140,Z2140⟩,⟨Z2965,Z7119,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R Z7671 u104 104),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5328 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u112 Z2280 112),(R Z6659 u110 110),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3118,(R Z7194 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R Z718 u70 70),(R Z4735 u76 76),(R Z7777 u104 104),(R Z718 u70 70)⟩,⟨(R Z1548 u90 90),(R (R Z5569 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2573 113),(R (R Z6954 u70 70) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7275 u82 82) u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z964,Z4881,Z964,Z964⟩,⟨(R u36 (R Z1844 u4 4) 36),(R Z6038 u70 70),(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R Z2779 u38 38),(R Z7035 u70 70),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3503,Z7442,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3746,Z7586,(R u65 Z233 65)⟩,⟨Z1185,Z5136,Z1185,Z1185⟩,⟨Z2156,Z6439,Z2156,Z2156⟩,⟨Z3012,(R Z7138 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4070 u76 76),Z7694,(R (R Z506 u76 76) u90 90)⟩,⟨Z1425,Z5395,Z1425,Z1425⟩,⟨Z2358,(R Z6886 u70 70),Z2358,Z2358⟩,⟨(R u127 Z3163 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4767,(R Z7798 u104 104),(R u79 Z743 79)⟩,⟨Z1629,Z5661,Z1629,Z1629⟩,⟨Z2647,(R Z6980 u70 70),Z2647,Z2647⟩,⟨(R u127 Z3299 127),(R Z7291 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4922 u76 76),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R Z6090 u70 70),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110)⟩,⟨(R u63 Z2815 63),(R Z7052 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3561,Z7481,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R (R Z7515 u88 88) u104 104),(R u65 Z22 65)⟩,⟨Z1075,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1075,Z1075⟩,⟨(R u36 Z2037 36),(R (R Z6178 u82 82) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2880,(R Z7083 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z341 79),Z3823,Z7638,(R u79 Z341 79)⟩,⟨Z1205,Z5207,Z1205,Z1205⟩,⟨Z2192,Z6583,Z2192,Z2192⟩,⟨Z3071,(R Z7159 u110 110),Z3071,Z3071⟩⟩,⟨⟨Z588,Z4294,Z7731,Z588⟩,⟨Z1491,Z5458,Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3214,(R Z7239 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z792 79),Z4807,(R Z7826 u104 104),(R u79 Z792 79)⟩,⟨(R u102 Z1755 102),Z5823,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2699 u100 100),(R Z7003 u70 70),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3399,(R Z7355 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,(R Z7536 u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1091,(R Z5033 u76 76),Z1091,Z1091⟩,⟨Z2121,Z6246,Z2121,Z2121⟩,⟨(R u49 Z2921 49),Z7107,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z3861,Z7657,Z406⟩,⟨Z1349,Z5290,Z1349,Z1349⟩,⟨(R u36 Z2244 36),(R Z6631 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3106,(R Z7180 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z680,Z4494,(R Z7759 u110 110),Z680⟩,⟨Z1520,(R (R Z5535 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u49 Z2544 49),(R Z6937 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3241 63),(R Z7262 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z917,Z4836,Z7846,Z917⟩,⟨(R u36 Z1820 36),Z5854,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2743 113),(R Z7022 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3463,(R (R Z7404 u88 88) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3718,(R Z7558 u88 88),(R (R u68 Z188 68) u76 76)⟩,⟨Z1136,Z5081,Z1136,Z1136⟩,⟨Z2144,(R Z6370 u88 88),Z2144,Z2144⟩,⟨(R Z2987 u26 26),Z7123,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z3986,Z7677,(R u65 Z452 65)⟩,⟨Z1400,(R (R Z5334 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2302,(R Z6675 u110 110),Z2302,Z2302⟩,⟨Z3122,(R Z7200 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4740 u76 76),Z7782,(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1552 u90 90),(R (R Z5575 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2598 49),(R Z6960 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3268 63),(R (R Z7279 u82 82) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z969,Z4888,Z969,Z969⟩,⟨(R Z1894 u38 38),(R Z6059 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2789 102),(R (R Z7039 u82 82) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3525,Z7453,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z261,Z3763,Z7604,Z261⟩,⟨Z1189,Z5166,Z1189,Z1189⟩,⟨Z2166,(R Z6507 u104 104),Z2166,Z2166⟩,⟨(R Z3016 u90 90),Z7142,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),Z4126,Z7703,(R Z510 u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5402,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6890 u70 70),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3175,(R (R Z7220 u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),Z4773,Z7805,(R u79 Z748 79)⟩,⟨Z1648,Z5726,Z1648,Z1648⟩,⟨Z2665,(R Z6984 u70 70),Z2665,Z2665⟩,⟨Z3320,(R Z7308 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z4934 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),Z6106,(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110)⟩,⟨(R u127 Z2840 127),(R Z7061 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3585,(R Z7491 u88 88),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3602,(R Z7503 u88 88),(R u1 Z4 1)⟩,⟨Z1048,(R Z4941 u76 76),Z1048,Z1048⟩,⟨Z2001,(R Z6142 u104 104),Z2001,Z2001⟩,⟨(R u127 Z2850 127),Z7067,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3773,(R Z7616 u104 104),(R Z273 u38 38)⟩,⟨Z1194,Z5177,Z1194,Z1194⟩,⟨Z2177,(R Z6543 u104 104),Z2177,Z2177⟩,⟨(R u63 Z3037 63),Z7147,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4194,(R (R Z7714 u104 104) u110 110),(R u15 Z531 15)⟩,⟨Z1465,Z5415,Z1465,Z1465⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R Z6896 u70 70),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨Z3191,(R Z7227 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4785 u26 26) u90 90),(R Z7814 u110 110),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1657 u88 88),Z5735,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2680,(R Z6989 u70 70),Z2680,Z2680⟩,⟨Z3328,(R Z7325 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3652,(R Z7521 u88 88),(R u65 Z28 65)⟩,⟨Z1080,(R Z4980 u76 76),Z1080,Z1080⟩,⟨Z2084,(R (R Z6206 u82 82) u104 104),Z2084,Z2084⟩,⟨Z2886,(R (R Z7088 u88 88) u104 104),Z2886,Z2886⟩⟩,⟨⟨Z356,Z3831,(R Z7645 u104 104),Z356⟩,⟨(R Z1260 u26 26),(R (R Z5222 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2217,Z6599,Z2217,Z2217⟩,⟨Z3087,Z7164,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4380 u26 26) u90 90),(R Z7741 u104 104),(R u15 Z634 15)⟩,⟨Z1499,Z5506,Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3226 u110 110),(R Z7248 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4814 u26 26) u90 90),(R Z7831 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1770 36),Z5830,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2707 49),(R (R Z7009 u70 70) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3432,(R (R Z7379 u104 104) u110 110),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3692,(R (R Z7546 u88 88) u104 104),(R u1 Z104 1)⟩,⟨Z1096,(R Z5040 u76 76),Z1096,Z1096⟩,⟨Z2133,Z6282,Z2133,Z2133⟩,⟨(R u113 Z2947 113),Z7112,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3874,(R Z7663 u110 110),(R u1 Z421 1)⟩,⟨Z1364,Z5314,Z1364,Z1364⟩,⟨(R u36 Z2256 36),(R Z6642 u104 104),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3111,(R Z7185 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z691,Z4626,(R Z7765 u110 110),Z691⟩,⟨Z1530,(R (R Z5541 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u49 Z2549 49),(R Z6943 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3250 127),(R Z7267 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z948,Z4856,Z948,Z948⟩,⟨(R u36 Z1829 36),Z5903,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2762,(R Z7028 u70 70),Z2762,Z2762⟩,⟨Z3491,(R Z7427 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3733,(R (R Z7563 u88 88) u110 110),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R (R Z5104 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2149,(R (R Z6386 u88 88) u110 110),Z2149,Z2149⟩,⟨Z2992,Z7131,Z2992,Z2992⟩⟩,⟨⟨Z481,(R (R Z3996 u26 26) u90 90),(R Z7684 u110 110),Z481⟩,⟨Z1411,Z5344,Z1411,Z1411⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6695 u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3137 63),(R (R Z7206 u82 82) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4753,Z7788,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5586 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6973 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3292 127),(R Z7284 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z975,Z4901,Z975,Z975⟩,⟨(R u102 Z1901 102),(R Z6071 u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2795 102),(R Z7045 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3542,Z7465,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z7507 u88 88),(R u1 Z9 1)⟩,⟨Z1057,(R Z4950 u76 76),Z1057,Z1057⟩,⟨Z2022,(R Z6155 u110 110),Z2022,Z2022⟩,⟨Z2860,Z7074,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z320 15),Z3806,(R Z7629 u110 110),(R u15 Z320 15)⟩,⟨Z1198,Z5191,Z1198,Z1198⟩,⟨(R Z2184 u110 110),Z6559,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 Z3051 127),(R Z7152 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4258 u26 26) u90 90),Z7718,(R u79 Z556 79)⟩,⟨Z1473,(R (R Z5424 u26 26) u90 90),Z1473,Z1473⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6900 u70 70),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3197,(R Z7232 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z761 15),Z4796,(R (R Z7819 u104 104) u110 110),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5740,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2688,(R Z6993 u70 70),Z2688,Z2688⟩,⟨Z3376,Z7335,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R Z7526 u88 88),Z35⟩,⟨Z1084,(R Z5004 u76 76),Z1084,Z1084⟩,⟨Z2108,(R (R Z6219 u82 82) u110 110),Z2108,Z2108⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7092 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z369,Z3845,Z7649,Z369⟩,⟨Z1280,(R (R Z5233 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2230,Z6609,Z2230,Z2230⟩,⟨Z3095,(R Z7169 u110 110),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4418 u26 26) u90 90),(R Z7752 u104 104),(R u79 Z648 79)⟩,⟨Z1504,(R (R Z5519 u26 26) u90 90),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z6921 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3232 63),(R Z7255 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4820 u26 26) u90 90),Z7836,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1810,Z5837,Z1810,Z1810⟩,⟨Z2724,(R Z7015 u70 70),Z2724,Z2724⟩,⟨Z3437,Z7386,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3701,(R (R Z7550 u88 88) u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5045 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2137,(R Z6322 u104 104),Z2137,Z2137⟩,⟨(R u113 Z2956 113),Z7116,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R Z7668 u104 104),(R u65 Z437 65)⟩,⟨Z1388,Z5325,Z1388,Z1388⟩,⟨(R u112 Z2269 112),(R Z6649 u104 104),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3115,(R Z7191 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z695,Z4722,Z7771,Z695⟩,⟨Z1541,(R (R Z5563 u26 26) u90 90),Z1541,Z1541⟩,⟨(R u113 Z2569 113),(R (R Z6948 u70 70) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z952,Z4877,Z952,Z952⟩,⟨(R u36 (R Z1840 u4 4) 36),(R Z6031 u70 70),(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R Z2776 u38 38),(R (R Z7032 u70 70) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3498,Z7434,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3742,(R Z7571 u104 104),(R u1 Z201 1)⟩,⟨Z1181,(R (R Z5113 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2153,(R Z6399 u88 88),Z2153,Z2153⟩,⟨Z3003,Z7135,Z3003,Z3003⟩⟩,⟨⟨(R Z485 u26 26),Z4030,Z7688,(R Z485 u26 26)⟩,⟨(R Z1415 u26 26),Z5370,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2347 u111 111),Z6711,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3153 127),(R (R (R Z7211 u82 82) u88 88) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4762,Z7795,(R u15 Z737 15)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R Z6977 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7288 u82 82) u110 110),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z983,(R Z4915 u76 76),Z983,Z983⟩,⟨Z1923,(R Z6079 u70 70),Z1923,Z1923⟩,⟨Z2801,(R (R Z7049 u82 82) u110 110),Z2801,Z2801⟩,⟨Z3553,(R Z7472 u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7511 u88 88),(R u65 Z19 65)⟩,⟨Z1071,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1071,Z1071⟩,⟨(R (R Z2028 u104 104) u111 111),Z6167,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2872,Z7080,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z334 79),Z3814,Z7635,(R u79 Z334 79)⟩,⟨Z1202,Z5197,Z1202,Z1202⟩,⟨(R Z2188 u110 110),Z6571,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3062 127),(R Z7156 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z577,Z4270,Z7726,Z577⟩,⟨Z1481,(R (R Z5430 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u49 Z2515 49),(R (R Z6906 u70 70) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,(R Z7236 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z786 79),Z4802,(R (R Z7823 u104 104) u110 110),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5818,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2696 u100 100),(R Z6999 u70 70),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3392,(R Z7339 u110 110),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R Z7530 u88 88),(R u1 Z43 1)⟩,⟨Z1088,(R Z5029 u76 76),Z1088,Z1088⟩,⟨Z2113,(R Z6231 u82 82),Z2113,Z2113⟩,⟨Z2912,Z7101,Z2912,Z2912⟩⟩,⟨⟨(R Z378 u4 4),Z3854,Z7654,(R Z378 u4 4)⟩,⟨(R Z1286 u90 90),Z5260,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2240 u111 111),Z6627,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3100,(R Z7176 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z659 79),Z4458,Z7756,(R u79 Z659 79)⟩,⟨Z1514,(R (R Z5530 u26 26) u90 90),Z1514,Z1514⟩,⟨Z2541,(R Z6934 u70 70),Z2541,Z2541⟩,⟨(R u63 Z3237 63),(R Z7259 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z887,(R (R Z4825 u26 26) u90 90),(R Z7843 u110 110),Z887⟩,⟨(R Z1815 u100 100),Z5845,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2733 113),(R (R Z7019 u70 70) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,(R Z7399 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R Z7555 u88 88),(R u65 Z130 65)⟩,⟨Z1129,Z5073,Z1129,Z1129⟩,⟨Z2141,(R Z6359 u88 88),Z2141,Z2141⟩,⟨Z2966,Z7120,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R Z7672 u104 104),(R u65 Z447 65)⟩,⟨Z1393,(R (R Z5329 u26 26) u90 90),Z1393,Z1393⟩,⟨(R (R Z2292 u76 76) u100 100),Z6663,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3119,(R (R Z7195 u82 82) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4736 u76 76),(R Z7779 u104 104),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1549 u90 90),(R (R Z5570 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2575 113),(R (R (R Z6955 u70 70) u88 88) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3264,(R (R Z7276 u82 82) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z965,Z4884,Z965,Z965⟩,⟨Z1871,(R Z6042 u70 70),Z1871,Z1871⟩,⟨Z2781,(R Z7036 u70 70),Z2781,Z2781⟩,⟨Z3505,Z7444,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3747,(R Z7590 u104 104),(R u65 Z237 65)⟩,⟨Z1186,Z5141,Z1186,Z1186⟩,⟨Z2159,(R Z6465 u104 104),Z2159,Z2159⟩,⟨(R Z3013 u90 90),Z7139,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4074 u76 76),(R Z7698 u104 104),(R Z507 u76 76)⟩,⟨Z1427,Z5398,Z1427,Z1427⟩,⟨Z2367,(R (R Z6887 u70 70) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3164 127),(R Z7215 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4768,(R Z7802 u104 104),(R u79 Z744 79)⟩,⟨Z1630,Z5693,Z1630,Z1630⟩,⟨(R u36 Z2657 36),(R Z6981 u70 70),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7292 u82 82),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z1005,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1005,Z1005⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z6091 u70 70),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u63 Z2826 63),(R Z7054 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3572,Z7482,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7517 u88 88),(R u65 Z24 65)⟩,⟨Z1076,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1076,Z1076⟩,⟨Z2040,(R Z6195 u82 82),Z2040,Z2040⟩,⟨Z2882,(R Z7084 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z343 79),Z3826,(R Z7639 u110 110),(R u79 Z343 79)⟩,⟨Z1208,(R (R Z5208 u26 26) u90 90),Z1208,Z1208⟩,⟨Z2193,(R Z6587 u110 110),Z2193,Z2193⟩,⟨Z3075,Z7160,Z3075,Z3075⟩⟩,⟨⟨(R Z590 u4 4),Z4302,(R Z7734 u104 104),(R Z590 u4 4)⟩,⟨Z1494,Z5461,Z1494,Z1494⟩,⟨(R u113 Z2526 113),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3216,(R (R Z7241 u82 82) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4810,(R (R Z7827 u104 104) u110 110),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u102 Z1756 102),Z5825,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2700,(R Z7004 u70 70),Z2700,Z2700⟩,⟨Z3412,Z7369,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3684,(R Z7537 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1092,(R Z5035 u76 76),Z1092,Z1092⟩,⟨Z2122,Z6254,Z2122,Z2122⟩,⟨(R u49 Z2932 49),Z7108,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3863,Z7658,(R u1 Z408 1)⟩,⟨Z1350,Z5301,Z1350,Z1350⟩,⟨Z2246,(R Z6633 u104 104),Z2246,Z2246⟩,⟨Z3107,(R (R Z7181 u82 82) u104 104),Z3107,Z3107⟩⟩,⟨⟨Z686,Z4502,Z7760,Z686⟩,⟨(R Z1525 u26 26),(R (R Z5536 u26 26) u90 90),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2545 49),(R Z6938 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3242 63),(R Z7263 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z935,Z4851,Z7848,Z935⟩,⟨(R u36 Z1821 36),Z5855,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2744 113),(R (R Z7023 u70 70) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,(R Z7406 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3719,(R Z7559 u88 88),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1153,Z5087,Z1153,Z1153⟩,⟨Z2145,(R Z6371 u88 88),Z2145,Z2145⟩,⟨(R Z2988 u26 26),(R Z7124 u110 110),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z455,Z3988,(R Z7678 u110 110),Z455⟩,⟨Z1401,(R (R Z5337 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2318,Z6679,Z2318,Z2318⟩,⟨Z3123,(R (R Z7202 u82 82) u88 88),Z3123,Z3123⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z4744 u76 76),(R Z7783 u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5578 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z6964 u70 70) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3269 63),(R Z7280 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z970,Z4889,Z970,Z970⟩,⟨(R Z1896 u38 38),(R Z6063 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2790,(R Z7040 u82 82),Z2790,Z2790⟩,⟨Z3527,Z7460,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3765,Z7611,(R Z269 u38 38)⟩,⟨Z1190,Z5167,Z1190,Z1190⟩,⟨Z2170,Z6534,Z2170,Z2170⟩,⟨(R Z3017 u90 90),Z7143,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4134 u26 26) u90 90),Z7704,(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5403,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2373 u38 38),(R Z6892 u70 70),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3177,(R Z7221 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z749 79),Z4776,Z7807,(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),Z5727,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u36 Z2666 36),(R (R Z6985 u70 70) u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3322,(R Z7309 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z1023,(R Z4935 u76 76),Z1023,Z1023⟩,⟨Z1977,Z6131,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z7062,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3587,(R (R Z7494 u88 88) u104 104),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3603,(R Z7504 u88 88),(R u1 Z5 1)⟩,⟨Z1051,(R Z4945 u76 76),Z1051,Z1051⟩,⟨Z2002,(R Z6143 u104 104),Z2002,Z2002⟩,⟨(R u127 Z2852 127),(R Z7068 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3774,(R Z7617 u104 104),Z300⟩,⟨Z1195,Z5178,Z1195,Z1195⟩,⟨Z2178,Z6547,Z2178,Z2178⟩,⟨(R u127 Z3045 127),(R Z7148 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4210,(R Z7715 u104 104),(R u79 Z550 79)⟩,⟨Z1468,Z5416,Z1468,Z1468⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R (R Z6897 u70 70) u110 110),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨Z3194,(R Z7229 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z758,Z4786,Z7815,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5736,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2682,(R Z6990 u70 70),Z2682,Z2682⟩,⟨Z3372,Z7331,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,(R Z7522 u88 88),(R u65 Z30 65)⟩,⟨Z1081,(R Z4986 u76 76),Z1081,Z1081⟩,⟨Z2104,(R (R Z6207 u82 82) u104 104),Z2104,Z2104⟩,⟨Z2896,(R Z7089 u88 88),Z2896,Z2896⟩⟩,⟨⟨Z357,Z3832,Z7646,Z357⟩,⟨Z1273,(R (R Z5224 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2219,(R Z6602 u104 104),Z2219,Z2219⟩,⟨Z3091,Z7165,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4410 u26 26) u90 90),(R Z7748 u104 104),(R u79 Z645 79)⟩,⟨Z1500,(R (R Z5510 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R (R Z6915 u70 70) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3227 u110 110),(R (R Z7250 u82 82) u104 104),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4815 u26 26) u90 90),(R Z7832 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,Z5831,Z1791,Z1791⟩,⟨(R u49 Z2712 49),(R Z7010 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3433,(R Z7380 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3694,(R (R Z7547 u88 88) u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R Z5041 u76 76),Z1100,Z1100⟩,⟨Z2134,Z6290,Z2134,Z2134⟩,⟨(R u113 Z2952 113),Z7113,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3875,Z7664,(R u1 Z424 1)⟩,⟨Z1366,Z5316,Z1366,Z1366⟩,⟨(R u36 Z2257 36),(R Z6643 u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3112,(R Z7186 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z692,Z4682,Z7766,Z692⟩,⟨Z1534,(R (R Z5559 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u49 Z2550 49),(R Z6944 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3252 127),(R (R Z7268 u82 82) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z949,Z4857,Z949,Z949⟩,⟨(R u36 Z1830 36),Z5907,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2768,(R Z7029 u70 70),Z2768,Z2768⟩,⟨Z3493,Z7429,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z194,Z3735,(R Z7564 u88 88),Z194⟩,⟨(R Z1177 u88 88),(R (R Z5108 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2150,(R (R Z6387 u88 88) u110 110),Z2150,Z2150⟩,⟨Z2994,Z7132,Z2994,Z2994⟩⟩,⟨⟨(R Z482 u26 26),Z4002,Z7685,(R Z482 u26 26)⟩,⟨Z1412,Z5350,Z1412,Z1412⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6699 u110 110),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3140 63),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4754 u26 26) u90 90),Z7789,(R u15 Z733 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5601,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6974 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7285 u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z977,(R (R (R Z4907 u26 26) u76 76) u90 90),Z977,Z977⟩,⟨(R u102 Z1905 102),(R (R Z6073 u70 70) u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2796 102),(R (R Z7046 u82 82) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3545,Z7467,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R (R Z7508 u88 88) u110 110),(R u1 Z12 1)⟩,⟨Z1058,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1058,Z1058⟩,⟨(R (R Z2024 u104 104) u111 111),Z6159,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2869,(R Z7075 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z323,Z3810,Z7631,Z323⟩,⟨Z1199,Z5192,Z1199,Z1199⟩,⟨(R Z2185 u110 110),Z6563,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 Z3056 127),(R Z7153 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4260 u26 26) u90 90),(R Z7723 u110 110),(R u79 Z557 79)⟩,⟨Z1478,(R (R Z5425 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u49 Z2510 49),(R (R Z6902 u70 70) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3199,(R Z7233 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z763 15),Z4797,(R Z7820 u104 104),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5750,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2691,(R (R Z6994 u70 70) u104 104),Z2691,Z2691⟩,⟨Z3378,(R Z7336 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R (R Z7527 u88 88) u110 110),(R u1 Z40 1)⟩,⟨Z1085,(R Z5007 u76 76),Z1085,Z1085⟩,⟨Z2109,(R Z6222 u82 82),Z2109,Z2109⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7093 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z375 u4 4),Z3847,Z7651,(R Z375 u4 4)⟩,⟨(R Z1282 u90 90),(R (R Z5234 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2236 u111 111),Z6611,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3096,Z7170,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z656 79),Z4422,(R Z7753 u104 104),(R u79 Z656 79)⟩,⟨Z1508,(R (R Z5521 u26 26) u90 90),Z1508,Z1508⟩,⟨(R u113 Z2537 113),(R (R Z6925 u70 70) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),(R Z7256 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4821 u26 26) u90 90),(R Z7837 u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1812 u100 100),Z5838,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z7016 u70 70) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3439,(R Z7388 u110 110),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R (R Z7551 u88 88) u104 104),(R u65 Z126 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5048 u76 76),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2138,Z6338,Z2138,Z2138⟩,⟨(R u113 Z2958 113),Z7117,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R (R Z7669 u104 104) u110 110),(R u65 Z440 65)⟩,⟨Z1389,Z5326,Z1389,Z1389⟩,⟨Z2271,(R Z6651 u104 104),Z2271,Z2271⟩,⟨Z3116,(R Z7192 u82 82),Z3116,Z3116⟩⟩,⟨⟨Z703,(R Z4733 u76 76),Z7775,Z703⟩,⟨Z1546,(R (R Z5564 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u113 Z2570 113),(R (R Z6950 u70 70) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3259 127),(R (R Z7273 u82 82) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z960,Z4878,Z960,Z960⟩,⟨(R u36 (R Z1842 u4 4) 36),(R (R Z6034 u70 70) u82 82),(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨(R Z2777 u38 38),(R (R Z7033 u70 70) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3500,(R Z7437 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3743,Z7573,(R u1 Z213 1)⟩,⟨Z1183,(R (R Z5114 u26 26) u90 90),Z1183,Z1183⟩,⟨Z2154,Z6411,Z2154,Z2154⟩,⟨Z3005,Z7136,Z3005,Z3005⟩⟩,⟨⟨Z492,(R Z4058 u76 76),(R Z7690 u104 104),Z492⟩,⟨(R Z1416 u26 26),Z5371,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2354,(R (R Z6884 u70 70) u82 82),Z2354,Z2354⟩,⟨(R u127 Z3154 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4763,Z7796,(R u15 Z741 15)⟩,⟨Z1617,Z5626,Z1617,Z1617⟩,⟨(R u113 Z2636 113),(R (R Z6978 u70 70) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3297 127),(R (R Z7289 u82 82) u110 110),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z985,(R Z4918 u76 76),Z985,Z985⟩,⟨(R u102 Z1956 102),(R Z6083 u70 70),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2806,(R Z7050 u82 82),Z2806,Z2806⟩,⟨Z3559,(R Z7473 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7512 u88 88),(R u65 Z20 65)⟩,⟨Z1072,(R (R (R Z4968 u26 26) u76 76) u90 90),Z1072,Z1072⟩,⟨(R Z2029 u111 111),(R Z6170 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2875,Z7081,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z335 79),Z3816,(R Z7636 u104 104),(R u79 Z335 79)⟩,⟨Z1203,Z5201,Z1203,Z1203⟩,⟨Z2189,(R Z6574 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z7157 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z581,Z4290,(R Z7727 u110 110),Z581⟩,⟨Z1482,Z5432,Z1482,Z1482⟩,⟨(R u49 Z2518 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3210,(R Z7237 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z787 79),Z4805,(R Z7824 u104 104),(R u79 Z787 79)⟩,⟨Z1712,Z5820,Z1712,Z1712⟩,⟨(R Z2697 u100 100),(R Z7001 u70 70),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3394,Z7340,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R (R Z7532 u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z1089,(R Z5030 u76 76),Z1089,Z1089⟩,⟨Z2115,(R Z6238 u88 88),Z2115,Z2115⟩,⟨(R u49 Z2917 49),Z7102,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z379 u4 4),Z3858,Z7655,(R Z379 u4 4)⟩,⟨Z1341,Z5265,Z1341,Z1341⟩,⟨(R Z2241 u111 111),(R Z6629 u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3101,(R Z7177 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),Z4470,Z7757,(R u79 Z660 79)⟩,⟨Z1515,(R (R Z5531 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u49 Z2542 49),(R Z6935 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3238 63),(R Z7260 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4827,(R Z7844 u110 110),(R Z888 u26 26)⟩,⟨Z1817,Z5846,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R (R Z7020 u70 70) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,(R Z7400 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3715,(R Z7556 u88 88),(R u68 Z173 68)⟩,⟨Z1130,(R (R Z5074 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2142,(R Z6363 u88 88),Z2142,Z2142⟩,⟨Z2977,(R Z7121 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),(R Z3899 u76 76),Z7673,(R u65 Z449 65)⟩,⟨Z1394,(R (R Z5332 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2295,Z6667,Z2295,Z2295⟩,⟨Z3120,(R Z7197 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4737 u26 26) u76 76) u90 90),(R Z7780 u104 104),(R Z720 u110 110)⟩,⟨Z1550,(R (R Z5571 u26 26) u90 90),Z1550,Z1550⟩,⟨(R Z2593 u82 82),(R (R Z6956 u70 70) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3265 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z966,Z4886,Z966,Z966⟩,⟨(R Z1892 u38 38),(R Z6043 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2782 102),(R Z7037 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3506,Z7445,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3749,Z7596,(R u65 Z239 65)⟩,⟨Z1187,Z5146,Z1187,Z1187⟩,⟨Z2164,(R Z6467 u104 104),Z2164,Z2164⟩,⟨(R Z3014 u90 90),Z7140,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4090 u76 76),(R Z7701 u110 110),(R (R Z508 u76 76) u90 90)⟩,⟨Z1429,Z5400,Z1429,Z1429⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6888 u70 70),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3165 127),(R Z7216 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4769,Z7803,(R u79 Z745 79)⟩,⟨Z1631,Z5707,Z1631,Z1631⟩,⟨(R u36 Z2659 36),(R Z6982 u70 70),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3317,Z7295,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4924 u76 76),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R Z6095 u70 70),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110)⟩,⟨(R u127 Z2834 127),Z7057,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3575,(R Z7483 u110 110),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z7518 u88 88) u110 110),(R u65 Z25 65)⟩,⟨Z1077,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1077,Z1077⟩,⟨(R u36 Z2049 36),(R Z6197 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2883,(R Z7085 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z344 79),Z3828,Z7640,(R u79 Z344 79)⟩,⟨Z1235,Z5211,Z1235,Z1235⟩,⟨Z2211,Z6591,Z2211,Z2211⟩,⟨Z3084,Z7161,Z3084,Z3084⟩⟩,⟨⟨Z618,Z4306,Z7736,Z618⟩,⟨Z1495,Z5462,Z1495,Z1495⟩,⟨(R u113 Z2527 113),(R (R Z6911 u70 70) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3218,(R Z7243 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4811,(R (R Z7828 u104 104) u110 110),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u102 Z1757 102),Z5826,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2701 49),(R (R Z7005 u70 70) u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3417,Z7372,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R Z7538 u88 88),(R u65 Z70 65)⟩,⟨Z1093,(R Z5036 u76 76),Z1093,Z1093⟩,⟨Z2125,(R Z6266 u104 104),Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z7109,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3864,Z7659,(R u1 Z411 1)⟩,⟨Z1355,Z5310,Z1355,Z1355⟩,⟨(R u36 Z2250 36),(R Z6635 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3108,(R Z7182 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z688,Z4506,Z7761,Z688⟩,⟨(R Z1526 u26 26),(R (R Z5537 u26 26) u90 90),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2546 49),(R (R Z6939 u70 70) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),(R Z7264 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z938,Z4852,(R Z7849 u110 110),Z938⟩,⟨(R u36 Z1823 36),Z5856,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2745 113),(R Z7024 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3467,(R Z7409 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3721,(R Z7560 u88 88),(R (R u68 Z190 68) u100 100)⟩,⟨Z1154,(R (R Z5088 u26 26) u90 90),Z1154,Z1154⟩,⟨Z2146,(R (R Z6374 u88 88) u104 104),Z2146,Z2146⟩,⟨(R Z2989 u26 26),Z7125,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z459,Z3990,Z7679,Z459⟩,⟨Z1402,(R (R Z5338 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2319,Z6683,Z2319,Z2319⟩,⟨Z3124,(R (R Z7203 u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),(R Z4748 u76 76),Z7785,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5579 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6966 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),(R Z7281 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z971,Z4891,Z971,Z971⟩,⟨Z1897,(R Z6066 u70 70),Z1897,Z1897⟩,⟨(R u102 Z2791 102),(R Z7041 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3531,(R Z7461 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3767,(R Z7612 u104 104),(R Z270 u38 38)⟩,⟨Z1191,Z5169,Z1191,Z1191⟩,⟨Z2171,Z6535,Z2171,Z2171⟩,⟨Z3018,Z7144,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4142,(R Z7705 u104 104),Z512⟩,⟨(R (R Z1444 u76 76) u90 90),Z5405,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6893 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3182,(R Z7222 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z751 79),Z4781,(R Z7808 u110 110),(R u79 Z751 79)⟩,⟨(R Z1654 u88 88),Z5729,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u36 Z2667 36),(R Z6986 u70 70),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3324,(R (R Z7313 u88 88) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z1025,(R Z4937 u76 76),Z1025,Z1025⟩,⟨Z1978,Z6137,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z7063,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3589,(R Z7500 u88 88),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R (R Z7505 u88 88) u104 104),(R u1 Z6 1)⟩,⟨Z1052,(R Z4946 u76 76),Z1052,Z1052⟩,⟨Z2015,Z6147,Z2015,Z2015⟩,⟨Z2855,Z7070,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z3794,Z7622,(R u15 Z308 15)⟩,⟨Z1196,Z5181,Z1196,Z1196⟩,⟨Z2182,Z6551,Z2182,Z2182⟩,⟨(R u127 Z3049 127),Z7149,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4242,(R Z7716 u104 104),(R u79 Z551 79)⟩,⟨Z1470,(R (R Z5418 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z6898 u70 70),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3195,(R Z7230 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z759 15),Z4788,Z7816,(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5737,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,(R Z6991 u70 70),Z2684,Z2684⟩,⟨Z3373,Z7332,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R (R Z7524 u88 88) u104 104),(R u65 Z31 65)⟩,⟨Z1082,(R Z4988 u76 76),Z1082,Z1082⟩,⟨Z2105,(R Z6211 u82 82),Z2105,Z2105⟩,⟨(R Z2906 u104 104),(R Z7090 u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z367,Z3842,Z7647,Z367⟩,⟨Z1274,(R (R Z5228 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2223,(R Z6603 u104 104),Z2223,Z2223⟩,⟨Z3093,Z7166,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4414 u26 26) u90 90),(R Z7749 u104 104),(R u79 Z646 79)⟩,⟨Z1502,(R (R Z5514 u26 26) u90 90),Z1502,Z1502⟩,⟨(R u113 Z2532 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3228 u110 110),(R Z7252 u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4818 u26 26) u90 90),(R Z7833 u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,Z5835,Z1808,Z1808⟩,⟨(R u49 Z2717 49),(R Z7011 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3434,(R Z7381 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3697,(R (R (R Z7548 u88 88) u104 104) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1111,(R Z5042 u76 76),Z1111,Z1111⟩,⟨Z2135,(R Z6294 u88 88),Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R Z7114 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,Z7666,(R u1 Z426 1)⟩,⟨Z1369,Z5320,Z1369,Z1369⟩,⟨Z2258,(R Z6646 u104 104),Z2258,Z2258⟩,⟨Z3113,(R (R Z7188 u82 82) u88 88),Z3113,Z3113⟩⟩,⟨⟨Z693,Z4698,Z7767,Z693⟩,⟨Z1535,(R (R Z5560 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u49 Z2551 49),(R Z6945 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3253 127),(R Z7269 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z950,Z4858,Z950,Z950⟩,⟨(R u36 Z1832 36),Z5915,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2774 u38 38),(R Z7030 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3495,(R Z7430 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3738,(R Z7565 u88 88),(R u1 Z199 1)⟩,⟨(R Z1179 u88 88),(R (R Z5109 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2151,(R Z6390 u88 88),Z2151,Z2151⟩,⟨Z2997,(R Z7133 u110 110),Z2997,Z2997⟩⟩,⟨⟨(R Z483 u26 26),Z4006,Z7686,(R Z483 u26 26)⟩,⟨Z1413,Z5351,Z1413,Z1413⟩,⟨(R (R Z2344 u110 110) u111 111),Z6703,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u127 Z3151 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4757,(R Z7792 u110 110),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5603,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6975 u70 70) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3294 127),(R Z7286 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z979,(R Z4908 u76 76),Z979,Z979⟩,⟨(R u102 Z1906 102),(R (R Z6074 u70 70) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2798 102),(R Z7047 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3546,(R (R Z7470 u104 104) u110 110),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R Z7509 u88 88),(R u1 Z15 1)⟩,⟨Z1063,(R Z4955 u76 76),Z1063,Z1063⟩,⟨(R (R Z2025 u104 104) u111 111),Z6163,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2870,Z7077,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z328 79),Z3811,Z7632,(R u79 Z328 79)⟩,⟨Z1200,Z5193,Z1200,Z1200⟩,⟨Z2186,Z6567,Z2186,Z2186⟩,⟨(R u127 Z3057 127),(R (R Z7154 u104 104) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4262,Z7724,(R Z562 u76 76)⟩,⟨Z1479,(R (R Z5428 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u49 Z2511 49),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3200,(R (R Z7234 u82 82) u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z764 15),Z4798,(R Z7821 u104 104),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5752,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),(R Z6996 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3380,Z7337,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R Z7528 u88 88),(R u1 Z41 1)⟩,⟨Z1086,(R Z5009 u76 76),Z1086,Z1086⟩,⟨Z2110,(R Z6223 u82 82),Z2110,Z2110⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7094 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z376 u4 4),Z3848,Z7652,(R Z376 u4 4)⟩,⟨(R Z1283 u90 90),Z5236,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2237 u111 111),(R Z6615 u110 110),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3097,Z7171,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z657 79),Z4446,Z7754,(R u79 Z657 79)⟩,⟨Z1509,(R (R Z5525 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u113 Z2538 113),(R Z6927 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),(R Z7257 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4823 u26 26) u90 90),(R Z7839 u110 110),(R Z885 u26 26)⟩,⟨(R Z1813 u100 100),Z5841,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2731 113),(R (R Z7017 u70 70) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3451,Z7390,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R (R Z7553 u88 88) u110 110),(R u65 Z127 65)⟩,⟨(R (R Z1126 u70 70) u88 88),Z5057,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2139,(R Z6353 u88 88),Z2139,Z2139⟩,⟨Z2961,Z7118,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R Z7670 u104 104),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5327 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u112 Z2274 112),Z6655,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3117,(R Z7193 u82 82),Z3117,Z3117⟩⟩,⟨⟨Z709,(R Z4734 u76 76),(R Z7776 u104 104),Z709⟩,⟨(R Z1547 u90 90),(R (R Z5567 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2572 113),(R (R (R Z6952 u70 70) u88 88) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z961,Z4880,Z961,Z961⟩,⟨(R u36 (R Z1843 u4 4) 36),(R (R Z6035 u70 70) u82 82),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R Z2778 u38 38),(R Z7034 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3501,Z7441,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3745,Z7575,(R u65 Z232 65)⟩,⟨Z1184,Z5125,Z1184,Z1184⟩,⟨Z2155,Z6431,Z2155,Z2155⟩,⟨Z3008,Z7137,Z3008,Z3008⟩⟩,⟨⟨Z503,(R (R (R Z4068 u26 26) u76 76) u90 90),Z7692,Z503⟩,⟨(R Z1420 u26 26),Z5392,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2355,(R Z6885 u70 70),Z2355,Z2355⟩,⟨(R u127 Z3162 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4766,(R Z7797 u104 104),(R u79 Z742 79)⟩,⟨Z1627,Z5650,Z1627,Z1627⟩,⟨Z2645,(R Z6979 u70 70),Z2645,Z2645⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7290 u82 82),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z988,(R Z4919 u76 76),Z988,Z988⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z6087 u70 70) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u63 Z2814 63),(R Z7051 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3560,(R Z7479 u110 110),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7513 u88 88),(R u65 Z21 65)⟩,⟨Z1074,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1074,Z1074⟩,⟨(R u36 Z2036 36),(R Z6174 u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2878,(R Z7082 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z340 79),Z3817,Z7637,(R u79 Z340 79)⟩,⟨Z1204,Z5205,Z1204,Z1204⟩,⟨Z2191,Z6579,Z2191,Z2191⟩,⟨Z3068,Z7158,Z3068,Z3068⟩⟩,⟨⟨(R Z587 u4 4),Z4292,Z7730,(R Z587 u4 4)⟩,⟨Z1490,Z5456,Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R (R Z6908 u70 70) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3212,(R Z7238 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4806,(R Z7825 u104 104),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1737 u38 38),Z5821,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2698 u100 100),(R (R Z7002 u70 70) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3397,Z7350,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R Z7534 u88 88),(R u1 Z45 1)⟩,⟨Z1090,(R Z5031 u76 76),Z1090,Z1090⟩,⟨Z2116,Z6242,Z2116,Z2116⟩,⟨(R u49 Z2920 49),Z7106,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3860,(R Z7656 u110 110),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1343,Z5266,Z1343,Z1343⟩,⟨Z2242,(R Z6630 u104 104),Z2242,Z2242⟩,⟨Z3105,(R Z7179 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z671,Z4490,Z7758,Z671⟩,⟨Z1516,(R (R Z5534 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u49 Z2543 49),(R Z6936 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3239 63),(R (R Z7261 u82 82) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z889 u26 26),Z4832,(R Z7845 u110 110),(R Z889 u26 26)⟩,⟨(R u36 Z1819 36),Z5850,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2739 113),(R (R Z7021 u70 70) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,(R Z7403 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3716,(R (R Z7557 u88 88) u110 110),(R u68 Z179 68)⟩,⟨Z1135,Z5075,Z1135,Z1135⟩,⟨Z2143,(R Z6366 u88 88),Z2143,Z2143⟩,⟨Z2986,Z7122,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z450 65),Z3978,(R Z7674 u110 110),(R u65 Z450 65)⟩,⟨Z1399,(R (R Z5333 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2300,Z6671,Z2300,Z2300⟩,⟨Z3121,(R Z7199 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4738 u76 76),(R Z7781 u104 104),(R (R Z721 u70 70) u110 110)⟩,⟨(R Z1551 u90 90),(R (R Z5574 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2594,(R (R Z6957 u70 70) u88 88),Z2594,Z2594⟩,⟨(R u63 Z3266 63),(R Z7278 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z967,Z4887,Z967,Z967⟩,⟨(R Z1893 u38 38),(R (R Z6046 u70 70) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2787 102),(R Z7038 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3517,(R Z7446 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3756,(R Z7598 u104 104),(R Z244 u70 70)⟩,⟨Z1188,Z5147,Z1188,Z1188⟩,⟨Z2165,(R Z6506 u104 104),Z2165,Z2165⟩,⟨(R Z3015 u90 90),(R Z7141 u110 110),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4110 u76 76),Z7702,(R (R Z509 u76 76) u90 90)⟩,⟨Z1438,Z5401,Z1438,Z1438⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6889 u70 70),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3166 127),(R Z7218 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4770 u26 26) u90 90),(R Z7804 u110 110),(R u79 Z747 79)⟩,⟨Z1645,Z5725,Z1645,Z1645⟩,⟨(R u36 Z2664 36),(R Z6983 u70 70),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3318,Z7297,Z3318,Z3318⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4926 u76 76),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z6099 u70 70),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u127 Z2837 127),Z7060,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3582,(R Z7490 u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7519 u88 88),(R u65 Z26 65)⟩,⟨Z1078,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1078,Z1078⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6198 u82 82),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2884,(R Z7086 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z346 79),Z3829,Z7642,(R u79 Z346 79)⟩,⟨(R Z1257 u26 26),Z5219,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2212,Z6594,Z2212,Z2212⟩,⟨Z3085,Z7162,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4314 u26 26) u90 90),Z7738,(R u15 Z621 15)⟩,⟨Z1496,Z5485,Z1496,Z1496⟩,⟨(R u113 Z2528 113),(R (R Z6912 u70 70) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3221,(R Z7245 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z811,Z4812,(R (R Z7829 u104 104) u110 110),Z811⟩,⟨(R Z1762 u100 100),Z5827,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2705 49),(R Z7006 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3418,(R Z7377 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3688,(R (R Z7539 u88 88) u104 104),Z88⟩,⟨Z1094,(R Z5037 u76 76),Z1094,Z1094⟩,⟨Z2130,(R Z6267 u104 104),Z2130,Z2130⟩,⟨(R u113 Z2943 113),Z7110,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R Z7660 u104 104),(R u1 Z414 1)⟩,⟨Z1356,Z5312,Z1356,Z1356⟩,⟨(R u36 Z2251 36),(R (R Z6638 u104 104) u110 110),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3109,(R Z7183 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z689,Z4542,Z7762,Z689⟩,⟨Z1528,(R (R Z5539 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u49 Z2547 49),(R Z6940 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3248 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z940,Z4853,(R Z7850 u110 110),Z940⟩,⟨(R u36 Z1824 36),Z5866,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2753,(R Z7026 u70 70),Z2753,Z2753⟩,⟨Z3488,Z7412,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3722,(R (R Z7561 u88 88) u110 110),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1167,(R (R Z5102 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2147,(R (R Z6375 u88 88) u104 104),Z2147,Z2147⟩,⟨(R Z2990 u26 26),Z7126,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z472,Z3992,Z7680,Z472⟩,⟨Z1403,(R (R Z5339 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2338,Z6687,Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4749 u76 76),Z7786,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5584 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6970 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3273 63),(R Z7282 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z972,Z4896,Z972,Z972⟩,⟨(R u102 Z1899 102),(R Z6067 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2793 102),(R Z7042 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3536,Z7462,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3769,(R (R Z7614 u104 104) u110 110),(R Z271 u38 38)⟩,⟨Z1192,Z5170,Z1192,Z1192⟩,⟨Z2172,Z6539,Z2172,Z2172⟩,⟨(R u63 Z3024 63),(R Z7145 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4146,(R Z7712 u104 104),(R u15 Z518 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5406,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6894 u70 70) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3183,(R Z7225 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z752 79),Z4782,Z7811,(R u79 Z752 79)⟩,⟨Z1655,Z5731,Z1655,Z1655⟩,⟨Z2669,(R Z6987 u70 70),Z2669,Z2669⟩,⟨Z3326,(R Z7318 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z1038,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1038,Z1038⟩,⟨Z1980,Z6139,Z1980,Z1980⟩,⟨(R u127 Z2847 127),(R Z7064 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3591,(R Z7501 u88 88),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31011 ok31011)
