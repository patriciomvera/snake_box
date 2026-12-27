import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s15207 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131949449314368) (lf 90117) (lf 90117)) (node (lf 8389140541) (lf 127555295051826) (lf 8389140541) (lf 8389140541)) (lf 13429788193594314407980) (lf 13087014940)) (node (node (lf 1225023080250851336) (lf 882806688410271800) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12175328513094792527882) (lf 9002857885863061717048) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16443654372) (lf 8053612608)) (node (node (lf 57728185999399) (lf 972852292208951304) (lf 57728185999399) (lf 57728185999399)) (lf 64327672045637) (lf 3260675) (lf 131948912050192)) (node (node (lf 3825623061) (lf 11945787428) (lf 3825623061) (lf 3825623061)) (lf 1990887) (lf 3318163) (lf 92365419708456))) (node (node (node (lf 872488965) (lf 8053850196) (lf 872488965) (lf 872488965)) (node (lf 1441187619047702584) (lf 120958896275516) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449731119) (lf 927836092177694764)) (node (node (lf 12416360585) (lf 972892974609006674) (lf 12416360585) (lf 12416360585)) (node (lf 129755929673868) (lf 9002956967253887303740) (lf 129755929673868) (lf 129755929673868)) (lf 113643749955258445950943320) (lf 10939727956)) (node (node (lf 1400875) (lf 120955675049996) (lf 1400875) (lf 1400875)) (lf 66526426882133) (lf 3522845) (lf 8322285584)) (node (node (lf 7852236821) (lf 972875381952888868) (lf 7852236821) (lf 7852236821)) (lf 16443580645) (lf 3375473) (lf 1080956277599633448))) (node (node (node (lf 2617319431) (lf 891787499385962504) (lf 2617319431) (lf 2617319431)) (node (lf 1630279) (lf 127556637229126) (lf 1630279) (lf 1630279)) (lf 1153054011731837160) (lf 107214598045750)) (node (node (lf 10478164998020038606868) (lf 828737101985251336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 53331750412305) (lf 9003056050843736145988) (lf 53331750412305) (lf 53331750412305)) (lf 68727329235005) (lf 13087244384)) (node (node (lf 59926403964965) (lf 101165002326036) (lf 59926403964965) (lf 59926403964965)) (lf 137453719216330) (lf 3359023) (lf 102258876825628)) (node (node (lf 8120639543) (lf 118753162035236) (lf 8120639543) (lf 8120639543)) (lf 16577781927) (lf 3506557) (lf 1080958476622889004))) (node (node (node (lf 13624500363) (lf 972858889748545556) (lf 13624500363) (lf 13624500363)) (node (lf 7047012361) (lf 134154915053656) (lf 7047012361) (lf 7047012361)) (lf 16846315699) (lf 1080971125435793466)) (node (node (lf 88859811084653856798556166) (lf 127552476479496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1089990970752647314) (lf 9003074085033454960744) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056439) (lf 837764092583575568)) (node (node (lf 61026049810471) (lf 9002812830075578630164) (lf 61026049810471) (lf 61026049810471)) (lf 778331) (lf 3424585) (lf 131949717749788)) (node (node (lf 138001394393259) (lf 103365502009386) (lf 138001394393259) (lf 138001394393259)) (lf 131957033566376) (lf 13086916624) (lf 100063611977782)))) (node (node (node (node (lf 1138821) (lf 113258019848270) (lf 1138821) (lf 1138821)) (node (lf 4094009373) (lf 107764488110136) (lf 4094009373) (lf 4094009373)) (lf 132507057873069) (lf 13087244316)) (node (node (lf 5570453523) (lf 945863680263340100) (lf 5570453523) (lf 5570453523)) (node (lf 15772377291) (lf 8707755016679445807160) (lf 15772377291) (lf 15772377291)) (lf 8121147479) (lf 113260637093966)) (node (node (lf 57727112224777) (lf 9003056017858387312648) (lf 57727112224777) (lf 57727112224777)) (lf 102762974726248130400632852) (lf 3350935) (lf 1080977167783411728)) (node (node (lf 7852236851) (lf 13288128548) (lf 7852236851) (lf 7852236851)) (lf 1990819) (lf 3473761) (lf 927833888658145320))) (node (node (node (lf 1409392645) (lf 1080981565830070358) (lf 1409392645) (lf 1409392645)) (node (lf 1441222253865320504) (lf 108864805060676) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16175194287) (lf 819750800632234030)) (node (node (lf 1777801) (lf 990910671653404760) (lf 1777801) (lf 1777801)) (node (lf 44535523139655) (lf 7969885260326791331908) (lf 44535523139655) (lf 44535523139655)) (lf 113643749955258445145505848) (lf 117658683703382)) (node (node (lf 90068884532266470469812234) (lf 9932406804) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 6510288981) (lf 3227941) (lf 1080956277062172700)) (node (node (lf 1499191) (lf 882806686598234148) (lf 1499191) (lf 1499191)) (lf 16443547845) (lf 3506545) (lf 94564442964012))) (node (node (node (lf 13355786375) (lf 990866691188293640) (lf 13355786375) (lf 13355786375)) (node (lf 1035945575865442498) (lf 118760812511306) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 140753663525096) (lf 107214598307894)) (node (node (lf 221199) (lf 1098953083654012936) (lf 221199) (lf 221199)) (node (lf 7583965201) (lf 9002956972751445442630) (lf 7583965201) (lf 7583965201)) (lf 114852675792889672658288700) (lf 95660598853648)) (node (node (lf 33538124849165) (lf 111060607123476) (lf 33538124849165) (lf 33538124849165)) (lf 68725987057755) (lf 3350935) (lf 8053587996)) (node (node (lf 4362543145) (lf 1044956066809085988) (lf 4362543145) (lf 4362543145)) (lf 8121098345) (lf 3506559) (lf 1080959575597252654))) (node (node (node (lf 24740957921293) (lf 115455096930340) (lf 24740957921293) (lf 24740957921293)) (node (lf 7047159877) (lf 134155988795496) (lf 7047159877) (lf 7047159877)) (lf 8121131123) (lf 113260637044800)) (node (node (lf 127005875314855) (lf 9002812823478508863496) (lf 127005875314855) (lf 127005875314855)) (lf 51132995625029) (lf 8658067577) (lf 1080958476085461008)) (node (node (lf 130853629149350) (lf 9002857866071852417044) (lf 130853629149350) (lf 130853629149350)) (lf 12987084341976450695256) (lf 3260747) (lf 774711500521963560)) (node (node (lf 137451571470514) (lf 118758665027626) (lf 137451571470514) (lf 137451571470514)) (lf 7181262891) (lf 10939727888) (lf 102262903865402)))) (node (node (node (node (lf 1138823) (lf 113258019946574) (lf 1138823) (lf 1138823)) (node (lf 12685099180) (lf 118759604551736) (lf 12685099180) (lf 12685099180)) (lf 16175177901) (lf 92369916002344)) (node (node (lf 1220629) (lf 945864779774967878) (lf 1220629) (lf 1220629)) (node (lf 13624713357) (lf 8560280143281303289912) (lf 13624713357) (lf 13624713357)) (lf 16577880247) (lf 113260637192270)) (node (node (lf 128105521160359) (lf 93467883945996) (lf 128105521160359) (lf 128105521160359)) (lf 135804250415303) (lf 3326221) (lf 131948912214032)) (node (node (lf 4094107685) (lf 14496235556) (lf 4094107685) (lf 4094107685)) (lf 7047258149) (lf 3162467) (lf 92367030485032))) (node (node (node (lf 4630814725) (lf 119854821277786) (lf 4630814725) (lf 4630814725)) (node (lf 1614019) (lf 120959433146436) (lf 1614019) (lf 1614019)) (lf 1974385) (lf 107214061338670)) (node (node (lf 1946378259) (lf 5460866824533992112136) (lf 1946378259) (lf 1946378259)) (node (lf 13893189830) (lf 972885277557784644) (lf 13893189830) (lf 13893189830)) (lf 8389615707) (lf 119857706958938)) (node (node (lf 129205167022219) (lf 81369229459476) (lf 129205167022219) (lf 129205167022219)) (lf 1777878) (lf 3162407) (lf 94563637493788)) (node (node (lf 135801968418983) (lf 972878680487821348) (lf 135801968418983) (lf 135801968418983)) (lf 6912794663) (lf 3449251) (lf 927836087681400876))) (node (node (node (lf 9740061023700435124228) (lf 945832893937762316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 5973270597) (lf 14764703824) (lf 5973270597) (lf 5973270597)) (lf 7718199347) (lf 102265520652346)) (node (node (lf 352291) (lf 101164197019656) (lf 352291) (lf 352291)) (node (lf 50033483997203) (lf 1044953867785797712) (lf 50033483997203) (lf 50033483997203)) (lf 1056879) (lf 8321728528)) (node (node (lf 103915460059277) (lf 120956211920916) (lf 103915460059277) (lf 103915460059277)) (lf 68725718605853) (lf 3473729) (lf 6443139100)) (node (node (lf 12416639145) (lf 103365233573926) (lf 12416639145) (lf 12416639145)) (lf 108807751488355205487820840) (lf 92369915805712) (lf 95665565466670))) (node (node (node (lf 11610988677) (lf 129749620613156) (lf 11610988677) (lf 11610988677)) (node (lf 5973352457) (lf 9002839868166017318962) (lf 5973352457) (lf 5973352457)) (lf 8389599349) (lf 119857706909760)) (node (node (lf 8486285992611741450374) (lf 7305757404690416893960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734814781461) (lf 8658034785) (lf 95663954444304)) (node (node (lf 133603213631667) (lf 1098959680724140052) (lf 133603213631667) (lf 133603213631667)) (lf 876647) (lf 3227987) (lf 774711502937882664)) (node (node (lf 4362575931) (lf 6936777505910978658346) (lf 4362575931) (lf 4362575931)) (lf 15906726059) (lf 102265520603164) (lf 8053751872)))) (node (node (node (node (lf 1335435) (lf 117655797940308) (lf 1335435) (lf 1335435)) (node (lf 1548460) (lf 107764756545596) (lf 1548460) (lf 1548460)) (lf 7584211051) (lf 783720904101576748)) (node (node (lf 10000416900) (lf 1062958370959122502) (lf 10000416900) (lf 10000416900)) (node (lf 14832672909) (lf 7969876248729490063420) (lf 14832672909) (lf 14832672909)) (lf 66528306077785) (lf 117660831105108)) (node (node (lf 127555698237606) (lf 108861046964236) (lf 127555698237606) (lf 127555698237606)) (lf 135254427492550) (lf 3522833) (lf 119853210615824)) (node (node (lf 7852204069) (lf 16375513124) (lf 7852204069) (lf 7852204069)) (lf 7852564549) (lf 3211625) (lf 963862687287787560))) (node (node (node (lf 10000375941) (lf 630578720997998600) (lf 10000375941) (lf 10000375941)) (node (lf 1613893) (lf 111063962566726) (lf 1613893) (lf 1613893)) (lf 13577380161132323209296) (lf 107214061436974)) (node (node (lf 51129237020685) (lf 666607514057605128) (lf 51129237020685) (lf 51129237020685)) (node (lf 6510223439) (lf 9002956971651933814852) (lf 6510223439) (lf 6510223439)) (lf 16846250203) (lf 119859854671962)) (node (node (lf 8633913991695749628042) (lf 1098959680723779604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 104576584825608357357895706) (lf 3457321) (lf 94566321848348)) (node (node (lf 135252212596902) (lf 1098979471933243428) (lf 135252212596902) (lf 135252212596902)) (lf 15638257831) (lf 3375485) (lf 981879285088993324))) (node (node (node (lf 5033271307) (lf 882786897200971796) (lf 5033271307) (lf 5033271307)) (node (lf 7047094343) (lf 134154512400466) (lf 7047094343) (lf 7047094343)) (lf 16443662515) (lf 107214866645050)) (node (node (lf 1466531) (lf 111059801817096) (lf 1466531) (lf 1466531)) (node (lf 133605361377491) (lf 8117540285406610391122) (lf 133605361377491) (lf 133605361377491)) (lf 115457138689183988937637950) (lf 963862685005709328)) (node (node (lf 129754989961386) (lf 6936777493816350752788) (lf 129754989961386) (lf 129754989961386)) (lf 68725718556701) (lf 3178821) (lf 1080983764853276700)) (node (node (lf 94905178124558541550665754) (lf 9002812839971183280166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1080992019110461608) (lf 10939269136) (lf 100062001102902))) (node (node (node (lf 5301739535) (lf 778320) (lf 5301739535) (lf 5301739535)) (node (lf 12101532530699875680264) (lf 9002983983354093436978) (lf 12101532530699875680264) (lf 12101532530699875680264)) (lf 8389566549) (lf 6442999872)) (node (node (lf 31338833174565) (lf 9002893888271801679880) (lf 31338833174565) (lf 31338833174565)) (lf 51133264076821) (lf 8657838145) (lf 100063611633680)) (node (node (lf 1089973376418857106) (lf 801731996492808228) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1990885) (lf 3424599) (lf 8855256902879259574312)) (node (node (lf 8389107771) (lf 107764085456946) (lf 8389107771) (lf 8389107771)) (lf 1941613) (lf 13086916636) (lf 119854821228608))))) (node (node (node (node (node (lf 90119) (lf 8322482240) (lf 90119) (lf 90119)) (node (lf 35738221912093) (lf 129754318340146) (lf 35738221912093) (lf 35738221912093)) (lf 13429788191944845590572) (lf 10939727900)) (node (node (lf 1225023080250834952) (lf 945857083193573432) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12175328519691862294538) (lf 7969876246530466807864) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16443654372) (lf 13087211584)) (node (node (lf 57727112241161) (lf 1098953083654373384) (lf 57727112241161) (lf 57727112241161)) (lf 51132995510293) (lf 3285391) (lf 8053587984)) (node (node (lf 7852204083) (lf 12348489764) (lf 7852204083) (lf 7852204083)) (lf 1892515) (lf 3375457) (lf 1080956277062369320))) (node (node (node (lf 1409359877) (lf 8322285652) (lf 1409359877) (lf 1409359877)) (node (lf 11806492703664705601592) (lf 127555966140476) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16175194347) (lf 981879287706239020)) (node (node (lf 14563844233) (lf 990907373118521426) (lf 14563844233) (lf 14563844233)) (node (lf 129757137682572) (lf 8560262131081817030716) (lf 129757137682572) (lf 129757137682572)) (lf 113643749955258445950943288) (lf 13087211604)) (node (node (lf 32438747504683) (lf 127552744914956) (lf 32438747504683) (lf 32438747504683)) (lf 6510288983) (lf 3490079) (lf 131949449314320)) (node (node (lf 7852040213) (lf 1044932977064558628) (lf 7852040213) (lf 7852040213)) (lf 15638241477) (lf 3441009) (lf 1080956277868068904))) (node (node (node (lf 4764803079) (lf 909801897895477256) (lf 4764803079) (lf 4764803079)) (node (lf 5839118407) (lf 129755660517446) (lf 5839118407) (lf 5839118407)) (lf 132507124990184) (lf 927848737836482614)) (node (node (lf 10478164998020038606860) (lf 891787497707962376) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 62127843434513) (lf 7969903275824812474438) (lf 62127843434513) (lf 62127843434513)) (lf 68726792364093) (lf 10939760760)) (node (node (lf 33538124898317) (lf 103364025614356) (lf 33538124898317) (lf 33538124898317)) (lf 137453652033738) (lf 3424565) (lf 102262634922012)) (node (node (lf 35737953558569) (lf 134148203872292) (lf 35737953558569) (lf 35737953558569)) (lf 15503777959) (lf 3539325) (lf 1080958476891324460))) (node (node (node (lf 1155085) (lf 1044916484390510612) (lf 1155085) (lf 1155085)) (node (lf 5973352517) (lf 127558113624156) (lf 5973352517) (lf 5973352517)) (lf 16309182643) (lf 107214866939962)) (node (node (lf 88859811120682653817520134) (lf 129751499767816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 51133264076883) (lf 2056431) (lf 94562295316496)) (node (node (lf 11142328850567594852366) (lf 828743700665794580) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 778327) (lf 3457353) (lf 8322482204)) (node (node (lf 138001260109995) (lf 107763548586026) (lf 138001260109995) (lf 138001260109995)) (lf 1925227) (lf 119857706909712) (lf 100063880609846)))) (node (node (node (node (lf 1204357) (lf 981897974907617358) (lf 1204357) (lf 1204357)) (node (lf 8389107757) (lf 108863999754296) (lf 8389107757) (lf 8389107757)) (lf 15906726061) (lf 774711505823563816)) (node (node (lf 12013707411) (lf 972885278027612228) (lf 12013707411) (lf 12013707411)) (node (lf 8634058124478159274122) (lf 9002902921859335503928) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147447) (lf 113262784577614)) (node (node (lf 57728185999369) (lf 666609713080860684) (lf 57728185999369) (lf 57728185999369)) (lf 102762974726248130400518164) (lf 3293449) (lf 113257751363600)) (node (node (lf 3422855189) (lf 13556596772) (lf 3422855189) (lf 3422855189)) (lf 8929278100447367282850) (lf 3490145) (lf 8855364989270316662824))) (node (node (node (lf 2483134469) (lf 117655798022230) (lf 2483134469) (lf 2483134469)) (node (lf 565315) (lf 13153992772) (lf 565315) (lf 565315)) (lf 16040943823) (lf 837765199141748782)) (node (node (lf 1777849) (lf 1044953867785855064) (lf 1777849) (lf 1777849)) (node (lf 100949364644900102929465358) (lf 8117459212916736180292) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 113643749955257345633878072) (lf 117660831187030)) (node (node (lf 102816082665643) (lf 801722100888141844) (lf 102816082665643) (lf 102816082665643)) (lf 66526963769429) (lf 3260709) (lf 92367030124572)) (node (node (lf 65424633258023) (lf 891813885987192868) (lf 65424633258023) (lf 65424633258023)) (lf 7047274535) (lf 3539313) (lf 1080958476085624876))) (node (node (node (lf 13356032135) (lf 1044909887320743944) (lf 13356032135) (lf 13356032135)) (node (lf 1035941177349128326) (lf 134153975529546) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1990771) (lf 1080963977066709046)) (node (node (lf 10551960982613441822734) (lf 91268592222216) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 62128917192721) (lf 8117540278809540624454) (lf 62128917192721) (lf 62128917192721)) (lf 114852675792889672121417788) (lf 5637373968)) (node (node (lf 59927477723173) (lf 9932767252) (lf 59927477723173) (lf 59927477723173)) (lf 53332555816989) (lf 3375425) (lf 8322023452)) (node (node (lf 8120705081) (lf 1099005860212703268) (lf 8120705081) (lf 8120705081)) (lf 66528037642281) (lf 94568939282476) (lf 95665565204526))) (node (node (node (lf 9887652990688889487364) (lf 118753631862820) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 5973254153) (lf 134156257230956) (lf 5973254153) (lf 5973254153)) (lf 8389566579) (lf 113262784528448)) (node (node (lf 100617059360903) (lf 8117396129536604045320) (lf 100617059360903) (lf 100617059360903)) (lf 64327672045651) (lf 8658067553) (lf 94566053412880)) (node (node (lf 15973343402) (lf 9002893894868871446548) (lf 15973343402) (lf 15973343402)) (lf 12987084341976450695248) (lf 3293515) (lf 7895981175048344272936)) (node (node (lf 137451571470506) (lf 127554758180906) (lf 137451571470506) (lf 137451571470506)) (lf 16040960235) (lf 10939760656) (lf 113256140750912)))) (node (node (node (node (lf 1204359) (lf 1080977168320561230) (lf 1204359) (lf 1204359)) (node (lf 12685099180) (lf 127555697705016) (lf 12685099180) (lf 12685099180)) (lf 15906676909) (lf 1080956280485314600)) (node (node (lf 1946329107) (lf 972886377539240006) (lf 1946329107) (lf 1946329107)) (node (lf 15906611403) (lf 9003002001051137835064) (lf 15906611403) (lf 15906611403)) (lf 16577781975) (lf 113262784675918)) (node (node (lf 128104447402121) (lf 101164465455116) (lf 128104447402121) (lf 128104447402121)) (lf 1108004270019068102) (lf 3408145) (lf 8053751824)) (node (node (lf 4094107669) (lf 14764703780) (lf 4094107669) (lf 4094107669)) (lf 7852630117) (lf 3228003) (lf 92367298920488))) (node (node (node (lf 9463472261) (lf 119855089713242) (lf 9463472261) (lf 9463472261)) (node (lf 1630403) (lf 127556503011396) (lf 1630403) (lf 1630403)) (lf 62129722695761) (lf 981880387217866798)) (node (node (lf 3959660571) (lf 630578717038575624) (lf 3959660571) (lf 3959660571)) (node (lf 15973605578) (lf 1098986069003206724) (lf 15973605578) (lf 15973605578)) (lf 8389615675) (lf 119859854442586)) (node (node (lf 8633913991695816810658) (lf 945837291111481364) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 1794139) (lf 3227943) (lf 981879282806915100)) (node (node (lf 101167352135846) (lf 990893079265738788) (lf 101167352135846) (lf 101167352135846)) (lf 16040927463) (lf 3473785) (lf 94564443127852))) (node (node (node (lf 11342520455) (lf 972854491702034444) (lf 11342520455) (lf 11342520455)) (node (lf 7047012421) (lf 15570108496) (lf 7047012421) (lf 7047012421)) (lf 16577896691) (lf 107214866481210)) (node (node (lf 417827) (lf 103363220307976) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 1062968266563715152) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1007735) (lf 774711497837576208)) (node (node (lf 130304812884139) (lf 127553281785876) (lf 130304812884139) (lf 130304812884139)) (lf 68725987057749) (lf 3506497) (lf 131948912214044)) (node (node (lf 12416630952) (lf 118758396592166) (lf 12416630952) (lf 12416630952)) (lf 132506789404841) (lf 100066497314832) (lf 1080959576402952238))) (node (node (node (lf 94567463469188) (lf 990885382885965866) (lf 94567463469188) (lf 94567463469188)) (node (lf 7047094281) (lf 9002857882564526833714) (lf 7047094281) (lf 7047094281)) (lf 8121131109) (lf 119859854393408)) (node (node (lf 8486322021408760414342) (lf 846751502105542664) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 64327135158293) (lf 8658034753) (lf 95665565057040)) (node (node (lf 837769598262853778) (lf 9002983966861419020308) (lf 837769598262853778) (lf 837769598262853778)) (lf 106994141370981130044981282) (lf 3277139) (lf 774711503206318120)) (node (node (lf 35738222026781) (lf 9002857878166480322602) (lf 35738222026781) (lf 35738222026781)) (lf 16846250155) (lf 10939269148) (lf 8322187328)))) (node (node (node (node (lf 1335443) (lf 119853210615892) (lf 1335443) (lf 1335443)) (node (lf 532543) (lf 108864268189756) (lf 532543) (lf 532543)) (lf 7584211047) (lf 819749701120606252)) (node (node (lf 1220745) (lf 945866978798223434) (lf 1220745) (lf 1220745)) (node (lf 15906414733) (lf 9002893916859104002108) (lf 15906414733) (lf 15906414733)) (lf 66528306077753) (lf 119859854393428)) (node (node (lf 127554691580040) (lf 111060070252556) (lf 127554691580040) (lf 127554691580040)) (lf 135254360342726) (lf 3391773) (lf 119855089664016)) (node (node (lf 7852204053) (lf 828760191729549348) (lf 7852204053) (lf 7852204053)) (lf 7852564517) (lf 3178861) (lf 8855419032465845207080))) (node (node (node (lf 13221601413) (lf 666607518017028104) (lf 13221601413) (lf 13221601413)) (node (lf 11953940565910645915652) (lf 13288210502) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13577380161132188991568) (lf 95668451344430)) (node (node (lf 51131384569877) (lf 81372987424776) (lf 51131384569877) (lf 51131384569877)) (node (lf 7583965263) (lf 8117540277710028996676) (lf 7583965263) (lf 7583965263)) (lf 16846250171) (lf 10939727968)) (node (node (lf 1417261) (lf 91269397528596) (lf 1417261) (lf 1417261)) (lf 121510733439179) (lf 3162411) (lf 95663954444316)) (node (node (lf 1515577) (lf 972880879511109668) (lf 1515577) (lf 1515577)) (lf 16040911047) (lf 3391869) (lf 1080958476085887020))) (node (node (node (lf 5033517067) (lf 891794096455729172) (lf 5033517067) (lf 5033517067)) (node (lf 5436399625) (lf 120960775323736) (lf 5436399625) (lf 5436399625)) (lf 16577880275) (lf 981891933633462330)) (node (node (lf 88255274378863047984037892) (lf 9127460872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410953375891) (lf 9002984000946279481426) (lf 120410953375891) (lf 120410953375891)) (lf 2105595) (lf 92365419511824)) (node (node (lf 129753983303820) (lf 7231925398996240449556) (lf 129753983303820) (lf 129753983303820)) (lf 12839492374438441861204) (lf 3227973) (lf 119855089664028)) (node (node (lf 94905178124558541550600218) (lf 7969885243834116915238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1080992019110461608) (lf 13086752784) (lf 100063611715638))) (node (node (node (lf 5301985295) (lf 14496292952) (lf 5301985295) (lf 5301985295)) (node (lf 1663051) (lf 9003056040948131495986) (lf 1663051) (lf 1663051)) (lf 16443654372) (lf 13087014976)) (node (node (lf 22542605918217) (lf 7748524298456525225992) (lf 22542605918217) (lf 22542605918217)) (lf 64327403610181) (lf 2105584) (lf 113254932676624)) (node (node (lf 8929061901273685835922) (lf 1098969576328445988) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1876163) (lf 3359067) (lf 819747499211669544)) (node (node (lf 68723570860061) (lf 11946033202) (lf 68723570860061) (lf 68723570860061)) (lf 68727060930661) (lf 119857706909724) (lf 131948912312384))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113256140800078) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 68723839311917) (lf 134152364916786) (lf 68723839311917) (lf 68723839311917)) (lf 13429788193594314358828) (lf 13087211548)) (node (node (lf 1204243) (lf 1044936275599810616) (lf 1204243) (lf 1204243)) (node (lf 14698537163) (lf 9002893914660080746552) (lf 14698537163) (lf 14698537163)) (lf 2007268) (lf 10939760704)) (node (node (lf 31338833158153) (lf 8560262102494514708488) (lf 31338833158153) (lf 31338833158153)) (lf 64327672045589) (lf 3293443) (lf 981897974504865808)) (node (node (lf 4094058533) (lf 12616957988) (lf 4094058533) (lf 4094058533)) (lf 1990891) (lf 3408225) (lf 92367030321192))) (node (node (node (lf 2483101701) (lf 131949449314388) (lf 2483101701) (lf 2483101701)) (node (lf 11806492703664705601592) (lf 129754989428796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16175194343) (lf 94568939520044)) (node (node (lf 14564139157) (lf 1044950569250971730) (lf 14564139157) (lf 14564139157)) (node (lf 129757137633420) (lf 9002983988851651575868) (lf 129757137633420) (lf 129757137633420)) (lf 113643749955258445950812216) (lf 10939760724)) (node (node (lf 58827831894059) (lf 129751768203276) (lf 58827831894059) (lf 58827831894059)) (lf 66526963769431) (lf 3178789) (lf 774711497837576220)) (node (node (lf 11363716799950563344404) (lf 1098976173398310948) (lf 11363716799950563344404) (lf 11363716799950563344404)) (lf 16443613413) (lf 3457393) (lf 92367299215400))) (node (node (node (lf 4765048839) (lf 945830694914506760) (lf 4765048839) (lf 4765048839)) (node (lf 127008023109831) (lf 134153707094086) (lf 127008023109831) (lf 127008023109831)) (lf 140753663541484) (lf 107214598209590)) (node (node (lf 10478164998020038557708) (lf 74772159692808) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 7584096337) (lf 972886377069412422) (lf 7584096337) (lf 7584096337)) (lf 114852675792889672658419804) (lf 13087244408)) (node (node (lf 59927477723179) (lf 107762072190996) (lf 59927477723179) (lf 59927477723179)) (lf 1810525) (lf 3359035) (lf 102262903357468)) (node (node (lf 66524816023607) (lf 1098993765584617508) (lf 66524816023607) (lf 66524816023607)) (lf 9076870068535266164902) (lf 3359103) (lf 94566322470956))) (node (node (node (lf 15944059559947) (lf 108858027065380) (lf 15944059559947) (lf 15944059559947)) (node (lf 7047094341) (lf 134155183489116) (lf 7047094341) (lf 7047094341)) (lf 9224480056519836713138) (lf 102265521143866)) (node (node (lf 100617059377319) (lf 134149546344456) (lf 100617059377319) (lf 100617059377319)) (lf 48933972369477) (lf 2023663) (lf 927836086473162768)) (node (node (lf 11142328850567594819598) (lf 8117396136133673811988) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 778319) (lf 3162443) (lf 6715389554328785485864)) (node (node (lf 103366643826858) (lf 108863060230186) (lf 103366643826858) (lf 103366643826858)) (lf 7315742795) (lf 10939531280) (lf 102262634971194)))) (node (node (node (node (lf 1335429) (lf 1080977167783559246) (lf 1335429) (lf 1335429)) (node (lf 8389107741) (lf 12348686392) (lf 8389107741) (lf 8389107741)) (lf 16175177957) (lf 819747502097350696)) (node (node (lf 14161191059) (lf 1044942872669577284) (lf 14161191059) (lf 14161191059)) (node (lf 14832722117) (lf 1098979471933440056) (lf 14832722117) (lf 14832722117)) (lf 7986896951) (lf 963883583041880142)) (node (node (lf 10920940896786378440712) (lf 81373255860236) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 103367511432038939215151126) (lf 3178765) (lf 113258019799056)) (node (node (lf 7852154917) (lf 655396) (lf 7852154917) (lf 7852154917)) (lf 1876069) (lf 3514795) (lf 92365419872296))) (node (node (node (lf 2483200005) (lf 117656066457686) (lf 2483200005) (lf 2483200005)) (node (lf 614467) (lf 115461874925636) (lf 614467) (lf 614467)) (lf 16040911055) (lf 95668450885678)) (node (node (lf 14564139145) (lf 1062968266563772504) (lf 14564139145) (lf 14564139145)) (node (lf 100949364644900102929432590) (lf 9002902928456405270596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2056315) (lf 117660831383638)) (node (node (lf 96218878664843) (lf 846758097832935444) (lf 96218878664843) (lf 96218878664843)) (lf 8120901717) (lf 3309861) (lf 92367298560028)) (node (node (lf 65424633258007) (lf 101160438923300) (lf 65424633258007) (lf 65424633258007)) (lf 7986798663) (lf 3252619) (lf 94566053576748))) (node (node (node (lf 1122313) (lf 1062924286098661384) (lf 1122313) (lf 1122313)) (node (lf 1035945575395639430) (lf 14093533264) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7852679251) (lf 100066497855542)) (node (node (lf 303139) (lf 93467615510536) (lf 303139) (lf 303139)) (node (lf 1728595) (lf 8560262136579375169606) (lf 1728595) (lf 1728595)) (lf 114852675792886373586534460) (lf 119852807454736)) (node (node (lf 59926403915789) (lf 115458653700116) (lf 59926403915789) (lf 59926403915789)) (lf 68725718605909) (lf 3408193) (lf 113258019799068)) (node (node (lf 8120639529) (lf 97867675353126) (lf 8120639529) (lf 8120639529)) (lf 7584161833) (lf 10939293760) (lf 95665833639982))) (node (node (node (lf 9887652997286160605194) (lf 120952655151140) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7046995977) (lf 6936804531906789441586) (lf 7046995977) (lf 7046995977)) (lf 68727597867109) (lf 13086916672)) (node (node (lf 6715398561535624495238) (lf 9002839845076273135624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 51132995624981) (lf 8658067521) (lf 94566321848336)) (node (node (lf 15973343398) (lf 7748524305053594992660) (lf 15973343398) (lf 15973343398)) (lf 12987084341976450662480) (lf 3457359) (lf 774711501327269928)) (node (node (lf 137451504287914) (lf 129753781469226) (lf 137451504287914) (lf 137451504287914)) (lf 16846266603) (lf 94568939094044) (lf 113257751363648)))) (node (node (node (node (lf 1335431) (lf 113258020143182) (lf 1335431) (lf 1335431)) (node (lf 1548474) (lf 129754720993336) (lf 1548474) (lf 1548474)) (lf 1080994218402152620) (lf 92369916461096)) (node (node (lf 1946329093) (lf 990900776048754758) (lf 1946329093) (lf 1946329093)) (node (lf 15906463885) (lf 7305793462074738245692) (lf 15906463885) (lf 15906463885)) (lf 16577781943) (lf 1080977171206242382)) (node (node (lf 128105521160329) (lf 103363488743436) (lf 128105521160329) (lf 128105521160329)) (lf 118761685926086) (lf 3457297) (lf 8322187280)) (node (node (lf 7852236857) (lf 15570108452) (lf 7852236857) (lf 7852236857)) (lf 7315693637) (lf 3309923) (lf 963862685677174824))) (node (node (node (lf 10000343173) (lf 1080983765658763354) (lf 10000343173) (lf 10000343173)) (node (lf 1663171) (lf 129755526299716) (lf 1663171) (lf 1663171)) (lf 13577312605488510992464) (lf 95663954444323)) (node (node (lf 6107144219) (lf 76974940848136) (lf 6107144219) (lf 6107144219)) (node (lf 15973605574) (lf 7969939303522319876164) (lf 15973605574) (lf 15973605574)) (lf 16846315739) (lf 119859854639194)) (node (node (lf 8633859947400709554314) (lf 972858889278357524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 51133398278219) (lf 3326247) (lf 94564442800156)) (node (node (lf 135252279746738) (lf 1044936275599491108) (lf 135252279746738) (lf 135252279746738)) (lf 16577798375) (lf 3539321) (lf 94566053740588))) (node (node (node (lf 92368171745412) (lf 990868890211549196) (lf 92368171745412) (lf 92368171745412)) (node (lf 4765294601) (lf 15838576720) (lf 4765294601) (lf 4765294601)) (lf 16846332147) (lf 927848738104918074)) (node (node (lf 1368227) (lf 107761266884616) (lf 1368227) (lf 1368227)) (node (lf 102158438020455122562727954) (lf 1098997064119550032) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1007727) (lf 92363272028176)) (node (node (lf 130303739125901) (lf 129752305074196) (lf 130303739125901) (lf 130303739125901)) (lf 53332555767837) (lf 3522881) (lf 8322187292)) (node (node (lf 1531963) (lf 127554489745446) (lf 1531963) (lf 1531963)) (lf 132506789388457) (lf 102265520603152) (lf 95665834098734))) (node (node (node (lf 1140973575) (lf 12617244732) (lf 1140973575) (lf 1140973575)) (node (lf 7047159817) (lf 9002893911361545863218) (lf 7047159817) (lf 7047159817)) (lf 8121131093) (lf 6442975267)) (node (node (lf 8486322024707295297670) (lf 7969840191345168711688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 51133264076869) (lf 8657969249) (lf 95665833492496)) (node (node (lf 1089973376620322978) (lf 9003056024455457079316) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1892581) (lf 3391829) (lf 819747495453573160)) (node (node (lf 68723839311931) (lf 101167015591986) (lf 68723839311931) (lf 68723839311931)) (lf 15772246187) (lf 13086752796) (lf 117654187327552)))) (node (node (node (node (lf 1597587) (lf 119855089664084) (lf 1597587) (lf 1597587)) (node (lf 516155) (lf 12617121852) (lf 516155) (lf 516155)) (lf 7584211023) (lf 837764099630121004)) (node (node (lf 1515669) (lf 972888576562495562) (lf 1515669) (lf 1515669)) (node (lf 129757137682628) (lf 891816085681651772) (lf 129757137682628) (lf 129757137682628)) (lf 66528305946681) (lf 13087014996)) (node (node (lf 1044936279962468488) (lf 9395896332) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1777753) (lf 3473693) (lf 131948912312336)) (node (node (lf 4093943829) (lf 846774590507466788) (lf 4093943829) (lf 4093943829)) (lf 6778560549) (lf 3244397) (lf 1080956277062631464))) (node (node (node (lf 13221666949) (lf 74773166325768) (lf 13221666949) (lf 13221666949)) (node (lf 15369543813) (lf 118760544075846) (lf 15369543813) (lf 15369543813)) (lf 132507192107241) (lf 95668451377198)) (node (node (lf 51131384569869) (lf 9127100424) (lf 51131384569869) (lf 51131384569869)) (node (lf 5436465169) (lf 9002983993249698086980) (lf 5436465169) (lf 5436465169)) (lf 16846119099) (lf 13087211616)) (node (node (lf 33538124898341) (lf 93468420816916) (lf 33538124898341) (lf 33538124898341)) (lf 1126020867820241098) (lf 3244331) (lf 1080959575597105180)) (node (node (lf 4362543159) (lf 1098981670956531748) (lf 4362543159) (lf 4362543159)) (lf 16040911015) (lf 3416479) (lf 94566053838892))) (node (node (node (lf 11476770955) (lf 909808494965243924) (lf 11476770955) (lf 11476770955)) (node (lf 7047159879) (lf 127557845188696) (lf 7047159879) (lf 7047159879)) (lf 16577880243) (lf 102265520914490)) (node (node (lf 1368103) (lf 118756383326216) (lf 1368103) (lf 1368103)) (node (lf 1089990970954113218) (lf 9003002015344788996178) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2105591) (lf 1080956277062172688)) (node (node (lf 129754989961356) (lf 7969795161945964691476) (lf 129754989961356) (lf 129754989961356)) (lf 1810650) (lf 3260741) (lf 131948912312348)) (node (node (lf 103916399648939) (lf 972868784883367974) (lf 103916399648939) (lf 103916399648939)) (lf 128108541542568) (lf 113260637044752) (lf 100063880151094))) (node (node (node (lf 44531361882121) (lf 15838576735) (lf 44531361882121) (lf 44531361882121)) (node (lf 50033081278475) (lf 7969840217733447778360) (lf 50033081278475) (lf 50033081278475)) (lf 16443654372) (lf 8053588003)) (node (node (lf 57727112241189) (lf 7969885227341442498568) (lf 57727112241189) (lf 57727112241189)) (lf 48933972254741) (lf 3219847) (lf 5637668880)) (node (node (lf 4094107699) (lf 11408850980) (lf 4094107699) (lf 4094107699)) (lf 1876131) (lf 3391835) (lf 8855274917277769089064)) (node (node (lf 4362575917) (lf 118759201898546) (lf 4362575917) (lf 4362575917)) (lf 13429788193594314408036) (lf 119859854393372) (lf 8053850176))))) (node (node (node (node (node (lf 1106053) (lf 113257751412814) (lf 1106053) (lf 1106053)) (node (lf 68723839311901) (lf 103366441533496) (lf 68723839311901) (lf 68723839311901)) (lf 16175177963) (lf 10939760668)) (node (node (lf 5570207763) (lf 891820484734795844) (lf 5570207763) (lf 5570207763)) (node (lf 13893197963) (lf 8117459206319666413624) (lf 13893197963) (lf 13893197963)) (lf 2023543) (lf 13087244352)) (node (node (lf 57728185999397) (lf 8560280116893024223240) (lf 57728185999397) (lf 57728185999397)) (lf 64327135043605) (lf 3318163) (lf 113256140750864)) (node (node (lf 4094058517) (lf 13153894436) (lf 4094058517) (lf 4094058517)) (lf 1990851) (lf 3440993) (lf 92367298756648))) (node (node (node (lf 4630585349) (lf 131949717749844) (lf 4630585349) (lf 4630585349)) (node (lf 1441222253865320508) (lf 134153036005436) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 16175194319) (lf 94568939749420)) (node (node (lf 1515657) (lf 1062964968028889170) (lf 1515657) (lf 1515657)) (node (lf 1695823) (lf 9003056046445689634876) (lf 1695823) (lf 1695823)) (lf 113643491687329514818043960) (lf 13087244372)) (node (node (lf 90068884478223274941366282) (lf 134149814779916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8120901719) (lf 3195173) (lf 92363272028188)) (node (node (lf 11363716799950965997588) (lf 846777889042399268) (lf 11363716799950965997588) (lf 11363716799950965997588)) (lf 15906676933) (lf 3482023) (lf 819749695819005996))) (node (node (node (lf 11208302727) (lf 972852292678778888) (lf 11208302727) (lf 11208302727)) (node (lf 118211393151111) (lf 13556645962) (lf 118211393151111) (lf 118211393151111)) (lf 140753663541480) (lf 100066497658934)) (node (node (lf 221207) (lf 990866690986508296) (lf 221207) (lf 221207)) (node (lf 6510223377) (lf 7969939304621831503942) (lf 6510223377) (lf 6510223377)) (lf 114852675792889672658419772) (lf 94560953008144)) (node (node (lf 59926403964941) (lf 108861583835156) (lf 59926403964941) (lf 59926403964941)) (lf 53332555817045) (lf 3522875) (lf 6442975260)) (node (node (lf 66524279136297) (lf 1098997064119549988) (lf 66524279136297) (lf 66524279136297)) (lf 1908841) (lf 3383707) (lf 95663954591790))) (node (node (node (lf 15944059559941) (lf 111057050353700) (lf 15944059559941) (lf 15944059559941)) (node (lf 5436383241) (lf 129757942218856) (lf 5436383241) (lf 5436383241)) (lf 2007157) (lf 107214866972730)) (node (node (lf 100616656707719) (lf 6789203534629336137736) (lf 100616656707719) (lf 100616656707719)) (lf 64327403610195) (lf 140754267586798) (lf 94564442800144)) (node (node (lf 11745444006) (lf 7969840197942238478356) (lf 11745444006) (lf 11745444006)) (lf 106390194929471084095537232) (lf 3244363) (lf 774711499179786280)) (node (node (lf 1126003273486450858) (lf 11409162282) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7315742763) (lf 131952334995472) (lf 102262903406650)))) (node (node (node (node (lf 1597573) (lf 113257751511118) (lf 1597573) (lf 1597573)) (node (lf 68723570745373) (lf 115461069619256) (lf 68723570745373) (lf 68723570745373)) (lf 132507057823917) (lf 837761900606865448)) (node (node (lf 14161436819) (lf 909835982755938374) (lf 14161436819) (lf 14161436819)) (node (lf 15906463941) (lf 8117513249515194957880) (lf 15906463941) (lf 15906463941)) (lf 16577880279) (lf 981897981551394894)) (node (node (lf 101716168335497) (lf 9395535884) (lf 101716168335497) (lf 101716168335497)) (lf 119311441748167) (lf 3244301) (lf 6443139088)) (node (node (lf 7852154901) (lf 14093533220) (lf 7852154901) (lf 7852154901)) (lf 7315726437) (lf 3539297) (lf 1080956277062533160))) (node (node (node (lf 4630683653) (lf 1080983764853325914) (lf 4630683653) (lf 4630683653)) (node (lf 680003) (lf 118760409858116) (lf 680003) (lf 680003)) (lf 16040714415) (lf 107214061174830)) (node (node (lf 118759605043336) (lf 1044956066809110620) (lf 118759605043336) (lf 118759605043336)) (node (lf 130855776895174) (lf 9002920942854914785348) (lf 130855776895174) (lf 130855776895174)) (lf 8389615723) (lf 117660831416406)) (node (node (lf 129204227498123) (lf 882786895388770324) (lf 129204227498123) (lf 129204227498123)) (lf 8120967257) (lf 3326245) (lf 94562295316508)) (node (node (lf 101717107957927) (lf 945857082320945188) (lf 101717107957927) (lf 101717107957927)) (lf 7986798631) (lf 3424633) (lf 94566322012204))) (node (node (node (lf 2751602697) (lf 891789698409218060) (lf 2751602697) (lf 2751602697)) (node (lf 5436399685) (lf 14496235600) (lf 5436399685) (lf 5436399685)) (lf 7986896947) (lf 107214598537270)) (node (node (lf 319523) (lf 97865662087176) (lf 319523) (lf 319523)) (node (lf 50033618231379) (lf 9002983994349209714758) (lf 50033618231379) (lf 50033618231379)) (lf 1056887) (lf 6442680336)) (node (node (lf 59927477723149) (lf 118757188632596) (lf 59927477723149) (lf 59927477723149)) (lf 51133398294557) (lf 3440961) (lf 119852807913500)) (node (node (lf 66524816023593) (lf 101166210285606) (lf 66524816023593) (lf 66524816023593)) (lf 8121032745) (lf 10938974224) (lf 1080959575597514798))) (node (node (node (lf 9887652997286160605188) (lf 127550328922148) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7047159889) (lf 7231952437086679138354) (lf 7047159889) (lf 7047159889)) (lf 68727597867093) (lf 117660831105088)) (node (node (lf 8486322024707362447522) (lf 7231970428395444469768) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 64327135158341) (lf 8658034801) (lf 95661806960656)) (node (node (lf 1466419) (lf 9002902902068126203924) (lf 1466419) (lf 1466419)) (lf 876645) (lf 3490127) (lf 8855211866882985787432)) (node (node (lf 1548349) (lf 134151828045866) (lf 1548349) (lf 1548349)) (lf 15906726091) (lf 95668450738204) (lf 131948912214080)))) (node (node (node (node (lf 1204363) (lf 117654187327572) (lf 1204363) (lf 1204363)) (node (lf 12685099180) (lf 134152767569976) (lf 12685099180) (lf 12685099180)) (lf 1957999) (lf 92369916493864)) (node (node (lf 5704491029) (lf 1044943972181205062) (lf 5704491029) (lf 5704491029)) (node (lf 15906611397) (lf 882808886426894396) (lf 15906611397) (lf 15906611397)) (lf 16577650871) (lf 113262784905294)) (node (node (lf 101166412513416) (lf 107761535320076) (lf 101166412513416) (lf 101166412513416)) (lf 135254427492562) (lf 3490065) (lf 117654187327504)) (node (node (lf 3825508373) (lf 15838576676) (lf 3825508373) (lf 3825508373)) (lf 7315693605) (lf 3342691) (lf 8855401018067335692328))) (node (node (node (lf 13221568645) (lf 131949717749856) (lf 13221568645) (lf 13221568645)) (node (lf 1728707) (lf 134153572876356) (lf 1728707) (lf 1728707)) (lf 13577380161132323242064) (lf 95663954616366)) (node (node (lf 33537050976269) (lf 7305541231908302716936) (lf 33537050976269) (lf 33537050976269)) (node (lf 130855776895174) (lf 8117513256112264724548) (lf 130855776895174) (lf 130855776895174)) (lf 16846315707) (lf 119857707188314)) (node (node (lf 8633913990596238000266) (lf 1044916484390027284) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 104576584825608357357961242) (lf 3424553) (lf 94566053412892)) (node (node (lf 135252279746726) (lf 1062950674377408548) (lf 135252279746726) (lf 135252279746726)) (lf 15638257863) (lf 3187075) (lf 981879283209945132))) (node (node (node (lf 2885787659) (lf 81370236092436) (lf 2885787659) (lf 2885787659)) (node (lf 5973352519) (lf 16375513168) (lf 5973352519) (lf 5973352519)) (lf 16443662547) (lf 102265520816186)) (node (node (lf 1400995) (lf 108860778528776) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222074355730) (lf 1099005860212703312) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 974959) (lf 927833887449874448)) (node (node (lf 103365704237196) (lf 134150351650836) (lf 103365704237196) (lf 103365704237196)) (lf 68725987057693) (lf 3547567) (lf 119853210615836)) (node (node (lf 32439015923739) (lf 134151559610406) (lf 32439015923739) (lf 32439015923739)) (lf 131957033582820) (lf 107214866432016) (lf 100061195796534))) (node (node (node (lf 3154255887) (lf 13154115652) (lf 3154255887) (lf 3154255887)) (node (lf 12101532535098593296452) (lf 972875381953134642) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 8389566565) (lf 10939531328)) (node (node (lf 1384489) (lf 7969876220142187741192) (lf 1384489) (lf 1384489)) (lf 64327672078421) (lf 8657969217) (lf 100059853537296)) (node (node (lf 1089971177395601554) (lf 11140382756) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1925349) (lf 3424597) (lf 819747496795750440)) (node (node (lf 4094124061) (lf 103366038880306) (lf 4094124061) (lf 4094124061)) (lf 9224444023324234301610) (lf 113260637044764) (lf 117655797940288)))) (node (node (node (node (lf 7158066364012550996100) (lf 131948912312404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516143) (lf 118759872987196) (lf 516143) (lf 516143)) (lf 7584210991) (lf 94568939257900)) (node (node (lf 1777813) (lf 1044946171204460618) (lf 1777813) (lf 1777813)) (node (lf 120959836651660) (lf 7969885255928744820796) (lf 120959836651660) (lf 120959836651660)) (lf 66527500640313) (lf 131954482479188)) (node (node (lf 127555698237576) (lf 118756651761676) (lf 127555698237576) (lf 127555698237576)) (lf 5973401685) (lf 3490077) (lf 8053850128)) (node (node (lf 7852236837) (lf 882803388063301668) (lf 7852236837) (lf 7852236837)) (lf 15906709733) (lf 3342701) (lf 92367030583336))) (node (node (node (lf 882786900221427845) (lf 882780300131205128) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 125357547602052) (lf 120959567364166) (lf 125357547602052) (lf 125357547602052)) (lf 141303419347177) (lf 100066497396790)) (node (node (lf 10478020865789331144716) (lf 801715503818375176) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 62128917192783) (lf 9003002007648207601732) (lf 62128917192783) (lf 62128917192783)) (lf 68727329366109) (lf 10939760736)) (node (node (lf 24741897609229) (lf 97866467393556) (lf 24741897609229) (lf 24741897609229)) (lf 137453719216338) (lf 3309867) (lf 95665565057052)) (node (node (lf 3825655849) (lf 1098986069003108388) (lf 3825655849) (lf 3825655849)) (lf 16577781959) (lf 3441021) (lf 94566322274348))) (node (node (node (lf 13624254603) (lf 945837291984273428) (lf 13624254603) (lf 13624254603)) (node (lf 5973270537) (lf 129756868477016) (lf 5973270537) (lf 5973270537)) (lf 16846315731) (lf 107214866743354)) (node (node (lf 30239724216359) (lf 120955406614536) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089988771729391762) (lf 9003002018643323879512) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2105583) (lf 92367030124560)) (node (node (lf 1433647) (lf 8560090972305744085012) (lf 1433647) (lf 1433647)) (lf 794719) (lf 3293509) (lf 8322285596)) (node (node (lf 138001394393267) (lf 101166478721066) (lf 138001394393267) (lf 138001394393267)) (lf 131957033582760) (lf 10939432976) (lf 100063611879478))) (node (node (node (lf 1225023080250851340) (lf 16375513183) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12175328519692063694914) (lf 8560136028093227171896) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2007282) (lf 10939727936)) (node (node (lf 31338833174537) (lf 9002902895471056437256) (lf 31338833174537) (lf 31338833174537)) (lf 64327403610133) (lf 3227907) (lf 6442975248)) (node (node (lf 3825623077) (lf 846770192460890148) (lf 3825623077) (lf 3825623077)) (lf 1925351) (lf 3244381) (lf 92364614402088)) (node (node (lf 4362575901) (lf 120958225186866) (lf 4362575901) (lf 4362575901)) (lf 13429734148749317144620) (lf 10939531292) (lf 8322285632))))))
set_option maxRecDepth 524288 in
private def p15207 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5bc0da41298786012c126400582520104002853e9673024c59c4b578b620da22bec57d0b092d5628f8552968702cc0fd8b428a330f3402785188a2314442cf4b5396022c1a5a8c48f09cd2d3e22e84e6969b154c2c5836c9697081c2768226969301dc03f4b4786ae2d1627582d283d704ac26d81ea960316242ca8a6d0b062c1403b841f16020ebc0818080967b081c59e4b438966076a5a0c3a915c92cfe2768227099615fc2a6407b80f60ab259ec35716692cee25e8342967302c40604b378822110a59ac2cb16512c9620e8b24966701e4156826108712cb61138b2d00fd170e095816a8a4314842e14b31808e03c22ddc5bb05a513461dc80f088770a1429a44358876134421a4b2f89ee089a596c5170aa52cae27c8226965313e41138b2795fe0b4a592c07905552c8e1d083dc9643165421c4b1f8aaa16aa2d4c58b0b511726214816a8b8f10bc0b545198102146421c451d94da14722e2c5030ab916f625883368b77132c2d8c57f0b0916b65838a710101169e08189948b4b14142c14373800a0dca041c2cb01062c1a28cc5190b55164e21382b48b1b0bbc4a245478a8e163a2c0c08f08c605e22b7c007002602622abc03900e506ae06781aa8a2b13c428a450d828e14320a7c14b029d0ebe10f83ae844b086c112422b8456164a093c3e9024d0dae019807282c7087c0b1412981a204a2169c35f06d5038e06780e281c3033c0704165843e0592140c22d0501088e10d82228443086c110423b845608ea117c22f05a50b5e11782d686730d8419c42ab86ca0aaa2aac5570aa9151e2ab85468a33155c28c40cb8b1a032a28fc58d0a3d15262c6856e8a2f163428b452f8a9214ba288c5490a2100162c080048b2b169c2d2456d8b4e15b22b1c5a70ac514e62d385388aef16c42bb45438b62150a2bcc5b10af115862d885608aff16f42dd457d8b7a15f22bac5bd0ae914162e385048af7171c2bd45458b8e15122b3c5ad0afd148e2d685668a1f16b428744d98b921362282c5c509b10dce2ca83728197148c06540058a0a0012280c501000913fe27f800483b308740ec41db843a076a19bc361066d0c361b1830c855b0d941564283845a0a0a13fc22d04fd0b5611782d486d30d7c1b4436786be0d9a11fc231047d2ab606a8aac961b035c5864aaf846e2aba58ec4f904512bb61158aec96370e8c572413581ae04d2099c0d702650a2e11a828a890b036424242dd846e0b72079c0d501e503be06a80ee81eb035407a413781ae04da0b9c0d902e505de06c817681db0354076424d846609320bdc0d902f505d606c817482f303640bc413981ae04e2125c23304950926119824885c308dc1704b19884e1dd2585c0d71615164606c8590962f0e8423e4b15870211f229bc5b10a6d28861af84f906d102de4a88a21016e2482589c39f07b92c462c780c10a43155c290436d86be0db211fc037047d10961dc83dc88471094211838a961f161c2d7c5b10b5d2a861af835506d12a6e4b48aa105e22a6a52cca3712ae0bc452c4b0d846a0fd41c54aaf811a0b82556c04701e50f061e083bd09cd053e0a7890e85bf08dc04682de8b2f08dc16f450b8b02142a284c233076e092a227caad155e0aa455943af80ee05920d5c3af089e06ac1b980e30a12165a585c3f500c204da2dbc4e908e2132202bc0d100ae04a2286c3e701a2015c2db81290a7614323bdc8d100fa244a2c9c3950475157e2c0855e8a830e9423e453d87861dea299c097018114561958368891b0b2c27a835f083e087c03b81d50b0616242e385a70a82171428a85a51612059403f8081086e10e409083ab0082015c1f3838f025214f42d685930a660dcc071848d09b212b40f54b09883e087c03b8162844b13b41124b0786be13d4165836a8b6f015c2db412780b6049a114c21b04512c162e38540960724a407d893a8a3716f428d40f181aa03c23bdc0d50ef52c0620f843895ff154c2c5c58d0b152bf625d842309cd1646231808f02ed100e1b9859108052bee214844495f3167429445b7804201f403545918b3616dc2c84af7829a2bd62198af387ca0ffa578c4030ab7156c2cec5ad0b392bbe24b81b495db0e64017830704752bae24b83168acb15942db850c95d3109c222444982da13940db4405885205b2200c05d00e50dbe202836f0801110e22184df089114d621782b281b7036406d45098a1214d22ccc4d9087217142e385a08ae716dc2b2453b8b6e14ea281c5030ae513f627e859895cf159c2d685708a0f141c29f456b8aca16dc2cd45078a0e15aa298c5b70a612b96118823e95c7023404c4083810629c62c48a6d8b4e14523edc445073e111a3bdc04b01e51dd614282b2844f086c1134485811605da23fc48506f211fa0dfc1bf039606f40e4877a837f1dd43ed81bf0f091dd60e081cd0ee926e6488814d13d9266e4878997028e25f245cc14d124d036e045845902ed033606680da832303541c0817101e905f60be88b9137226f40bf8a7282fb266c0ca817d03222692485c90b032a06444cc49b9830606644ce49a7930a06344fb48b99172266e4d38189033e266a4d3c9b9030a29c2485c983033e285a45cc9a714da063454048b183a202ba014c0390131008e0118029004200944854029804622e401588b08047008c014802d116505160a2814b12f9) (q (ReplayFast.packedGroup 6 0x2fa3a1cb1f165d151e5a38547168507ce0f981f5040e1d0a0f9c76303e61fa25acc46f06560d4c5ac4b9d8b6216da253c5b5094d2dbe2da8b6e82af035c0ab41f783ee07e43a54acd89e62b323eec1c10fb91be61aa8b9c81eb047c08c805301e9023e04782e08def1be437b87028df3072c37c44a98916071425442ad89d60ab25dfc475177d01b627882c700d92f2e21e8bca8e1b0ae438647eb8fd61bfa568c1ff09510d0e2718342959b13a43ff4ab1879224da4edc4f109e61fea482c34b0ff112a627984a891fb010c02089da84c30984482827304b223f2482c90504b62b32130c901158a098456847078e0e2404558825515890eee1dd82488e8b07c40ff82010e892f4606b815a97970e7c5dc44df89c6137c5e54bcf800e02625e6c6db05721b5a3ccc79f06461e625e5c3c101e9148619785209793035c06c81ed0ca12f1e11b8b750d712f1616386e4978707fc1114bc185b211925dfc5af094d2e760e58b9c977b2c3c37640c186b20302290c4e90a4114ce05981f70a652eee1f584148a4308341ab84710a420da21d9c3b307b12ee61d983d6885710b42154bb789d211bc2524bb5841a1cba5d9c0d9046e118c1c549a18342271a267c18f134112ae1e483cf0edd129e25584cf094d1e4e23a84710f251b9615c86e48a43161c2c285af0afe129426985b68183132429080c096af081c39a4b1183ba04ca4e5c4f106d913365ab84cc93472c44169495f89e21e8249bc95f126e268c4e54bb18afe13324d1c18f0346268a587c357040e2c3a593c4f9164e2b0a5d2c4f506d924de4af8936973b07fc5874b91858a1b9a070c0e10a49143e1038224800300ac000850f01991bde0e086f6971f13c40364b73809603c2254c2230b6a12a25b7c4e908e212925b5c007174925e60c7897896c704541ef45638952158c2d94b0f94422bfc5614af789f22d34561406f802e01ca036c32f161e0db2000c06f000201b2393c0490a1105a60b4876e8113016404443ab8092092a0bdc787041e1c9a0b4c3c90ee1034e1bc8375035e0eac009817a81030b24040408981a60222096c169025912ee27184ba95eb0e5c57b471d89d21c7229fc3490a7d0aae16082aa95972dac533482386962e42176c02b171d021e1768086871f0e3c57a45158696208a081c35f0a29038e08180e2824f07ec5b940d181a2049a561c4f9044505560aa8b6291ef23dc561866503e6181a561c1f5040e17c247bc6510d0a07ec2f9480d892e0c62405c3b3076a139a38ec32b17390ab6169856d05591c265658ac7066a2b0a382c705058e0af440547058e320ae438247078e0e099c12d8aa88e0f23f412788f685771c2415d82bd0592203215dc7090e0e0aec38e4709858e0b1415c870896670eec12540e781ce06da53dc10b16dd1fae15e87ea92eb293c46e807d123d257e4ba8a7b0346257a4bac18d031625d2409c46102f115c619288128acf159c2b84081883a01e42a985510a2e15242ca8b33010110ae215838a94e301dc1658a71160d2e4605a80c2902713c44094087810e2e423a8c05d02a2155a3a7c74f0ea12ebe0458098906b001c572481b80ba04d216ac2d50ec114061ab881a85ab20d41a58836811308b416a80890a012eb601e8b95874e2b9216ac33505a9148e22c8b948a03140c28044ff89fe148c1404b0f961e12a25d5c00b06f22b925d4c38102ed2e9e0ea8214974b00440394ba383ba08422afc0310abd2e8659082d28eab1d541144b218b5210e23aacb210aa1133627584cc8e9f1d541a4874e973f035408c4b9d86be0d4c2378515161e12925ccc03711ca2e6401b8b9b834622f25ccc037007a22ea5cbc38101e501ae02c806a972b07740bc428180b20f94140405787ce051c02b43ab835e03ca071c3ab01c5114624b831a85ab022422882d48b6b15542da4b9389e608a25c8c33505a9038629880e08abf03342af852c971f053406644fd95f20ffa1e8c4fd07a12e36045817a8387070c3ef43e987d20a025c5c3c3009603d25c4c30f170f0124126428380b60fa4141455f8abe08ea22bc45708f52e1601e8b1a970701ac287c50f0a512d0601e8b409703115c58b42df861e0b7a5bfc3b704992df601e8ae496f70ea411f4b79874608fa076c04701d92dde20f8436969f0804112421d843a12cc2824a8d89ee2cb20b4c0d701aa05a2230c461169d132e25984ca92c7258c54681a3135904b6096801e8883137427284408b770d2425884eb168e08342dd42ab80f20aac1b64b75897a0cfa5acc4eb16b12dce05984b303b12dc624a81b896df04144ca4b6d91a2284c084898290470d441a7882296d7248c0a689948f73244c0a689828e671ccc3dc834b0e711cce1a483570e652da64c88a5f029a247a29fc4b10a7d22e64cc88b914d5204e24484a48e171c2c15e82c910251c2e39182bb0e1512ee26d84b709761f6c1c54b67885e0ad25b2c985122a04fc4f04b6380ba0fc409a471f96c61c7c15e880e96c70b1c15c870a8df306f437c4b0988b212021f0cb0909ee2c142a5822887bf0f7c1ba83e096a70b2c27a835516a52d865a38a7194e201fa075c0eb02d9038e02080e296bf10bc0b64b5d8b8e1fb25adc18d11c90aae155856d8ada16225acc3690b7716c4264453f89d616ea200c5351616171a0b5c039080104b6096816a82df) (ReplayFast.packedGroup 6 0xd941af8805071e0acc213835f103e0b2438744b585b210aa226c4b509720e2a1fec42705650e3e1c6828510fe0d941c7880708f220521c7c38d06be0d94142887f08ea20121c6c87f06be0d84418847110650d6e23a883085bb11e440842d7876a123c1c5423d847a21fc042823f15ca00f4139883b034620f213fc23f108108f61328876845f00ec572408590fe15742e283a306ea0d8411e886f045e22ac13882571096225c01b83ab010a0a3414288af097e0bdc40e422f874608f443781a310c606640528884810b227c13f85690a0602142b388a4810b0d841b1844d045e0b5c17980850132218a11ec38d04b209cc1378433047a0b741ad884310ce22740d180a310b90d6e13f838f0ad2140c23c822e85bb10cc1bb838d06ea14ac16e83fd04fe0e3c2b984bf0b360d6c57a8299109e20e45c4885287fb210c44e8b89111d0e3e1f2827f0ad60ff21adc849112a0d6c5c342dd8866226c44883e504fe21142b985350b362bd41c783fd10a204ec0a084bf0532206c439423d84de09cc12c823d06ea14ac1bc82dc8a5720f4432886b171221a216ec52b108a0a1416e484584920eac423830f108914ae420885711250b76295884705ba2112295cb870a56228455781a310c114ae18781a30332217c052888286b7228c18788a8847b0a44139825906fa0dec1c6837506c20d8c226823d06b60a3442a886d109222540a6802b00920eac29582870a06007c04282d68b8b0e9c43e456783462b8c431455d8aba21fa16ec30f05b908be1b08363089a08ba2aec55d0ace099c1328263109622ac05180ad10c6066c44245678aba0dd4446825904e609bc443883f11162e1c187888906be028c056885911020bcc24d882086b70d841b1844d05d60d6c2b3822e86b70d841af84bf05d60d6a2cbc05f003d157643b826704c6093c426855d108e224c435872700621714450859715da026c430459780920df41bd85590ae609fc44e81a310c200d40468287003d15761bc83750aba20f442080310b8a2114187824d0026165a2e2c36106c617122aec55d10ae21922e2c2ef089a171411548578346028c42d455d86ea2e1c187855d10d20dd45c3830f0346028c42f455d871a0d841b182ef089a08bc281855d04762bb401880a310ad21361cf838d06ea0d841b1889910e221344568b8700620c3c45382ef089a08ec2e2c5c5045d09fe1b2836107ca09fa295c52b019a03dc02a4c0f811a007a606c4f505a5256e0258c0c925f24bc0d1818d12b530361e1824a9817124c18c492f925e063c4cf4c0986fe0ddc1ee445f88be1a9c23a86c488bf11e423886a288b7117c22d84e6980f123c273845f06353016284804b080903ce1dc80f288ab115422984e69807044421240c3841e01a40614565873e0f5a140c06b0aca0a02600c4f51801128627782cb1802161c2c485af0b2a128426b843898030b2c1b64bd7883e01dc28c49d580762c6a4e9c9d311ba29741368a2e93a72f5c13a826911a904064e989d5020e04044bb4bff87de0a2a5fec3d7173d2fee5f383de97f30ee408b4bf785462e5414f43bb825205b421783ba97eb011c0b647938f261e4423c87a4929b13bc4a64bf3946e099c52b4bf194ae068c4a54bef87422fb61eb8381162d2f9e08b83b907ad2f8e5ec83b707ad27164e28be717c50c0e1818a3114ca0c1c4a84ba186ea0dfc20a49d39426274c4c14b73809201525a6c3ed08292c8627782c516412c762798b1d065e2d32597c4e309b611121edc3b707b502f627a8ba0817302e405e8942906f26544c68259131120be5118a1d04b2286a3aec82f106e0d443ae49eb924604fc4f54acd89e22b324edc4ef13b501ee210807a85db0e5c1764a59892e06da516c3c316e51466164851893ab275407c899493a703f44e749b99686127424f8a689337266c58f89b9027e24924e2cbe305f60bf44ab49339322297407e89d281e3011c07847778eee271449c477785de0c1c499458d945a163452c43038606255c180894486070c141818a36877b07143bb40ef877a03ba1b9c37304512c7e4cd814113712b861b98b2e886f284c504826d11a10fa6180823a86e72c7c21b405b80b60fa2022c04506e5232e08288ca87230e4457040f1877a03c24e2c2f113892fae0a0893c97d327a40a08a5e97cf2984183894e97c728dc51782ff1289169e2d388e117c622f22d3cbe70b4e25da5f3c10901f627525f2c8e1020e22f2516ca5905e60c1c5164be3821203f446548cd91c622f40a088cc97b32f645158be311a92f665ec8be3049e235a5eccbd911b52f8e12d826714511c1e5ef870697c323744e980fb13212f7e5ef827104c623525efc8db04d628aa5edcbdb149d279e52a814113cd2f765ee88db14a609b45154bdd97ba099413988d497bb23841338a328f330c6c19847958f320c9c197879497b723741338a2e811f118c0474bd984aa28ea505ca09141609544684ba5931a053448e4145828a2e925ebc8e104d628ca5eac99513d6050453349ed93c605044c349e5931205044f2425384a62f54519824f1481094e5158a3b04a6294a0a2c14513da04f44cb4ba593c228940a0898496432e941e48b20929b0f2421c422989ee08a221bc4f7086d16362c6894c97ab09641328a288b5316a421a4bd3969a2c725a1ca1114ba126c53047e98a3e))) (q (ReplayFast.packedGroup 6 0x18ba118c00f082e08d411b80850462170432c86a7167613a434d84b10d3a0bc434582c10bc10bc633985a5043e18c2118c38706f611ec19a8307094a093c1788653046208cc11b844f06c5129619a8233060e0e1c1bd847b046e1292183c335070e0dec23d8653046208cc11b82ef060e093c133836312da028c47d44a5849e2b22227c26712de028c47f4335894a0e1c1bd847b082e08c411982350996113c2c6833508de18245e3834f15560aa41588696866b08c411b8abf15720cd42fe8359178d16361c3837b08f6003c20b82310cce196c237834d157d113e1c3837b08f6003c20b8231046608d411b8b3b0562199c32a846f089d132e1c3837b08f6003c1188233046a08dc265844f06ba2cec32a865f1046175c16586608997003c20b8235046e11bc3338b3b06b912961c3837b08f608d422f8a4a86cf13c41b3401d899616c4510400f8b1a105c25285f908de0e1c1bd847b03aa0074118800f046e02640fc8215153516963298673104618c42f0869f1802107c2d2458d8c12129625284170d82194c27886a70c0a0d5436044a58c0207ec20b84e90966194c2c685c108be13242df85af094a19160e583688b1b0e1c1bd847b046208dc346858c8b330f242cc45c1882e08cc11b85c08c0b2a842c2851b0a651706244848b0c89105e35e86a3046a08dc20b8b3b0cc61b1425984eb0c0a07ec05980c0882f1af43518653046208d435a834706ba1b1427584b1053a0fe420b85c10b162a8430244178d7a13ac20b86a28d1b007400780988d0f08041b4414193be260c0a08a148d0708040e58ac28c9308d411b8505043a12c43354643846608dc244848b0c9115c611982370c86114434644d989e2194c1198237094a15c424584d88abf194c2af456b883a15aa33dc21b043e176c31c407b848601ea335c6b31676197a329c653063e0c9c35146538ca61a6419686ac8ca70c7411982370629190632089908c9f2fa44c8464193d204fc48f462f8bb618c22afc62f046628f41278a4e873b0e742af462f846228ba27ec19f033a25ca246c48d05962c021d8c025072e13f406640e1876203822fac39d0199136632784510d5d13161fc8b1e86d31a1c1b485f4882f11e426243698cf6105c34184e90c82176c317821f046a08dc1af835710920da42c1858b09b2087432944178bb618bc1198235082e1084157866a904708cc11a88428b37166c2be46ab814224da337c7171331147628e88228c93192422886aa8cdb27fc532818d13251806300835906ae1a72300c5f906a61802320c233046e122c244864108a219ba2edc6870cf6176c339866b058219b41c3837b0d0611ec2378a5690930ca433640c1812e11e40604847865e2c82339c42f108d194e32984b1167619ca423c233046a0ada422cad915760bbc56f4843884e0aba420c4e10f31191632284510d3120fe29e8b5e8f1b20fc3cf832d0f1920fe19783290f2106260c4819f0af9062641f8939031224aa41fc1870342269241ec21502b920ee222844710730edc5894831858e0cbc0e58af6905b06dc1df8497170d20a61a589a2899707d426543d9925e0f6240dc3570a1e081c5d8854c87db0fac1f684e6902b25cc49a818d12b9203e209840b07150cee19d835c8fcf08343f3480587e22012406c4dd09ca111a402c16d02650cde05a83368eeb0d2c169414f829e265c0a489248e83125c0dc4717940a062c4ab43d987b226fa2e2c3810b530de41eb44838752120a170c33b05c1166e0c6819f034625622bec57d03160674539457d92d206144b04337869630342be83368b2f1d140fb87408aeb0e041bc83dc8ad70b0c5704569806a303a17cc2f905ee255a185c369061615d42c2433985a615f419c4567831e26622aec375162914ae16585a9160d03e607c80fb11a1140e46589ce811f023c228410d87960432078c4e501e206da266c29f17fe0a9225ac38306fa0f5a1ecc92f14ea062c4b543ab811a0c5a1b1c36315510e3e1c1837d07b1033e4068a2d14b102ee1cb84fd05d902e605c890d01762452022c0cf00890e3627584cc86c72b3c1778ac681c30384066435b98022bfc1144343876e092216ec0330b2d09fe08983de849b0e841eb423d876e2e1a042c47f05ba021411e827f047e093412b827110810936449825b108d08f612682dd047a02141db88ab068609c4281424d86be0d9412682dd010a21fc125800706b6203c1af8365100a2b9419688a105de222a1adc24b000e0eac16e8085059a2b941c7884504ce222a13fc27f1116093c449427f84ae098c443424d871a0a14126835b071a0b6411b808504fe2b94006842b056509fe13f826310ed09fe16e887a849b0e3416e828506c609341a183b7170e12d2126c38d050a0d8c16e823d010a09fc45583b704990d8e1b1835f0a5509fe042825704e209fc11e80850aba093641a824c8abb0edc281c23f109512d61c7888b04ce211a1c7c27104c620fa1adc36306be0d6c43f856708f2205a1adc2dd06b6139418b435b8eea0e321a1c2dd047a22ac131888c85bb0d841af82dd0a060d6c43f42dd85ba0e3c042836306be15741a182370ad220b435f84b48ad30d8c1af82af061e20b21a1c2dd071e0acc1c783428acf0d8c1af882c8abb140c23c887e8a570abc2138717059220a216ec50310fe0d7c1b282dc8a07) (q (ReplayFast.packedGroup 6 0x30606c80b5942e260c0c689f4812b01dc1c34093917a018e5ad88ce803727344bb818d13ad006600c86a508e21a8200cc47908ea1b0a006c06301260064226806303ae025400c801b001a104415e80990d12025c1c480d9125224fc221818d162e1c5a04ac06300320af42fb40638b9e17ac2ec84ed002a07bc03182330bc612c405a80c10bbd024e00c82c9057d011605f8077083e00540f7804480ff255c49f818d125101ee1c781f080c7085400a404595c2018c5464019802a07bc11380930032011432e82330d6219dc35f84b100f6049c59f83f900fd011604a80c306be02fc03b801503de087c2e686690ca2108411986710d0a02d41a58b4709d60494022853e818700540f78b2906ae0d2c1aa827d0cad025600a81ef0be208cc30385f3024e2ca200cc093044e02fc00c86250cba17fc034823316921ac435f8513016a049c039c51b0185006600c800d00e6024c113801503de035c04a85ed0be208cc2fd8607098a14fa04ac0bf012a079c0348b490a2629b428d8589168e09f415683550cad0ab600a81ef018a025c32b427d84661ada0f3c61d0466188a04ac35f017e01dc00a81ef043e02d41a580950c42172c2108627168e13ac29f84b1008b0ab42dd8583067220a41f2850508ee011204ac01503de02fc034851d1691024e11385cf0bca0c342ea404588d6079c13e809501260eb4022430d8466178c1a580b5002a07bc2ec85eb09f22c9c2dd819b1051089e5d3801480ff02fc03b801503de06f411085530a2e0c3403f407b802a07bc05f80d901aa19dc348864709da1d0411386a90aa6152403d444d857a1a52215c1cb0461108e0348b2c826b01841fa8134882f26f40c7899c871728b429a895a867302d419c4387859616b21bdc38306fa0f721b4c1cb16de2d3a007c00f101d0d9e007856885bb003c16e4361801e113216bc00f05ad0d3e007842a825b003c09642f7801e12ea11bc00f0845007e007801e83f3003c1c541f5897e0dba0f8c1f101aa169c08081f9014207d20fcc0d50b4e0404050893a83e3024419a80d903e224dc07e81f78ace26020fac92901fa254a0f8c0d901aa079c4bd818b13b1079e06c80d5034625e20edc4e3088d0076276801c83b30bdc11b418983de06220ebc219002906b601885f4835713e41b64085810a21e20b0c1bb1371055e0e58ad081ff07c40fb40c7818e25dc4c180ff117904f64f3898c8247244409e890e802b006400680150276048c0ab412782c20d5c09341618bf60d242ff412786a21ac2091c123002a081410785f28247005434281230406181a091c015017e0e2406c837d01ae0d3c332812313e225fc0c6847d13e5049625684b31791032e0ec812503b5005606c80d7002a189c06581e506c1032e1c4837d02c100560658015024e2e7c06b815906fa0e0c20883d6824f0e241be81270c0e07fc0b0c16108fa289a0b0c0d9134d049e0dd820102c2035c0ac80d9134e143c2a6857f09da0fe440d8127098d0586100838906fa11f40d58602824f036406b84ad0966079c32e40cb81961a141c4837d0cfe11f40d540cb8d0a08342f94015869e032c342865103f2005430840cb81960d3c47b8015802a035400689d1130a03ec02a88d281970d3c05f821f01b2035406b86170c1e07d427685d113a221d44f089f700ee049c0b081d70aa6152c065821d035a121c0dc860c86c30d8430f41f58c2e07d4307434f81b2035c0f241ab88e2289a092c1250355055e039834e80c7018c0ab4365879610e205fc0bf01aa035c0b342bf8bca0afc2ee436386ae2ca21b0c1f50c39020627b8080824f07d411340bf824e02fa17dc2c7163908964aa89970316280a05fc2fb017e1864112834f81ae2d9217dc0bf0c3207f43164225817e0064006807282af0fe45e841278c7a17bc10a8157046618ca05fc3350c5a18f42f78207044a154c2a5851f0a8a055c31982330c56085409380bf0122063c17d41578c5a08942a6857f040e0d4425885b70c7502fe3168207016602fc0318156844b18b410080d901aa08940dd81bd036618a219ac38906fa1202186c06317a10c1e1c7810085f703642be89bc85eb0ee40898aac81e310a407842f1929e0be44a842e794ae0b8e4a581a313190b0601b8054846f0bec1738ab6846b0bdc17a82e3157102e61a7835906aa20ca05bc0b9016d08ce06c80d703db12f40f6423189ee1d52040c0810451086e27c8bd281f30d5429940c781f2140a007c00f04621b02007c2310436003c11a8237018e0d3433540c78d0e086c20b846f09d208c40638365001e194c11a82370cbe19ec3218b3b0d6612c426485bf0b7216bc3248bb7084218e40e585da8463194c20b8231043608cc1a983670b1e155434183688467117c10d8231001e105c3298235046e199c59d86b9068e0d9c2c385af0c8a1362063c0c70abe08cc11a82370f32139415b40c7843608c400784170ca608d411b86970caa1a4c59d835306ce1a3c2c385830af216bc2bd82c10ae21224167830d018e16f2160c65309162edc0e28368843708c40078417046a08dc2e086590d4e2cec274869b06c212c410d82c10d1619cc41186310d3e107c2cc42c184361a9c11b8235001e196459d869b09620d8420b84e90b8208c4329869d06920d9c2c1858f0aaa141421086310d06176a10dc21b043e) (ReplayFast.packedGroup 6 0x200a283c3850a0d06260c481d68a9307cc3a4454188662552299c5491251108e211853282bb056c2a0815c8a9b251c2a68a448ad3068c4c8455f8abe260c4a081a3142d063e4a08a17031e27d2256c19d0959159e4cd81dd029d12b60c589f6893b12742564563930625040c589f48a3b04ec28e455f871224a42a8c19912ad15360d189888a97262c0d189488a9306844cc41f783ee26522a0c12b042912762a0849d14551506131853f84d2294a25ac4b5130905e6288817883ef254c0d18a6880ff07dc03f4423879e108c400453388461e0a28fc83f16cd070e1bf83770385125624a8b308a3b04d44cd42e985d22b6a17fc3a7047d0be617c82f105fe2992283c379082905860b08b431426126450b40eb81d604b2211c3cd07921e120a4c991123e052450f428392a626540c58a0081a3034428382828673080c211420186960ce2022c20d0089050e0a1820086e700341b9401b801a006a161c2c3164902ee0a680ba8a332f7c5ed413f925224f409f890c83fb07f450f45178a0a1eb211bc945130e062c4fc41c7801a08da060c0c10fae071c3f841c3870a070a289ca37130e068c4a24335866a258a06ac48b01aa06ca23bc47707b904e60ad81390a23056c0ee815c8a1f116c18b43bd8f220ef43bf406b80d6144457940bf817e20820abc48902ad13a65aa80c4899713a423884a281ff03fc3f343f789960c5a11bc23707ed0496194832f0249113622684e6894f11c419784a70d0507de04881f6840308045da87ae8a07140c3d444cb89c21132262cb79094b132c26284a489d713ac194832d0f79141639b82070f89140e5ab87be840308040ff873887e713841f944ed863a0c94067876a89d71ed419787b289b723ac54881091365136613a88d6824f049c5b64493980e302c0fc43c589260f12267c927133204fc4f744cb947628ac1288a4e8993261c51b818d13f1131e48b8987027e278a262c26304ae28a21a3c3470eb512fe41a8508897b286413588d2897709b447144b793da28d225ac9430346289a259c8bd04ce261a105c95b17b108264718a5504b6290a0feca5f029626420a1c1fd0412082c3a5412396ca048c0a4814312f912c64ca826f132112b652e8265145d053e0a78985122a053451244a9949e1296517824f147900be0178928893b09bc519435f836a122c26e84e50fb50cd619a835f033225c224dc3ef0565122e1f081b48903028c240433b86760a921fbc3f703f11206052811688ef10945b843499742159216ac2d506ae0d243ac446f876e302a227c4e715fa113a1f9c3f705ad04ce1f9813283c311542a0413383c204ca235c2870565076e26d81da88bf2ea412541df89c2077c0da444f896e07e2226cb51092607e21acc3590ff9088640a8221099e271a223c385026d108636586fd0e1e2c3c38a441d96b2134c38e441786c22f0219dc33b05410fb64b28a9305e62a3a1f0c495092207e21edc3f103f1095612a83db11e2093c47743db84b6099c54a43b3826a0a821d6c3ad07662a9c24e8aa28767126c24f8aa4875b2a0453f849914f90e3e23081b107da07e215cc7eb05721bea19ac35f126105ee0bd8203040a1cb212aca9d11e6095454b41f7866a07da1c4c197033626621acc1c10fb10af615e835886fb2e9452a437387a6006a1b4c4dd09ca11121afc1970336270a15ecbc5057a1ec21acc6e50dcd0cd60d18716861b279452143078f72285215fc39715e62be406642ad95f207d2154c9c115aa063453b428183462a9213ec46102ed09de0db83b507b901ee03d82c70e1908ce4c8894f031627f2113c2a90501067e0ce819f12ad088640a81a3031629e210fc427076507c65e682bd058e1e220f3c8f504aa2a7a0d5c2c50355075e2cd84171259073e16b831883872c341f882a0828f0e7c1ed407980f2107428c412794f62f92092c3231031000603e800081bf028408d40c38da21b341a486ce8183073c0e140bf864e205a03dc811057a1c82036c56304ed011623c83590991006e203840d03f100661d08b08802b01a45b0400d801a0064213801500360dec223401b802a0cd406c80d509ba06e40924015866a006c0608335002a17a435d82c70089005605f807b091600542ec85e5065e0da42f54015817e01ec00c801b066a00540618115088610440eb401581aa013408d83c7091601b433b83c7002a07bc2548271008902fe06c80d503a206ca03dc5d30c9a18fc00a81ef1062191a00dc0d901aa06ec0d9807b0036072c31f407b8352070400dc64d037a19fa00cc3350032179c2f4801b00f617441c780de80f7006c00c85e70bd20cd406c80d5096a046c0508ab0803700641be838317fa035418385d08033036406a801b003219340d981d100f6185200cc01503de02fc06c80d5003206cc0dd81d1071e07c430886130442107c2a885950592253206fc0d901aa0f2c35585a680330cd400c8124808b03644fd8a57031a263200dc335035202fc00d80df008904960e981bf0181011619a801b00320114164861280330e0c1be83d7017e0cd40af80d901aa046c07a80a1003219ba022c0bf00ee00540f7812701be18fc3258125083e01141f08373151a051c30d4127817e01dc00a81ef0c22184c092841f008a0f841b98a8d028e182a00dc0d901aa006a092c1c9037a1832061c0d90125)))) (q (q (ReplayFast.packedGroup 6 0x301210dc7310e6a12ec194872f0436072c39b44bd872611a420144bb8e6a0b1c36344b9897213d44af44b98f3a13bc3cf444782e605d400b8446891328241ce8982864f2a0c1ce89b08487028428c406d864e1224121806c895b002c00980548957280446781091301129e25d8a34841f135c5c742038406200c1078748893f0e9c180446b88d6097426c449d8f1a284224ac1b3092a06d2248c0a3015a123623f855e811f023c5774105820a136a23ec5150e661eda23dca59066111be3838b7f13a5081625e8a1e82d311f42af40cf82d212ac06742038a0a0814101876288d7238412f8a4088a72dd4585813709720cf21f9c9050e910f6e4f58994830b061449f438f81ca2d7a1a6c8bb173623921a3c943095a2612196ca6113fa06344c8401d8dda1b8c373801d0dc10c16542818d14dd036606c832485d71044180410785d6294206cc0d9091504160828907020e231a06bc0d707b5032e26980ca85f313d424642f189ca0fca06cc0d9071d0b9e0e584a683431d3c1a3834c832b11ac4eb4193834206544ab8193144d06560ca819b128506865038a1703422502140c28109fa268449a428192ce0a044dd4001814e0002160c04705810006229800107be074c17381f700fe06bc2d3879304e623920ecc27511b5020617c82f114c20c1452d400188a60c041d38001051e0a6c14b823f03a2046c2b2838117ee002c0bb807e800303dc229830107f206ec087811105360a3c14b82b112b600040f782bb03b1000609d80b70102000441741d99296295c528830503b10ac6088810f0a6a0cb4158446d8a6a28b4158400188de1c2c23d84c108da24844c9800111bd11ee522825b11c911be52b84c114a111ae49d81a312ed0bae46f807d1241010e175804288a72eb41804089831a2802021c8db131a28ec52889fb148e2474526802500860222175ca5714a20bac526430186022d8c1808441815a0f121fbc46b003d0f1624e83c487c315a44a743c5949e14fc5154307860e245a028c02500a1059e0b38b8a86032f741cf8be28103020436841b983720c04132826712110efe05289d281f726644eb80fb11c90ef61cf8bec876b169c0d7807e830f061c2568980865b046c0e88b8a82cf171c4ad8166863f264c531810911bd02063b0874b01021d32180c8f904e62b0207fc5970e8a03fa174c2c7058a1b7211ac34f046906e656b8ab304da240a092c1b903a502fe05f8125065a0c7c4154235848a0f120ecc1d908e21fc441287130ad6201a0ecc7f3104e20242b587148217076411a82e90602042a174c23505d22af21d9c31705cb13741d941d9908a076455f82e515b90d363af834d0ead0ece27084e5089902fe09280be82170bac55a4105820a042c4e4437b86f6072c0de87de875b1f74401437b8fae07043f840c181820ef21afc441036d0ab61568bdc86b3140c1ac87ff041e1d1a1acc20504061d7a1a9c33114210d0e1ac81bd03961f8219cc915143a01f4469432587c206da156c2ad036e12441da801b06d10ab608b81bf055901be005806e8617022c4094307924609b445a42ad941223441338a0c849311bc0fc82d70a1d08461d1842483f7267c0c189be83e707cc0cc8183117d07ce474817f1191079e53789a9031a2a12038c1e7153100fe038803e838b0e5c15680cc82f70f941d8414985660d0a099c1f303f5033e1e687c08123256c124406986be01a43b887670eda1c943b4832b0df101a610c8133019e0d7c057809102f601a41d683a508ae11ec22983170f2a287a034c17b0f3e1cac36f87850f4a01a41ab84e9165504ce09981ef02920d7c0e2876d0ede1c943b386d3166a0d543b441c5829202bc09981ef019e0d7c0488211038a1e7c3c2872b0f421b7c1a984f916560ce4034855301921fa20e2c307038a2b2c24f8b68860f193c24f8bd484230c1c0b58140826705241af8211028a04ca108c149019e0d7c0578091038a053c3b687710e4a276c0b084670ed20cac1aa830b14ba09b446e41c582d602ba0a4c0cf088504ce3b687670ede1b4c3928b3d0ee5033e1ef814902660d7c2e481c5019e08441fb87950c8108461cf80af09a209da0e2c35f038a1e540df8a10838b05240abc43d087e0e7c237800d0036101c1df414987be04cc1af84310b9205240ab899b0eda1dc427689e914be26440e2891e82af052405784d106d206da0a4c13306be05240ab41c587ce02ea0abc1570eda1dc43b387650ed607141928a1082af06fc0a0414988de0f741d1851882670f7c057835f02d6055c1cf8b13087e10941da83b71016101418c81330f2a05241fb4157815e05ac1e3835f06f608443ca8b690ee21d9c3b581570e4908461af8aef04221db43b886d3065e25d21bdc0af02d60dec23783dd07460da418c853d080a0eca1bdc35f06f60fde3b687710ed61b4c1928974877f116c1fb435f86be049a1bdc1bf060d0d7e05783df018e0ee42688b13077e0dec604856706be084427544d196d605ac2e484d08acf031c21283a30a7a1c1a108c14f0ace08422b8c90b0ae215e451343bf8afa2842124ca5904920efc0db459980122b922c6c8e3117a053445a457d91ba04144c8435186a21c6205ec2c5017915ee0c189808af306644c245719216281a2a4c34f055d0d4e3cf82cb0dbd0d1e05c8353068d07ee2a487e503f6) (q (ReplayFast.packedGroup 6 0x42e073803f1325039e04780f7073a039c035803f0605023e0358017011e28d2073c3130901023e01f806b067e0f5400b80f7086228c44c388d5072e009404780e702960ec406683e70a52278c2ce836f0986042c50c414b81ee005c035803f1462261c19f88d5004a023c07384b7029628643a88019046d042e3a88b09046d039e4c38431146e071425b814b14321d44289408f80d60c9401fc03f16320d7201fc33100d60cfc1ea801707a6003408581d10982125c5778091011e11ec16d82d901ce2ecc1b08313038e070c02e801f007e08640a1824e8217042c055801700d60da4198833f07aa0ab4189895b0f320d7422b82db05b205dc0c7410b80d60cfc0dd818680d70f54035810b05321664173410b87aa08bc0358017051101ae0358259067e237c12c806b07aa12fc528825b147d01ae0858b85067e0f5400b80f708620a641468ae5000e1424035820902f60df403e825b123105ee113807d148e05ec4c64227923605ec487420991b20f9445a80bb117901ae19f8023002e03dc218806b0b1a089c1f28209118602ec45b4227867e2362104c2bf1166089c462406b867e008c07b84310412262448c8a39029a0e5c03542098412096c523420987ca096c48e80bb1319042e19f83d5002e2b9400385090411030e08580c285130a8c14382e684b30a241ea89d515ca001c004825909ba0b9c284879884b30a241ea8ae5000e0964272842716661e62144c9d5068a0f5400b83d3001a0a8c19880b905120b640fc410b82161c6c1a58720861f11840bc42e7884e0b9c198830f05690b9e00b833f078e11fc18e815b13360b9c10c814306710b9e37586e30dce0b9c376431d970a0cfc1ea834716be0e3c21d853518060a3419a83430ef60c7405c83ed08410d1e00b83d507a62cbc1b483fd026a2c341fa813908c90d0e37b82c706850cfe23f8115065b028c2af4327832e1542192c01705490c4e04f811281ff03fc503421d827605ac3274113970a044c28c420b896626320c3c20b055902161cc83e880631fd419787f6805f021410e402d805a00bc4c3402d806200b44a24185868e061c0c2892885530aa416382c90f750c4603f81af0abd0bde25a80fc85d3045c03442d78316281215cc2b9058e1faa0d0c04907a102e60d085150172140440e42c585d21b6c164879c841f211c1e482c5041d040601c883c81fb11fc07b85a7020202b449980a103ee065407e826904ba261c4c482d5806e2dca0f2c0ff03ca050a038c07105aa097c12888ee85ab2a5413588f0849f287450d824f14310af624c895685532e44374422d88822f720f2c12b03c90166116805909fd0a7e22c8482834f2f740a38bd882cb107c0b241a589de0d920b7c1a7034a06ec0b74293847e0dd45c44261881e127a0c3c1ef030d071e0fc8289038d096600b844484ab11ac130424984ce23320f0c32d012609ac264418d86220eea0b4ca57131a055e0cc8a0c82ab2f9c08f413786ea08fc21682af076e0f141c08375015a028c0b44123936a09644d5410797ea015207ac17f140902de08c83c101e9005e21e843f02aa0dcc0068043087e10f41e9801703c20e7c198835d091e105a00ec0ff04a9005e021801d0022003400b8009087a0fdc2848373087e116c4208407073e10f421f8043001a1134198401d880e104400683d3073e07e421e843f003a155c22a84610432062200ec01d001a0f4c1cf843d087e010c19882d7089e085a00ec00d07a60e7c0fc8043003a0d8419882d9067d007600683d3073e010c21e843f06620b5c227813700860c741fc8123043611f400e8107014602da0aac46106e5052616a875c82170d5c1a840d981d20c9206bc8ed031a239a036c9b5086626b2015c02b029a2e0c17640438822055421e843f00da0f4c1cf810b01ae1154230845b01b204444028157022a092414b828f16ea052442180bf053e010a124c155087a10fc03683d3073e042c06b845b02ae0364088829302920922149c293026a01842298b5f099909260ab82bc82ab01b408580d902ae045414d815507761c1a085c15700da036408a843f087a0dcc2308455017e146414782a902920aba06cc41101b201b421f843d073e00341b9840708b6042c17282490625042e21e80d90292042c14b82bd817e12a2085c0d900da10f40a48843087e0dcc22a8461021602fc25282a98536190415e82a8853f1c14384828b84b62372085c0d900da10f421f837308aa118408580bf02d60882085c29f16f22eb405740d980da0f4c21f843d073e00341f781f908b60364585813500c20bdc22683bb16ce0a4c229828a81b30e7c036843d087e00341e983ef03f2116c22a828f01b203dc149829502160c9c1d980be864f19043d387b503820c9a06cc06d07a610fc21e839f001a136420380d889b30744036c06d087e10f441d84a480db10445bc8839053613644ba8239073e0f1c03481bb09b610945f0828f0db21b6c36f884303e213c403686d689b720e41cf800d1812073a26cc39f001a101c41c81cf017d095e12b827111ad0926124814887530ea411744d387be109415642df876e16a416f44b5808e0f46019805486e30bb405d852706e20f42228c1d308a216043a0419f896a067c299427d895a09f2268c4f3094513060488450816f048c05b821a8977047c034432996be) (ReplayFast.packedGroup 6 0x1e8c3cd80451676135413d828505561e2a012c7a30f3a01cc3c78479012e08341aa841d02062d6419581c10b0e1614257838d0ef2150c28d849702de02ec062401586ae005200ec0d9003a0da40148025014202945c28706804b00640048017145a0092014c0170aea2c5c0cf4025975e049200ec01d16be036400c801715f607ac60180d3031602740c4401d803203641b480170316057c09d8c05003a00a418c80db017e2f840f88ad5138224044ee8ac515a60e4c01288fd01c1036e602801d0052300c1d18706803b301406d80d900322bec0f58017042202b400e40db980a006406c8afb03d6005c228833081b3104400cc0190086063c06c84eb143d03660dd80af01b6086c1ac82c701b100660528018831f05140a7813b02d600620c5cb17002e15d2076c49501d906161cb839082930aa410d87c30f762d1c2c7855516961eaa064c18f019206640a44005875e00140b14019830a00640cf418788fe02d20c1c3ad037a072c3f14169870605a20c0c2b108d901ae0e8806a82fb0ed4093417b81ea0c120b4c375046905260c1819b125503264ab8a050302063a061c0c305920522036c06d136d01ce0b4879e802b00545a380c900e616120b4c0af058e1b7a0acc46d01f9055e13888e081e70b1c3fd40098012029401e82430011009e15d80ae801300d40798027023e2fbc05a803501e6045c01c815700160024288817302f203940ac40f3807a05a401c8157006a00f4005800707be15d4156817901e62bbc5bf8bd882af00d401e817b02ae05ec1cf8035004e2fea0bdc03d02d300d45ee40b5816a03d42bd899882b30e1409c4157873e134a060c3d9031e0c9c3bb80c081170864045401180220daa0a8c4f309de1eaa0a5c18b117503be188819481d728b407782b481330e5c1b8408b81162dec0cf408b806e2dec0508099011605f206dc0eb065e0d62057c15114a6052c52781d9015e295c5bd80da82a305a406dc0db015e295c1d0814b027a1292057c2e3131a02bc0a881570296293c52980a103b1055e0ab8a5682a32d0405780db82960f12057c14b02d2090c0b4814b0a3228340a8816902b226340a5817f13f6036c57580ae82a3263452b815102ad05b61db812c82d3052c5bc88db0746293c12f813d147505664c68151141a06645c08a5682a302845c28519029711fc4c68bf108fe02940b440538aba014a09ec3b701a904c61478252825f010c5d689d2825b0e7c06a411388fe11e44ab40ff81fe1592085c3a1020f0ee406a40d781ae2302080c37f06ee035207fcbf907bd03d60cc80f481d7080c28b40e7873e047a06ccbbd0dc503561ee801707ad01c610f82ae8053010c014807101aa10a45fa812d0066005c2ba81790142074c23b83a100fd035600b84ac80e301c45bc80af847a1292038c029002e0284021836906321c9c5af851f0aea06bc10c8b170286075a014c01700e200a40344071808610a406a80710b8602bc019883c81ab005c0df84290b86085407f40af8852005c0834071885201c426e81b5008602bc2e1808b020203aa038c017085203640388035020d01c600b84050b92010c108842900d2170c06a8ae912b601c400b8069008620f2038c01700d205440f2807081b3035406c80af080a0bd457780bf0441036600b8429074210940b640d5802e10a423080d501b201a405785c31719036600b842904f90356214801701aa12b422485c90362139c0f1881281ab10a40b6801700d2010c21481b109ce035409581df02b1035618580ae811f081c1b1408d858203f2042c3b700a501ae006837506fe0362030cbb301a9014e1268017164500fe00b8442805315d458b809b0abd009e08f8017802e009c01f802907aa08bc5c2847f050201241104029805200fc013801701ee28bc029847f1389014e4c8839d02762fa40fe8ba3046500fe029803f00c2005c01383d507a602fc5c28ae51162001c125847f06d22c6418b835d01721644336406187aa08fa01fc027002e00fc05f405387aa0f4c0138017017e018408a8053005201ac125803e80d72ba426e831708ae157a030c02701ee00a423f8061138a04ec289839d04d622f2030c21902860812024c2150a220862014c029004e044c08b8b85048500a6014802707aa045405f8991142206640bf8a61161227f2014c02702260f5400b80f7001a10c40148a5f13220e5c02f804907620ffc46e859f022a14bc50881ad033228bc5a08a6080930f8c1f283e7149227a40308049022e2df41214049839e0ecc024836680bf08745b440298052017c035801107fa1422035c02907aa01ac0468b7d179e005c006801f00720a82035c3d300be009c00b831709ba2ba42b7824a80bf00a401383d5002e003418c82f105ca017c02e812f026213ac10b814e80bf0034013831507aa2df402f808d179d017e1b387068053009c00b8029007f0da418c4029807e017c0068039004e005c014824706d20eac00f4029807e0f4c1258013005100fe0138113002e01ac194851d007e009c1ea8017001a0fd41d98b85067501ae01383d5001a01ac1fa81ce80d7005c4cd803f82b613aa013c47f004e005c047833f007e092409e403f80d6005c01f829d004e04ec09a806b067e0f545ec832918060c4c2af40278862005c19f808f01ce042c45e89971332009c0fa855b0109))) (q (q (ReplayFast.packedGroup 6 0x1ff452c83230061021e01e80b480930124035c2190039012600d800b020200fc003806b16be0124150828701ce04e409240498016074c00e801b007e001c043804916e101ae057800b003a006c1e381bb03de00fc00382b90e3e01ac27982230a9e16bc25184870092049200ec01b001615d458b801d0ae101ee06c8104807f0474005803f015a0684262801a807f02dc057871f00f6002c01f812308e2285a091c053003502de08e800b016d047608e80ab0036275428c411d88fe123401c8028817f2824036c8d100da02bc05f88d0811b03dc5bc808c817f28445bc826f142501b65bd8a1700da02bc14980bf0146068c4a040bf96f2048a036c0a312822de401b82ff034601b44d782f3003204bc406831b00162dca059c11f024e02fa058c077016602c4002411989ae08c2087c2f905a503fe218810e81d7001c1a440e7800e0da206bc1f301ad035615d818101fa046c16240c98a1a27ba062c273015d02de0d0859280d71c7c238807a8097001c07f4027827a001c07f816d098900360068007174204b409e804b0002009c08c895b001a01ac1d2832d01cd01ae00384151776126a013c007000204f42488127004d012e08e8252801b0034025841308fe001c000832d02a9012e0068491000e02bc02281a680532ebc05a400f80122eba006c06b000e00341ef8007001e03f4013c2c5015d003e003853d004e2d9c075400d88260004007811902da04040648029179601ac00384fb000204bc006837b01aa060a007c06b000e000427d800f02622d9c02584e3177202da025c00709f601ac15a800f8816256c094804b0786031409f845b001d04fe21784de80d701ac09ec11d078901ae003812d00d60f7a098c007004d047602280ae81c303844a9401382e605d40098b9681e703cc3804105851a210a07dc1cd0796069426b84ca81c31504057401792a60af44a7400d801a005a064c00d039d031600683b2801f003400740c3801a0b7200fc00d003d02fe00d8024817303ec1a681a3160502460e481cb00e501c65ce8b44808b001c0224061931209744ca4043800e0d7a01fc1f1039a1c7a00dc0070885002e01f80078016010c00d80070262210a00dc01b081a002c0218001000e094c11f811c803702bc20684110016010c000871f02c22c24203800d00d207c424580fd0aba2ab200bc493017d002e005800704a602bc003828f10860bfc0058001023e049c0f8400b881a02bc0038001002e1244005828f00e2109406381f08017005c206800109a5001e0308491003600044ad8091055a2e54003800b08be032200dc01b0922018200dc01b002e038200dc16d0002006c51682ad051e0ff200dc061000206341dd8b5f048a14f40da8b37080205c400d406180c2000420880b900d22dcc01a800108fe064a05cc0c3025202e2061c001018602440218061001a03145758aef08c604140fc83ef07f9041600083a501ce026c0c940c380c2104405c83c30252256c5c5816707e21004021880d03b60c5c2068bb303d101860218b3700c2000403482d500860f12030c043017204a4030880d062d02e600080430231018602183c30432000420780b90812018205cc0010232054c0b34045851e0e9c14b823f01920aec022840b0172138c2168bb3067a000407f8155018502e615982ba808b0aa409d800d01720aec28383a7051e011205cc13b052e0e9c5a6828f020a0d0405c4105972a0a5c0008037020a047c16240c981922d0400080b48193000423f80c881870b14061831e826f05cc5d58174826b0e6c0c2412f817e0d4a07fc00101fd04ae3a18434823b04744ad8254821f13dc0a887ac820f0f241e6807282070e8c083403d807a2eba06fc0df023103e60ae821881d30b0c2b68b0681c3000408f40db825607b206ac47914c1034e2af8485016902ee26885b51725022e5f58928810f0e8c06a40198fde021c41284f30116154c2c5881f00320cbc1b6408b89e62f0c3a940198032207a043c1cb1049006616387108003000420880870286086400c8001002e02bc50c82651445021e04580d300030c041478001017600640148087023502ee1808001074a08fa043c181004d0006057808700020aa415d801901760a5406d8b5f026a131c070811504ca0f6a070c0190002036c1a4811a81b7021c00c8111021e2f7205dc2bb030202ec1ba80da81770aec006801901b602ec09b811a81b7021c00c812d0882046a043c2bb001a0e9c000828f05660d3c225842d07d6036c14b829b054e0aa45be84cf00fe04fc2a58bb3034625f44c7899300b62b9c04340db80020aec147853501b60fc4588809d00fd036e00080db074e0a3c05782bb17760aca06dc0db0142067a06dc519014a067a062c38101d205a200cc0af01b60314053801881b7036c15d82c502b2036c147822c81b703141ef8043015a0062062c26105d6104414782bb058a11b406280fc81b30e8c09e40d38822006606c80190156034c4e9828f01fa0e2c12a40d981a6006405589d3051e02bc1fe81f08033086400c40d388fe02bc00b80d303ee09cc1a640d3814a04ba062c14700e102ee2e2804582da1522014c01707790096394878f00e600943be879d06aa040c2c2851b01f10096039878f08ea025c012879706421b743ce84b906aa040c2c385850aee15fc18482cd059e) (ReplayFast.packedGroup 6 0xbc3e6806d065e0082021c02f0de9010619781aa805f00bc37986ef03961484364402f80821cfc03d832f079200ba020c04101720b1c0474041967a1f2c1ab82cb041a01c426a8846807728440198940805300a42af4039826a0332019c0a3003100c608c80ba800f0244002c0c9009200c40088039000a2b340e68007014a19d433c82c9009e00cc06e810d0a7214dc2d985a3007610d2003c039000e0b2c0734007800a00c406481cd065e083c4e58587177e001a01dc1cd087203ec26b8419083612f425140058022032401c87fd006202cc27a8079009e2f5c3e587ed085e1fb400287f9016613d4163867d0e920fcc3ba8387010602f429585870b0a01d403384d50832158428d8337040209ec02c82b716720b44120820d008609e201cc7030dfe02dc01881cd041d00ce07e80318f0e1e04012807301920cbc36a802f88e21282016c1e702f607ea010c1cb06b500561e780f0800b1c0c05983330ffa0b2c4018749002a0d5c002815f00421f942a3812101a203a45ae4021800a1fc4401870301661ff41658749002a1eb406d8097001e044a002c8030e0602cc3fe82cb0e922d1c2c485950b0a146c2c18b05002a0d5c27a86810cfa1f2c20f8077012a29c40b18b77004201941f3802d03aa043c00281ef167100b605987cb083e200c38187fd05961d245a38583160a0d5c04a867d0d020054538802100ca16242ca84f516ee01dc0b183e701620fec0b280410fe22d4c2a287e50266032c017401f96f20062008c0110152006200ec433015d006e01d83a916360142008c13b003a003400c8033002201bc00f805d0c9e006c5bc806b17a9006e09d801d001a002c00c8033002200c4037801f00ba12dc1ca801b005a193c04582fd047615642b981410186065c4be898b04d2094402d8bd5061a0a9c2844031814e006200dc01b001a04ec0a7816b0289006e09d8031013a1d4404f809b097603ac1748103003500c604f801d803a04ec10c401d804e053a00cc0af00622f74022801901e6036401c801d08fe017c45d40d980622f7400c80f3015e09cc0228039003a11fc0fb4019815e00c401f8157003100c602980af020200c400980d91636153412d8b98820302bc28c80d904ae0a2c51e40f981ee0122079c3a900a1021e5a0808681e3041c0124019815e00fc52e4007800e0062012c007004903b6003814881cf001c07940d5800e0aa2067c0070b8903260038422818f001c06740c1800e09fa05cc0070f9102de00387008167001c40040a5800e1fea040c0070e4501f600387ce80f7001c39e406d800e1f4a025cb4100a6012a028c007005601440578291015a0352028c02b013a014202fc1a3000501460038299010202bc00c805103ed00ae015804d00da0e24015809b00be253c035895280bf0cb4015c02b00be284c0cc8a6880bf001c093811f004a02bc028c0450866002a01fc27304de2372015c007015e2654022800b08662664059802b014624a441b8293131e0bcc00c402b896202ba00dc05f119a09ac25b40138026006c289803f0699006e0038b630abd004e001851303ee157c1368269069a02b41f040038abe004c5348003146e06e413480ad14c1004e0018a370abe012408a803f11c9000e03d8b790abe2664000801b015e000c4ea8926800726640cf807f11ca01f400180f701720c4400981d503ba0322001c2ed005614b4001850b00a101ee534807b00d6298203dc0af0abe29a413980ad11c901ae13780ae809702841df4049800e0f7a021c39515e208aa01cc99504e622f2018c053006200e45d780428063012c5c2820b003b00c4233801d007a010e05280b4803b00740188199014a10da00ec007006200740cc80a50092001c5c28a0909120bbc50582df141d00c601888e500862fca024c0f707bd010e4728b85018a29a2018cb4100a62f7200ec00b029a007401888b916820c1a018c00b029a02940cc8912803b002c02988b9033202743dc400b803a238c00580a3132e002c00e88e3006229ac0508199142900c652f8031008628d2018c06b142a012453580310742265c0bf8b09140501ae00e88e30142002a024c01d11c6002c02480a1142901260cc899680872d04005401d801600fc51a8b85003900fe13380ae801725540058a6700a629ac0d18996801700fc00584a6807f25544cb81a3044a0a7c535401b8036255200ec0c514cd002e4cb801d146a25540058a5f003600c61348a668037014c00d401d92aa265c5bd801b834629aa005c99712aa065c0568a14800f001c018801b00a6002c0e9809d0621001e003803100160074516801b02062f6200ec0430039001e018801d007e002c00384ad008e086410a804301da06440bc4043807e001c07c403180360124035803100160ab402183a3015e09dc1a14043855a036411c813b007e002c0038431017e031c0298b85015e008c0f8825b00f62a244d58a8b038a2a1a018c049009a00c402180bf016e0302021c06b001612b4024803f000e039a018c00b009200c402181be806300c4024800b093a0124051848c806303f4018806b001612b4024803f000e0304073c1bf036e06cc07884dd061d03065bc800b0aea12b4024803f000e284402980a305420a941988a5902ee0b840604031809a012401880bf016f098c05740318092002c0e481cd037e)) (q (ReplayFast.packedGroup 5 0xfc0574009801200a2009c0050032004c00b4019800a00cc007826904d6006c00680cf014220b40694013803e046c050802a800b00140298005003e004a002c019000a2dec220848c800b123400d8005001a09d4055800e800b004c028807f000a1232000c00100c1006e0008994802f00044c3400f80022642006c0011179002e000898280072624000c00d002e002c00780330036000400180b5010a1c1a00dc003002e008400740178016021c007c00b0002009a005c00f0036012c00580010006024c08480490045003e005800f00a60004001802f095604240a5400b802e002c025801b003e03c4011400b80360094005801d005d006e001801b023e007c08b810b0002000c07a803501ae00b4135803a8037006c00bc017009600cc000800303c1005e00b802f800201fc02982828037005c00f801b0096008e00080308037007c00b80010505005e00b804b018a00040018062802f11fc007c07f0003000400d800e8003003c14f800f003e00ac007803d000200bc007801f00060d340fb805f0212005c0394001800200bc008800f003e000c01981d3004605f401c85250a6206a4007801f00060d340fb80e301dd00be007829f001e00bc01e819e805f003c00f8037053e01440174037801e007c001809d023d00be007801f0006047c08d81af000203dc00880230072149429d802f001e007c001811f023606bc0008511026d00be109802f03aa002c02f893d00ae2432017c1dd088d008601989d2801f0104007848508ba16440198003062e15bc237400f801e0274020400f804201040198003001e01a2010c00303a2045c072802100220104001811f022e0f1c06e8baf001203b407f841f005e035421c4031811229a2001c031000600dc11c804d1682028407a80be806f00dc5d7400380622dec001403583460b5a001c031003e014401880350005001617f851103a205d41bc823e80070bfc00f80050016000c0fb805f07c2126448680e1013100d60568034806300c4050804188fe004a018c031030d00d60138031891a00d45d740278ac605fc0cb893e800b03dc0218027008e029c00284ad00aa00d40e48941033a281c2af85230ac5009e0188491004d00c605380f7000a0044018815b01f201040e48a12808703e407e404181ee031a018c0f701f20bda017c41f0b4216ac5828555075e1b8c37581cb0451008601087c7005e00843e8402f8396010c27b8011079201140ff8bc30aa6162c02086f10c6e18d4164842b025600c420c841b08e611a40178402808b1b2417d873a805f0b240174043804201f2017c3c908e2072c0184021804200bc3ea40218086) (ReplayFast.packedGroup 2 0x4405780d5000a0004024801b01e2041c00a8081009e000c0064005801600040034003815a0004024801b001e03c4134808d002d000600480050066003c0018001003e03045ef40038012000c0028033001e004c00f8251002d004e06f8004801311fc00280330026002405081110036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15207 : (runProg 6 (evenMask 217) (s15207,get4 s15207 0) p15207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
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
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h80 h82 h88 h90 h100 h102 h104 h106 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u95 := (R u80 (R u79 Z745 79) 80)
  have u111 := (R u80 (R u79 Z746 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u80 (R u79 (R u76 Z785 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z789 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z790 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z791 76) 79) 80)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15207 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5750 u96 96) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z1513 26),(R (R Z7498 u24 24) u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R Z2777 u38 38),(R (R Z4176 u78 78) u112 112)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6455,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1894 u38 38),Z7642,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z4547 u96 96) u124 124)⟩,⟨⟨Z979,(R Z6864 u104 104),Z979,Z979⟩,Z2153,Z3323,(R (R Z4856 u72 72) u96 96)⟩,⟨⟨(R u26 Z1291 26),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u113 Z2531 113),Z3756,(R (R Z5264 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5848 u106 106) u112 112) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7518 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u63 Z2826 63),Z4282⟩,⟨⟨(R u76 Z605 76),Z6655,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R u102 Z1973 102) u104 104),Z7722,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z3092,(R (R Z4666 u106 106) u124 124)⟩,⟨⟨Z1023,(R (R Z6955 u24 24) u88 88),Z1023,Z1023⟩,Z2245,Z3458,(R (R (R Z4900 u72 72) u112 112) u126 126)⟩,⟨⟨(R u26 Z1307 26),(R Z7222 u82 82),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u113 Z2569 113),Z3826,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5995,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1765,(R (R Z7536 u24 24) u88 88),Z1765,Z1765⟩,(R Z2907 u88 88),(R Z4428 u96 96)⟩,⟨⟨(R Z694 u16 16),(R Z6752 u82 82),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z2039,Z7767,Z2039,Z2039⟩,Z3196,(R (R Z4720 u112 112) u126 126)⟩,⟨⟨Z1083,(R (R Z7083 u24 24) u88 88),Z1083,Z1083⟩,(R (R Z2345 u77 77) u111 111),Z3536,(R (R Z5127 u78 78) u96 96)⟩,⟨⟨(R u26 Z1398 26),(R (R Z7273 u82 82) u104 104),(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u113 Z2635 113),Z3878,(R Z5415 u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6151,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u36 Z1828 36),(R (R Z7560 u24 24) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u113 Z2956 113),Z4504⟩,⟨⟨Z940,(R (R Z6803 u24 24) u88 88),Z940,Z940⟩,⟨(R Z2134 u106 106),Z7852,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3253 127),(R Z4787 u72 72)⟩,⟨⟨Z1142,Z7106,Z1142,Z1142⟩,(R u63 (R u15 Z2417 15) 63),Z3654,(R (R Z5191 u78 78) u126 126)⟩,⟨⟨Z1482,(R (R Z7400 u24 24) u88 88),Z1482,Z1482⟩,(R (R Z2699 u100 100) u124 124),(R (R Z4024 u72 72) u106 106),(R (R Z5648 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5822 u106 106) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1517 26),(R (R Z7502 u24 24) u88 88),(R u26 Z1517 26),(R u26 Z1517 26)⟩,Z2783,(R (R Z4188 u78 78) u126 126)⟩,⟨⟨(R u1 Z426 1),Z6547,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u102 Z1905 102),Z7658,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z3024 63),(R Z4622 u106 106)⟩,⟨⟨Z986,Z6882,Z986,Z986⟩,Z2159,Z3328,(R Z4880 u72 72)⟩,⟨⟨(R u26 Z1295 26),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u113 Z2538 113),Z3761,(R Z5288 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5857 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z7522 u24 24) u88 88),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u127 Z2841 127),Z4318⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z6675,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1978,Z7736,Z1978,Z1978⟩,Z3096,(R Z4678 u112 112)⟩,⟨⟨Z1048,(R (R (R Z7039 u24 24) u82 82) u88 88),Z1048,Z1048⟩,(R u36 Z2253 36),Z3491,(R Z5070 u78 78)⟩,⟨⟨Z1341,(R Z7228 u82 82),Z1341,Z1341⟩,(R u113 Z2575 113),Z3831,(R (R Z5369 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6015,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1812 u100 100),(R (R Z7541 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R (R Z2911 u88 88) u104 104),(R Z4456 u112 112)⟩,⟨⟨(R u15 Z732 15),(R Z6763 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z2049 36),Z7786,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3200,(R (R Z4753 u72 72) u78 78)⟩,⟨⟨Z1093,(R (R Z7087 u24 24) u88 88),Z1093,Z1093⟩,Z2351,Z3613,(R (R (R Z5146 u78 78) u96 96) u124 124)⟩,⟨⟨(R u26 Z1405 26),(R Z7287 u82 82),(R u26 Z1405 26),(R u26 Z1405 26)⟩,(R u36 Z2664 36),Z3885,(R Z5461 u96 96)⟩⟩,⟨⟨⟨Z261,(R Z6211 u82 82),Z261,Z261⟩,⟨(R u36 Z1832 36),(R (R Z7565 u24 24) u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u26 Z2969 26),(R Z4522 u96 96)⟩,⟨⟨Z952,Z6817,Z952,Z952⟩,Z2141,(R u63 Z3265 63),(R Z4796 u72 72)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),Z7127,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R Z2477 u16 16),Z3666,(R Z5201 u106 106)⟩,⟨⟨(R (R Z1496 u77 77) u95 95),(R (R Z7406 u24 24) u88 88),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,(R u49 Z2719 49),(R (R Z4042 u72 72) u124 124),(R (R Z5707 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5834 u112 112) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z7507 u24 24) u88 88),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,(R u102 Z2795 102),(R Z4210 u96 96)⟩,⟨⟨Z459,Z6579,Z459,Z459⟩,⟨(R u102 Z1957 102),Z7682,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3057 127),(R Z4634 u112 112)⟩,⟨⟨Z1005,(R (R Z6932 u24 24) u88 88),Z1005,Z1005⟩,Z2223,Z3380,(R (R Z4886 u72 72) u106 106)⟩,⟨⟨(R u26 Z1299 26),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u49 Z2545 49),Z3765,(R (R Z5296 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5864 u112 112) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7527 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2859,(R Z4344 u106 106)⟩,⟨⟨(R u15 Z619 15),Z6713,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z2025 u71 71) u104 104) u111 111),(R Z7749 u104 104),(R (R (R Z2025 u71 71) u104 104) u111 111),(R (R (R Z2025 u71 71) u104 104) u111 111)⟩,(R u63 Z3127 63),(R Z4694 u112 112)⟩,⟨⟨Z1069,(R (R Z7046 u82 82) u104 104),Z1069,Z1069⟩,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z3498,(R (R Z5081 u78 78) u106 106)⟩,⟨⟨Z1382,(R Z7233 u82 82),Z1382,Z1382⟩,(R u49 Z2610 49),Z3861,(R Z5393 u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6079,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u36 Z1820 36),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u49 Z2932 49),(R Z4470 u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6794 u24 24) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2090,(R Z7824 u104 104),Z2090,Z2090⟩,(R u63 Z3234 63),(R (R (R Z4767 u72 72) u78 78) u126 126)⟩,⟨⟨Z1110,(R (R Z7091 u24 24) u88 88),Z1110,Z1110⟩,Z2358,Z3617,(R (R (R Z5174 u78 78) u106 106) u112 112)⟩,⟨⟨(R u76 Z1428 76),(R (R Z7309 u24 24) u88 88),(R u76 Z1428 76),(R u76 Z1428 76)⟩,Z2669,(R Z3982 u72 72),(R (R Z5504 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z6227 u82 82),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u36 Z1836 36),Z7577,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u26 Z2978 26),(R Z4534 u96 96)⟩,⟨⟨Z966,Z6830,Z966,Z966⟩,Z2145,(R u63 Z3270 63),(R (R Z4809 u72 72) u112 112)⟩,⟨⟨Z1274,(R Z7157 u104 104),Z1274,Z1274⟩,(R u49 Z2514 49),Z3701,(R Z5206 u124 124)⟩,⟨⟨(R u26 Z1501 26),Z7412,(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u113 Z2733 113),(R Z4142 u78 78),(R (R (R Z5736 u96 96) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5841 u106 106) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R Z7512 u24 24) u88 88),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,(R u63 Z2808 63),Z4254⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z6595,(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R u102 Z1968 102),Z7692,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3085,(R Z4652 u106 106)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z6950 u24 24) u88 88),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R (R Z2240 u75 75) u111 111),Z3399,(R (R Z4894 u72 72) u112 112)⟩,⟨⟨(R u26 Z1303 26),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u49 Z2549 49),Z3794,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5955,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1712,(R (R Z7531 u24 24) u88 88),Z1712,Z1712⟩,(R Z2884 u24 24),(R Z4356 u112 112)⟩,⟨⟨Z689,(R Z6731 u82 82),Z689,Z689⟩,⟨(R u36 Z2035 36),Z7758,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u127 Z3164 127),(R Z4708 u126 126)⟩,⟨⟨Z1075,(R Z7052 u82 82),Z1075,Z1075⟩,Z2319,Z3512,(R (R Z5087 u78 78) u126 126)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),(R Z7237 u82 82),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,(R u113 Z2624 113),Z3873,(R Z5411 u126 126)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6131,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u36 Z1824 36),(R (R Z7556 u24 24) u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u113 Z2947 113),(R Z4488 u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6798 u24 24) u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2121,Z7833,Z2121,Z2121⟩,(R u63 Z3247 63),(R Z4778 u72 72)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z7096,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,Z2367,Z3632,(R Z5184 u78 78)⟩,⟨⟨Z1470,Z7331,Z1470,Z1470⟩,(R Z2695 u124 124),(R (R Z4006 u72 72) u96 96),(R (R Z5604 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u36 Z1841 36),Z7626,(R u36 Z1841 36),(R u36 Z1841 36)⟩,(R u26 Z2984 26),(R (R Z4539 u96 96) u112 112)⟩,⟨⟨Z972,Z6847,Z972,Z972⟩,Z2149,(R u63 Z3274 63),(R (R Z4836 u72 72) u124 124)⟩,⟨⟨(R Z1286 u90 90),(R Z7175 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2527 113),Z3719,Z5244⟩,⟨⟨(R u26 Z1507 26),(R (R Z7491 u24 24) u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,Z2753,(R (R Z4164 u78 78) u106 106),(R (R Z5745 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5752 u96 96) u124 124) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1514,(R (R Z7499 u24 24) u88 88),Z1514,Z1514⟩,(R Z2778 u38 38),(R (R Z4182 u78 78) u124 124)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z6471,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1896 u38 38),Z7647,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R Z4548 u96 96) u124 124)⟩,⟨⟨Z980,(R Z6868 u104 104),Z980,Z980⟩,Z2154,Z3324,(R (R (R Z4857 u72 72) u96 96) u124 124)⟩,⟨⟨(R u26 Z1292 26),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u113 Z2533 113),Z3758,(R Z5265 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5849 u106 106) u112 112) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1628 u24 24),(R (R Z7519 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u127 Z2834 127),Z4294⟩,⟨⟨(R u76 Z606 76),Z6659,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R u102 Z1974 102) u104 104),Z7724,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z3093,(R (R Z4668 u106 106) u124 124)⟩,⟨⟨Z1025,(R (R Z6956 u24 24) u88 88),Z1025,Z1025⟩,(R u36 Z2247 36),Z3465,(R (R Z4901 u72 72) u124 124)⟩,⟨⟨(R u26 Z1308 26),(R Z7224 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u113 Z2570 113),Z3828,(R Z5311 u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5999,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u36 Z1770 36),(R (R Z7537 u24 24) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R Z2908 u88 88) u104 104),Z4440⟩,⟨⟨(R Z695 u16 16),(R Z6755 u82 82),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2040,Z7771,Z2040,Z2040⟩,Z3197,(R (R Z4730 u124 124) u126 126)⟩,⟨⟨Z1084,(R (R Z7084 u24 24) u88 88),Z1084,Z1084⟩,(R (R Z2347 u77 77) u111 111),Z3566,(R (R Z5136 u78 78) u124 124)⟩,⟨⟨Z1399,(R (R Z7277 u82 82) u104 104),Z1399,Z1399⟩,(R u113 Z2636 113),Z3879,(R Z5416 u126 126)⟩⟩,⟨⟨⟨Z247,Z6159,Z247,Z247⟩,⟨(R u36 Z1829 36),(R (R Z7561 u24 24) u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u113 Z2958 113),(R Z4508 u124 124)⟩,⟨⟨Z941,(R (R Z6804 u24 24) u88 88),Z941,Z941⟩,Z2137,(R u127 Z3254 127),(R (R Z4788 u72 72) u96 96)⟩,⟨⟨(R Z1153 u24 24),(R Z7111 u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u63 (R u15 Z2420 15) 63),Z3656,(R (R (R Z5192 u78 78) u124 124) u126 126)⟩,⟨⟨Z1491,(R (R Z7401 u24 24) u88 88),Z1491,Z1491⟩,Z2700,(R Z4030 u72 72),(R (R Z5652 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5828 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1518 26),(R (R Z7503 u24 24) u88 88),(R u26 Z1518 26),(R u26 Z1518 26)⟩,(R u102 Z2789 102),Z4190⟩,⟨⟨(R u65 Z440 65),Z6551,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1923,Z7659,Z1923,Z1923⟩,(R u63 Z3025 63),(R Z4624 u106 106)⟩,⟨⟨Z990,(R Z6884 u82 82),Z990,Z990⟩,Z2162,Z3357,(R (R Z4881 u72 72) u124 124)⟩,⟨⟨(R u26 Z1296 26),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 Z2540 113),Z3762,Z5289⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5858 u112 112) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2846 127),Z4322⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z6679,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z2001,Z7737,Z2001,Z2001⟩,Z3097,(R Z4680 u112 112)⟩,⟨⟨Z1051,(R Z7040 u82 82),Z1051,Z1051⟩,Z2254,Z3493,(R (R Z5071 u78 78) u124 124)⟩,⟨⟨Z1356,(R Z7229 u82 82),Z1356,Z1356⟩,(R u49 Z2598 49),Z3832,(R Z5370 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6019,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1814 u100 100),(R (R Z7545 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2912,Z4458⟩,⟨⟨(R (R u15 Z741 15) u16 16),(R (R Z6765 u24 24) u88 88),(R (R u15 Z741 15) u16 16),(R (R u15 Z741 15) u16 16)⟩,⟨Z2050,Z7787,Z2050,Z2050⟩,Z3201,(R (R (R Z4761 u72 72) u78 78) u106 106)⟩,⟨⟨Z1094,(R (R (R Z7088 u24 24) u88 88) u104 104),Z1094,Z1094⟩,Z2352,Z3614,(R (R (R Z5147 u78 78) u96 96) u126 126)⟩,⟨⟨(R u26 Z1407 26),(R Z7291 u82 82),(R u26 Z1407 26),(R u26 Z1407 26)⟩,Z2665,Z3911,(R (R Z5462 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z6215 u82 82),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u36 Z1833 36),(R (R Z7566 u24 24) u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u26 Z2972 26),(R Z4524 u96 96)⟩,⟨⟨Z960,Z6825,Z960,Z960⟩,Z2142,(R u63 Z3267 63),(R (R Z4797 u72 72) u124 124)⟩,⟨⟨(R (R (R Z1179 u71 71) u88 88) u95 95),Z7136,(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R (R Z1179 u71 71) u88 88) u95 95)⟩,(R Z2478 u16 16),Z3668,Z5202⟩,⟨⟨(R (R Z1497 u77 77) u95 95),(R (R Z7408 u24 24) u88 88),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,(R u113 Z2727 113),(R (R Z4046 u72 72) u126 126),(R (R Z5728 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5835 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R Z7509 u24 24) u88 88),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,(R u102 Z2798 102),Z4242⟩,⟨⟨(R u26 Z465 26),Z6583,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u102 Z1958 102),Z7684,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3061 127),(R Z4636 u112 112)⟩,⟨⟨Z1006,(R (R Z6947 u24 24) u88 88),Z1006,Z1006⟩,(R Z2236 u111 111),Z3393,(R (R (R Z4887 u72 72) u106 106) u124 124)⟩,⟨⟨(R u26 Z1300 26),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u49 Z2546 49),Z3769,(R (R Z5297 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5865 u112 112) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7528 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2871,Z4350⟩,⟨⟨(R u15 Z621 15),(R Z6714 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z2027 u71 71) u104 104) u111 111),(R Z7753 u104 104),(R (R (R Z2027 u71 71) u104 104) u111 111),(R (R (R Z2027 u71 71) u104 104) u111 111)⟩,(R u63 Z3128 63),(R Z4696 u112 112)⟩,⟨⟨Z1071,(R Z7047 u82 82),Z1071,Z1071⟩,Z2295,Z3501,(R Z5083 u78 78)⟩,⟨⟨(R (R Z1388 u75 75) u95 95),(R Z7234 u82 82),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,(R u113 Z2621 113),Z3862,(R (R Z5399 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z6083,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u36 Z1821 36),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u113 Z2940 113),(R Z4472 u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6795 u24 24) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,(R Z7825 u104 104),Z2104,Z2104⟩,(R u63 Z3237 63),(R Z4768 u72 72)⟩,⟨⟨Z1111,(R (R Z7092 u24 24) u88 88),Z1111,Z1111⟩,Z2360,Z3618,(R (R Z5175 u78 78) u106 106)⟩,⟨⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R Z7315 u24 24) u88 88),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,Z2680,(R Z3998 u72 72),(R Z5507 u126 126)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z6335,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u36 Z1837 36),Z7587,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u26 Z2980 26),(R Z4536 u96 96)⟩,⟨⟨Z967,(R Z6832 u104 104),Z967,Z967⟩,Z2146,(R u63 Z3271 63),(R (R Z4811 u72 72) u124 124)⟩,⟨⟨(R Z1282 u90 90),Z7166,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u49 Z2524 49),Z3703,(R Z5207 u126 126)⟩,⟨⟨Z1503,Z7443,Z1503,Z1503⟩,(R u113 Z2744 113),(R (R Z4146 u78 78) u96 96),(R (R (R Z5737 u96 96) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5843 u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7513 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2811 63),Z4262⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z6607,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u102 Z1969 102),Z7696,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3086,(R Z4656 u106 106)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z6951 u24 24) u88 88),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R (R Z2241 u75 75) u111 111),Z3452,(R (R Z4897 u72 72) u126 126)⟩,⟨⟨(R u26 Z1304 26),(R Z7215 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u49 Z2550 49),Z3810,Z5304⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5959,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1737 u38 38),(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2885 u24 24),(R Z4362 u124 124)⟩,⟨⟨Z690,(R (R Z6734 u24 24) u88 88),Z690,Z690⟩,⟨(R u36 Z2036 36),Z7759,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u127 Z3165 127),(R (R Z4714 u112 112) u124 124)⟩,⟨⟨Z1076,(R (R Z7054 u24 24) u88 88),Z1076,Z1076⟩,Z2326,Z3517,(R (R Z5098 u78 78) u112 112)⟩,⟨⟨Z1394,(R Z7243 u82 82),Z1394,Z1394⟩,(R u113 Z2632 113),Z3874,(R Z5412 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6135,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u36 Z1825 36),(R (R Z7557 u24 24) u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u113 Z2952 113),Z4496⟩,⟨⟨Z887,(R (R (R Z6799 u24 24) u88 88) u104 104),Z887,Z887⟩,⟨Z2122,Z7836,Z2122,Z2122⟩,(R u127 Z3248 127),(R (R Z4780 u72 72) u112 112)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),Z7097,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R Z2369 u38 38),Z3635,(R (R Z5186 u78 78) u126 126)⟩,⟨⟨Z1471,Z7365,Z1471,Z1471⟩,(R Z2696 u100 100),(R (R Z4008 u72 72) u96 96),(R (R Z5606 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z6383 u24 24) u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1871,Z7631,Z1871,Z1871⟩,(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R Z4540 u96 96) u112 112)⟩,⟨⟨Z973,Z6850,Z973,Z973⟩,Z2150,(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R (R Z4851 u72 72) u96 96)⟩,⟨⟨Z1287,(R Z7187 u82 82),Z1287,Z1287⟩,(R u113 Z2528 113),Z3733,(R Z5245 u124 124)⟩,⟨⟨Z1510,(R (R (R Z7494 u24 24) u88 88) u104 104),Z1510,Z1510⟩,Z2764,(R Z4170 u78 78),(R (R Z5747 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5819 u106 106) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1515,(R (R Z7500 u24 24) u88 88),Z1515,Z1515⟩,(R Z2779 u38 38),(R (R Z4184 u78 78) u124 124)⟩,⟨⟨Z406,Z6483,Z406,Z406⟩,⟨(R u102 Z1899 102),Z7651,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R (R Z4550 u96 96) u126 126)⟩,⟨⟨Z984,Z6875,Z984,Z984⟩,Z2155,Z3325,(R Z4878 u72 72)⟩,⟨⟨(R u26 Z1293 26),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u113 Z2534 113),Z3759,(R (R Z5266 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5850 u106 106) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1629 u16 16),(R (R Z7520 u24 24) u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u127 Z2837 127),(R Z4298 u112 112)⟩,⟨⟨(R u76 Z607 76),Z6663,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R u102 Z1976 102) u104 104),Z7726,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z3094,(R (R Z4670 u106 106) u126 126)⟩,⟨⟨Z1038,(R (R Z6957 u24 24) u88 88),Z1038,Z1038⟩,Z2248,Z3488,(R Z5057 u78 78)⟩,⟨⟨(R u26 Z1313 26),(R Z7226 u82 82),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u113 Z2572 113),Z3829,(R (R Z5312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6007,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1808,(R (R Z7538 u24 24) u88 88),Z1808,Z1808⟩,(R (R Z2909 u88 88) u104 104),(R Z4444 u106 106)⟩,⟨⟨(R Z697 u16 16),(R (R Z6757 u82 82) u104 104),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u36 Z2047 36),(R Z7777 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3198,(R (R Z4732 u124 124) u126 126)⟩,⟨⟨Z1085,(R (R Z7085 u24 24) u88 88),Z1085,Z1085⟩,Z2348,Z3589,(R (R Z5137 u78 78) u126 126)⟩,⟨⟨Z1401,(R Z7282 u82 82),Z1401,Z1401⟩,Z2645,Z3880,(R (R Z5417 u124 124) u126 126)⟩⟩,⟨⟨⟨Z249,(R Z6199 u82 82),Z249,Z249⟩,⟨(R u36 Z1830 36),(R (R Z7563 u24 24) u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2961,(R Z4510 u126 126)⟩,⟨⟨Z948,(R (R Z6805 u24 24) u88 88),Z948,Z948⟩,Z2138,(R u127 Z3257 127),(R Z4791 u72 72)⟩,⟨⟨(R Z1154 u24 24),Z7114,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u63 (R u15 Z2421 15) 63),Z3661,Z5195⟩,⟨⟨(R (R Z1494 u77 77) u95 95),(R (R Z7402 u24 24) u88 88),(R (R Z1494 u77 77) u95 95),(R (R Z1494 u77 77) u95 95)⟩,(R u49 Z2706 49),(R (R Z4034 u72 72) u112 112),(R (R Z5661 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5832 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1519 26),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u102 Z2791 102),Z4202⟩,⟨⟨(R u65 Z441 65),Z6559,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u102 Z1955 102),(R Z7672 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u63 Z3031 63),Z4628⟩,⟨⟨(R Z995 u24 24),(R (R Z6887 u24 24) u88 88),(R Z995 u24 24),(R Z995 u24 24)⟩,Z2212,Z3372,(R (R Z4882 u72 72) u126 126)⟩,⟨⟨(R u26 Z1297 26),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u26 Z1297 26),(R u26 Z1297 26)⟩,Z2541,Z3763,(R (R Z5294 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5859 u112 112) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7525 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2849 127),(R Z4326 u96 96)⟩,⟨⟨(R u76 Z611 76),Z6683,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z2002,Z7740,Z2002,Z2002⟩,Z3124,(R Z4688 u124 124)⟩,⟨⟨Z1052,(R Z7042 u82 82),Z1052,Z1052⟩,(R u36 Z2256 36),Z3495,(R (R Z5072 u78 78) u126 126)⟩,⟨⟨Z1357,(R (R Z7231 u82 82) u104 104),Z1357,Z1357⟩,(R u49 Z2608 49),Z3854,(R (R Z5371 u96 96) u124 124)⟩⟩,⟨⟨⟨Z141,Z6023,Z141,Z141⟩,⟨(R Z1815 u100 100),(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u49 Z2920 49),(R Z4462 u124 124)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6779 u24 24) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2083,Z7788,Z2083,Z2083⟩,Z3203,(R (R Z4763 u72 72) u78 78)⟩,⟨⟨Z1095,(R (R Z7089 u24 24) u88 88),Z1095,Z1095⟩,Z2354,Z3615,(R (R Z5171 u78 78) u126 126)⟩,⟨⟨(R u26 Z1409 26),(R (R Z7307 u24 24) u88 88),(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R u36 Z2666 36),(R Z3931 u96 96),(R (R Z5463 u96 96) u126 126)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z6219 u82 82),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u36 Z1834 36),Z7567,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2976,(R (R Z4528 u96 96) u106 106)⟩,⟨⟨Z964,Z6828,Z964,Z964⟩,Z2143,(R u63 Z3268 63),(R (R Z4798 u72 72) u126 126)⟩,⟨⟨(R (R (R Z1180 u71 71) u88 88) u95 95),Z7139,(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R (R Z1180 u71 71) u88 88) u95 95)⟩,(R Z2479 u16 16),Z3684,(R Z5204 u112 112)⟩,⟨⟨(R (R Z1499 u77 77) u95 95),(R (R Z7409 u24 24) u88 88),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,(R u113 Z2731 113),(R Z4126 u78 78),(R (R Z5730 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5837 u124 124) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R Z7510 u24 24) u88 88),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,(R Z2801 u126 126),(R Z4246 u124 124)⟩,⟨⟨(R u26 Z476 26),Z6587,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u102 Z1960 102),Z7688,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3062 127),Z4638⟩,⟨⟨Z1016,(R (R Z6948 u24 24) u88 88),Z1016,Z1016⟩,(R (R Z2237 u75 75) u111 111),Z3395,(R (R (R Z4888 u72 72) u106 106) u126 126)⟩,⟨⟨(R u26 Z1301 26),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u49 Z2547 49),Z3773,(R Z5299 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5867 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7529 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2882 u24 24),(R Z4353 u112 112)⟩,⟨⟨(R u15 Z622 15),(R (R Z6717 u24 24) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z2028 u71 71) u104 104) u111 111),Z7754,(R (R (R Z2028 u71 71) u104 104) u111 111),(R (R (R Z2028 u71 71) u104 104) u111 111)⟩,(R u127 Z3162 127),(R Z4704 u124 124)⟩,⟨⟨Z1072,(R Z7048 u82 82),Z1072,Z1072⟩,Z2300,Z3506,(R (R Z5084 u78 78) u112 112)⟩,⟨⟨(R (R Z1390 u75 75) u95 95),(R Z7235 u82 82),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,(R u113 Z2622 113),Z3864,(R (R Z5401 u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z6087,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u36 Z1822 36),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u113 Z2943 113),Z4484⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6796 u24 24) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2108,(R Z7826 u104 104),Z2108,Z2108⟩,(R u63 Z3238 63),(R (R Z4773 u72 72) u96 96)⟩,⟨⟨Z1112,(R (R Z7093 u24 24) u88 88),Z1112,Z1112⟩,Z2361,Z3619,(R (R (R Z5177 u78 78) u106 106) u126 126)⟩,⟨⟨Z1447,(R (R Z7317 u24 24) u88 88),Z1447,Z1447⟩,Z2686,(R Z4002 u72 72),(R (R Z5508 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z6359 u24 24) u88 88),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u36 Z1838 36),Z7596,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u26 Z2981 26),(R (R Z4537 u96 96) u112 112)⟩,⟨⟨Z969,Z6834,Z969,Z969⟩,Z2147,(R u63 Z3272 63),(R (R Z4812 u72 72) u126 126)⟩,⟨⟨(R Z1283 u90 90),Z7171,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2525 113),Z3708,(R Z5236 u96 96)⟩,⟨⟨Z1504,(R (R Z7489 u24 24) u88 88),Z1504,Z1504⟩,(R u113 Z2745 113),(R (R Z4148 u78 78) u96 96),(R (R Z5739 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5846 u106 106) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2814 63),Z4266⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z6611,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z7698 u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z3087,(R (R Z4660 u106 106) u112 112)⟩,⟨⟨(R Z1021 u88 88),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2242,Z3455,(R (R Z4898 u72 72) u112 112)⟩,⟨⟨(R u26 Z1305 26),(R Z7216 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u49 Z2551 49),Z3813,(R Z5307 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5963 u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u102 Z1757 102),(R (R Z7534 u24 24) u88 88),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2886,(R Z4366 u126 126)⟩,⟨⟨Z691,(R (R (R Z6750 u24 24) u82 82) u88 88),Z691,Z691⟩,⟨(R u36 Z2037 36),Z7762,(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u127 Z3166 127),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨Z1081,(R (R Z7068 u24 24) u88 88),Z1081,Z1081⟩,(R Z2342 u111 111),Z3521,(R Z5099 u78 78)⟩,⟨⟨(R u26 Z1395 26),(R Z7247 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u113 Z2633 113),Z3875,(R (R Z5413 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6139,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u36 Z1826 36),(R (R Z7558 u24 24) u88 88),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u113 Z2953 113),(R Z4498 u112 112)⟩,⟨⟨Z917,(R (R Z6801 u24 24) u88 88),Z917,Z917⟩,⟨(R Z2130 u106 106),Z7839,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3249 127),(R Z4781 u72 72)⟩,⟨⟨(R (R Z1128 u82 82) u88 88),Z7102,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),Z3637,(R (R Z5187 u78 78) u112 112)⟩,⟨⟨Z1478,(R Z7378 u104 104),Z1478,Z1478⟩,(R (R Z2697 u100 100) u124 124),(R Z4018 u72 72),(R (R Z5607 u96 96) u126 126)⟩⟩,⟨⟨⟨Z366,(R (R Z6395 u24 24) u88 88),Z366,Z366⟩,⟨Z1886,Z7638,Z1886,Z1886⟩,(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z4545 u96 96) u124 124)⟩,⟨⟨Z974,Z6851,Z974,Z974⟩,Z2151,Z3320,(R (R (R Z4852 u72 72) u96 96) u106 106)⟩,⟨⟨(R u26 Z1289 26),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u26 Z1289 26),(R u26 Z1289 26)⟩,(R u113 Z2529 113),Z3735,Z5255⟩,⟨⟨(R u26 Z1511 26),(R (R Z7496 u24 24) u88 88),(R u26 Z1511 26),(R u26 Z1511 26)⟩,(R Z2774 u38 38),(R Z4172 u78 78),(R (R (R Z5748 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5821 u106 106) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1516,(R (R Z7501 u24 24) u88 88),Z1516,Z1516⟩,(R u102 Z2782 102),(R (R Z4186 u78 78) u126 126)⟩,⟨⟨(R u1 Z415 1),Z6535,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u102 Z1901 102),Z7656,(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3018,(R (R Z4552 u96 96) u126 126)⟩,⟨⟨Z985,Z6878,Z985,Z985⟩,Z2156,Z3326,(R (R Z4879 u72 72) u112 112)⟩,⟨⟨(R u26 Z1294 26),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u113 Z2537 113),Z3760,(R (R Z5267 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5851 u106 106) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z7521 u24 24) u88 88),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u127 Z2840 127),(R Z4310 u126 126)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z6667,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1977,Z7731,Z1977,Z1977⟩,Z3095,(R (R Z4672 u106 106) u126 126)⟩,⟨⟨Z1046,(R (R Z6958 u24 24) u88 88),Z1046,Z1046⟩,(R u36 Z2250 36),Z3489,(R (R Z5062 u78 78) u96 96)⟩,⟨⟨(R u26 Z1314 26),(R Z7227 u82 82),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u113 Z2573 113),Z3830,(R Z5345 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6011,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1809,(R (R (R Z7539 u24 24) u88 88) u104 104),Z1809,Z1809⟩,(R (R Z2910 u88 88) u104 104),(R Z4454 u112 112)⟩,⟨⟨(R u15 Z731 15),(R Z6760 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z2048 36),Z7782,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3199,(R (R Z4752 u72 72) u78 78)⟩,⟨⟨Z1086,(R (R Z7086 u24 24) u88 88),Z1086,Z1086⟩,Z2349,Z3596,(R (R (R Z5144 u78 78) u96 96) u112 112)⟩,⟨⟨Z1403,(R Z7286 u82 82),Z1403,Z1403⟩,Z2647,Z3881,(R (R Z5460 u96 96) u112 112)⟩⟩,⟨⟨⟨Z258,(R Z6203 u82 82),Z258,Z258⟩,⟨(R u36 Z1831 36),(R (R Z7564 u24 24) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2965,(R Z4512 u126 126)⟩,⟨⟨Z951,Z6806,Z951,Z951⟩,Z2139,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z4795 u72 72) u112 112)⟩,⟨⟨(R (R (R Z1176 u71 71) u88 88) u95 95),Z7123,(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R (R Z1176 u71 71) u88 88) u95 95)⟩,Z2475,Z3665,(R Z5197 u96 96)⟩,⟨⟨(R Z1495 u95 95),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2707 49),(R Z4038 u72 72),(R (R Z5662 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5833 u112 112) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1520,(R (R Z7506 u24 24) u88 88),Z1520,Z1520⟩,Z2792,Z4206⟩,⟨⟨(R u65 Z452 65),Z6571,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u102 Z1956 102),Z7674,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3056 127),Z4632⟩,⟨⟨Z1004,(R (R (R Z6903 u24 24) u82 82) u88 88),Z1004,Z1004⟩,Z2217,Z3375,(R (R (R Z4885 u72 72) u106 106) u112 112)⟩,⟨⟨(R u26 Z1298 26),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u49 Z2542 49),Z3764,(R Z5295 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5863 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7526 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2852 127),(R Z4328 u96 96)⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z6691,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7747,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u63 Z3126 63),(R Z4692 u126 126)⟩,⟨⟨Z1059,(R Z7043 u82 82),Z1059,Z1059⟩,(R u36 Z2259 36),Z3496,(R (R Z5077 u78 78) u96 96)⟩,⟨⟨Z1369,(R Z7232 u82 82),Z1369,Z1369⟩,(R u49 Z2609 49),Z3860,(R (R Z5372 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z6067,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u36 Z1819 36),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u49 Z2927 49),(R Z4468 u126 126)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6793 u24 24) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2084,Z7790,Z2084,Z2084⟩,(R u63 Z3233 63),(R (R (R Z4764 u72 72) u78 78) u112 112)⟩,⟨⟨Z1096,(R (R Z7090 u24 24) u88 88),Z1096,Z1096⟩,Z2355,Z3616,(R (R Z5173 u78 78) u106 106)⟩,⟨⟨Z1412,(R (R Z7308 u24 24) u88 88),Z1412,Z1412⟩,(R u36 Z2667 36),(R (R Z3978 u72 72) u78 78),(R Z5503 u112 112)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z6223 u82 82),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u36 Z1835 36),Z7568,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2977,(R Z4532 u96 96)⟩,⟨⟨Z965,Z6829,Z965,Z965⟩,Z2144,(R u63 Z3269 63),(R (R Z4802 u72 72) u96 96)⟩,⟨⟨Z1235,Z7144,Z1235,Z1235⟩,(R u49 Z2510 49),Z3686,Z5205⟩,⟨⟨Z1500,(R (R Z7410 u24 24) u88 88),Z1500,Z1500⟩,(R u113 Z2732 113),(R Z4130 u78 78),(R (R Z5735 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5839 u106 106) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R Z7511 u24 24) u88 88),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,Z2806,(R Z4250 u126 126)⟩,⟨⟨(R u26 Z478 26),Z6591,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u102 Z1967 102),(R Z7690 u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u127 Z3063 127),(R Z4648 u126 126)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z6949 u24 24) u88 88),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R (R Z2238 u75 75) u111 111),Z3397,(R (R Z4890 u72 72) u112 112)⟩,⟨⟨(R u26 Z1302 26),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u49 Z2548 49),Z3774,Z5300⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5870 u112 112) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7530 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2883 u24 24),(R Z4355 u112 112)⟩,⟨⟨Z688,Z6722,Z688,Z688⟩,⟨(R (R Z2029 u71 71) u111 111),Z7755,(R (R Z2029 u71 71) u111 111),(R (R Z2029 u71 71) u111 111)⟩,(R u127 Z3163 127),(R Z4706 u126 126)⟩,⟨⟨Z1074,(R Z7050 u82 82),Z1074,Z1074⟩,Z2318,Z3510,(R (R Z5086 u78 78) u124 124)⟩,⟨⟨(R (R Z1392 u75 75) u95 95),(R Z7236 u82 82),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,(R u113 Z2623 113),Z3866,(R Z5408 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6103 u82 82),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u36 Z1823 36),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u113 Z2946 113),(R Z4486 u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6797 u24 24) u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2109,(R Z7831 u104 104),Z2109,Z2109⟩,(R u63 Z3241 63),(R Z4776 u72 72)⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R (R Z7094 u24 24) u88 88),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,Z2364,Z3620,(R (R Z5183 u78 78) u112 112)⟩,⟨⟨Z1464,(R (R Z7319 u24 24) u88 88),Z1464,Z1464⟩,(R (R Z2694 u100 100) u124 124),(R Z4004 u72 72),(R (R Z5601 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6363 u24 24) u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u36 Z1839 36),(R Z7613 u104 104),(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R u26 Z2983 26),(R (R Z4538 u96 96) u112 112)⟩,⟨⟨Z970,Z6843,Z970,Z970⟩,Z2148,(R u63 Z3273 63),(R (R Z4827 u72 72) u96 96)⟩,⟨⟨(R Z1285 u90 90),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2526 113),Z3710,(R Z5240 u106 106)⟩,⟨⟨(R u26 Z1506 26),(R (R Z7490 u24 24) u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,Z2750,(R Z4158 u78 78),(R (R Z5741 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5847 u106 106) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7517 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2815 63),(R Z4270 u96 96)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z6619,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R (R u102 Z1972 102) u104 104),Z7700,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z3091,(R Z4664 u106 106)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R Z6954 u24 24) u88 88),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u36 Z2244 36),Z3456,(R (R (R Z4899 u72 72) u112 112) u124 124)⟩,⟨⟨(R u26 Z1306 26),(R Z7217 u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u113 Z2568 113),Z3817,(R (R Z5308 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5991,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z7535 u24 24) u88 88),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2896,(R Z4426 u96 96)⟩,⟨⟨(R Z692 u16 16),(R Z6751 u82 82),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z2038,Z7765,Z2038,Z2038⟩,Z3194,(R (R Z4718 u112 112) u126 126)⟩,⟨⟨Z1082,(R (R Z7082 u24 24) u88 88),Z1082,Z1082⟩,(R (R Z2344 u77 77) u111 111),Z3524,(R (R Z5100 u78 78) u124 124)⟩,⟨⟨(R u26 Z1396 26),(R Z7256 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R u113 Z2634 113),Z3876,(R (R Z5414 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6147,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u36 Z1827 36),(R (R Z7559 u24 24) u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u113 Z2955 113),(R Z4500 u112 112)⟩,⟨⟨Z922,(R (R Z6802 u24 24) u88 88),Z922,Z922⟩,⟨(R Z2133 u106 106),Z7845,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3250 127),(R (R Z4782 u72 72) u124 124)⟩,⟨⟨Z1129,Z7104,Z1129,Z1129⟩,(R u63 (R u15 Z2411 15) 63),Z3639,(R (R (R Z5189 u78 78) u112 112) u126 126)⟩,⟨⟨Z1480,(R (R Z7399 u24 24) u88 88),Z1480,Z1480⟩,(R (R Z2698 u100 100) u124 124),(R (R Z4022 u72 72) u106 106),(R (R Z5636 u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z6399 u24 24) u88 88),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1892 u38 38),Z7640,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R (R Z4546 u96 96) u124 124)⟩,⟨⟨Z978,Z6855,Z978,Z978⟩,Z2152,Z3321,(R (R (R Z4855 u72 72) u96 96) u112 112)⟩,⟨⟨(R u26 Z1290 26),(R Z7191 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u113 Z2530 113),Z3745,(R (R Z5261 u96 96) u106 106)⟩,⟨⟨(R u26 Z1512 26),(R (R Z7497 u24 24) u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R Z2776 u38 38),(R (R Z4174 u78 78) u112 112),(R (R (R Z5749 u96 96) u112 112) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15207 ok15207)
