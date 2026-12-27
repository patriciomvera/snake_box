import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s27478 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819744752848519196) (lf 90117) (lf 90117)) (node (lf 1333122668064718856) (lf 85767007830044) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16040714383) (lf 9298167939321234718810) (lf 16040714383) (lf 16040714383)) (node (lf 16712130743) (lf 1062957271447273532) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624270987) (lf 138549404860488) (lf 13624270987) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 810743594733699118) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555816989) (lf 828737102253850632) (lf 53332555816989) (lf 53332555816989)) (lf 1056891)) (node (node (lf 14161207443) (lf 981863889644355600) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 9298167918430513791028) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257863) (lf 8117477196528920117260) (lf 15638257863) (lf 15638257863)) (lf 3424553)) (node (node (lf 121506572181645) (lf 123151745286168) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 1080983764853276736) (lf 1614019) (lf 1614019)) (node (lf 16040911023) (lf 14093533244) (lf 16040911023) (lf 16040911023)) (lf 3162467))) (node (node (node (lf 1089541) (lf 107213927022636) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 9150548916650155622428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361377491) (lf 12819251250) (lf 133605361377491) (lf 133605361377491)) (lf 141303956283577)) (node (node (lf 95117487743109) (lf 16107462768) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025331) (lf 1008901980485681198) (lf 134702591025331) (lf 134702591025331)) (node (lf 138553499295900) (lf 8707745983091911983112) (lf 138553499295900) (lf 138553499295900)) (lf 1958111)) (node (node (lf 98966516703364) (lf 10469212184) (lf 98966516703364) (lf 98966516703364)) (node (lf 94905178124558541550600218) (lf 131953610063926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117024664621465828) (lf 6789203541226405904404) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359035)) (node (node (lf 1269911) (lf 138546787221528) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 1135020364117164104) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175177961) (lf 134153975529546) (lf 16175177961) (lf 16175177961)) (lf 3228021))) (node (node (node (lf 4765048839) (lf 1135006073083625524) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 837764092986343468) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553853078) (lf 1098993770618060882) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980599019)) (node (node (lf 9731956871) (lf 9663873040) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 837768491569725492) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 8707529812508821061644) (lf 942187) (lf 942187)) (lf 17249018097)) (node (node (lf 3825410057) (lf 1008901980485435416) (lf 3825410057) (lf 3825410057)) (node (lf 33539064504349) (lf 123157785346106) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846250155) (lf 115459861659686) (lf 16846250155) (lf 16846250155)) (lf 3342661)) (node (node (lf 6509830161) (lf 6641602571436743295004) (lf 6509830161) (lf 6509830161)) (node (lf 7047028745) (lf 1080977167783411788) (lf 7047028745) (lf 7047028745)) (node (lf 16577880243) (lf 7231925411090868355114) (lf 16577880243) (lf 16577880243)) (lf 774708755769425936))) (node (node (node (lf 4899086345) (lf 1008908582051905594) (lf 4899086345) (lf 4899086345)) (node (lf 131953073684624) (lf 927836086473424940) (lf 131953073684624) (lf 131953073684624)) (node (lf 104576584825608357357895706) (lf 97865662087176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658288700)) (node (node (lf 9731940489) (lf 95667175669776) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813337) (lf 98961147363380) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258181) (lf 828739301277106188) (lf 7047258181) (lf 7047258181)) (lf 3457297)) (node (node (lf 1286173) (lf 100060658843672) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 622656) (lf 516155) (lf 516155)) (node (lf 9298240007368016167084) (lf 120958225186866) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195219)) (node (node (lf 6912598055) (lf 819740898383806492) (lf 6912598055) (lf 6912598055)) (node (lf 59929625469003) (lf 119861129461846) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104933028069) (lf 7453367412465659838520) (lf 139104933028069) (lf 139104933028069)) (lf 98966985670680)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620667269148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 1008892084880998428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174932113) (lf 12818907144) (lf 16174932113) (lf 16174932113)) (node (lf 16577781943) (lf 1099005860212703292) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 117658683621452) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 102266258800686) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057741) (lf 7748461248061741924360) (lf 68725987057741) (lf 68725987057741)) (lf 115457138689183988937637950)) (node (node (lf 1220629) (lf 9664299024) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 100060658925622) (lf 136351858475188) (lf 136351858475188)) (node (lf 16577781959) (lf 8707908114877520871436) (lf 16577781959) (lf 16577781959)) (lf 3309867)) (node (node (lf 990879889489084556) (lf 5100863512) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681079912863791333380) (lf 1135039055815114816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13577380161132323242088) (lf 16375513148) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342691))) (node (node (node (lf 1409392645) (lf 963864889196724268) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 9298239962830412316700) (lf 33538124898317) (lf 33538124898317)) (node (lf 981902380672499858) (lf 13154902084) (lf 981902380672499858) (lf 981902380672499858)) (lf 9445854497302812360888)) (node (node (lf 702640716170477700) (lf 1008923975214694486) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134152768102578) (lf 123156980039726) (lf 134152768102578) (lf 134152768102578)) (node (lf 778319) (lf 8560199052099731406856) (lf 778319) (lf 778319)) (lf 8658067569)) (node (node (lf 5838921751) (lf 1134992876326060056) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 102259682181178) (lf 138001260109979) (lf 138001260109979)) (node (lf 136355549880548) (lf 9002839851673342902292) (lf 136355549880548) (lf 136355549880548)) (lf 3350935)) (node (node (lf 1237135) (lf 15033171992) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 16107044936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17248952553) (lf 129757942218856) (lf 17248952553) (lf 17248952553)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 100066497495094) (lf 13355786375) (lf 13355786375)) (node (lf 11745452175) (lf 94563100786732) (lf 11745452175) (lf 11745452175)) (node (lf 6510272537) (lf 6789032397843495747592) (lf 6510272537) (lf 6510272537)) (lf 16846315707)) (node (node (lf 13892706443) (lf 702640711539064848) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 8855274923874838855732) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 9395732492) (lf 1990885) (lf 1990885)) (lf 3162371)) (node (node (lf 3959660571) (lf 98960341893144) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 9298167921729048674362) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930661) (lf 134151559610406) (lf 68727060930661) (lf 68727060930661)) (lf 3424585)) (node (node (lf 15100813457) (lf 94568469331996) (lf 15100813457) (lf 15100813457)) (node (lf 99740291179273090748661770) (lf 16107044940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224480056519836713138) (lf 8560118005998136262698) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89619861864464))) (node (node (node (lf 79174032212100) (lf 10939334720) (lf 79174032212100) (lf 79174032212100)) (node (lf 32439284441139) (lf 1116987273641558060) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139083) (lf 108860778528776) (lf 138003542139083) (lf 138003542139083)) (lf 139105067245789)) (node (node (lf 1187981) (lf 819734301850910736) (lf 1187981) (lf 1187981)) (node (lf 66524816023607) (lf 1080962874132201524) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906709733) (lf 8560117989505461846028) (lf 15906709733) (lf 15906709733)) (lf 3277077)) (node (node (lf 51131384569877) (lf 1080963973643681816) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 131948912148544) (lf 1564855) (lf 1564855)) (node (lf 1135039063399366828) (lf 12348522552) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342675)) (node (node (lf 127005338427527) (lf 102265050841116) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458639373) (lf 138552827412566) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135043461982863588) (lf 8560181064089500958776) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 10939367448)))) (node (node (node (node (lf 1335429) (lf 1080953531236483100) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 1134992876326453276) (lf 129204361732267) (lf 129204361732267)) (node (lf 16107815056) (lf 1099000913752653832) (lf 16107815056) (lf 16107815056)) (node (lf 8121131113) (lf 8560199085085080240196) (lf 8121131113) (lf 8121131113))) (node (node (lf 42334217707533) (lf 13825761358) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412501) (lf 1116988373153087534) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103322218715) (lf 882780298319200264) (lf 139103322218715) (lf 139103322218715)) (lf 2105567)) (node (node (lf 10182836931262867980292) (lf 136349106503696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16644513972) (lf 1116992771199598646) (lf 16644513972) (lf 16644513972)) (node (lf 1908841) (lf 101165002326036) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 270351) (lf 119852807815192) (lf 270351) (lf 270351)) (node (lf 13222035588) (lf 117653516157000) (lf 13222035588) (lf 13222035588)) (node (lf 1657395039200723048) (lf 127556503011396) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 1080958479508570156) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 6862999537914772619308) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1761367) (lf 14094426194) (lf 1761367) (lf 1761367)) (lf 1153058410180968632)) (node (node (lf 774704907479523460) (lf 1117015863829921888) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134152768102548) (lf 9298167915131978907694) (lf 134152768102548) (lf 134152768102548)) (node (lf 1827023) (lf 8707809033486695284744) (lf 1827023) (lf 1827023)) (lf 8658034785)) (node (node (lf 14429642887) (lf 94562832187416) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 1116994970222854202) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181262891) (lf 8707773011286746021908) (lf 7181262891) (lf 7181262891)) (lf 3473729)) (node (node (lf 2214830105) (lf 1008923970718318616) (lf 2214830105) (lf 2214830105)) (node (lf 57729259987013) (lf 1117010363385823304) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852679251) (lf 7453250308979743342630) (lf 7852679251) (lf 7852679251)) (lf 3391869))) (node (node (node (lf 13355901063) (lf 1080963977066709046) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 1135001672419377196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120967241) (lf 8559919828922833928200) (lf 8120967241) (lf 8120967241)) (lf 9298289549712696230074)) (node (node (lf 7600842263877932630150) (lf 6420241635954756255760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 927840484519837748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 120955675049996) (lf 1892515) (lf 1892515)) (lf 3293443)) (node (node (lf 10537361547) (lf 963869282075574296) (lf 10537361547) (lf 10537361547)) (node (lf 35738221912093) (lf 5100863552) (lf 35738221912093) (lf 35738221912093)) (node (lf 68726792233005) (lf 108863060230186) (lf 68726792233005) (lf 68726792233005)) (lf 3293515)) (node (node (lf 352291) (lf 8264925057125391384604) (lf 352291) (lf 352291)) (node (lf 129206509461643) (lf 1008926169741606988) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936103172250681444) (lf 882806686598266936) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 10939924496))) (node (node (node (lf 1138699) (lf 117658683621440) (lf 1138699) (lf 1138699)) (node (lf 102816619602099) (lf 119858310889516) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407790235) (lf 127552476479496) (lf 138003407790235) (lf 138003407790235)) (lf 141304224653533)) (node (node (lf 3422724115) (lf 79169669562384) (lf 3422724115) (lf 3422724115)) (node (lf 4362543157) (lf 113261777895476) (lf 4362543157) (lf 4362543157)) (node (lf 15906676933) (lf 909804095509331980) (lf 15906676933) (lf 15906676933)) (lf 3375389)) (node (node (lf 85837127663780156267462668) (lf 102259413696536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601592) (lf 14362001472) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449731119) (lf 115461069619256) (lf 7449731119) (lf 7449731119)) (lf 3490139)) (node (node (lf 1035923583015338118) (lf 85766739329052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 136354475212896) (lf 1695823) (lf 1695823)) (node (lf 1135041812513980596) (lf 8560280143281303289912) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 117658683621400)))) (node (node (node (node (lf 1204363) (lf 819749701120606252) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 123155772080156) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668972421186) (lf 12819005460) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775554793) (lf 8707809067571555745862) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321394720907) (lf 1135020366734786638) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299797) (lf 11677532206) (lf 64325524299797) (lf 64325524299797)) (node (lf 138553499295962) (lf 1062924286098374664) (lf 138553499295962) (lf 138553499295962)) (lf 2056383)) (node (node (lf 85771907383428) (lf 837755296490422296) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064422427) (lf 12214435894) (lf 33539064422427) (lf 33539064422427)) (node (lf 8121032777) (lf 127553281785876) (lf 8121032777) (lf 8121032777)) (lf 3309875)) (node (node (lf 1319067) (lf 138546787188760) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 138546787221576) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194345) (lf 134153707094086) (lf 16175194345) (lf 16175194345)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 819754099167117364) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303820) (lf 9297969755648862617644) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804116164759) (lf 15839256684) (lf 135804116164759) (lf 135804116164759)) (lf 8389615707)) (node (node (lf 3154255887) (lf 774698303697911824) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 100067638165556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304993) (lf 81373255860236) (lf 15101304993) (lf 15101304993)) (lf 8657838145)) (node (node (lf 31337759285257) (lf 1135001672419213336) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026797) (lf 1135009369000837178) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906726059) (lf 101166210285606) (lf 15906726059) (lf 15906726059)) (lf 3178821)) (node (node (lf 2214797329) (lf 1135030259721961496) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 1135030259721961544) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846332147) (lf 7453286337776762372134) (lf 16846332147) (lf 16846332147)) (lf 3359103))) (node (node (node (lf 40133315338247) (lf 102265520717882) (lf 40133315338247) (lf 40133315338247)) (node (lf 16174653585) (lf 1008900880974020652) (lf 16174653585) (lf 16174653585)) (node (lf 1549304248956157976) (lf 7231790284410349322248) (lf 1549304248956157976) (lf 1549304248956157976)) (lf 68727329235005)) (node (node (lf 1224996691971784712) (lf 7600833256674315042832) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 1008905279020466228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 6789149493632830849036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221)) (node (node (lf 14698111123) (lf 1135006070465789976) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 131948912115776) (lf 68723570810925) (lf 68723570810925)) (node (lf 139104127639725) (lf 101167015591986) (lf 139104127639725) (lf 139104127639725)) (lf 3408207)) (node (node (lf 1466531) (lf 810733699934355484) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 1117024657037197388) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936103172250566708) (lf 1044936275599523896) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 1134996725959720976))) (node (node (node (lf 10403029131) (lf 136350381572160) (lf 10403029131) (lf 10403029131)) (node (lf 102816619585683) (lf 138550008840236) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 8117333079141820743688) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609606975708)) (node (node (lf 10403094675) (lf 79169938063376) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 131953475846196) (lf 8120639541) (lf 8120639541)) (node (lf 7047274535) (lf 7453367388276404027404) (lf 7047274535) (lf 7047274535)) (lf 3359007)) (node (node (lf 121506572230797) (lf 4832362520) (lf 121506572230797) (lf 121506572230797)) (node (lf 565315) (lf 16643981376) (lf 565315) (lf 565315)) (node (lf 16175194287) (lf 134152767569976) (lf 16175194287) (lf 16175194287)) (lf 3473761)) (node (node (lf 7046897703) (lf 1008892084880932892) (lf 7046897703) (lf 7046897703)) (node (lf 16040714443) (lf 138555109113976) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 891820483057057852) (lf 7986667575) (lf 7986667575)) (lf 136350381572120))))) (node (node (node (node (node (lf 155653) (lf 837759151358033948) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 927827290380369948) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 9150666047623862812768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 990902974870536252) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476885643) (lf 622627) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 810743595270570030) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605901) (lf 7231952413996934955016) (lf 68725718605901) (lf 68725718605901)) (lf 1056879)) (node (node (lf 12013756563) (lf 1008885487811231760) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 837769590544482358) (lf 8120639513) (lf 8120639513)) (node (lf 15638257831) (lf 8560199054298754662412) (lf 15638257831) (lf 15638257831)) (lf 3457321)) (node (node (lf 720662262378037388) (lf 131948912050200) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630403) (lf 1080987063388209216) (lf 1630403) (lf 1630403)) (node (lf 16040714415) (lf 14764703804) (lf 16040714415) (lf 16040714415)) (lf 3228003))) (node (node (node (lf 872488965) (lf 94568939356204) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 9150593952646429409308) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953375891) (lf 12819300408) (lf 120410953375891) (lf 120410953375891)) (lf 136905641238713)) (node (node (lf 95118293082253) (lf 16644595832) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702322573461) (lf 1080959575597350958) (lf 134702322573461) (lf 134702322573461)) (node (lf 794719) (lf 7748524298456525225992) (lf 794719) (lf 794719)) (lf 1958079)) (node (node (lf 1237015) (lf 963856087935844376) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 136351656640566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 131957033582820) (lf 801722101559345172) (lf 131957033582820) (lf 131957033582820)) (lf 3391803)) (node (node (lf 1269903) (lf 13825064984) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 14362001480) (lf 127007486173319) (lf 127007486173319)) (node (lf 17248952557) (lf 127558113624156) (lf 17248952557) (lf 17248952557)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 837769597188259894) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 102266124582956) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 5460866824533992112136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599003)) (node (node (lf 11745239183) (lf 1008885487810838544) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 837768491838160948) (lf 101717107859607) (lf 101717107859607)) (node (lf 106994141370981130044981282) (lf 91268860657676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249018081)) (node (node (lf 84626873552489231146975240) (lf 1116988373152940056) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860085) (lf 131953878499386) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772246187) (lf 120957419880486) (lf 15772246187) (lf 15772246187)) (lf 3162439)) (node (node (lf 6510092321) (lf 6862963500321660567580) (lf 6510092321) (lf 6510092321)) (node (lf 12101532526851584983048) (lf 14362001484) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16846315731) (lf 7453286339975785627690) (lf 16846315731) (lf 16846315731)) (lf 810737552788455440))) (node (node (node (lf 4899151881) (lf 1080966176089964602) (lf 4899151881) (lf 4899151881)) (node (lf 16107552912) (lf 11543347244) (lf 16107552912) (lf 16107552912)) (node (lf 121510733439179) (lf 101164197019656) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672121417788)) (node (node (lf 9731940489) (lf 810727102059282448) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136309) (lf 12080185396) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852630117) (lf 7231952416195958210572) (lf 7852630117) (lf 7852630117)) (lf 3490065)) (node (node (lf 15944730714125) (lf 12214255640) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 117653516156992) (lf 516151) (lf 516151)) (node (lf 1080994218402152620) (lf 127555295051826) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3227987)) (node (node (lf 56628540203047) (lf 100066027552796) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 123159664394326) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104933028021) (lf 8117450199120411656248) (lf 139104933028021) (lf 139104933028021)) (lf 100066497314840)))) (node (node (node (node (lf 1106053) (lf 927831143905607708) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 1116978477548503068) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16175079569) (lf 14966390792) (lf 16175079569) (lf 16175079569)) (node (lf 16577650871) (lf 7453376426261984362564) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 131952334995532) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 95662343979054) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555702301) (lf 8117396129536604045320) (lf 53332555702301) (lf 53332555702301)) (lf 2105595)) (node (node (lf 29139004497941) (lf 113259361976336) (lf 29139004497941) (lf 29139004497941)) (node (lf 136351858475188) (lf 12214337590) (lf 136351858475188) (lf 136351858475188)) (node (lf 16577781927) (lf 9003056020057410568204) (lf 16577781927) (lf 16577781927)) (lf 3375405)) (node (node (lf 990878240020267148) (lf 113254932742168) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940559313576148996) (lf 1135043453861691456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13577380161132323242088) (lf 108864805060676) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244397))) (node (node (node (lf 4630618117) (lf 981879287706239020) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 9298275991627431346204) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089988771729391762) (lf 13289119814) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1153058410315284664)) (node (node (lf 774698310208405636) (lf 1117010366271782998) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098979476296319124) (lf 131953073193006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843423) (lf 8707773004689676255240) (lf 1843423) (lf 1843423)) (lf 8658067553)) (node (node (lf 12282159251) (lf 810742494416699416) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 12482773050) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925227) (lf 1098959680723976212) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 1564823) (lf 16107044888) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 16643981384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974505) (lf 134155988795496) (lf 1974505) (lf 1974505)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 927841589735833654) (lf 11208351879) (lf 11208351879)) (node (lf 16040452267) (lf 11543248940) (lf 16040452267) (lf 16040452267)) (node (lf 8120885321) (lf 7231754255613330292744) (lf 8120885321) (lf 8120885321)) (lf 16846250203)) (node (node (lf 11745222791) (lf 85771570872336) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 9297996781644673400884) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 107761535320076) (lf 1876131) (lf 1876131)) (lf 3187075)) (node (node (lf 6107144219) (lf 98960878764056) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977645) (lf 9150666026733141884986) (lf 35738221977645) (lf 35738221977645)) (node (lf 68727060930637) (lf 101166478721066) (lf 68727060930637) (lf 68727060930637)) (lf 3162443)) (node (node (lf 123156108116112) (lf 8264916049926136627228) (lf 123156108116112) (lf 123156108116112)) (node (lf 99740291233316286277107722) (lf 16643981388) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2007157) (lf 828760191998033970) (lf 2007157) (lf 2007157)) (lf 89619861930000))) (node (node (node (lf 9195012228) (lf 10939367488) (lf 9195012228) (lf 9195012228)) (node (lf 92484965266054652776169490) (lf 1135001672419475500) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510733373595) (lf 111059801817096) (lf 121510733373595) (lf 121510733373595)) (lf 139105067180253)) (node (node (lf 1187977) (lf 837748699823554576) (lf 1187977) (lf 1187977)) (node (lf 3825655833) (lf 1135006070465953844) (lf 3825655833) (lf 3825655833)) (node (lf 16443580645) (lf 8707691942095406694412) (lf 16443580645) (lf 16443580645)) (lf 3293461)) (node (node (lf 51131384569869) (lf 1116992771199516696) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 136347495530560) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 107764488110136) (lf 1957999) (lf 1957999)) (lf 3293529)) (node (node (lf 127005875298439) (lf 8855274910680699322396) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551661581) (lf 123159932829786) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298276040563618513076) (lf 8117477220718175928376) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 13086851096)))) (node (node (node (node (lf 1138823) (lf 1116982328255512604) (lf 1138823) (lf 1138823)) (node (lf 102815948431499) (lf 113260167282716) (lf 102815948431499) (lf 102815948431499)) (node (lf 131956429406352) (lf 12818939916) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121131065) (lf 8707773037675025088580) (lf 8121131065) (lf 8121131065))) (node (node (lf 42334217805837) (lf 981897979403911246) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538930286613) (lf 1135002771931004974) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709890977949) (lf 891787497708158984) (lf 123709890977949) (lf 123709890977949)) (lf 2105535)) (node (node (lf 99516339626131) (lf 138548129792016) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 1135007169977516086) (lf 1531963) (lf 1531963)) (node (lf 7584161893) (lf 9932603412) (lf 7584161893) (lf 7584161893)) (lf 3506479)) (node (node (lf 221199) (lf 123151745351704) (lf 221199) (lf 221199)) (node (lf 125357547602052) (lf 123151745384520) (lf 125357547602052) (lf 125357547602052)) (node (lf 1657395039200706664) (lf 129755526299716) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3375473))) (node (node (node (lf 13221568645) (lf 1116987276527599660) (lf 13221568645) (lf 13221568645)) (node (lf 11611234445) (lf 810742495222071340) (lf 11611234445) (lf 11611234445)) (node (lf 5839151175) (lf 14765514844) (lf 5839151175) (lf 5839151175)) (lf 2056315)) (node (node (lf 1171471) (lf 1135030262339436640) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 6863008549512073887796) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 8560280116893024223240) (lf 1843297) (lf 1843297)) (lf 8658034753)) (node (node (lf 14429905047) (lf 94563100622872) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998013082) (lf 1135009369000771642) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040960235) (lf 8707854076080038838292) (lf 16040960235) (lf 16040960235)) (lf 3506497)) (node (node (lf 2214830097) (lf 1117010363385823256) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 1117012562409111624) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852679219) (lf 8707628905994274553894) (lf 7852679219) (lf 7852679219)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 1116992774085738550) (lf 13356032135) (lf 13356032135)) (node (lf 11745468561) (lf 94563100852268) (lf 11745468561) (lf 11745468561)) (node (lf 6510157849) (lf 8707493781512778776584) (lf 6510157849) (lf 6510157849)) (lf 2072701)) (node (node (lf 1187857) (lf 6715389541134645952528) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 12080119860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 127552744914956) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 12550643867) (lf 1008905279020367896) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311917) (lf 589888) (lf 68723839311917) (lf 68723839311917)) (node (lf 110016824881924623630630956) (lf 120957688315946) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342667)) (node (node (lf 417827) (lf 6862999529118679597084) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 1135026961187029068) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13724936103172250681396) (lf 909828284765143096) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 981874338628845584))) (node (node (node (lf 5033271307) (lf 119857706909760) (lf 5033271307) (lf 5033271307)) (node (lf 100617462112403) (lf 123156845821996) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191345281055680184474) (lf 129751499767816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139104664527069)) (node (node (lf 5570207763) (lf 9664200720) (lf 5570207763) (lf 5570207763)) (node (lf 35737953542169) (lf 117659824472116) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443547845) (lf 990868890009960460) (lf 16443547845) (lf 16443547845)) (lf 3391773)) (node (node (lf 85837127663781805736230924) (lf 12482723864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 14630469696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194347) (lf 120958627840056) (lf 16175194347) (lf 16175194347)) (lf 3318163)) (node (node (lf 1035927981061849222) (lf 85767007764508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879339945998) (lf 138553498501216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982748852) (lf 8707854095871248138296) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 117660831105048)))) (node (node (node (node (lf 1335435) (lf 837764099630121004) (lf 1335435) (lf 1335435)) (node (lf 129204361715851) (lf 131951865233436) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470404365078690807826) (lf 12819152934) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775554745) (lf 8707854105766852788298) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 95117487743115) (lf 14362894422) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337364) (lf 1008901980485648430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123160135155868) (lf 7453367386077380771848) (lf 123160135155868) (lf 123160135155868)) (lf 2023663)) (node (node (lf 98966516703378) (lf 85766202163224) (lf 98966516703378) (lf 98966516703378)) (node (lf 32439015923739) (lf 1080963973643862070) (lf 32439015923739) (lf 32439015923739)) (node (lf 136905372803303) (lf 129752305074196) (lf 136905372803303) (lf 136905372803303)) (lf 3326259)) (node (node (lf 1319063) (lf 622616) (lf 1319063) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 13825065032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194345) (lf 120959835799626) (lf 16175194345) (lf 16175194345)) (lf 3506545))) (node (node (node (lf 882786900221427845) (lf 837768497676632116) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1433647) (lf 819749694476828716) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 16376127604) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389615675)) (node (node (lf 5301739535) (lf 79169132363792) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 8264961099116549947444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1153045214564941984) (lf 6789068428839538032652) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050873)) (node (node (lf 1677893641) (lf 95661806960664) (lf 1677893641) (lf 1677893641)) (node (lf 35738222026781) (lf 12482871354) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943819) (lf 11140562982) (lf 16040943819) (lf 16040943819)) (lf 3227973)) (node (node (lf 4362346521) (lf 1117024657037197336) (lf 4362346521) (lf 4362346521)) (node (lf 7047028805) (lf 1135039055815114824) (lf 7047028805) (lf 7047028805)) (node (lf 16443662547) (lf 8707664934791293583398) (lf 16443662547) (lf 16443662547)) (lf 3383707))) (node (node (node (lf 40133852209159) (lf 102265520750650) (lf 40133852209159) (lf 40133852209159)) (node (lf 11678351504) (lf 1080958476085690412) (lf 11678351504) (lf 11678351504)) (node (lf 1794139) (lf 8707529810309797806088) (lf 1794139) (lf 1794139)) (lf 68726792364093)) (node (node (lf 1224996691971768328) (lf 94567664025616) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1515577) (lf 1080962874132135988) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 747674507984289804) (lf 1876069) (lf 1876069)) (lf 3375377)) (node (node (lf 12550627467) (lf 837769590141796376) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 136347495497792) (lf 68723570810909) (lf 68723570810909)) (node (lf 139104396091565) (lf 11945869362) (lf 139104396091565) (lf 139104396091565)) (lf 3490127)) (node (node (lf 1368103) (lf 98966515908636) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 123159127523406) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104933028083) (lf 1062950674377441336) (lf 139104933028083) (lf 139104933028083)) (lf 89620666875928))) (node (node (node (lf 11476770955) (lf 138549404860480) (lf 11476770955) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 8855446056262632734764) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810525) (lf 8560054936911655288840) (lf 1810525) (lf 1810525)) (lf 1153060609606910172)) (node (node (lf 12013707411) (lf 927820693310603280) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 136351522422836) (lf 66524279119897) (lf 66524279119897)) (node (lf 6912794663) (lf 8117450174931155845132) (lf 6912794663) (lf 6912794663)) (lf 3473695)) (node (node (lf 88521223348365) (lf 5100797976) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 16912449600) (lf 581699) (lf 581699)) (node (lf 16040943823) (lf 13153894460) (lf 16040943823) (lf 16040943823)) (lf 3490145)) (node (node (lf 7046750217) (lf 1080949679992602652) (lf 7046750217) (lf 7046750217)) (node (lf 13893197967) (lf 8855446079352376918102) (lf 13893197967) (lf 13893197967)) (node (lf 16712130803) (lf 909834881834975292) (lf 16712130803) (lf 16712130803)) (lf 138549404860440))))) (node (node (node (node (node (lf 286725) (lf 89620667170844) (lf 286725) (lf 286725)) (node (lf 32438747504683) (lf 10469572636) (lf 32438747504683) (lf 32438747504683)) (node (lf 16175079631) (lf 9298240000213807661152) (lf 16175079631) (lf 16175079631)) (node (lf 16577880247) (lf 1062960569982206012) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 1335372) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 51133398229021) (lf 7305739390291907379208) (lf 51133398229021) (lf 51133398229021)) (lf 1007727)) (node (node (lf 14161240211) (lf 1116971880478736400) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297269) (lf 102266795671606) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040911047) (lf 8707773006888699510796) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 8117288054694580748428) (lf 136347495432216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 1135030259721961536) (lf 1663171) (lf 1663171)) (node (lf 8855513644349823500462) (lf 15570108476) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260771))) (node (node (node (lf 1409359877) (lf 927836092177694764) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 9298167905236374257692) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 14966784056) (lf 133605092909203) (lf 133605092909203)) (lf 141303956185273)) (node (node (lf 95118293049477) (lf 16912769148) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025301) (lf 113261375242286) (lf 134702591025301) (lf 134702591025301)) (node (lf 778331) (lf 8707754990291166740488) (lf 778331) (lf 778331)) (lf 9445859000902036996286)) (node (node (lf 3691192343) (lf 1008892084880637976) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 138550679928886) (lf 102816351084699) (lf 102816351084699)) (node (lf 136355080093924) (lf 828743699323617300) (lf 136355080093924) (lf 136355080093924)) (lf 3506491)) (node (node (lf 1564827) (lf 14362001432) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 14630469704) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 17248952557) (lf 129757136912476) (lf 17248952557) (lf 17248952557)) (lf 3309941))) (node (node (node (lf 10134560903) (lf 100066497396790) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 9297996777246626889772) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510272585) (lf 76974940848136) (lf 6510272585) (lf 6510272585)) (lf 16980598971)) (node (node (lf 13892722831) (lf 6862891436130552741904) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669479) (lf 102266661453876) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 93467883945996) (lf 1892581) (lf 1892581)) (lf 17248952545)) (node (node (lf 1946378259) (lf 1135002771930857496) (lf 1946378259) (lf 1946378259)) (node (lf 33539064438813) (lf 136351925076026) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224444023324234301610) (lf 127554489745446) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211591)) (node (node (lf 10805813393) (lf 774704902110019612) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 14630469708) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 7748434245155675324458) (lf 16846315699) (lf 16846315699)) (lf 819744752043212816))) (node (node (node (lf 79174032212100) (lf 1116994973108994106) (lf 79174032212100) (lf 79174032212100)) (node (lf 16107536528) (lf 1008900880974053420) (lf 16107536528) (lf 16107536528)) (node (lf 138003542139091) (lf 9127297032) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792886373586534460)) (node (node (lf 10805715085) (lf 98965710602256) (lf 10805715085) (lf 10805715085)) (node (lf 4362543159) (lf 981883680853655604) (lf 4362543159) (lf 4362543159)) (node (lf 7315693637) (lf 7453313345080875483148) (lf 7315693637) (lf 7315693637)) (lf 3522833)) (node (node (lf 33537050976269) (lf 963870381587218456) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 119852807848000) (lf 516143) (lf 516143)) (node (lf 1135039063399415980) (lf 129754318340146) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3277139)) (node (node (lf 100617059360903) (lf 837755296893321244) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 131955757547606) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905641205941) (lf 8560172056890246201400) (lf 136905641205941) (lf 136905641205941)) (lf 102265520603160)))) (node (node (node (node (lf 1138821) (lf 10940022812) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 1134992876326420508) (lf 102816082665643) (lf 102816082665643)) (node (lf 16107962574) (lf 891817738707189768) (lf 16107962574) (lf 16107962574)) (node (lf 9150697582724241866934) (lf 8707755023276515573828) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 24740957921293) (lf 136350381572172) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661834773) (lf 11677466670) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057693) (lf 8560117987306438590472) (lf 68725987057693) (lf 68725987057693)) (lf 2105591)) (node (node (lf 29139004465157) (lf 123154966773776) (lf 29139004465157) (lf 29139004465157)) (node (lf 136351858475188) (lf 1008906378532094006) (lf 136351858475188) (lf 136351858475188)) (node (lf 15503777959) (lf 91269397528596) (lf 15503777959) (lf 15503777959)) (lf 3391789)) (node (node (lf 990879889489035404) (lf 589848) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940561512599404548) (lf 113254932774984) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1657386792662171752) (lf 111063828348996) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3260781))) (node (node (node (lf 4630683653) (lf 1008900885470511148) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 783720897994670124) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 14966898758) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1121531563521933496)) (node (node (lf 774704907479523466) (lf 1008926174237950042) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1098979476296319124) (lf 136351119769646) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827035) (lf 8117513223126915891208) (lf 1827035) (lf 1827035)) (lf 8658067521)) (node (node (lf 14429642899) (lf 819749693805658136) (lf 14429642899) (lf 14429642899)) (node (lf 855786745484361882) (lf 1008908577555349562) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315742795) (lf 7453367392674450538516) (lf 7315742795) (lf 7315742795)) (lf 3408193)) (node (node (lf 1564815) (lf 16643981336) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 16912449608) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105585) (lf 134156257230956) (lf 2105585) (lf 2105585)) (lf 3539321))) (node (node (node (lf 13355835527) (lf 981884785264377910) (lf 13355835527) (lf 13355835527)) (node (lf 11745419407) (lf 1008900880973955116) (lf 11745419407) (lf 11745419407)) (node (lf 5839069209) (lf 7453115184498247565320) (lf 5839069209) (lf 5839069209)) (lf 16846250171)) (node (node (lf 13892706439) (lf 8264843985735028801552) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418967) (lf 98960878862388) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925351) (lf 108861046964236) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 6107389979) (lf 98961147199512) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 9298239979323086733370) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930605) (lf 11408998442) (lf 68727060930605) (lf 68727060930605)) (lf 3244363)) (node (node (lf 1335331) (lf 9297933718055750565916) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 16912449612) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867061) (lf 9002839868166017318962) (lf 68727597867061) (lf 68727597867061)) (lf 89619861962768))) (node (node (node (lf 9664798854) (lf 113260637044800) (lf 9664798854) (lf 9664798854)) (node (lf 92487031301390908245950482) (lf 113261241024556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139035) (lf 115457848393736) (lf 138003542139035) (lf 138003542139035)) (lf 141304224719085)) (node (node (lf 1319057) (lf 837748700360425488) (lf 1319057) (lf 1319057)) (node (lf 8120639543) (lf 12080218164) (lf 8120639543) (lf 8120639543)) (node (lf 15638241477) (lf 9002839847275296391180) (lf 15638241477) (lf 15638241477)) (lf 3326229)) (node (node (lf 85837127663781805736280084) (lf 1135007169977434136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222010401) (lf 138546787221568) (lf 35738222010401) (lf 35738222010401)) (node (lf 7584211023) (lf 108863999754296) (lf 7584211023) (lf 7584211023)) (lf 3359067)) (node (node (lf 819750800901554310) (lf 9150422815860589019164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625468941) (lf 131956025983066) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135043461982863540) (lf 8560199078488010473528) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 113260637044760)))) (node (node (node (node (lf 1204359) (lf 1134996726765027356) (lf 1204359) (lf 1204359)) (node (lf 129205167038635) (lf 117658213859356) (lf 129205167038635) (lf 129205167038635)) (node (lf 16107962512) (lf 909832137485139980) (lf 16107962512) (lf 16107962512)) (node (lf 8121032761) (lf 8707854102468317904964) (lf 8121032761) (lf 8121032761))) (node (node (lf 81000834017446539126980612) (lf 1080977171206242382) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325524332597) (lf 95662612480046) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103053766813) (lf 990866690986704904) (lf 139103053766813) (lf 139103053766813)) (lf 2056439)) (node (node (lf 99516339626117) (lf 8265123208911926280208) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064487979) (lf 100060658991158) (lf 33539064487979) (lf 33539064487979)) (node (lf 8121098345) (lf 108861583835156) (lf 8121098345) (lf 8121098345)) (lf 3162419)) (node (node (lf 188431) (lf 131948912115736) (lf 188431) (lf 188431)) (node (lf 125357547602052) (lf 131948912148552) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192107241) (lf 127556637229126) (lf 132507192107241) (lf 132507192107241)) (lf 3408241))) (node (node (node (lf 10000375941) (lf 1135001675037114412) (lf 10000375941) (lf 10000375941)) (node (lf 15906218155) (lf 810742495758942252) (lf 15906218155) (lf 15906218155)) (node (lf 135804116164807) (lf 15570821224) (lf 135804116164807) (lf 135804116164807)) (lf 8389615731)) (node (node (lf 1140973579) (lf 1135039058432458864) (lf 1140973579) (lf 1140973579)) (node (lf 31339772796967) (lf 819754092523339828) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 8707854069482969071624) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8657969249)) (node (node (lf 963870385950048390) (lf 11543085080) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 12482838586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846266603) (lf 93469628776486) (lf 16846266603) (lf 16846266603)) (lf 3522881)) (node (node (lf 4362346525) (lf 1080987063388209176) (lf 4362346525) (lf 4362346525)) (node (lf 7047028807) (lf 1080987063388209224) (lf 7047028807) (lf 7047028807)) (node (lf 7718199347) (lf 801731997163995174) (lf 7718199347) (lf 7718199347)) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 1135007172595253302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174669997) (lf 927836086473392172) (lf 16174669997) (lf 16174669997)) (node (lf 8120967193) (lf 81372987424776) (lf 8120967193) (lf 8120967193)) (lf 68727329366109)) (node (node (lf 1224988445433233416) (lf 774698305040252944) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 963869282075672628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 129751768203276) (lf 1925283) (lf 1925283)) (lf 3326211)) (node (node (lf 14698127515) (lf 1080962874132037656) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 117653516124224) (lf 68723839311901) (lf 68723839311901)) (node (lf 110016824868412175078228012) (lf 127554758180906) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3391821)) (node (node (lf 1368227) (lf 810733699129049116) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 1080987063388209228) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724918087124272316468) (lf 945857082320977976) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 1008895936393117712))) (node (node (node (lf 5033517067) (lf 123156241842240) (lf 5033517067) (lf 5033517067)) (node (lf 133602945179827) (lf 131952938975276) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029675162) (lf 134149546344456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345131228)) (node (node (lf 5570453523) (lf 1008885487811166224) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023605) (lf 119858847760436) (lf 66524816023605) (lf 66524816023605)) (node (lf 1099008067021611204) (lf 1062926485121630220) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3473693)) (node (node (lf 86322065875085) (lf 1116994970222805016) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601568) (lf 15033172032) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194343) (lf 127555697705016) (lf 16175194343) (lf 16175194343)) (lf 3375457)) (node (node (lf 8486322024707295297670) (lf 10469507100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339913230) (lf 136355548954736) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2023543) (lf 8707908139066776682552) (lf 2023543) (lf 2023543)) (lf 123156241842200)))) (node (node (node (node (lf 1335443) (lf 94568939257900) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 136349911810076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12470512451469747699730) (lf 14966636582) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775456441) (lf 8707908148962381332554) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 95118293049483) (lf 14631067738) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363716799950966136852) (lf 927837185985052718) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1135030266232520860) (lf 8117450172732132589576) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2023647)) (node (node (lf 98966046916740) (lf 85766739034136) (lf 98966046916740) (lf 98966046916740)) (node (lf 67623924949035) (lf 119858981978166) (lf 67623924949035) (lf 67623924949035)) (node (lf 136905372803301) (lf 134150351650836) (lf 136905372803301) (lf 136905372803301)) (lf 3424565)) (node (node (lf 1319055) (lf 131948912148504) (lf 1319055) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 981897974504865864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974511) (lf 127556905664586) (lf 1974511) (lf 1974511)) (lf 3539313))) (node (node (node (lf 2617319431) (lf 98966985769012) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 819749695013699628) (lf 25841409253391) (lf 25841409253391)) (node (lf 999917328870719638) (lf 990902981514461258) (lf 999917328870719638) (lf 999917328870719638)) (lf 8255135803)) (node (node (lf 5301985295) (lf 79169669234704) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 9150404814656219037748) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 7231790286609372577804) (lf 942181) (lf 942181)) (lf 17249050865)) (node (node (lf 3825410069) (lf 95662343831576) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311931) (lf 1135009369000869946) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040943787) (lf 107763280150566) (lf 16040943787) (lf 16040943787)) (lf 3260741)) (node (node (lf 6509830169) (lf 1135039055815114776) (lf 6509830169) (lf 6509830169)) (node (lf 4899512329) (lf 1135043453861691464) (lf 4899512329) (lf 4899512329)) (node (lf 16443662515) (lf 7231952430489609371686) (lf 16443662515) (lf 16443662515)) (lf 102265520676922))) (node (node (node (lf 1677860873) (lf 927843788759089210) (lf 1677860873) (lf 1677860873)) (node (lf 16107552940) (lf 1116987273641525292) (lf 16107552940) (lf 16107552940)) (node (lf 51133398278219) (lf 91268592222216) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672658419804)) (node (node (lf 9731956877) (lf 9150359758868735950864) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 1116991671687970868) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315726437) (lf 8560036924712169029644) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 14698373275) (lf 100059853537304) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 138546787188800) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104127590573) (lf 108863597101106) (lf 139104127590573) (lf 139104127590573)) (lf 3539279)) (node (node (lf 3691372583) (lf 8264952078723155656732) (lf 3691372583) (lf 3691372583)) (node (lf 59928551710789) (lf 131955220676686) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905641320629) (lf 1098979471933276216) (lf 136905641320629) (lf 136905641320629)) (lf 94568939094040))) (node (node (node (lf 13624254603) (lf 10939367496) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 9298167914032467279916) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332555817037) (lf 8117369107938839773192) (lf 53332555817037) (lf 53332555817037)) (lf 1139548161054703836)) (node (node (lf 14161191059) (lf 9664266256) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 138550545711156) (lf 4362543129) (lf 4362543129)) (node (lf 16040927463) (lf 8560172032700990390284) (lf 16040927463) (lf 16040927463)) (lf 3490079)) (node (node (lf 121506840682645) (lf 524312) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 1135024762163740736) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 13288128572) (lf 16040943791) (lf 16040943791)) (lf 3514795)) (node (node (lf 7046897673) (lf 1116978477548437532) (lf 7046897673) (lf 7046897673)) (node (lf 16040714439) (lf 9150593984532266614870) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 990899676335603772) (lf 16712130791) (lf 16712130791)) (lf 774708756574732316))))) (node (node (node (node (node (lf 155659) (lf 89620667236380) (lf 155659) (lf 155659)) (node (lf 90068884532267570048622626) (lf 963856087936204828) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15101190289) (lf 9298276037806919712880) (lf 15101190289) (lf 15101190289)) (node (lf 16577781975) (lf 1062970465587003452) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624500363) (lf 622659) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286643) (lf 8264952088618760306734) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718605853) (lf 7453313342881852227592) (lf 68725718605853) (lf 68725718605853)) (lf 974959)) (node (node (lf 14161436819) (lf 1134986279256653840) (lf 14161436819) (lf 14161436819)) (node (lf 12416630964) (lf 100060390490166) (lf 12416630964) (lf 12416630964)) (node (lf 16040911015) (lf 8707854071681992327180) (lf 16040911015) (lf 16040911015)) (lf 3244331)) (node (node (lf 990879889489084564) (lf 138546787123224) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728707) (lf 1117024657037197376) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 15838576700) (lf 1974385) (lf 1974385)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 11544059948) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 9150666010240467468316) (lf 1417261) (lf 1417261)) (node (lf 1089990970954113218) (lf 1564732) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1153058410315284712)) (node (node (lf 6346382602072256233604) (lf 981902377450422358) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101167217918100) (lf 119858445107246) (lf 101167217918100) (lf 101167217918100)) (node (lf 778327) (lf 8117477194329896861704) (lf 778327) (lf 778327)) (lf 2105473)) (node (node (lf 5838675991) (lf 1116978477548142616) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 102259413745722) (lf 138001260109995) (lf 138001260109995)) (node (lf 136355549880550) (lf 8707691946493453205524) (lf 136355549880550) (lf 136355549880550)) (lf 3522875)) (node (node (lf 1826971) (lf 14630469656) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 15033172040) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974509) (lf 134155183489116) (lf 1974509) (lf 1974509)) (lf 3342709))) (node (node (node (lf 11208302727) (lf 100066497462326) (lf 11208302727) (lf 11208302727)) (node (lf 11745452199) (lf 94562832351276) (lf 11745452199) (lf 11745452199)) (node (lf 8120967255) (lf 6124949611188743929864) (lf 8120967255) (lf 8120967255)) (lf 16846315739)) (node (node (lf 11745222795) (lf 702640711002193936) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 8264979113515059462196) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925349) (lf 101164465455116) (lf 1925349) (lf 1925349)) (lf 1157563659344281824)) (node (node (lf 1946378251) (lf 819754091852234776) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860077) (lf 138550948364346) (lf 68723570860077) (lf 68723570860077)) (node (lf 1941613) (lf 129753513033766) (lf 1941613) (lf 1941613)) (lf 3260743)) (node (node (lf 15100813469) (lf 774704902646890524) (lf 15100813469) (lf 15100813469)) (node (lf 50033081294923) (lf 15033172044) (lf 50033081294923) (lf 50033081294923)) (node (lf 16309182643) (lf 8117369126630537445418) (lf 16309182643) (lf 16309182643)) (lf 837759150552727568))) (node (node (node (lf 79174032212100) (lf 1135009371618508858) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 1080958476085723180) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 107761266884616) (lf 121510733439131) (lf 121510733439131)) (lf 139105067245805)) (node (node (lf 10805715085) (lf 8264952072126085890064) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558553) (lf 1008905279020531764) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564549) (lf 8117396131735627300876) (lf 7852564549) (lf 7852564549)) (lf 3178773)) (node (node (lf 51129237020685) (lf 1008906378532012056) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 123151745384512) (lf 1564859) (lf 1564859)) (node (lf 1135037413930598572) (lf 134152364916786) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293523)) (node (node (lf 127005875364007) (lf 837755297430192156) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468997) (lf 136353804124246) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104664461493) (lf 8707746009480191049784) (lf 139104664461493) (lf 139104664461493)) (lf 10939269144)))) (node (node (node (node (lf 1204357) (lf 1008895937198424092) (lf 1204357) (lf 1204357)) (node (lf 96218878664843) (lf 10469605404) (lf 96218878664843) (lf 96218878664843)) (node (lf 15034073232) (lf 1044940126038065160) (lf 15034073232) (lf 15034073232)) (node (lf 2039929) (lf 8117477227315245695044) (lf 2039929) (lf 2039929))) (node (node (lf 42333143965709) (lf 138549404860492) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299827) (lf 1008901980485582894) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718491165) (lf 8707691939896383438856) (lf 68725718491165) (lf 68725718491165)) (lf 2105583)) (node (node (lf 10182836929063844724740) (lf 131951059927056) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16644513974) (lf 1080963973643763766) (lf 16644513974) (lf 16644513974)) (node (lf 9076870068535266164902) (lf 97866467393556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457325)) (node (node (lf 270363) (lf 117653516124184) (lf 270363) (lf 270363)) (node (lf 15302435010) (lf 622664) (lf 15302435010) (lf 15302435010)) (node (lf 1657395039200723052) (lf 120959433146436) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309933))) (node (node (node (lf 9463472261) (lf 1008913530458210348) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 95669054717996) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 13557555274) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1153058410315186360)) (node (node (lf 774704907278172292) (lf 1135026963804553306) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134152566751380) (lf 138550143057966) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827031) (lf 8560235080896750436360) (lf 1827031) (lf 1827031)) (lf 8658034801)) (node (node (lf 12282159239) (lf 94562295316504) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 1080966172667019322) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315742763) (lf 8707745989688981749780) (lf 7315742763) (lf 7315742763)) (lf 3440961)) (node (node (lf 8191210140627507527822) (lf 16912449560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4899528773) (lf 1008923970718318664) (lf 4899528773) (lf 4899528773)) (node (lf 1990771) (lf 7231889380094826070054) (lf 1990771) (lf 1990771)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 1008906383028650038) (lf 11208417415) (lf 11208417415)) (node (lf 16040452263) (lf 1116987273641459756) (lf 16040452263) (lf 16040452263)) (node (lf 8120885273) (lf 8117197971152999383048) (lf 8120885273) (lf 8120885273)) (lf 16846119099)) (node (node (lf 13892968591) (lf 9297861653864642740240) (lf 13892968591) (lf 13892968591)) (node (lf 135801968320663) (lf 98961147297844) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 111060070252556) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 10537361555) (lf 12080021528) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311925) (lf 9298276008120105762874) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129722466349) (lf 107763548586026) (lf 62129722466349) (lf 62129722466349)) (lf 3260747)) (node (node (lf 319523) (lf 95667980976156) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 1080981565829988428) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727329300533) (lf 1098976173398392882) (lf 68727329300533) (lf 68727329300533)) (lf 927831143100301328))) (node (node (node (lf 9664798852) (lf 1335360) (lf 9664798852) (lf 9664798852)) (node (lf 92487031319405306755432466) (lf 117659287601196) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407855819) (lf 120955406614536) (lf 138003407855819) (lf 138003407855819)) (lf 141304224719069)) (node (node (lf 1204243) (lf 9297996761853464100880) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 1135006070465986612) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443613413) (lf 882782497342455820) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 102258876825624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 13825065024) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584210991) (lf 111063023042616) (lf 7584210991) (lf 7584210991)) (lf 3391835)) (node (node (lf 1035927981531652258) (lf 9297996768450533867548) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249124504285601153092) (lf 131956428636256) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1117027414004498612) (lf 8707773031077955321912) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 1597464)))) (node (node (node (node (lf 1335431) (lf 810742501865848876) (lf 1335431) (lf 1335431)) (node (lf 129204227498123) (lf 119857237147676) (lf 129204227498123) (lf 129204227498123)) (node (lf 1728595) (lf 1062954524816015372) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943288) (lf 8707908145663846449220) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 81000834017453136196747268) (lf 1117005968225271886) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864341) (lf 927837185985019950) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218653) (lf 1044909887320457224) (lf 139103322218653) (lf 139103322218653)) (lf 2056431)) (node (node (lf 810733704834072708) (lf 783712100156669976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064487963) (lf 12214403126) (lf 33539064487963) (lf 33539064487963)) (node (lf 7584161865) (lf 111060607123476) (lf 7584161865) (lf 7584161865)) (lf 3227955)) (node (node (lf 86441664369572614215221262) (lf 136347495497752) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 136347495530568) (lf 1630279) (lf 1630279)) (node (lf 16175194349) (lf 129755660517446) (lf 16175194349) (lf 16175194349)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 11678277678) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 98967589650476) (lf 15906218125) (lf 15906218125)) (node (lf 118211661586583) (lf 15571083368) (lf 118211661586583) (lf 118211661586583)) (lf 8389615723)) (node (node (lf 1140973575) (lf 702640708586242064) (lf 1140973575) (lf 1140973575)) (node (lf 31339772796951) (lf 819754093060210740) (lf 31339772796951) (lf 31339772796951)) (node (lf 17248821469) (lf 8707908112678497615880) (lf 17248821469) (lf 17248821469)) (lf 8657969217)) (node (node (lf 1677910025) (lf 1116987273641295896) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026805) (lf 1116994970222919738) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906726091) (lf 97867675353126) (lf 15906726091) (lf 15906726091)) (lf 3547567)) (node (node (lf 6509830173) (lf 1117015860944044056) (lf 6509830173) (lf 6509830173)) (node (lf 4899528713) (lf 1117015860944044104) (lf 4899528713) (lf 4899528713)) (node (lf 16577896691) (lf 7231925408891845099558) (lf 16577896691) (lf 16577896691)) (lf 3539325))) (node (node (node (lf 1122313) (lf 102265520652346) (lf 1122313) (lf 1122313)) (node (lf 16174669969) (lf 11543314476) (lf 16174669969) (lf 16174669969)) (node (lf 8120770585) (lf 666607515668217864) (lf 8120770585) (lf 8120770585)) (lf 68727329366077)) (node (node (lf 1224996691971784716) (lf 774698305577123856) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 981883680853590068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 134149814779916) (lf 1990819) (lf 1990819)) (lf 3178765)) (node (node (lf 12550627475) (lf 1116991671687872536) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 123151745351744) (lf 33538661785629) (lf 33538661785629)) (node (lf 139104396091627) (lf 129753781469226) (lf 139104396091627) (lf 139104396091627)) (lf 3359055)) (node (node (lf 1400995) (lf 810733699665920028) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 1135030259721961548) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936101522781798452) (lf 990893079265771576) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 1080953530431176720))) (node (node (node (lf 9597722763) (lf 131952334995520) (lf 9597722763) (lf 9597722763)) (node (lf 102816485367955) (lf 136350985551916) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029609626) (lf 6789149491433807593480) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153060609606975724)) (node (node (lf 10134659219) (lf 1134986279256588304) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 123157382692916) (lf 3825639449) (lf 3825639449)) (node (lf 7047274567) (lf 7305793435686459179020) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 121506572230805) (lf 1135009369000722456) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 16107044928) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194319) (lf 129754720993336) (lf 16175194319) (lf 16175194319)) (lf 3408225)) (node (node (lf 3825524745) (lf 981870486714056732) (lf 3825524745) (lf 3825524745)) (node (lf 13893198023) (lf 138554572243056) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 9003074058645175894072) (lf 8121147479) (lf 8121147479)) (lf 131952334995480)))) (node (node (node (node (lf 7158066364012550996100) (lf 94568939323436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 138548935098396) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12470512453668770955282) (lf 12819185706) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956283625) (lf 8707908153360427843666) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86321394720901) (lf 15033720928) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716973740181) (lf 11677564974) (lf 101716973740181) (lf 101716973740181)) (node (lf 138553297944732) (lf 8560172030501967134728) (lf 138553297944732) (lf 138553297944732)) (lf 2023615)) (node (node (lf 810733704834072708) (lf 85767007469592) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558541550665754) (lf 123157516910646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117024664621465828) (lf 747678906030800916) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424567)) (node (node (lf 1564833) (lf 136347495530520) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 1117005965339246664) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177961) (lf 129755928952906) (lf 16175177961) (lf 16175177961)) (lf 3178869))) (node (node (node (lf 4764803079) (lf 98966985867316) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810447) (lf 7896026213243641315372) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553951382) (lf 1062960575552520266) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599027)) (node (node (lf 9731956875) (lf 79169937670160) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 837768491032854580) (lf 101717107957911) (lf 101717107957911)) (node (lf 827459) (lf 7453151215494289850380) (lf 827459) (lf 827459)) (lf 17249050849)) (node (node (lf 2214797321) (lf 11677319192) (lf 2214797321) (lf 2214797321)) (node (lf 33539064504365) (lf 117660227125306) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846250187) (lf 111061815083046) (lf 16846250187) (lf 16846250187)) (lf 3293509)) (node (node (lf 4362346513) (lf 1135043453861691416) (lf 4362346513) (lf 4362346513)) (node (lf 57729259970569) (lf 13825065036) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880275) (lf 990883183661121574) (lf 16577880275) (lf 16577880275)) (lf 734172510832263184))) (node (node (node (lf 40133852274697) (lf 981886984287633466) (lf 40133852274697) (lf 40133852274697)) (node (lf 131953073684624) (lf 1135001672419442732) (lf 131953073684624) (lf 131953073684624)) (node (lf 104576584825608357357961242) (lf 93467615510536) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672658419772)) (node (node (lf 1187983) (lf 783705504831881232) (lf 1187983) (lf 1187983)) (node (lf 3825655861) (lf 1135006070465888308) (lf 3825655861) (lf 3825655861)) (node (lf 7852597349) (lf 765688906493804556) (lf 7852597349) (lf 7852597349)) (lf 3440913)) (node (node (lf 8043618171440365453450) (lf 100060390408216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 113254932774976) (lf 532543) (lf 532543)) (node (lf 1135039063399416036) (lf 111062620389426) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162451)) (node (node (lf 3154436103) (lf 9297969746852769595420) (lf 3154436103) (lf 3154436103)) (node (lf 42336231399437) (lf 138552290541646) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104664576181) (lf 7305793459875714990136) (lf 139104664576181) (lf 139104664576181)) (lf 107213926793240))) (node (node (node (lf 11476787339) (lf 1597512) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 6862999539014284247086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725987057755) (lf 8560090965708674318344) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609204256988)) (node (node (lf 12013723795) (lf 963849490866438160) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 8855446060660679245876) (lf 8120705081) (lf 8120705081)) (node (lf 16577798375) (lf 8707745985290935238668) (lf 16577798375) (lf 16577798375)) (lf 3522847)) (node (node (lf 121506840682637) (lf 119852807749656) (lf 121506840682637) (lf 121506840682637)) (node (lf 680003) (lf 1008926169741606976) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 13556596796) (lf 16040911055) (lf 16040911055)) (lf 3539297)) (node (node (lf 162734700691494) (lf 1134992876326354972) (lf 162734700691494) (lf 162734700691494)) (node (lf 13893165199) (lf 8855446081551400173658) (lf 13893165199) (lf 13893165199)) (node (lf 16712130775) (lf 1044942872669356092) (lf 16712130775) (lf 16712130775)) (lf 810737553593761820))))))
set_option maxRecDepth 524288 in
private def p27478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcba196c367065907ce0ea81f283df07540f741f583aa07d2111c1d7044538fe0eb8e3e84f7076413d427f83b209fa217c387085d10a61c3842883db07540f643ab87060eaa221c4af088511062578440887f12bc21f42d186d20b4216ac36905a90a0e0ec828284fb076413e428183b20a02112c1d704490eb61c183ac87530e0c1d443a587060e921d3c383074d0f5e1c283d687b30e141ec442d870e10b221dc4af087510f6257843c897712ac25d4479895a11e223ac4ad08e911ce256847288ef12b423b4e31870a38c2783c3831e0d33e60eb8cf88e9712bc3a54e8183b23a0273ac3691ce93c6601b8e549ccb07547324f1780723942377c7ab0ddd07c628681f08e031eac380471f8f561c7a78ac20d06593c4e0a981829e2317541c58f0f8e7e1e92786c24900fe0882785c6eb0f493c2628585030c513c1e029850d07593c160ec86450c7e0a0a780c0cb018e007a1c5c3790715341e78082fd1a0d3c0e32184950cf13c064bc82eb160d3bfe0da833b1dfb05240b64efb89d2149277cc645065d15ce2ba857309b13bde18182ed05fe257277ac0a303153b3e018806496230de4016810f1d9e0e2a4b5cb1112d53bce0a8809d03053bc635e855b0ced24464d6805d12213bbe4cb805d12093bb64c28975067224da775c3850a861362037c035046601ba198c36706612c4617e82eb162125ae4b582e513093ba607e842c9dcf00c408c8ee5802a0192771c50b0a0e1a92770c20d065d09b60e9826c968b28745a2833b16f110ae1c380fd08553b7e32283309d0b1af47424edd870e10aa683c95f05ca25e2035c03100d534160ea850303dd340605c824486670d9c1994cff86ce19141994cfb82a6062267cc543010e088a65dc5810afa136256ec8f9140202345294abd88ae2eba55ac44f089211345db4947828204ec65d42ef85de251c67d83dd1a0d251e177894707b633fa4abc3bf09c20e2a4a3c3e105df341468083e719f10b8e171894705de2ad41808abc85df0b9c1778adc928f0b8c4ab894705d2252276dc6950d1618ba76cc6a90cc11b4e1be85310da63b5270ac3e307be385276bc02b1da53b560e8807504153b4e272838c8e7f1dcc39f46eb8ee61baa2d4c5a90b361a92768c3030ba93b3e3a086ed8e521bb2766c3e707d2314a765c4cd099e1942720c50d1c813b26274850301613b1e34c86970d2a079c16c81a904a13b1635486390a96120c3318ec38b1e1ec43d987949d831ab41b94ebf89461ad425a467f8146027433f804b003d3af627186570aa93aee05886bb0d493ae630e86250d493ade09d810e9d6b094404080cf07ad3ace03a82088e2b1ebc38a4eb19d6215342a78bd69d6329942a58a7c9d5f13642ed855e85730d8c15c4ead8892266a746c35f1d1907c60ea8053049e07c2755c2bd1c813aa622489ae9d4f01f41ea47118f761c42752c7770de71ecc3794ea38b22396672c87568163190431f84d8815b02b400680b09d4307540f84e9f80fa0f5a720c1d51c813a7627586230a413a6e0c980d69d33190c24a867a9d2f052c2304e958ade1642749c07d07b13a4624a867c9d1f128c0e18e8d096a1ccc3bdc77d0ef53a360e183769d170d8c0ee856f048a065415d4e898c7a053418f4e8786ce1934742c5730d493a0e25683670c9e1a921c9c03907253a062e3810704fd06362db84d90bfa17ba0c5c18b03320632584c2fd05d62c2273fc4fb00820e72318c6450d4918b6318868d0c5939ee0178e7a9cfb029c0ba817b035d39ee07180aa8f171ea43c54e798cae175a73bc02f1cdd39d6305813305a939ce07580689ce3004c0068e6f81c6019a736c4e7005a0e32735c5c50c9e0a02734c0f302211d2e3058133087d1ba63c886e88daf1d2c3d786d69ccf186430f86a48243190c23a411b8242003c08d406f80f6029a036c06f001601b2730c3851cc1399628182c3009e07ca731ce5f022d39862a1808707ad396e326832e800b00140018e5a9cbf03e407b81ae9c4f12c42c184028cff05d40bd809d035e03dc713467d8cfa1a2c33f4e2783aa02a400f817502f6389a72ec051003d38de0ec82a31c6d396e2d9826c9cb31eec3c947438f5e1d2a365c6cb0e851d9607d811c8e0b1ebc382411f8032047a1cac4f10729000600280010a5e0822367c6cf0ec9395e27b839a8e8b006408c46cd8d9a1d121c8c38107211b4e1e486d30e1139360138023004239347298cca9cab13b4729c381072539461c084f30729393e2d585228ea303ec08f46d38da61d42726cccb09da334a725c7170e0f1ea43834e498ef21b863cc86e08ad304b4098801e8acb15a426385649c8f04bc095801e9c8b190c0aa84749c8702e406c4e4180a607ca1bac35f06e938fe03f8249044917ce14f80fb04fd17b62f984c90bd90b8e71f8e4105f60b8c4ae4e419c7e2c4417089849c7f0bd416e82f312d538ee71d834b1c7b0cdc5214e3b949638e619f8b2a9c6f03ec2de827e9c6b066c0d081889c6738cc6f183df1bd538ce1f183e91bc138c60a8815507b138be7178def07d63782717c3e507be379a716c3eb1bf538ae0ce81a3031133ce6798cf507d2381a679c3eb07ce33ca714ce291c5638b46c44e299c520a541438d669c5b0a2c6ad4e2b9ad238a66bc828f1ab1389e02781ae9c4b00dc1ca4e23806a047a710c1c306e5) (ReplayFast.packedGroup 6 0x26b24d9cbb108a626ca7eac54d0cc93f4e31c8ec097633f4c5d88455131d3f4e2238449132d26ce2288445136528fe0928127147d386e0a781829c1f0bbc3d88e0f07d6386a7e8c105020206ba4dec54f1379247e7e88489091a247a7e8c9a1091624a27e7c45317553f36228898c9f9712242458a1e9f9306ec1a786ad05e60dca7b2c6ad0c72120c7b24f6d86ce054c0d74f2b82a60cca15cc12905711c8e0e18205067218f40a68f2b06430c84391872c9e8b070c795470f8c7a3d12385c205067208c4385870f0e221cc4121868306e9390e0a98ede8a53123c2a586a9036e3db47218ec08a4f149c26285289d2f06cc37186f71d2d392672480d69f8f083419946fb8df6035a7e0c02f014d05667e0815904f53f067408fc104f93f160db8f6c9f8718e43314fb79f6e05b2215c6950c0a182c21584749f83171423a4fbf84d23a227dec269063d3eee07d827a9f7304cc2204ec18d563b0215cc5f905711be637c875c9f6f1bdc3924e438ef21a147214fb5806a029a36cc6d90e810e0601b83809f67193410a83329efb0d9c7be4fb180623aba7d7c03307213eb638882409f57055424981889f53131c26985ee9f37084c7cd4ef79dee0fca7d3c4eb0bdd3e961ce8e491edd3e8e0dc805d01b13e861ba816f1f3f1bdc3994f9d8176035a7cdc279003d3da60a48f689f33053c0a8801e9ed30d247b44f978b7610aa7cac51700c2163474780da8df71b8437d476f8d7e12ea3acc76f0eb13b2628b80611d913e4e0a98cfe9f231a3434a867a9f1f190411282389f1b1ab41a98f609f171afc7c4c6450cf53e1e356833d1e993e1607e811c9f07180c3524f81878e3dfe2b883f29efb19241988f7b8b821a927bcc57104853dde01580969eeb15041124f738c9a0cca7b8c643092219ea79ec3551e793bde77b80d69edf02e406b4f6d891a1aac1ce4f6b8ef21e2437087750e2202e42b78e950f4607ec06c4f5586aa3d527b4c63b06413d9e3568f6586ea198c7b1c7870e593d860df80911e993d7e0e18eb69ebb00dc1c84f498d6e3d227adc63d078e11827acc2110a893d5e72382d687eb02f41fa4f55836a123475b40a18c9e11e204dc0a10136007a7a9c4a108ed3ca62b68f289ea302e47a64f4f806a02a27a6c3751e5a035a7a5c56f1e933cc47a3cf210b1d1bd60b786f501ad3d160a684609e87011c7504ec19d820e727a0c5031d413cfe278838e9e7b1ab41ba4f3b82aa11da79cc56d07e53cde28683aa9e6b18e42304f3382ba193c23b45938d3611022c6c5930d061632798c1b51e5f1adc1ba4f2d8dc61cca795c6b906e93ade35c8eb69e5302ec1f94f278f121642792c14902dd3c8e32184769e431cd43ce4f1f85fa0dba757ceaf00d13c7628b856d0b213c561ce8f118ef61e6a786ce8f01b13bde3ab86da9dc303ac0364ed78a2e3a52769c57104893b2606c8e8f0b211bd637086f49d83198c3c387769d6f0dd475ac7330ef60e72759c05d011a036a757c043008a06ba74dc4e90a413a5e74d816e9d1f1b943ce4e8589ce3c4273ec6390969395e05d80d89c871e242c747278e4e1dfa710c2030641385608385c7050119fe01a867e9a0300d473e496b89de3aba4abc3851d691eee0128eb68f730d7c74747b386ce3c523d8c3e51c291ebe1f58ed68f57009c4ab47a98c823a12369c0750da51e8e1b28d008f330dac77047979dee25aa3c8c1d51d911df61af8ec08ee70de476947718a623aca25ac4a51d2d0dee1bd8e5684d7074c135437786be0dda121c3650485081e0e8820684170744105420983a208221e4c1bf1c850e7625184b486c70dec1ce42bb86c60aea122c36504890df61be83c884830d94120426f83a609ba39bc35f1c410dce1af837286e30d7c1b8436f86be0dba1c4c37907110e361bc838c883b0dfc20e439b86f60e6a20cc37f0831106e1bf841a88c3129423043f389520fca37cc7370df11cd639b87348e4f1cdc39346e58e6e1b920cbc77d032d1bde3be86f68eb71df43ad47298efa1dc2371c77d0dc5002639480088db31ca436c471b8e521c6a368c7730da11dae3b9876a8ecf1dcc3b347898f321e5a387c7990e1d1c0e3cc87028e3b1eac38e47498f561d223c3c7b30f611dbe3d9876e8eab1ecc3aa47238f661c8a386c7b30e191a263dd86888dab1eec36a476d8f761db23abc7bb0ead1c863dd87208f0b1e443d1474d8f521d323c0c7af0f011b263d786c88ebf1ebc3af46898f721a22261c78509851e0e3c184c28f031e0426146ff8f12130a37ec7870985065e37e81968df71bec0cb46f98dfe065a36ac6f9032d002636a80088da31b4400446c98d920022191c36106450c7e1b0831e86430d84190445f894a117a1fac4a907e90f2e1be83ca883f0dfc20f439583ae3c321c0c38107293be61b38ef8824312b40904eeb83ae3baa76fc3671dbd3ba61c38ee89d5714347554f1b83823afa746c6b91d193b562988ed49d4f0e147534e93870a3a4a736c3791cd939ae0ec8e6a9d130d847444e9f870a3a7a73fc37b1cfd0e4e1c083929c4b0e047124e5b86ce396a722c4951c8909461b58250880712c4201421d83ae0872110c1d70441087e0eb821e871f0e041c743d5870a0f521e9c38507a517ce0ec85f285a70da416942d786d20b5a16cc36905b1109e1c38426866b0d9c19a432f86ce)) (q (ReplayFast.packedGroup 6 0x27bc1a989e489830d9c1a8835d16650a1e1b38a4283c70d5452241cf81e20a140e784c1097a16bc2da8c3109f2309c11384c307ce0f746198c2f01d2118c82d842c839f309c14280f1044e14c460f8315005a0de40e981cf06ce0da41b5826f0e321c5c38d86eb0e0e0a1c0888ed5186205a46178c3308c640847498b05151230e429581e309ca1bfa298d037209640ec6178c390a560f7427284c2850f309c1b387410ed2107420f845b050e178c5a2853118721394225838a8a63116c339902118661174617428789f21dcc1f3849f186504e661081d3056a0d9c1b4828702722ae45858b0506022c8c29885e3184e0cf4592453198420a1c1b481d3056a2ae416d82a88273074c15a813889f702e425fc1bf1f0d04e61b489628083038c80e400386ce0da40208c29182612fc142800318760a8c2de905718320a0c620800f0032005460c8c23005a04e4374873d071603a41de8069181104e6088810f02c204e405480e31811130e0168367071a1d0439d86ed0f1604442aa835506c70d245954003a012010460984bf050a30a4001836318320d9c1b48283001e03bc00c8015186216c42618c1b0ba9130e01685b106f21e7c3d287850ebe1bac20e81110862058405784c30dfa13e611b8c388987074c0e7852b099a130c1d584fb1855000e8048c310b620a141bc84d3099240ec60f80031872154c2e885d70f3e1d7c20f845b1d2630bc29884f88d931b243734553800630e4804903d1832134c2648c310b620a141bc85530bae174632990528aa71e7c01a903b183e1a640d284f90a6230bc03e902108ea060480c44f983a6073c3c084f9186a168411b85628007134c81d8c1f0992133c8048c310b620a141bc81d3039e14bc3c78003184e195c11585d70ba21e7c3d0873f0f021e2c1c684fb0aa60f746158587185e03a41fb84108f1f134c81d8c1f0a5e13242679009186216c41428c270cae08ac2eb85d10f421d9c3c5841f20663af237ec5b11cd912fe804836706d209ec7dd827d001e03bc00c85bd097d17461bc81d3039e1e3c3d286fd0aa6174427c85870c1e147c61a4e6d8ece1cfc20f8e6d2067116c1ee8e93185d12fe61d8c311852306401685af184e0a6481984bf20a630e2819c6990d26194c33b85d7046e1e9405786eb02c239a225fc02d06ce0a6432b8e7915962b7c3d2833b2065010602084e718510106804836706d230a461d85bd050609f415180ef1862306401684e109ca12f425f81d3039e0d9c1b485bd20ae0a0c13e8015050a30d46098c391846412c60f90470dce1d7c20e841f0862116c8108c2f00ea1b240208ffd1855417600980aaa03b00bc80e505b801e006405450598b3e149a620c0ef1881415e1b383690b7a0a8413e4e798b6239e282ac2590a45414e26484d320a540ee1b3836b2075414e11b85669cdf00bc73740678092019a828c23305d9413e0078019209b03a4054504b86ce0dac29c903aa0930dac1315047827a043a822c369061d306e30781f483a7306c81281d2a087134c1124c4181e60d9c1b49009050616f4620503d81e203cc811cc21201230c2785c21f204608720e9cf0b03a630d42708c2883a73c2c0e98c1aa05313342af4fef85620d8c15447ab89de17a4269855e86c70d9c1b480fb0505074e0e98c2883eb0da43cb830f1845074e0fa8c2b186a0da41b58fef181207b40f7903d0026005426684cf18420d9c1b58225183e074c01f83b109ee0de43d587390d960e6c1b183f108620f5c76e8c2f186214c481447ab86f21eaa820c6930d3e18ba143c287184d40fe005801502393fc61b48ff0a07b0d9c1b4836b03da005414184cf03dd40ee03d8224a07303a4131503786ce0dac81ac543010e0892785cc1b06d20dac78584c503dd40ce3758110a05714c41be5027850a0c1a785d0271835137e078829109be3c2c3dd44df89be0a448155031883a40be3678746a05b12a405e8196a05716cc80650298b6a1e02813c36906d6394c00581ec83eb0da41b5850d00a607d2812c36906d63412811c4cd002607d2810c5371d25407e2788392a03b019c80dc0130151406611b80aea02f16ac206501587ee3982809c0390721404619d8355168d403e311830e9cdf0124737500d8c221752805c4ed071d40261b383692003041c2e382829da314dc2af42ed86ce0dac800426d8b6603c4176826d0e321c54375879f1da2043a176c2eb05da043c78585d496272c4c1758986a00f16f413e500586762b2a801c9d513a60cf44ef500180f608727ffc03f06c53ff628083aa9ff72adc4a582e715993fc67f883089ff313b41c94ff78b763ba27fac2e505d625227f9c369060d3fc634983690d3e0c1c3144fef86d20dac02381ec9fdb15bc2c74feb869e1df21b0c3610c761a227f4cfe9159a0cf45604fe986860d3c5934f4d8d6e06fc7a64425899e0ea421284429ef717147bd4fe78c76198a7f2c08f036605ba7f1c4f31c493dfe05e8f7e9fc3064c2304fdf838a062272ec1af1fa239727eec15d0c9e11d27edc6c30c5502fe05f80c1003d3f663618bfc9faf3cb41bb4fcd82923ac631d831e9a4f182416c4bfd838e12ea094c5f902520aea5eac48d02dd2af62b6858e956b323c09d8d2694f72ad47588a7a956b3ac4602855117a926c655a89b71326112c4d84ab5956a2af45fe4bb19f9a) (ReplayFast.packedGroup 6 0x882759c08304410dfe26484c5057a0dfc00a82828cff075433f426d852e09b273cc1b31d651bb627186ec9cdb11fc7e94e698d523f525eac1b717a9391635b8f4a9c0706fc7a8495786d6255a615c4fd1855305e0818c16960b070458244db86ce136a6fdc2a51fe536b61b2902c9b4311547e74d99817a3e026b7c14d1eb535960df8f6e9abb070475b4d1b83723c7a68bc3511e6134561a48fcc99af06d479e47af838e3eaa1bcc3790f5d1cde35c8736895b12b47224cb99972335c433833b1029335e19e8355100532e642b887b06922012620c46307b130e63058fb8986713f427f86a4986316f415085ee821f140c08740e78032003c073817f015130be0aa8474985b01441d34425802a04b42124c2b8a6613a426c4c218a0a0ea260fc6a30d3612bc0988441183b01340d74c1b97e630665d68453135d305e0d381a518273dec14048b7896203140d747f383aa0e0c28680b08fe31fc43f984d8916306d40df81bb116d22ae455844911612d1e5a383e707ba380a5a3cdfd07c237ea5a2c9f515a6042c4be4b258a86021c24a83d8964715ec26c4b058172392478d47b98d721ee2559c54d0d52163a53fc08508d60f623ddc07b04451eb635d86268f4f11f478d4781836e05b23b4c781076a12ac25787690f020ed44c645eb8b7a17aa367c6cf14311e867fa8ab88f1f0cec0884781895e12c43c04047808e39da3c6c01506fd1e2e0c0811a8ecb0a7c3b2441b87b6106a36cc08b04710e361c686d9012d1e1629c82228f0330747838c2c87131b641c4477383823b0237cc6f907e51dc62de80fb05460a023b4cba308922e9a3b3c5bd05011d8e0068761898e394a3afc9a908fe26ba3a9c0bd1ef11d3e0db87478e8e0e723a6c6b70ada06fc39fc73f06ed1d1e78885908e831adc1b8473f9e4e1cc239ecf630cc11cee00584c51ca501ae023806a8e370af418346658d56199238bc6bf092e2ff2367ca1f08fe285a366c64f02ba0cca1c5c355069225ba002c4e70f3e1e9438a873f000a0e2a32cc0531e6d18c6360862e89b71af431844798a060dfa22ec40507ad107e630829118a9107628083a8801300241c7441b88ba2f1220cc5390ac50e6e2d3856286fb14dc1eb437b933611545e341d18a860f62004c037006600e427984f109da0022087c2471d41025603983e50129016e24c8155094100fe24c84a1007b055423c4009801a1c5c0048c551972346c2638d1d007a345432c8d1707ca0f045c7403d8b620ee45c783e51a2e0f641eb845b07e200fc3a386cf08661062010c0730a5a1c6a004c4db004200340058009007a31cc62286ed18c900f626d803d03a216c407984db06f6043c148805b0835043e26384c5021e1d843b186cd0e9a0df41f28d5f07ae0fdc1f88d5d007f13dc1dc803f07350df62628b8f077235741d4865907e2357c039852d06f9043e20e841f0862116c1d583d91aba043c6af441b8f4a106a1bdc5b11aca0a441bd87a520190dee079805a83a313140fe81fb03a235dc1bf8d4683a307ec0fe85b101e6131c26d84c50dda1cec1bd8d3b057a3a846b6823b048e0eac32c8d4b086235bc0e8822d0ee210743b387088e7713140f98d3a8ddb0a6473c81650f4a1bac734437b877200fc5c783e50dda0f641eb845b07e2107c817837a8ddb35bc15e8d3e883716c4806410f87ca0ee45c7405b8dd61eea01ec03d19aa016c087437f857a07ca087c7a71cf2332202dc03d01e61bb43dd403d85323322004ccd71b5a31d4010800f001a002c07984c9098e131400483c107ca36841ec83d70cb2116c1f88d99086600fc1bd902f08350026079837f171e220c1dc8d9907520eac1fb83f108623684039852d06fa1d4c3a786ed00121b3c01e805b083a352408785b51ace0a1413f82bd1af20a4c6c4471b87ca0df238cc54b17511c5e26484c50042003c0058d19082e1c641d584310e961c5c6d580f30b6210743b486ed021e0a14148827f1ac51c666ca8719076e31c238cc98d0e2f04ec63846ff87d60e2237ec6950d1a1ba62f386768dcf021404383328cb3131c26283f70752004c1eb45d18426056c19645af8d720e722aac0190155154e1ee8c168a6306d47d0452b81d202b2260c4ef0be1073e003826e82730cf451940ef8e6a1eb2001c003184230a4609813901de073c60c8c27051a30a40e9836706d20dac2608c1f062a29fc0ee8ab28983309c14680f10a61073e0018c13184e30841b481cf098209a419b8b0a8983309c34c83670d262cac1a6834b069e27a45218b47030208dc33d41cf86ce309c0018c211852304c09c80ef20a2307c18a83691566074c1b581dd14fd03be6138c2318420a140e78c19054a30ec27385b301de307c81b82ed209640ec6178227187214ac1ee86571d7a175c3c2878c81df308c1528c3b09ce00d41428c270d320d9c3498315098203bc2a98119030219e45a3455386ce1964619818113d20d5459544c1862a16cc13787190e2e1c543b387070f3e175c32986570cb230e4619818109823b54617902108b6118c20f8c30839f0a146138c2102120abc0e78161005a03c408886e70dd21c5439e8531183e0c5413784bd07160ef41d78c091cde30aa298c2ed044e14c227cc1bb06ed130e39a8376850f1acc1bb41cf984e0d9c0e782ed183e0c5414389e906a22caa260c3670982))) (q (q (ReplayFast.packedGroup 6 0x92c12e512f9aee31cc0fb8d46a25b03a489290f9225144ae116822f1a9944a669a822d221d449e89190f921bd4496622822d18bd437e86f8c72a2471a6c890868f214a2c8c2648491080e07242628c1f2032440c87d8fbaa2431a6c88190fb21c9447e28283fd0b09447688c8f2ea237146428b89baa2333c84870502b80ea40aa88bca4b13920cec52150ff802243fa88acd7b07be35fa889cc45222308a462f510f99a607ec661510d9b4607ec6a1510b83ca0c3a884cd9d03f634fa86fcd4703f636a2783c0271e0d351615890df055134e615882bd055d317669c8c7118ba07e46314d399a7207f40fb8d449a7334e40fd8d7489c313942708da89c27141c1278ea08d431a8c350801500a2384a883cd911a7a07ec633510598ca36140fd8d3aa20713f4880c4e90a4543fe00e81d902320aba3a3c6b50e8d43f65a882fd131143ee2f187ac983f0e9461090ed21e6119c60f50f9849e097287bc5190a2e2f6269acd5503f634d287ac68f0d36436a879cc2121da005421650c58b8e431284ec5e709e93eee5f38fba969f2d3c84e50f18d2e1a3c33d50ef89022f12534ca6908aa24ca84ecdff213902be008801b015d3eee4c68fbb175543b634d850520da429a875c1c30376264a874c1c321cf06ec3fa50e5976236844d450e38d6e0dda870c6b70b1d1d563aa8794a1bf03ec08c508b96f2422c4be458b8d6e162a692c13b1a4943762f18628a1b7178c3154f699e423cba709c15f035d2d3e6ff81bb036a2492515c283055d1ba634b868f0cee1ba42ef8cba8e4f3f143938f6893db28ac19e835513d928ae515833b169d17ae27785ea91ef231c47b4e0f8a760fe41e947b18d461a8429e8225215e01fc0d742ef85de383c3d883ed07d2384a865c343165123ae1a790ca918f2314463834911d543662a58fe6a1af0d041a189fea1ab120c3ac4f3b89263cea869cdd11bb60f746e950d1805e02a2462c33d06aa2312867c1bb0362231a866c5330abd27de23f89f6a1970d0c59750c98aba1362863c7870cb94316083842ca11b09c48468330a1870e8402a4da19762368422b8ba6a183004400d80a8a037002c80d50bfa10e2ae285ec113030542ee1a08b269e4f054c7938330a0ff1a5c347907e8427084c04450b9a17237d25b1c39916c542e667483eb1bc942de35b8372a15f020c85750b5867a279a697c3df1a5d42ce2de827ea1631ac43598b829bff070c0db81bd1235325e64b83bb0782324264bcdff077a325a7ddc44f17452f9e7dd844d08ae2f9a7ddcfbb135942be29e8224a15b12045d250ab987226c2854c0190501429e28283a4a14b072425d40c1818204bc02a5099898a42626e6c28d1b99428e5c489fb06922cba6e5cddd1a4a0a446e55033a06626b24d8c9b3136142862ef8ef0a0c70e1c831509f866e0d341a789eea13b26040d889f8a137004c1125099898e16125e8c48f090e2f4284bc34d069e28a284ac53b07ad01e603c8077035d424e02683a8a12314f4110508f810606ba846c1a105a936866d08bf0a11711545ba508982460b62843c10b13c54216410881f09b1420e27e8522a103005c1d444218842172283fc4970cf541f626784d30b0941ee5368a63078e29c283cc2f315f5270e4e189c1067628c24e1c34d066e270a83bc2d505a604bc7504eb39d660cc27eacfd514e541d61388330a0e707540ec82d2a0e31a5c34786769f6f34541a481491f6d2c8e29985628aff15fc5914cf59c0a33d470049c586b6271253bca77126a115c52b506f806a0462836c43f087604c41d44387870e0e0c21d506b83b20e1c2e384d89fab3f5449a47df8fba1f7c26c482f905a20bc26c506980a20b62833ca6f089629da1d9cd9507663642832c45314e5343609d8d0ca0c715a4220506182aa10b282fc0d1035d40662209019087535be03f82208eb335bc3ac8d989257417c18082f51255417e49782fb1465272e1aa89caa0af125479d5053811e271a828c01501a1412e1388e74a08f04cc16c503d9436042c57c503b8d1e1a6c31350379a3236ac1488d62a067042c50e502f84e20aba816cbf508ae2ea280ec1c5116d4066096842c9dbf09c476f4f2583420b6275ac1b7068a3c9239bc6b91d6a1cda23bc49108ed0aee38f82ba8efb1df47b18fc29b170efc1dc8d8aa01b11245f250099cbe04d27fac6a30d421a6c16c8325035d3f5622a8a769fa7040c0d74e179c5e33ac67183dd19c932a665b8ca907ca3142706c15d02ae10b2684c13305ad329670e8d0907be385a0c7cfd1085905ce0b98ca5075e32820b9c3bd076e38320b8c171031e05ca374c6970d1e1ba27e7c30313053f3602781f29f77112c4d24fb99c2a0b626cfcd9319aa0f7c6cf4fab8a9a2db27d0c54d0a9e2e627c0cf8117e93cde0ae83349b4b3cdc6cf8d9307b636927c3c0531d413d6e0278f5a883f107c63a4f81935611545f74bb19b422ec27bcc72f0e3a0a727b7cd0d052234da7adc2c303e53d467a88c67075e31a27a8c3b7077a362a7a5c3e507e53cf607d827e9e6f3cdc6c783e11b193cde1ee83e71b353c9e14f8182948b3c9c1a7833714893c9e520834314a133c667883dd19dd3c7e78f8d8d07ca332a78fc3eb07ba333a67ac3df19e91b2603d80aa82231b240884f1b838a060a788c3f91d3d3c1e2d98e849d7b01241d44eb78026) (ReplayFast.packedGroup 6 0xece1d988d6a41f0fdc616520d8a7e11a41ec520b8b7e10b2904c08107f60f52903c4cf0992147a902c4692291480e2358177093548062d58526a3ff140c72751fd8b5610528fdc4f30be147e62dd91f788c610b2796cf2d01a947d619d8f30a3e70b9c41051f182920d240b7519b8d7616648cd51ef898e134c2f85003a006427c86b89e4812f01cc0b583e3012d47b606982629f0712bc7c151eb9ef60a0a8f4c4c90abd479e28180db849a3a8206ac0d50322036a8f2c1a10661478e356814b090e14c28f0c0bb1e990c8619d8f3102920c8286cc6a921b1477e26284cf0be13ade0f781ed099a3ada72cce591b31063e06785bf031d47762a7899aa11f087403f908ea3b7178c31651d98c0218ba8ebc4cd09a60a0483b499f85ee0c0c57d47eb853e0c42180c7eb0fd2007a17ac2f520f2267a17ac2f5060225328eac53707b1402680481aea3a713542658566a3a3075c11c51cf845e331a8e6c4e9237e157a7e7c2ff1f9d472e4dd82fd170d47265f4844f135d471e17e89bea38b153c2a88bf6a38713442658520a3831354265855ea37f1334263851ea2b7075c8ad51bd98723974684429b85ea0d3c2e6829a9fa70da40958fd32377180416a47018e02364a8dcc36706d20a7c13d48c3837606fc46151b7a19219da8daca0f179a12345e351b381d612ac258840ea36303ac12f51738d5a15348b98f46a35f05540e38493030d46b62ff843aa3570dac2c086a4a35307140518188a34f14041d2452d805e14b28d2c08107ad185e30b865ea34739d4862874aa343042c57b519f89de157a3dbc15d0c9e0cc230bc7b70e6a0dd2077c0ef0c2d467626584d70bd1464e279838e870b0e1427791928e332eb438c8b8e9f3f3e7c1b9516fa2de13628cdd1430d4902860ae80a08c8f191c32584d88e8b00343a2519989fe180c26c5197848e39728cac2531cb9464e29b84d88b2f165c35251918d82463e2ff8626a31b005408c452d80fa007a1e5c52d079544fe05e913e8e6f070c39b518b8bb617842bf518986d2180435251678d6e459a0e8c08703a1414e02991888a3b147428d84d88aab003c2aa4d8b8022006c05543b38122414a1d8c3b11b160eca8c4c50d07510ec66388c67076231a28c3c6070881461626684c70a49460e02e891c8b7f170c2df86a48887180c35285c30885460628181f28b73262402e88f88b6f16e42db86a4a2ff191419a517d86a60dd28bdc6b722e145e608981151e0145de0df833906e93b4e05e8ed2a2eb17f42fd84d8a2e71a1432f50c98ab243227ebc1bf1fad025630081331a1210fc16c83051c29008604a86d7004145c60df805d1faf3f5c06c43cf879e100a33ac6bb0ce945be00d83d8a2db176c3d6516b886e01441d551698bfe11028b3c56f01723b228b1c4cd09a6458a8b2c4c5099241b480c9163885a00541d45161874a429c8afc5090d494576619851ea2af3fa48ab515b83aa09428acc1bf06e9455e5ae8337167144fe2b88f7f227e09128aacfd701ad38f62dd84269c7338e48aa8e3d146d45561a58339158938e65258e3915a542062689080a2a7454c566835315d5454e1a5835916b945462b6911ca29f15b47a3514d898a13342b04a318346061a09cca31027228e28a5c19d0346028c78d90bd022a02fa39ec34f0d5a1cf47e451498a7e0f4a7dcc13318721d2c72e8fb8a28f0c4473a51458bc619f28a1c51d0a3602c28a0c7531efe44fe3ad87128ed31da461b4f478d6e3d1c1b8513d8a02148a89dc4e9099a14d475c85208e9f08d420c45898d6a1d3a230c3c70ada1aa42a584830c7216243cd87290eb611841f9c19307e544e602d8f1b094144de1fc8e6094530cf451450cf8d6a1aac5c450b18a2e1632376c0290dd942860dc90cea0af1abc85844778c8611da7c3c63f21410fd62b883f4884b180c2124f118c86415a684c60b1a1139762868f868df314ec788438387063972254c4a90df1440e2c1857704b930861fe8c208b2b165488151358ce60ac24d6c2fd05fe26b2455d13511562daa89ac2ff060625ea455c2fd133d1fc63f888ab0ff11fc63f887f5089e22a23f8c455088e1fc2895ccc51b0d419649a906514ad353e27e84ed0a4529be49a8a73089229ba417c4d90fbe20bc22488288e03332c1168d4e84030804380872e998b331489551318a760f4a662c22f04563312895d12b199144b604183250206057a894d0a50819161627e8584a01b40345f7512396ea27d42408b72a24312142458bea8d4303ac350511995122a3419d89cea1f32d841a88a0ea1e7445466446a18b3a1a82876c81f21bd41ae0da88208d431a848358253080e41f484c868f0d364294841849121f643cc80c8fbaa0ff4434637506b8d2e1a3c890906a8a0f141c0f7500da01a26aa587cb0f05d6260a78ac6b51e2a163a835c67720cf178c8724821a232438a261c6b70376130c3ce46a1a2461a5c34790ed0d411ba649a844d14dd1a86293906b224643c4074869b21f2097489880ed01be15f42c08583226a41fc24886e9103e1a841c784c921e6406483346a1a13a1a847a8481fa2524492374c527224644b440f88210dd144d612e85830819449e52387b914b141ae89186970d1e41ac876c5e30ced41ae29391268d4343b4350906b1df11a8661080130d41311e62881f9188d44ce23d867aa263)) (q (ReplayFast.packedGroup 6 0x135c26584d503aa13440eb85a70b56437c7a69169103e0fac1f28829210a0e64705435f83b2075416d82e505fa0b443f142b783b207540eb87cf104a21b40df809124f20d7c7c686db0dc22264390873108ee45fc449885d094a053431e917706721bec18f86b306de0adc44b82db04de212a3e8c7d1255a4aac0ec84cb09aa07540eb88410a8e08dc2af8ef90e2e20c442887d70f7e204440281bf0ada208416d82ff05ca204c13788008faf023c3eb87c90f8e15b419d8f4890a31f3c047880a906307640eb84cb09aa157c77c8547255621443e78895101621b4418885c90a3214416d886e9e9b075477bd10f188921be2a388a1101a21bc45ac56d20d5214626584d50abe07640eb8ef90a8e005c008806503b2132c0ea84d118ba1444290826f198e22d443b82e510a122d62c6879b0f3a1b8c39a88b50f92201405d81b301ad22d6172929690630cec41848418fa24ab495591d10116430494e871710821f5c44a887710c622d405d84be908343040ec88411dee0aa415381811fb2467277bd0c12556076400b81d509a2004416d8f4d055e3a740328ef70a96437a7a6c2db038e12ac955836b099613440c081751f623bdc7a68fd90a413d360ea924a9def1f6444c887b0ff602ec8bd489183520942420c1d9003a00444488841253e04746874841907a210419e883a98ff005c008806491234aac860801703aa004463f84cb09a2144429086c317fa124c44e889108c222923efc1bf22a11f4695684d52556006c1eb84cb1b16158c3e888a10fbe1c5c9578ef70ffa02447a64ef7a556023c0d98f4d104a20ac2b680bb078e3bda957c7c10f7e024c7a6c54f19a920c60df92b51e991f7e26580110922394c17747d18fa21f5c41888b50122154466a47d1a55e1f443ef52b5816644742b5915a8fa31f440488cd48fbf4abc95584d70996135426887c1104a20d405d86a9157a1e6c3718fa30fbd4ace19e9158a56302ec7c652ad89aa4aac00d83d704ae094c07492aca55f153c2a58834a55b13542658563224b00447298d9e9dab20dc26584d503aa13440eb8ed504ae094c2b1882301d203ac29190ec9dab20dc9558ed51b1609542084ed590fa1f3400b81d700224ab476a82551046018489285a718e54ab69558410a2e30bf48b852ab819e160c8ad52a98b4e09821cdc4cb09aa0e6a953c5a118fd4a962ad823904b24302951c6430cf14a861488d88a53f135c26585f0a53b07640eb9004a537122c7af4c7f80ca441263dcc7b062a31fa94cc1b900ba050a19ac15d06694a5e42191f510014a563598fd6a33714549494fb7870e466a2eac1b1091a04f47db40058b6600142ea529383864a462b6873ea51f091c12e528d92aa15344ac528b8bfa143a518c19d14614a2657387b9159928461a78a10a50f12343dc4d4183f63502942c3870c92193428e48598f8e018442c48818fb2018444048f5836e06d40d988f4866b07640eb864f06694a0e927825aa5031234331527fa4fe0d3c1a68a1ea4ff2bf41aa89da8e7f1adc39f527d89d2157a93dc6e10e620dba72cc56f1cb2438293cc09101ad49de3398566a1bb1aec86e5275a24a31ca939c6970cf149c630082d69de31914778526b8d7a1914935526f9c66339a936c6950cf149ae2d386769c0f0cec1ba4e05968e381470083db1c0d3d8605d8f60a4d306ec87142e985d23a32933c1a9080513e635984f8a4cb09c415343f38eb61ca41e383f31e693bf61a48efca18f431c3bb489b8d8612ea2dac35523c503d62da80f490ff103420a87ef818a100a1c3c7ef10fe0e1c44d52618d5a3f5a451c6b70b211fbe93087ee90ff21fc45184570fdd498e356865ca4c3113443f525f85b61ee273ec3c71cf94976356837082db06d40a5816c8e7b18e439e4ed584ae01a20d3c1a70d49392e2d3826484df180416940f581ea0c541378e4b1da940160a9832ca007400c80251e584e20b4c168869523c9496e2d08562a4b31a54345862aa1b71aec86d525783760bf487152558d2a19da929c1a1023a3c6a928c47d0eb1392605c81c11c920e72927c5a7047149269248182a49b0b140f9524ba1be41fc32d9104a493054c1414f0da162018478652478dc60362922c08f23e10e1e2ff8386a48709c415452418342066c0c3523f8d8a2ff2713c0cf1c4d48f613891baa477053c0898186a13f152c78a4d9f9e3e367a801c35520054016801909f200948e618182ff130d48de27785629acf190c2164d0f9ace34741478d0e9acf0a3414c8d66a46b1a94237920a88a319c433586a48427084c22b845112a5084e57384551295056e0ad82129fcf0cf47f3523388fa122c50b4c3f87d60f7c61f4ec1891a06dc7604c3d87d20f7c61e52318a6614d4352505f80f2417a917c2a50621428e3008b4d8d7618ba534c7ad062128a62f284f493d7428c51489eb06aa2d32514c33b145129965348a64a45b411c083c1070e9548ae09692209b2716ec21644e18d361a3c31744dd89c2364c26e8d90a453176c2f084d8a44f0dac0638085035d4896096843ea447150419843ad8a1217fc1d652218bfe10fa90fcd750c2235e290ec09d0e89073e18a81cf0415486e339919ea4331aec33b86950f59485e0048390a42b122c78a5213a426018403188b8a427235c02e8930a08f182c823521184a2098a8f3c04b23cd) (ReplayFast.packedGroup 6 0xadc11d848704b9051e19a82b7047607542d385ab028e20d440d825b067a07360759104828f075c12c8239011643040a388b3039a18dc2e7414781160adc35681470b9e18dc2448e030f99173e2e78f5e853b006c0eb801110f6207424385a703be08e482688750d560a740f04487856e08ec26584d503ae098c2af845d81d208e20efc01b03aa075c008840b18fe169c2d58239209a0516249924a821b0cd415b823b03aa04340a281df08ba21ec40288570e0e098c63f8709046e121c24985ab2495121e43582b710e6120c202875910d911762438cb90e0e0adc11d801b09aa098c22e8c7f18d6216419e88808e13075c9274707899613540eb80a304b23b52243c665099613540eb8259090e096444b46d18996134482a4665856e08ec13184fb98fe07542d5910483bf051415b823b04b6102c12e4145866a0adc11d8145103a20d440d882d067a3d14395871119b6096c0ef8ed309f5198e3a984fb881220920efc38703b2075415b81dd1032411c26b84cb09aa13444174145866a05140ef84fb11660cf443044fb83be32e415b823b09f611ec31b826323520554331833d1149198e433847f10bd18de35c82b704b218d424487d9017245c43fd4635911e0cf442d44fb83be075c27d8259249e173e35c81c3056e022c2e7833d1f4a1f1a2e7c2b71f4a1f6227dc2b70476098c65c84cb09aa075c243c0a31da9077e65c84cb09aa075c43d88750d560a740f0823903be082e15b823b0b4e098a0a2c10d066a051443d880510ae21d4105829d891221aa105c87b0d5618ec0eb81e10472151c43d91c104b21dcc3e441e1856e022c0518e490f9105160a288a4839b1ae415b80a31c061f620a2c10d066a1ab40b8872d0f0e05140e6808b101a028c0a384891109051e15b814710c107360eb8239099613540e681df84b2157a0e6c1d704720adc11d801703aa0044953826282e30dd47a290e6828b1ab40868335056e075c0a286630a8e08e40458f5f10c2203c051814789f61f520a2c63b1ebe2182086c335056e07340b08cb9114a227440b8487032605240a3814510ae1ef44308cd7091a1cbc399872b0e5a1c7437b87110f0e05c434286370c6a091412181dd03c2077c10588430e121c1c3fc87f10da21e0c16d883b0b9e043414e41718d5a07640eb8dbf0cc2151c2e58239011605c40848d3c890f0cd40b08cb9114a227440b84870e661ed466b88750cca1bcc3bb8fc48ccb075c42b88750c761aac5ea86d92501121e3bd833502c232e4452889d090e3f1443a44878dee205c0ec81d719ae1cb43c3848710c212345ea87810116042411c85470cca172c69ec2af107634569508d5a890f121c246889e902f076440e881b105a1ab466b863b02921234399872b0e5a1bdc39087870f02205c68a489d856e08ec44e8cdb0816096a40bc66102120a442e582af102d336e15b8c7b8476097244ec33502c232e444e88978996075426881d718f6470411c80e1112d22760b08cb90816213663f90c10a6307540eb82390b424412243ccd70e5a1e1c356814903ae3f9c36c8530866b121c0eb8835066a08e40ec81d7065a054c40ac01b0022413219ac4871e4a21540ec81d7065a054c40a82b703ba20d40ea8237066a336c41a84cb09aa157c4478259011e1f6219ac48703b2075c1968153102a20d47928855046e0adc0ee833503aa330c0b5849f1a7d121e24381d903ae0cb40a9880c890f0adc0ec81d7065a054c2438f25109a07740ea8355103a227469e82391986132c26a886b0abe023c12c87c89a7f07546a14d3d903a08dc0ea8d46913b0d5432b881d03ae151c11c833503aa35247f18d3d113a34fc1ee886a913b0e1c26b84cb09aa13448b7484d908a0d544004487856e121c0ee889c890f07640eb832d02a60cbc3198f25066a211440c884d100206d424391e30db23d9a44ec1d903ae0cb40a9889d101936fe0da8f66913b0cd46df8487113936fe0ea8dbf066a07640eb832d02a6127a792c1d903aa075c197832d0d2a3c9236cc5470db13e3680288149e93169c8954ed58abe08e263dc4cb09aa075c2af8837a18208e21afc1d903ae31ea15bc837056e030c129915b1daa0d7c7a4881d10ae18f419f86a110793d267a4833906a60d2c43386a110753d2640d833d066e20d435088169dab0adc41b80eb04ae132c0ea84d1112f148c882489583aa075c7a69113045234d23f8c4d703b2132c26a81d509a2411c3fc83050fe11fe60ec81d5208e135c26584d509a209bc3f847e385b60bf417f82e50fc609bc3fc42b7906e0adc955840e875b0eb4317489385b6076415485e30f2d21c643a87e7089221c2437c0bb1fad2146407833b10c1212e8b887e490831f243e3833b0f7d162e2c58f210e8120c628b881f83760bf439f47d78fae1ff419d881a8faf0ce41a888028fa302ec94a47cb837e438a31ec81d10f60d1c42b439985fe145439f435f83b2075c196832f03461a5c8ad42b7906e4aac00d84d503aa075c1eb8ed5255a1f4412a857904a202cc0d181a9056e0d7c1cc80170996134400890811ca61f2c034852507610d7e26a801b07ae0adc6c5801700220d7c40e80910b5601a47a6435f9b160d7c1cc84d7002e132c26a84d1002201a42928f4d012220cc842847780c24a521cccd8b09aa006c1eb8017099600448408e5300d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc36880af0c7a02bc24382b7014e20443df80b9022e14442a3858d0f361b8c7d187da815f029c3fe8117099613540eb80af24b644aa08bc117028e045c0ea8c7f2209045e0538805022e07640eb80571df2029c40187d704b2204407587db100e05ae28b806306bd045e0ec81d700ae3be405382b704760c7440240a7856e045c19a81170c7a029a08bc0e9014e075c368823900ae076477c81470416045c0ea80eb1e9a05ac83f411780ae19cc87f40a7822e029c2058cda814f065c0ec81d700ae3be415b801b00221f043e380a70a41065e17480d303b2075c02b8ef90036004411f863d014e065c7a4881a832f034c11f863d0b9e08f417485f70296129415b81b3017207640eb80571df20d9431b86d5032e090c39587130e4a20648ac836f1d121a0c15a87a28c6f07640ea86371032411c41481270fb918de09287dc8bef034c00d8011044e029c31b45cf847e08f406981170036004431e80a700ae17dc31b85cf105518de0d982b70172075c0468cc50e1517de02b81d903ae3be442f85cf8b4e1622121c2b701720d940ec81d50daa065c395871322b20dbc34186b305b6090c1378865040a20ca2c4c6bf1ee108f6069823d03b2075c02b8ef910ae0adc00d8011014e2074290c2050b9d0ba606982e906760d1436c881c89470adc19ac23b04c50c7633287d68637066c16c42e983b2075c02b8ef910ae1f5c11ec0d30db1082e1058857069a20ea105c33b068220f208bc1170b120c7443a4117866a08f408b858903b2075c02b8ef9056e214418d820b0472151c17488110ade47cc3ed42e9856e0cec431870710b5082e0ec81d700ae3be408b8851047a082c19d81d903ae015c77c885b09160b943dc420b81d2045c0ec81d700ae3be440183370ffe0adc19a88110ade1624428808b047a210411b820b160a0ba423d91451025111e39986e31ac90cd619a8588847b045c0ec81d700ae3be411e8845100a215c1a087f1107908fe15b823b23d908f60eb8057022e076477c823d1006200419b87f10ffd08f60eb8057022e076477c833b069a210c3f8883a822f045c11f823d1002211494d8848863b015c18e85470ab61bc218ec58903ae205411c431b838606dc402423f822e213c11ec2b702e307540ee8d3a822f227c08b81d903ae015c77c817110b60524404417182e2076411e831b1ab508f60ec81d700ae3be4401929b10ad045e2c482b70036075c00884470172045c3e482590e121bc208bc2b7088e02e42c4801b03ae004408b87bf04b21c242904117888e3d1439586b909464a6c0ea8171056e08f40ec8db5047e411c0eb80571df20d9411d801d09a2004442d8889063a1a242fa85f720ee223418281170fd220fc0858d1e8a43070c3b982b6888f162402b82b70476075c223863704c5111e25181d903aa411c2c482b706ca096429085470de2070c7a28733032e048c16c86011ebe111c2458773902215bc88e44479112111c44646f1856e201443b886b036e1c1a290c58904b2128c02b82b706ca076426581d509a2075c11c808b01c24414290826f0c02043474e82d90cfa048c23d86d50de21cac0b78f45100916262c488268cc706dc75f458982e2162415b82050036004433180e9014d198e0ec81d700ae3be44018cc90126216a2c4c1d903ae015c77c82b7040a200c1a88856890f075c41b4171856e006c0eb801102e2121c4028875036e0cd443b886b0ade122c3848f14890f05c40eb8057254a1624243833b066e1ffc0b8801b03ae004440886630e13151c82682388cc70adc2b7880f0386208417287f110010cd60eb92a500ad05c619a81d903ae015c77c82b704762074416825b04ba1f5c35c81710e561c4433147078ade48522c4c33503b2075c02b8ef9103621840ec81d700ae3be440185890db30adc11d866584c618f60eb80570c6f156c41b458983b2075c02b8ef910ae0adc12c886310b615bc0db848b1d7e16243dc877503f23eb219ac1d903ae015c77c8227066a215c3eb8486866b0cd41a2848783ae353219ac335101e0adc243822718f5121e11381d903ae015c77c82b7100a1f5c7a2872b0e221d4c2434335844e006c00880a7066a173c402463583ae355a2e7c1d7068a337c04680930f990cd611380110036029c0ec81d700ae3be415b823b0fae4aa4895405780ae0cd411381d723a614c689580e91b15121e204880a866b0cd402b822703b2075c1a9835d0c7a4014402433580ae07640eb887b066a0ce41a88f8d10cd0cd602b82b703ae0cd40ee88551e4a219c1028d4c866b075469d429d8e660dba105c7310f121ccc37182b703ae438436c8d6483bf129c25288a6828f07540e6410da1d221d40de87e680af0cd40ef810d056e08ec14e825b04c6015c0a3887b10e6120c1e3886d041632e4426420b856e08ec131825b03ae101443a86ab0415051e19a829d056e08ec12d826300ae077c08684870a6222bc1e38899080a051a298c2b70d5a0cf43e380b91095121e14e866480af0adc447885b10d618d43e686ad2566380c399808b0dc614c402b83c8853b0a744118259090d0a760ef8335056e121c12c8409106a206c41590d51049082e10581e10471077e24385ab0b4e0a7408682b70476132c0ea81d70022051c205825b18fe394c11c81df21be4304447888107ba124c1f08c9c890f) (ReplayFast.packedGroup 6 0x30e20e7c5b309c6195c29785d70f3e1c1438a81ce8f231b34141463d8c7a04b421e47838d52152c7f647818bfe18aa3bec54b10411dce0d9848f24891c2e2b7873e8e1313ac2f8456189d21582383c05118391bee0478e9682bb057432790748de3122475f46d9810e150c11046d5a0420f6429f867a8da3076c77185030ed11a26066801e8d070d447af467f813e3c6a332c6ad0aa20d4c3be4647814a0274174463d887630e4301827e8c6f1344281850100aa007a31ac6430ced17de354854b1f85173e244909e8b0f00e47c245058a0a457a1c3c387245115fe1c390c88a5b0e1c2964573870e46da2b4c3870c8d14c61c391988a430e1c7cc451d870e452a27dc387228513661c3917489ab0e1c8bc44a5870e3d5a251c3872315121e1c3851c88ef0e1c7cd43f3870e15fa1cdc387185502fe1c380be86bf0e1c65d409b870e026a19ac3870ae50c761c3867e86330e1c3c84317870e3aea18ac38712d506361c3818c81630e1c0584301870e391a174c3870ad1007e1c3801e856b0e1c26c4243890615b42a586a90c720fcc3da865c847f34d462f423da08e0c3a105c1d3186a07e461141a7834a069a102c1bf06ed078635692b283bf0bfc8cd41cd86a649720c8c4831cf905c62b788a282d706fc8b3414d860a48f20a3c1c31185045e2fd916c821b1ae486740af81f646e2053c38704760adc78040698a0a307a02bc33721ad00760a790bc803732d409d8d32802f0aec397401183ae006c00b82270022169c298401b8022006c204801c8037006c0088259003b005c27d401b80ae029c26a801b07ae3c440088069056e208c412882b24a220b40e384970816169c6c581168023029c2518cdb021a028c057801709960044664801d1092394c88a401d802e128c66d80a70146075400e91c30399007605381d9003a0754008860104de0b641829252815f0adc00b817080d307640eb80571df202bc15b81d903ae015c77c806910c6215c42d8017014e132c00d84d50022051c4308497080e0f5c42e8e531e222d1c72c885e828f0adc0ec81d700ae3be4034886310ae15bc42d80a7038a005c26a81c31ebe447423d85470a9e045c051881a80d307640eb80571df2216c00b80a700361354205840910c20f5c42b8f1110be11f47af4017802e209c0a38587002e01a415b84cb09aa0534102856301d2075c6628634829b051c2c3801700d207640eb80571df2132c26a856310b6153c0748635045233520a3c06901d2005c0348147111603ac2d588951045051e1c384d709a2132c26a8057014e01a40e280170736045c24a916f2249045e0c581891c620bbc78b867c802f01a400b816b022e09644504117814e028c0758057021a3c440eb82390a8e0adc26581d5002215bc08b8147029a125c368907f1e9a21a472983e307d2145c7084117856e15bc2a3882105fa0bc408b87e082d7005c05380690146015c0eb82390a8e09640ec8ef9056e216c435888b066e15bc4108117107d0536410887510e611f478a410d870e015c05384d7099613542688e3122de12548d4401780d209640ec81d700ae3be400b885710ee043436880eb02d621a2086c7e7002f0adc0dd810d0ade005a086c06904b21fda00bc1bb0322029c03480a303ae08e42a3801d002e006c00890e10f361d6c0868301014e028c02b81d5092e1b4407584071e9a41fc1f18f390fd9045e053805703b2075416d82a90ce6224c71a82d080d301a402b84a30d7a029c15b823b03ae045c0a6884503ba096c2ad82391d3221ac43981df0e2e21d20efc08b056e02e40e0847d01ae078436d86830e221e8a0a6c1d903aa411c08b80a700ae1c5c43841478fce0b6c0ec81d505d60c0c422826f10f1045e0ec81d50fc601a415b84a30476075c08b8e8d0e661b8c6b2808b2505045e08b8337067201a415b8057094608ec0eb8147029a077412d855b0472022c6b28197837e1b6c37087110e621e8c3418376829b0adc05c80a700ae206442788390ab6125c8a2884708ee214a0a3c4a3022e0ce403480a700ae135c0ec801d0996006c26a81d503ae0044823814d092e10141eb8e531e2210bc0a38319062e371c6e28dc10836370a0a6c0570d7a029c416855b1d32051c0a688ac828f07640ea904703be0adc11d825b037e0adc05c805706ca075c2ad82390116051c37d81d903aa411c45481270fe9051e15b80b9014e015c1b281d903aa125c7c890890df501a61c3811700ae128c35e80a7056e135c26584d509a21f2419c83370f821f0c2ad8e9922de1f343e9814703ba1f140cb87d5080a01a43e78315078e45020cbc4b30fe101a60ec85ab00d21f3c1e38d5e80d3005c0ea8011080a1f54034847d24be31720a3c7cd03b2132c0ea8011028e0c546dd8db907ba394c6db41478f9a132c0ea81d7002236c46d983dd1ca636ba08bc1d903ae015c77c80af815e21943e384a3056e08ec42b825b056e015c35e80a703b2075c77c855b022e3a6442d86db0dc2217c3ab8731028e3a3443084051b3221720a3c1d903aa0b6c172826f108502be0ec81d700ae3be405787e4822f075c02b82b70ab608e40458d64815f029c0ec81d700ae3be422a871710c1029e15b823b022e098c08b80af014e07640eb80571df2201431e87d6822f029c40280af022e07640eb80571df21b443eb40af822e)) (q (ReplayFast.packedGroup 6 0x362c678440988121d8407585ab24ea1c041838d468ec310246af86c1044e03ac2d5825701da0c1c69f470183fa36a4669822d1aa9102620485ab01d6095c3808d5f0d82102c3b08763054a178c8959139031621d23b1c6c10c4e17f40f790ec8ec33b6c69944098b5603ac12b84090e76350a204c2270816357c36087010812398412b80eb0b5603b469f8761054a178c89c818b05de21d469e47618d82189c2fe81ef1a851c06204876101d649d41de83b70e021f0c42b47619abe102412b80eb01be16ac07686c1044e36bc6d8876323260d9c31391910d2a36cc1578325035e219c453800b0ec208826d9c76307260a7c2638eb29b630ec48298d429b5f18bc3168edb0d3e17fc8c98d9790260ec26c5c3e51c5935966ed8ce107d637426afc40b21c9354682983a5185a349a6a6d04720a630e239dc1ef0e7607b26a3cd77198e08b46a54d43a20a437c1178ef69a7f31741058d331e160cac6194763843e1d8c10e4d3d97262e64500848d1a6b2e4c7af8b509a67317410586d103dd34c6263838e9a5f04cc305827105b127be19c835313dd24a61c589289a4b0d441ae83451665015602a85209a3f1af433b4d158b6e20241574d0186960d5c1ac89fe826b17fc09a4cdf978e1ee45b045b5933225e448e85b5132128d630482d4928f251c51a4cdb8c120b62666c545056933060418222997f13a42b14ab580fa100a09ec13d156932f634d868f0c55041e0838e74975f14048c347fb86ce1a943fd8bae99771a7c0d5844098ff1a5463f4cb989b2189a4fbc48d13ed32062268bfa98ff15143044c7b8c9e3cda62dc82d0ca1229e00988a698af16fc76e4c43a07a26aa61bc2fb075530ce42281ec985718243524c258faa2f1a60fc4cf1db9307681d84e10f6a0c1a609c6bb1019304636881f298171a94368860903e52f5616286a497a7072c18782c3035d18f6740863c978b2dcc5b0847d16e92eee29a8baf8c920ad25aacf830c0e0ad25a3c97d16e211245ba413d828204f462d4947928e04f462144218ad21082582c5bf15cb201476e4a35928e312250ec61119d126f66978d3092d732f466083dd197d24662a889bc918b2fc45fc848d1439230e28283a88c13182430282b491671aec11d82b70c36206c1c348af8a7e1a92456c61b0c421a92454c5390569229e00c8134914b20242f947f78fee2d5a451c01101622222446c1411119225e44b86150c263822450c2e91859227e5d390ad1409227626c86289133024c04888c8912f37743088dd8912b222434a90dc91271914444488f8a164932446c13d18ad222e6928c809113178c442c6bb0ced21d6442887513e122161a98351141922060bf8179035d1b2601b86c890f713bc93b487989b20c5a43bc66d0b6d21d61ae8b5c877f36141df8c6490e70a5c6c4487180fa02aa072c6310c5a13bc26c40dd81ca03740d7486d9182239408588ca8a3f1d9c13e812b0a3d084e1098afa90d7022400f4869842a1512433c0ff0269147e93882d709fe147a36bc6d7205521962ff906c90c70c9411c4861901209fa42fc59b21052176195822490b7190c0af485986ce4a143524857999a365c1168d5090ab055c00f4723946a2b345728a8315821c8c5734853810a0f62428c2e503ba065a427c6cd2189213668a8d1290971afc24884ba909310d42328467108f1a9417d8c20814f029c12846d9848e1b62422c04f009606ba421c019023921060ba81ae907f020c0d7483d817615b4764483b9076296c529854b14bd20ee7d08b950aa22eea41cc31924f920de2ff862e8e0f1c1c0a0813b1a211c1e631813d18a90bee17d87068f7b0bec3de450585f614122cbc2fb0b2d20d617d8fb690670bec913482f85f6417a416c2fb246120ae17d923490530bec905445185f61142412c2fb2011208e17d908e903b0bec8f5481b85f646aa40cc2fb1fa5110e17d8442902f0bec609481585f6457203cc2fb00f116fe17d85be8b6f0bec2db481385f64582408c2fb1d5d203e17d913a901b0bec8c4480b85f630ca2d4c2fb0b51136e17d84da90130bec7bd438385f60e0a403c2fb1ed9201617d8fd090070bec7be480185f634023d4c2fb0f510c7617d831c8fff0bec75c431785f60c5a3fec2fb1ccd1fee17d8e868ff30bec73147ed85f6397a352c2fb0d4906be17d81ae8fcf06d419d8f9f1dfd1a7626c862a8d230bec38383a889631b0c8c744af83ba44fa17dd1b305f512ae26784c90a450bee17d82db0d2212ac257869d136212c4317476992fa26bc19e897285f730943f6876918221f9c31182fa8ed31a4425584af0d3a172c4d884b10c4d0bee61b82fb0ed11fd612382388fdb1fb43fa47f796aa11244bc47f5895612bc3f8cba7174611244c644b1895612c480b47ed895612c41e09017186d1fa647888c5120d1f9e25584af13611f9600c82228fc70bdc17889788fc3140c29147dd886639fa3edc433175d16962d28a0c8fb3002c8c642fb83f6302a17ac2f516d625ec17d8ace8faf1f4c5e347d59d5a2f0a3e9cbcd08fe2f123e7c481091a2f4a3e6d0ef141d1f26005905c8f8f08cc36447c5885a16ec31f86788f870e441c7800b098a0ea23e0c4890f71063e2c184b106d6063a3dfc47d1d7d169685a89f087170e2c48c833d1235165e2d285968f7b00bc75747b58bca177415a47a39cba) (ReplayFast.packedGroup 6 0xd6c4f94a11869a2842754cb4706a62fa65f98ea917d127f64f689fca15b19b43338c2a8463024c1184be197d211fc5f04eb983423ae284fc21f1f423f3a847caf315ee11244a74ee38d3e1a4c3134c7f8d3631fa07fc0ff1dc5366e6cd8564a113087c7d08564a10b199c36883149c671b0c8ec4de586220c1c3618d2d8c02189a672c645101526f6719926f1bca0f6c672496b92d626f41f283eb1a5941d60f3928a92f725ec83a50798a760f4a620cc4109a647da83ac94d05fa2b3a678c10301fe33c413e506995f6146428a8ae89dcb43dc772495d8a760f6217bc6bb20790b7e17b82f105be2572314c6bb0c51417e56982fd129d41764c68ae3021628124bdc2f705e225ea457d07d0b6d14ee29d88ae8847108c9104f4d838a3c4a3f1c7e31e9a2b3282ad1ef233d41366098306a08719a47be503d901a3042815c11706be38b2814c35d06a22b7a3eac7d5172540863779298a02f150429e88aca01320341834fed85e20bdc4be4fe786d218044164fd3898a40a22c9c5650d76366c31344438b26110a6f2ce3319c5377e6ef8de5075e37a244ec55d1139377e1da83bb1bbd3f462458a0c9f9f3e6493e4b878a32145c5c34fcb8d0a3d9a7e4c6bb11393f0e26c90da8817102c5234b179752263454c8b1713a62d4a7dcc6bb0cf130ae1b48c2a90d71484435496d85fa0b944b64fb7a03226c27d8c7b703a13eb62ae8e2c9f4b15643048fa18d4211427cfc32520860a0a7cdcfcf23953e6626684c70a453e364cd8453178d28ee2318e3c925f471c5c5492d925a28ec175892e9f07054c73e4f7d8d2a1a2c3134f7b83a21edc81a4b0b9daa2c2c175897c939b07140c58183034a11444e64b2786aa2c9a716c6bb1c593dc64f48a1f067a27d250aca19142a11244904f6d833e060a3dac6210f693b965cb85151729366e277866d105a158a6c6c74b218a1e8a668c4d323d1333e0078ee499971ab443743e3999e33446c783e3199533461ed83df19a1333e6678d8d07d2366a75cc19b030521663608858839f0a3c0e74665890619926b3c63f1acd274e0dd8eb89387274c4e142599a0209624e9c34b13a5228684088a0907314d441c47cf89161f3a2fbc4830bed3c7635b8f1c9e6f118c26383d9003213242164f2580220ad2368c1db0da13ae62b791f29ccf0d4c8b9480f8c163ee2299c533101d11de0ec8476999b399c75c8a18961300446664961961225824eecf251e6e0d3c1aa89dc9ac30a3c6b04f579eae260417b8ad89eaf0bc417e89529e9b0bf44a54a3596da12344f942d1946a07541684f4980263a824a1c2ff05fa250a79bcad906b627e2792ca25170a0d345804f0b96f60d6c4fa45c78b8e383470a44a5a0e61292784c3b71bbd2aee2df843e92cf2aec4a982dd12cd2aee17382f315753c067fd82dd05e6257a77fc2e7163d37ae1ee8dea9dc7040c0d74e5985fa0e2c72c496192f60b944b04ed585fa0b944b14ec9802202fa75dcc8307d6323a72cc2fd1cb225da75cc48f17e53ace13b832c9d5f2fcc5a0833d16e93ab633e863509353a760018d1483232b3c56f819115ad3a1e174843e9a3f16941aa8b3986762ce2666c3351999077654581dd160d13ee27d8d1e989b32ac62683dd18a532ae1f583df195539f604182249ccf12cc7e591b49cc7275c566835515d5397e40288289cb30cec49449ff8912122c4ff4e49985230f400146ab8d56431c1ce4a4fa2723bd249bc5ff169924ae495893720f2293a5aad0530a0234241d249c596aa1a924e0ca39138228ca09cca450271096612c89c514a1391e35e867a9397272c5264e2d89b232e433386a49c1302141ea4e03908a3a826eec5bb055d027e04c809f003d27360aa89cc9bb730e45374dc788ca1262496c2fd05ca24b2520c349148137162db8fa694fb0bc417f8afa83c70cec0f149c186aa27024e5c9cb14f9316e0898115003d27360d281a702a6316a205ca5f06aa271a12cc34f069a273210fc40b04b2087c8324dc398ca07dc69d4dc1948e0bf44984dbf9ad236140fe8c6486e31acc1b84dbd83a6308c0fb8c089b77076c0f786d183a61b42693cc2d1a4d36e672e850120d20eaa693ce5d1a4e0e926dbc6011b6b464c31347a38f46411a32fc6ad0cbe3d8c7e447638ec625e417f89969b6736f40fd8c829b633d6c0d74d5399a208a46a949df9a0227541a989de868b0d144ea47b58c361ed24e9c33906a2274a6d7c33302ae21841974da986d20c0400f81af02060b626c5d249055d357e2468a048ebf1d7c4d347b5905a1ed208cc7ed0231355e0ee8ed29a7f2f1c3e6d2330f99087e2d3821e8813102454a44438886461c15a4d33933e349669282f105f22612692cafb06060bfc4a44cf186ce06ba66ac011070e19da1bdc37b179531ae62f822b18c92c563f6906e93df442463549e5a25633541148d5690af0c0c17e89fc8ec70c0c17e8b5a8e47352c1158d688813077458a432b9a4a27bc4f2834713fd095e20383a484431504352421f81d2087c12b85ab1abe102420580eb0b3a1b0440682270ec6088489591530c8a190c391833f06962c9a110d275198a0f046d4421f81d216ac6af84090c020da4360822704ae03ac06f859d01da20342a0821f0442136c324832b002606bc3b18d431d420b0c26285f11e111d8e30083050c5d102607484088ec3))) (q (q (ReplayFast.packedGroup 6 0xe543cb81370ac2276462e8395134236fc1518011027a3b6c2f1825b065e30641a98b470a160aec8a681e901fa1c04195809f04c927664ec85610c5a0e5409b8dbf055209c45d18eed05fa422a5d1c6130c2a36aa586c43f136127661ca85610c5a1e5a4d0c2471d6d183635285050c191b2630482d28ac305041ca8d47045f2794947912f1b8608bc62281f7198510f683b8d04872b04dc21e8561072a26843648d77161a377c6ba89d9112a265a586cc5d1b7e35dc8cb822b1a951b266df8d770456352c07486c893432cb41cac395026e2c3487245619cd204dc008839509d615821cac395056204da4cec7b9211515862938f991f8615824cbc9950a2a265a4c7c99d0a9a2682400c53d0a821ff2391cce9189207ec66c4395a1ca0e545d18136872b435409b8ced237e470c4c78b2d0e460e5440081131ccd200603d8035003e03a4400813113611c8e676898f0e4635da676cced1cd305045964e67a0de1d1407c80f701ba3ed2596cb2d1aed27664ec89950a9a26626b8cfab16d110f609b843d21ca2e8e62e8dbf174635dc115928f1a9535b66df8cc7122308a46a545d381fe0a0a21ecd47027a115421e8c631aee24440748b2c887b174c288813d08a630645d4843d16a50c96192815e9ab3436c35d85e324a9351e09b898f19da15942f182b09933099464c825a99db159427490d5026e436c87a85e30d2a17ec2fe860100223ee4154887901f614e414186cd1e56126a64cc0df04a104f609e90e4965b473c6b445d99f9a11020a0c0e904c904f609b81410c5a2e8c2f1813d137226d42a68d7718ba099494780e90e0104f609b81410c5a178c53d85d902823b6c3168137174604f462e82a31b7e0d4c1a3928f065e2cb25d1c62d161b178c2b245d9826e050431685e314f62e1417e85651aed05064d485d3026e3e642b08b0d05fa050417585d8961b174c60d8f990ac22fbc2a68c8f00c62e9a2ecc5d9170a2e0c586854d1cea09c459683471931176617e8b468ba704dc86d85fd0a4613a437e44bd8bb212f42e94a1d943a33b24cfc54f178d263e8df8cbe8433086412d495f80220e1a3d0c24b21210b7e16f87a0929b0d7c12f48e98bfe29ba380c70124e91fde4228f408fb7180458542698d2a180462e8c1104b6091c134450b9c823f348b4443d9d1a10be398878920050bde2a1825084d3002c00985a70156351a09fc61f0c32435a09bd06521ca431c4ec8ae3026e04fc134905716ad09a613485ff0c561aec8a98d6884d311ec3dc87f6826f04fc23d87db09c23b6c62e82f7026e172c3838269132a1aec4bc9153133243ac85b8f631cd10bde62e8dbd023636fc0bb817d108a0bdc8a942f9933e265c17c894a827f04fc87242bb8e96390421d843d0a163f3209fd06521ba431c4a68f97027e04de31885ff0bea3b6c27086c1101a087c5718c5d03b61fdc6318269028e0d2c1b7805d026e1cbc15d88e8827f3e5c4a68c5d21ba431c2e5813f1326265413486bb12f226647468f631ccd09a64a590411db6138431785b7101a40f436885ff12be07bc7208015131e091c6b690b3086635646b88269085e31ec4b8413f929a431c63190dd0b9604fc09d8ba3176a2b9c5ab834b0d6e3de41bb4ba39f2e43742248ba30d76454c6df4ba38c5e17fc5d14f97a1ba431c4a687db8b5613ac84184ab0a4636f44c685011ada1c1c8748f9721ce1f6c6b850e98a02186430f84eb175e46b40968ff70be220ac788811aa1cf11245d150e1877a0ebc64250dda18e276286bc3170b6e1c2286ac36b04b52546222845312a1431e3f18fed218e2bda801c54d0b193f768de81ed1cba07bc098918693b3318c4ec8c63078235d24ecc5ab077a0edc6b58d6d09da44f24a6c9d91fba253480182132116415e1a58d689fbb27646994d0181fe0a024ecc62d0b5609944a6c0e920ca415c86a862d043e3e6465f867d1fba25342768393031635a44ec89df0126331a4a6cfdd18c643543169057043e3e6465f867d13ca4a3c2558d0121ae25340318ae0a1af26f46b2840d07ee3d448a94d0193ca19f47148d01184a342413f8e81245534064de8d6501da33e467d8d009fbb43543169057043e3e6465f867d13ca4a3c3f18fdd09da0e4c0c590d7225e29ec229928ca1af34046e14fdda0ae43543f1862d043e3e6465f89e5251e3f746849271184a0bbc9078f509fbb258417781d119f23f7474087b6a1ab415c10f8fd50a4e084c6df834b2115432e31690e4a0af43948fe862ca007484c6314d1f903a0a0c26490cc83bb347c0ee4f0b93d6400c28a89fc96db28645ba833b16812cf6871837720ae300a580d0cb16d92b1e563833d1601283619b834f167927f64fe8b3106922e2a1add27f1e162b4a12eca0d16ba0d6c4f8425b84b6087c12e47b59fa61ed2867d001055d43262f18f7d111140461a78bf29a1f18842db8d0e897f023c25f4be188922f827b8cb9916a20d545004b5996b614545ac4363a0223dc41b18b7a941b0d3c1a68a0ca18f114c4a750c1974e1ee45a950bd9a2a362a1a1cb2d06862e127f4cfe922ae2baa85acb53175a0d54502500393d614544f6405780ae400c5955011a0223dc27d6c82d24f933168908a1893e7292c3dc8a7293cb33144f249d993e62b3c4ec835515dd343e32888ac942315647d6484d9a1e21324f9ca1116da) (ReplayFast.packedGroup 6 0xb6c4ce415b8ab21574008854705b62dd45f789a921ca49a435d84d90e62189c3c485110b1903f67708d83046a08dc07e829f0076213c1b185c304e20c3c0b6801124420aec8d685ff1d0e06a483f815b0dce13a42808bba909f004416d855d0ab22fac5b6884f1b463ee418284d90c7e27643f34da3861e352e3a589b0909f352c4274beb8c8a09c47dc830e81fb08d407e83630b860cbc1968695034210fc0b6cb4717d20d5450a40fd8ab2157416d8235169e0abc084816d002234ac07e8fb91efa1364058850108761f9e3dc8b4682db2dd45f78a1921c61adc39987e70dee2d043668ef917d62fcc1aa816c958f2b1c56c4baf89d22ebc2914d6d8d7643926b0cf030f89110e0ed8e4103a61104346844281fb0abc07e8d2b0d763ee432187c48b871b3486285c29a970c148724d2b8e8a0c3c4d882351df21e8c1298d2a8b870cbc19685c31c19352628a858c9a8f145474a447382aa11ca38dc29f0e3534f636691209a57411c09980110aba1564304836904c6072c0f3824d0afe1fb40d7842102bd348e8178d3906c64412666cccd236934865ba834d143127760f4841280af015c4ee927f0d9a27de4fb8b7a9a171a5434d89c49a0743143668e1499bb33746c14cf398ea36ac0fd8d4899e3023c06a4cef9e421632676c0eb04c533ae68c82991b55339e299927c99bb35846d34cd98d2a1a6c34f89c490a714dc4294cc399e209fa635c1e91c82389a427c84f200131466c18d1302ce3322623d0c51bba10b2622cf711a7930b6043832704492f9e62281fd19a52c1e1ef83eb1c39216e0f786d10c8a076c0e981ef03da30cc3688013002a216a581cecd19420fb46254a2583fa368a3f2c541064e1f9440e49cb94ae2d4c5c788fd175a4ac45cd478580261e12401c8031395185668183dd19f9184e30986151a15200e4018b8506ba27e2401c35306a2289214bc25b0b3a0942145c3cd0c110a2614482970516348a144cd2b0512373a285c8030a1604f241fc0b10ced1a4617d81af0d22032400f407f80fe20fa09ec80302792b7607d881693c30ecc56e42eb85d6278244cc5bd04dd21d643a8c510776312a43ac3bd078233f2205c87508150ece44c83b284d317f413442e19ff63c044bc82e1160d0fee1fd81ae8c2f1ab430b495b92b60bf41758b0292b725bc172895a96ab0c9c3804b1398d631ca585c6c10022216440b4abb8a763a4a176c13105d92ad61f58c9c94c301dc55a444783023d3a176c0cd2185097612e8e6284430bb411087ba840b111c1024081810206ba494c92914c20fa41f58df294c333ac1f38ce6947f3cac36691488ff733cc6778e0107da37f21f0c50f0ff50a3e14782991a410f6e1ed83e107ce37aa4b3c6950a1d0f6e6f38df307b637ba4b2cf0112ce2544229844505ba25924bbc5ab12ee005c12a8a3f1fba3eea51fc6c109c23b6c4068dba93fb095472e49eda0b6388a4ecc283200248924bbc5ab18b9251e052809d09490f866f183e11bc124b603c80a89253379c6f183ed19c517d613782de8bb3283c5b0833b167514c65d782b50a622aea2b1c9ad12fa0c0c5bc450b842a0ad2284d0e11e12320a261c11306390e2e61c85d884af0e2c4948987067625da04fc9ed13f9005e04f80170ac61b0c1178508802f005c2618563020f464c3164017a1aa251c2618107013e09942b186c31c663b6c317840701d224b42fa85ff04ae142c40990b91bbe296c4988a47147a07ec51f801724d1251e04f84c3043e041c90985631c6624b46468c830776295a2b1c10714ed142e6468c8318920eec75d8a528987402c04f92010d86041c2d58f9904ca142c20390a501d2130c2b1892d16aa30e43748dc08ac7385c12b44c38d86435473083d707a6326400984692079095e5298a4914ce24cc53084c31e3905060478946820f050404f81070d86095c284c62d0b4e099485286730ac9095e0a0822f89d216847cc85628283041c117862d232627640a08107013e1b0c117862f0bfe17f4719850904ca095c1d849d98282041c04f86c3045e18bc2ff85fd1c6610141d283b10a13341c59641418282041c04f86c3045e3b6c8208e33043e02b40e38fd902f2142462e496d92da2c4a117c5ab04ca03a41178b2c811b0234049809111950236507808d12111f6e38b85648e0315043284107820e027c20387010f2e1d8c391c32b18722f9a195d05306551c0612d87230e0235b41238c5c8e4703a40834701820e087c2934107813e1c0486a826504b61b142bc8bfd0b4e124c3918b2d0f2e3eec3a5810710511c8e380809f04ca1b1486a825b0af22ff42498555105216ac7dd82bb18b91c0672587008e0f34247dd4701815a096c4f28b2d048e1e5c3b18d0917cd15862808c368a1732f427590828437086c1284509908a304204fc09f20c90e5640582b4865734241d28c2d0a120b5a0f4c58303d109a62ff83aa83ef087c05641e9819e094209ecf73056904de3918c4703fa07dc66e409fa1ca04f404f81370fb618c209ed0d5013e1b0410f813704d218c209bc5ab013f027c4d8813d0ac20e5409b87070f2e412c6df908b05fe3bb204fc9d9026e178c2b08edb027a00441ca90d518ba07a4300826504b607946df82a7211a0cac139809f0b2608ba0f4cb0b072904f64ec8561026e0a8c6df813d1cea26c42f18ea8827b)) (q (ReplayFast.packedGroup 6 0x188c7708011046a08dc0ee84410f690776131861b0c4213bc3c6921b219a20b472d89cd03a60774613478d84c6186c310818b214a13bc8cf8ed1188a3924416453386d61ed2214c311007a14cc3d58011046a19cc33385df0cda15fc85286d1085114ce01e87ab09de00442ac85330d4242b41874533802208d433385df0cda14cc38ec6d10afd110661483bd0776303a1fdca7f07f5015e2b78f46807b015c01e83068707358c69b81fb18c1015e1c18253007a015c00884410e3a10543618de51fce49f21c1c05707060da43e64383870600f46f2438386d2015c3e6878d1dc20da401e8057046a098c1c180ed062218043d6805b1fa630dc1d847cd89d2149c42f8f990c0211442af478d807a08d41c187f08ebf05f40bb81ae888300f41884383901e170c3a54159801a210a01ec057007a098c1b58011046a104420a80cf03d212e422083050e3a31ac7e9853714fe36c201ec25300ae3b842a3803d09d2149c29183050c3a140458b909f18520ef41d78c0c807b03b412980571dc208d411b854705b60e0c6688fd302b2007401e84b7080e124c2168741060a3df477188651b2e2c5a3a0c30f0e3f1d2c7dd403d846e3b8416d8547046a015c129838302b203b406f80110e3e126402d840d022a4394182903b1efa3b8c58b803d07ee0ec20acc49f0d9a0d8c64b815915310e0e02b80110aba1564338838319720c3a38fc237038a007400891391e3619c43508383034a42f21c1c3690aba3e9201ec03d01120e0c20144298852104238ec36b0aba156433586bb2056136440d85228d1707ec604458b930a26fc1aa89268883076c0e98011061e34e416282c30b1612e425b868b1fa61c740bb8441035d1c760ed81d30fb2127c750824f049a1a9423681ae8d17076c0e9849708a21f64709458b882a103407688b71f42016a0f8ce4103e230aa299c9dd04c5110628e84d504c50d864a58a8315d22b344e98ab6868706bc1948d008633286c4fa88cb0fbe284a180c30105b10ae64ed8aed090a2bd202bc05705721c5c1a18de500ae0ae45fe868d1fb208dc0e381891c6a062c008829f022a148418782d903ca112215cc057046a0ae41a186bf0cf20c6425d90a50d2e14ca1a1d1cd0d86187425d819f1f590ae602b8de500ae3b8411a823708820a7c01d82b9046a1b0c1828f7d0c4e3b8c81d84bb214a3ee42fe8199033a098c199834304a10ae618782b9057a09cc35f8679214a1a5c1b04441855e015c11a87d908821b0c7be8ee3207612ec852903d0a6706749084441846a015c2c58ee1061e11041b185328b170cbc196868b033212ea299cd83192e2eb4502848f171d11263d18fba8883004411a855d0d7e19e485280b11d8e098a214c407084307a41314361814e098a1a1c78d1a3d0ae614f829b9a460c3a0accba916a628142b7906a81eb32b463e8c9518f203d4653412996722d7207ec25700c601743f440579dc208d411b80fd02520d0c6818057031638d408480fb015e056414d82b9060e1d7c3a58be0857339ac617429b84ce0b6c5ba8bef15ee2fcc22487410e5e1c7438f829b17e248845f182b9163e0af4673910482b308dc0c580af01f608d4214831080af08d409483431a0603f4220815900ae0c1c3a5842080af015c50c811b1352042c6894159846a04a41a18d0301fa151c16d83610f9a1b3432181591f721d2c4d9436194320d8469e8bc6894f2bd423e8aec868708d42539005046e38d409480fd060e0c4430082d90a660d0c2c584890bf33e345c7458b8b162f321a1c34319922f1c1f48d7a8a673ee418c87ac894f04a407e8441023621321b0ca1906c22f1c7dc86432241110657b89db09162bb2214c6bb1f723e4c34b881686872b1c1a1834f066e2d221b8ccef21c50d865ba8bef17e22db41b8851519dd04a607e823702520a7c0c583611999108650a848d17d10d8614f818b0fce4392094c0fd046a08dc2a382db055e10846668113022a4014214830508822fa45a3900d02523a34398878921621fc2094c6ad13522f8c58f8b4124d2129c2fc872f0e561c7c388836102523a2c2b581db014e2aa2220c2371c6a03f477085ff08823904299858b109e441461386251f5911fe23f8ba4909f2f345b0833d1675162e2448c1a8a6700442a382db16ea2fbc7579105184e144427485330c4a14c42b5858a9073263402e88fc88430abc7708011046a08dc2ae855908420abc07e8d2b0fcf3ee432185c98f9a331469f44299c56004418786c713620da43a5860b1872411c02981f1003e14844158088884338d47158113022a108435d8fb909b2189c34b80b11072094431b826302a246a2210c30f002215742ac8609046e38d416c87e70afe02c42e48e2b046a108421447e7802207ac0f385212352098a214c42902aa46a420a44218aba15643048c3900a6143400f85210afe022421083f707a51b9e5ba8d21066e3e4c5a0416d8d1a342a07ec23505b603f4183831106d218040ad8cdd1a060afc21f816d1b062d1c1a78be8889340445ba416d8d763ee434b8645182e105420680ed116d056e56987b915ed03f67708235046e360c07e818b053e40140ad87691d5e05b422483050dce2d1c5f4833d167d1b9e71a91691c822ebc83f415b81fa08dc0c581131c6a004416d855d0ab2056c0b686bb09b2358421f87e682db) (ReplayFast.packedGroup 6 0x3c6c70d8155061e0a6c12d8f1b02aa062c24b84b714ee0abc4f282c104962d52299cf1b00b6062a192c021038a028c129818b146a007478d8eb902aa0c3c15782c104721ec420484b70537311c6d140218042096c18785330cfa0a6c06180e90a820abc13982bf13ca03b40d7832508ce368a2a0c02105363f5224ec6cf093a41fa299c2af0536008418782bf05820abc1388d39043e1b1c20680c5220603b40d78c990d4a1504660429b83920c3c06f829b0d421afc42982ed9cbe1c7a041c09f2209008618780e91802094c008822705b6087c1578d39205e08e401d8273057e0b0406f80ed206a1ec40d7840901060c946d48533081a1b1c1f882ed004219f2299c589096e04a42998c9698030abc12980e90472037c076830f205e0afc0d78d311cf900ce77b803321bd2fee28b8c0693a739744e94361843e0d825ddc1c50312044c08a8bba97e332044da4bcb9796115c4cd4beb9faa2f5c5374be196a60d445024b8998e204ec68c498f8a9e2e2248cc21f1232087c4c74a07876e365248eca0b140e113c48e4bd78bfe1eb25aac80916aa1a92520ca4114a12f560d3813b12d50a2e1458c7e92cf41c44b34bd18a4e3e6426884e90b2a3f3c26c845095fb2be457e854b15d92f1e9038fa68fa734d43e98b9297773b243af4ae195d62ba42a58ae09693094c5a44bafa38a437a411cd6f2446208a5c3c64516b31afc33b47098e1219a43fe403387ca00ca20fc41f206e07ec7b78cf2938f441c4f783df171d22d64e38a5b148e22d452a4ac78a0a0eaa3f4c3bd077631c21a2cba916a611ac1a2412982524412010c47b0042337a299c67d06c511c63f4825984b20d3429941a7989a2b1a042c08508e2069a44ec6731139217632288848813020c0d3854110b90f2e2048ae080e701cc1e54b499cfa08e2268c4d10996148a59fc46b16a62ea45028b9b06a2453a59cc34d146d1836333866d0c1928963378669034d0d168a78b9a83bf2d4c5d38bab1752077c5cd4027804e213477c834491df004447749dfa132420a4e0ca251ae511c623883d888d72e3c52b854f1751112e1278bd484b342ec4f8402784b2277c4e0402388d63822010c21f01a6112c0108ca90046009c67e4b0798ce0f046c847618cb209440f490a68c2b1d8467a4021994a18540108b071c212bfe56d87b915fd0c96041832488972ce43dc844a96732e1c5ac49a193ca26846a14b3387820ed463442318aa208c2004c3b5078200246514ab7835e03fc55b4b27818a0fec201444b88961454593444b976a2fec2258c02964f145c5db4b019d060b043db4a0d941a2c0258bc36920f20f541e982c5018d08ae86f823f045644124b3c67712ce20fa577c3dd13dd2b1e6508c9b07ca312a31ecc390c79277e81489de90c30d4c7b3427b84f62182561ce392209246e6a08c6c916301dc068485598f60b04741481b9162246a3e7c38709b2206a367c7cf0d9d174619685d110a9111e90e844690f3156443c4a25944a31ba560c5a101c921ae0c58e2b022621aa4d9c0391a8922762ac8671113914b680d852c919f00444d947cf8f9e233a38ec1d50e3928fe7308a3e956f020c7cf4a4f8b0241d20e7c22b039d291635a8ed6867f0cfc52245438a8630b241bc6c3106d086e356917c818f031c10d4a3581463d32211c12d084522a623d82ee83af075c4544a338d6a3daa28fc5bd0a3d1bd60518a4e8dab06cc37a44e780fa1b52002c4e7000915ce0088572939b1aec66a465f869e197a185c7a10615224613a860905ae0d7c44849c39aa6360a4a1d11118c914862908188823f003408f433f86960cfc1ac8b32922324446b447e5811e236a185c7e50d4909861b5826084fb451c185410384fe09f40818cfe868b270c55f83451465214e35f849125450206429808123a9129e2538af6823b00d42aa811c80ab38ac71a805503111816267860520ed0c760ed81d3063921ce4a18d72852b2bbc567833d15850a4e4e6829310e6344a149c295052634724e6cd691af20a6468849439ad60fa466348f792862a42477cbbb06650a261448dca806700cc4f748cf97a22732463c8f7118e23bc19d88ce94573cfc01e49ff801e00e451549e78d6e0ddc8b8872f032a4082283ce411c4e141a04fc09f025109ee1b3827a93bb21bc50149d981724a52296c01120b614b24e9d0471a4d027e12b8457013d27365eb848518010ba608a82e90ebd26ce26a819c933b1a1478a494b971e2e942428a04914f2d4c419c34f17590df61be88a71065248e4268ae2916f3e843388cd888ff11fc5d648b399a23f4c2778385219a100a421c09d014a007a38ec6670cda177c38e44c383b6074c26147e995822b3419d89d68fcf27fc51a47df95a62cac1a089f4833b068c0ce81828b4b115c225892286870afc1608343034e06ba094c5a502522c9c18983490b491f366c286111b11141e72e81ed0a0e012c20147b5873e30e23c6c9bf091a249a347c01d1b151a2606486888bbb20b488f86a48a670cdc4f3450f8d1e49ca214c0ff103910265a8834d14010776346926c807b00f421481dd20aa186c31086231dc200442ac86730cce0e1c45986d1081211068948410881315641c3867309de128c8568a110a1e074c614800308820fdc61e840883bb00f421480110bc614cc2148305007a178c2ee82a50542))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c11c8e99084a094c0e8842d0bc6176c81f8159021e11841b382150c8a0e52230c6230ee208942fa8c23100110b635d801120e220fc28087ef0819106e20d80eb0849106e90086bb0316402c2d5801108361564600921b0d39106e805803b24021aec20d8eb9033a004411c8425038a3c6c51a8ef31c362d2431b8801107d10962d58a06883706947b643d38cde19a42db8394829f068c0a7863685db087c176437d80da25da1a1c239164a385c1bd42ed82fe05e43de8976859b1d8471342c581d2062a02ac01100a9037607b80dc843b088c10e84cd0a7a0dac18b4229890e3df20eec7e514c506ae35989dc8127024c72540bf9746487a049c0eb002e169c2b281ab09d20b1487d85ff060a435407680e90d4203ac05f84ef098e1314114840d01263d6c7208b2703b9024e77b8a6f184a024c50a42298b4e15940d584e9058a43ec2ff830504b603b407480eb017e13c42628547080e0df41d282291dee0ec44e3422985b64a3c45a8229167d0b162d3856521aa03b406f81ab0d42131c18782cd058a11443b790e4859b43543508c99059a26c46978133198206ba166c84b0d7e0bb2163ca4d16ce024c4fc41e59a5a0c1a0d5c1ab0b4e13a40fa8311060e18042c940bf8b4e159408b80bf0316045c05f8e4b0b4e13bc27484cb098e0b1c0a98cc101d638c40ee850f0f5a005c12d8311061e326408a81e510d50b1e08b80bf1fbe392a0fac0eb002d06ae27784e91dc607d208bc0e91c9502fe72580e91c96037c2d38565092a392c1a18f1b017e05648ea84e909de1c5c2648ee90356071427881af022e1eb4163411789d213bc38b849509923ba40d587ed02b2475481f866b0ce213c434d8117058f422c1098beb06f60d2c87940bf8b4e159472583431e36044c2658115017e13a42778717092a132477481ab01d60b1a0d5c69f03563b8c58642c78aca1a8478d81130cd619c40e28fa117760b1c7938016858f0b3415482c7092e0c3c64c8785022d0b3616684288687169c2b28e4b038a13c427784e90992068c0d2817702a603ac1a18fa1226a0abc160868e868738e46808c9712450986860847f174d090e08a803a82e30d0c66141359ba637546eb841b1ba1045e406813480d3090c295806881cb10ec65d83ad0d4901a60728261048629dc83286c30dd2110425c81710d460fbc1e99169244221240348117093d0fbe8c9900b09610f4e2ff86c3088212e435186970342211c21d812d08220f4c24f842d022f12ac08b43d38972212c231856501d6067e0b981a7076e0ef470583e519ed05c63748a7720ca090c13080e50d86110425c85ff02e206a40d586a5075a10ec3e1819e875b119472f419f82621b0c2ff8437083a0f4c1f7849e82e31ba453b90650486098407286c3088212e44e491690f86067c1b5836718520eec49a8a4b222e28bc53a81b102e1067e8b487c3210248842ff8849093e11441d640e584c2090c53b90650dd2087c00880ad01ca1b0c0cf84910b3a17fc2129169087632ec0968828884b17fc8b2838f07a6458c1d6887b0b3e1eb21e9d22110ca06ac28090430a090eb62ff9165086e458c1e983ad0aa630a21d6c5ff0d4a14c4821419f8d8617fc25d819b033e45a491087a90f8616742df86a5090e190c25890790cce0bba072c243043e02b4008826114ee419436186e90bfe0eb425d819b033e45a491087c3084a167407244258f86459483c91630ace0bba072c6c30976067c35285bf043e11bc32582ef090e263c07243ad8dd229dc832824304c227241d6849e87df3a0c7708b32875b087c36185ff0b3a3a0c46d8a6d14f2292c52180bb097d09861218a7720ca1ba420380ad13921b0c2ff893511b606c402f8261080a0fbc63480110bfe190c31f864120320e7c1fb838707590fbe00885ff094615ec1fc83ad8f5a32fc8058c2e84c3272420388db080a29e40478a750a963e52121ca7720ca1b0c37487171fb2301c23d893504c2090c202840704c9090e34c86970d86301c0e387170bfe090c765906d0b7e397c849901884871a642ff86c3180e45945368a710e2e29e441381c702a619243269019056a0bec28083ad09620b6c2e5824314ea292c10f86ad00c621bc46d426194e229e436185ff04c229b41f786a506d60d9c517875914850fbe2ff916520f629b453888270ad60fbc53a83350aea1664212906d1b2612c21f7c46107760fba130ca790d8617fc202840714ea236c2a586a90372017c13086a50ad6160c2c78a2f0f3602e49234c6984c21a92207c21f00d91036207840c989b0f1c36d87571e5130fe1e38f28987b0bf41bb4abd8d52152c55e4c37865630e2617c06d034d1df62b6877c985b208439986e30eb63d2c06b47558f361b8c7d143ef8a961aa42c7875507dd250e29b9236845321d464b822912860f046aa4c2b8e2e046a613c9e51fa917d62fa8d32871300ac1c48f7682e33da40b84c1582e23c847a24553987e154c60a4c178a4e157429184ff0d761a94333862a981f01b400b4c0d900a47e2603c49317f9103e10f840e980703a420a4c018ab600f2599c363192d28862268a20940f1c5c20a48b5876222d24c7c5a71456392a3edc0ad0fb61052367c5a700791b1e0fd8d0c8a8335c42a8898e892f211444743259c8230cc0d0916885372ccc5038c70804300840e2832501d2) (ReplayFast.packedGroup 6 0x36c2cd84610c4a20fc20081990336098c80e811a8803000c3f580af01f60a7c06d859b08c214f4312883f223e100431e87b1156e0a7c81f8866815f000c312829f0ffe2b7432280ae8f630afc15e8ff50f6102be001829f01f6036c0578add16022d522cdc0030b362c2a41fc003041a092c56e48278b960aba40dc5df0bce0ad2404c99b02162bb22f5c4ef03aa16f42f582b50cce19b436843af90120edc1d78c90901337e41de8c929003000c6e247f79266018c52947e59c1e0fe4248840c8fb7000c2cf8bd083bb180486d408d811a07744e447bd96c22dec2a58b768ec3244c487854b12111a2e0018037125910ce129841086d740e411c41d398723974697400383a6402c001436988661d820d8c1b12142206a001c00303a730d4770868b03a5000e001837d06d636f2001cc29000600ac1b48ff3061e0a1430786231dc230ec60483bd1d0a16c42d990228f0b14dc90d436b86d633b23b7d0250fed016e512805a8ec340c47ff443d8a0610f2317c80b0c5d16e62dc806100c622fa3a7cfb119f11ba61fb8e9e8043087c2938020805b41140104025805200940168c4a8baf06d414344e3a3062322109c4631c1e084a1bcc4e30bae3c3c1bc46e7858630ca36bc15503051ac610186cc8d470b6c00b46a1894232d234fc8e91fa909162b782448d330ad4058882d0cf51a4e79b8e53001a003c620468f846602b206ec0dd20dd16166ce83dd1b2236741f28f5d19a503e62ce841481bb03e406e905a815f02bc45244618a7a1612166c1bb18790b0606782cc84630d7411840db8d360b02025c04b01b50f3e16d8460819303241e7415782ae3aca063c57d018d194e10f8092835b05ec0d6884083830704519459383b222422bdce8d167904fe275813e8a3f13ac28f41f183aa07c2221c1d5088514868e088b2827b004409e450b8022142a1b3c3671b5d10660088520852b283414a41b1836206cc0da88ba812708d4049874e870f0e1c77d43f1846a13bc20c43cb8af62d442ad859307962e5c29382ff1ae90f2e2bd83f110fa156c2ae85590d76194c7e481a50a4612ac2ec83cb1fde3392329c57b07e2178c0ad83ca8b27156c2bd887d0aba15642888ee50417082c2c943f196a2056c50081b50ab62e542a3911d0ca608d45a8855b172a1adc0ad8a01036a0dd4398878910fa15742ac85471c8a163454a851103d20fc477246538ada2e32325c64b0d621acc5ab464b976e1ae45ad40e381c61f6a08bc237022d019e01780668c930a141884637805e21c2302c605091e122450446059fa22ee224ac1db03a6406c025804f11010eb60c0867c871b15f424a41ad81d241242d581ad071a0eb47f8820a875b1a4c34f862706d20c3c154438d815e082a0d6cdfb04160da480781ad01d636f20d6c36b035a188c770897704c506b6770922f03a6076c35181ad002e25dc20d434792ca2d1a14bc29704c90cfe015838c867307241d690a482730cfc09c8adf14720ce456541398ca604e41a38353157d16664868f5f11e51616125858482e320240b8459389c238b2149c29315f5163e2c782fd06062cc22c7c97505fe25ba13ac2750c090b0634682c104f515ee2ad8a2a8403018c0dd86b70a2e080461e45678bc61aec75645539db6138481e416d82da10ea298c253002d143e300862889e30c148dd44cb8b424402216c5011c9d0d0e4e28ac685db18ec1a48ec08427257400c882882b7069438b815b126e43920adc3430e2e025c7c8869f02b6028c10982ed0825084e1a1869b04261c5c04b89b10bc2056c008869509b211840ce81a5085a08cc2a2442d87ee377c3f84343834a1c5c5a689b0851f3cb43e5415b88c2025c0ce81a50e2e056c7c88b4d12520dea0adc461085a025c0ce81a50e2e11ec1478b4d0bfe30945a38e171aca2c943dc86e702b50a3e2308097033a1c5c1a1421388c210b404b819d034a1c5c33e8e91072a11ec31489b10426422c1bd84bf051e385c6b28b250f721b9a147c011014a02740c08e871d020a26144828f1b9a34a225fd1a31361125e0ac8ef288c3118421682de892b19047ac447f928e38d416b4461834a428c2168d3286fb087c1be442d834a025c44a84258e2e439204bcee1012d0fc635d90851f91025e38b855b082a156c0ce81a5007a004438b84250e2e00440e280a3085a025c08a840d0ab606740d2803d0d4214742ac91a90a4238c4201805318b9025e0518717046a156c0ce81a5007a15642ae8011044e11848d48e31081a0fc404b84d91699025e69989bd1dca37c46f68ce91bb232346e48e4d0dae025a230c55b033a069401e80110e2e1092216c55b033a069401e80110e2e3bd4212c89d21c9067679f9193202606741498285072a0694534419d872a3d7411c8eb9033a19f45928e91034a1c5c21287ad042510961ca9071055e43142068403071e0e44262800b087e0eaa20dc23324210e563469254834b06942d5871718050c561888edf061d06962d58527034a13a426384c5139a191418a842516923c6a18ac5ab0e2e10540d284e90472131c26289cd0c8a13ac33e8e9108f60744805871704a608940ac8d5905b6367c66f41a58b56149c80585ab072a30040d290832092305a0d2c011072a156426c900b18021aec2d581c50c561aec00886730cce0c540c481a510150e5635d841b0022)) (q (ReplayFast.packedGroup 6 0x396417542e5843e2c3c10f82fd05ca25a22c0c585194915f66b583eb1aed11ae4de85ec885f1a5c37c8f3a86db08cc7c18182859b06541d2881302a63b2a0efc1bf22a905e63ff9184805f00bc0bc881083bb48fc132419585f60e9a06cc93f01b20bf454640d9951a0734470893f03720b3406c836f0e661cb43718787032a1b0c54c805f1cae03545528a9f011e273c38b8c07080a2abc55385f715550656235893e81b3077439986e30e5e1bbc0e688e1127e06e41b68aab085e2aa40ef8a9900be036414781950116050c0848165139e071c789442f885e24fa1b6c93f06da11ae554842f88a62a621b6c1dd0e661b8c0e688e1127e06e454c805f1cae101455241dd839a238449f81b9059a49a41bb8e8d15561ab45548aaf0e2e07740ef89cf145e19141a6855b11122a121acc5fd22010b365568a9908ae24fa10dc2fb0839077e5468a8922320cf438b8aae83bb0d4c1a88aaf0e2e273a0e6c21f06b2000c49f8aab05fa49a439887891532114c78e8aa9080e2a920e1c3c51e65000e1298002824326a48d08a188007087c001812113562fbc2298ba882430d640018123059a048416d82f11daa26b417e894f131a145c0ee89af085e086a091c1c3037626a2090c2cd06b2438c3988789024226348ee90b08243087c1ac90e30e621e2400182cd056e048c54c8ba70242077c5cd856d25261fc455985110bfe2eb43d68ee1141904865d390e30e661dec2c181cd175a2e3c75f87bf08f6122c5d28da10fe228140aa84231e4604842ff86bb105507363788b8e82470d6487187310f12000c1668453133e42c2001c2cd06b20adc12d821f00060bf44d5898d024607343988789080e11aa0e6c21b1a2e26bc38b89208247087c17e89ab135a1b0c1b681b512421c5c4d78919133642c43ca87870bee301c4d34003880e000c09181bb036a11ac490879d0e2e1cd40e689ae8247048c87187310f123c7428b85cd177d11ae4c68f1d1345048e5cd856d043e11ac4104003843e26ac5d48003089a2f92001c21f135606ec402872f0dde2ea40318407018607242e3902d113630e436185ff22d246b41f78bc901d6000c07281230b0215f40a180e9183a32fc0848bd48b8f087c4d581bb100a1cbc37780c30b8d20161b7821b06a22fdc38b8a1a8b8f414c10f89ab1752018c0e4902d11361b0c2ff8bc901d6005c2e38307164222b40928143021220140d08131107e10748218bae900b06bc21f880508ce311a2e3c133208e1d2c18285c7035d0b361ac821f14ea1adc49a82cd0e621e2452b8f1d08a629b42038a72941b176c2f0835f0bc6005c311861b10ca0c1c18b864503ce2b0a173c2e712c60b744a7467f838a316c33f82af01fe007a4eec9db06762b12173c2f305ce2ae24e2ceff135122963528643114917362a7858c86b327745468359138a422c506822716f234cc10f8b7715a61c5c2f68b7b0b9a15342b283111bed28365068ad286b32b4c1298a4b06b228364fa811b168a0d5c689435984a6292c10f8b7715a628345ba86c30e2e2d845bd8359080e2dbc2b68ec5180e2dca506ca0d12f927764e38b79151a25f44ee8b75141b114c5a94a018a9a3c524eec97d0392226c5a9844d16e217fc1f78b61043e2ddc4be825301d203ac52588ad0a9e05cc03181a7202a49d24e3c97d08ae2d4a4e2c253149526f65e386bd100125d62d586230a4d16962d2891c92df2884493431f9d120c7c0a48a168843048c0d742138b4e104411a84208007000c10946e780061b9a010c003004118be001862e8d33000c34c45d38006174a19cc00306710466001811887a7000c1e9434380060d0a0b6c00302d9154e001855292cb000c5dd495d80062b1a0b8c00302e10c96001832492b7000c606494780062c52499c00317a11836001860c8e13000c384444b8006112a496c0031c050c2e001830a90f3000c43c408180060202494c00312590ba600182e8916f000c45b475f80061d7a214c0030851177600185dc87f7000c1fd492380062842474c0031615236e0018aba9103000c440469180061a42464c0031a1d04fe001813e9187000c62b48bf800634022b0c0030ac122d6001895c81ff000c07f48b38006405a457c00315c914ee001853a915b000c84448a5800641e244ac003115d22460018d9a90fb000c72f487b8006271243bc0031a2921c60018bd290d7000c461486780063042432c003115921260018c32908f000c43b484580062122420c003108920fe001884685f7000c17d4505800614122cbc0030b2d20d60018834905f000c417482d800620b2415c003105520a6001882888a3000c22848258006209240ec0031039205e0018816902b000c40a4079800601e22dfc0030b7d16de00185b69027000c409481180062042405c003101516a600185a8900b000c40247a980061ea23ffc0030ffd0c5e00183168ffb000c3fe47f980061fe23f6c0030fd91a9600186a4835f000c0d748238fe226a42268be28fd7000c58247b18006302a0f8c7f303e1166e001817518b605ec17d453d891a06dc7e28ea523e11006001907d0b7d01fe001807f044909260f3825a83c706fc2b680bb185a1f2a0d1c6cd0b121ebc4e481e3148103ee4b6834912b5037600180dc81b7000c0d18249104502be3f580af01b6092c12d40db80061fac05780fb053e) (ReplayFast.packedGroup 6 0x11c38b84be80cb003c00a806512ed05fe7c48771031500be0bb86bd005e391c7c4817f200e3c14150815b199e005a0bfc02f02ee1af47c48771248216f40ec8f910d32011c2f782a105ae056c124402f82ee011c618817f005e25da0bbc0470b7a05dc2f7419d91ce081454341778542056c13241358742103206dc0970ce608642d380470e2e250c1bd811707c5011e2f080470cce004406d855709b2165a06dc0470022199c33985db0bc2178c35d871701b6139443286a5101a24dc2fe892303ae0e147c98f111c7a05dc10c8135033908661c0901f0315067653780e9138505de35d85e3008e199c06d84e50022248c1324135894e2f1471d813505ba2c6458f847d1639036e02385e1012e2c8a043c011066901de11d82b706bd011e0238f930c8a01dc119807b1cf61e84432801680ef011c721864500221c5c03b8e370a3a304a03bc0470bb6054c32280110bc21c5c78d807710ca128c19a841280ef011c0a98f1b0d76178c2ed8f891f26191400885e102b601dc5a6821909b1011e0ce815b008e005a03bc6190b522534384404781b606742f1804700ee3ae40c5815b08f61c5c6678767010e2cb44f940db833a03ac0704077808e178400880db00ee178c0ac821d13ca1aec74c8393116a367c53140db80ee1dc435d8e99002217842f186950d3617fc26c8f910c0205dc0be903f104a06a406d92090a8901de0ce815a808f01dc023819d01c101de0ce807701c3056c00b4077892e06740ad80e11cf601dc14b4497833a08cc03d8e7b002d067630d86bb1d3200442f085e30e2e143429086690162125c770830703ce14940ce852d09ce119a296c18b1c6a1dc416c45258022283224bc5210c4619a42f1825b092e098c08e818b02b23e3a24bc5e3038a028c24b8f8e8a43004438b88650a3b128c206450d8c361aec74c80110bb617842f18307203204cc407874b06be431435287f305b113b62ef85e707e513963fe880088c73a4c45a861b1f5110e65d38d5f1759102609c8e05192e1f4a08ec21f0bc6118c08e821f0bc200442ed83350872118c4329043081228c405644098bc2176c21c861b08c6178c10f8011066a1b0418b84db044210242868296845708ac832440988120c5a231c5e10022176c12a83350872186c432864309b6410c2f18ee1060e203c71284630762139438b87f089cb11c44a58d8288c717842d386c1043e00442ed83351c4a10e42f1861b09b60954183880f10ca190c46d904309ca118c202901b074d118e2d385e30bc21b0400885db0872186c19a88652086190c46d8ee1060e136c12a880f1c4a397423184e58e2e119e6d28c2488c7172483f44399db6169c36085e1043e00442ed83350d4a136421c84630a8a08cc03d8fc112ed118e10f852d12ed10e63608011066a1a942fe85a708722c240ad821f0c6e005a21cc23300f639ec4bb440984b6293c183439b80a2005401a817502f61a42021ce7121a2010c767404580220e6c02284cd09fe3f4c20486670d4901161cd84eb1d36011415a442d88c648244ad44278b5a1a92204c4ef0cda168c2af43cf802221ea011c40d0046481425c84b705f621aa1b6c80b0a4906162498155038e061213ac08f140906b6275842c808b14d43fe4043808a010c0d64217846614aa0fec18101b907be36187808127169c049402b8056139437f40e5855e0ac418285d2811316b42ce85bf043e12e404481fd04aa07bc0d48437087203920fec555015a301c41441ef80f207bc414905110f907be2498467203620ba044c4271dba124c82d408785be46ec699405b81d6071410f80e900b61a8c1e78253010e341442481ef02a20554266873b12c23f4c1ec81fc810f1a8c02d82e5079e25b410f82db0bee25842a58fcf225d016e02d8d330c021a8c12983cf011203a40e282db01be206410b8503010d085e0e2821f125a41dc0d0815323ae01fc45f8cd10471021e07480890d460f3c129805b12f6037c0e2821f098a13347e982391f060db41c981af03fa0b247bd405b810e02243518253079e087c02d80110a3a0b6c72e82170a421eac719840c842f0b6c3168562810f1a8c1e7821f1f9e016e0e280e90d46094c044821f0472016c3b781531f3239f202dc0e90d4608e416d825304ea004428e83cf0112071410b808702a639f402d84c70c0217a2043c1c501d202243518253002208e472e8841125a3c6c62d84c50726021c0fe83b121f9016e12981a102a642bc20482d50ee2062c25b805a842f36fc69c82a924860454164903500fe1d7c26389c11ca622a442741fd834e07f42c0408985b6342407481c50d460f3c2fb85cd24e209bc0d48089099213a4276912f042e25ec45f87e31e3e28fc2038f571fda254210bc2db01d21a8c2fb808909d244bc1e785cd09da13ac300825323ca08e481a8f1f1fb63e3487e408985b61a8c1e785f7043e071400880e90b9a49c409781a9034209bc10b865324fa3f4c66890cd1da223bc29a87fd011219fc45f421785b6004407486a30bee44bc1e785cd24e2094c6848eb904723fe410b897b1e3e398420387959eae1f8c222c453088a269210bd271025e1804137827523ca0a8c62d9035042e0ad427e85010fde3f6c20645cd843e0b6c8e685cd225d17de16d8c5c8b9b087c7cd88ab0a9648e449745c793320bf45ae42eb84ae))) (q (q (ReplayFast.packedGroup 6 0x1f8207bce651dc2005a035ce6500d6005c281804f1e82043c07b81a90336075412a91010472210c4a3422b9ffa142209fc285009e3d04127813f0a0607cc1648e651c5104fe28181d5027e11aa110cecb101508462d2896f12390416082906081ff0ac415780ff057e0a0a0f2ce191c3e0ee4658418fa09a0c42050c0a1086a3a0a0bfc9550a962562098c43f087604c420e417588ca11b410d843a82e330e43a58845218a1e8c0c78d4c82af09941088262825319b4352411d82aa06ba068c011023a18a40688394823b00442d084fa822719a433786a481a3155c56040cd8a9a2182052c20d04c9022627b836880930224203804881130224052821f08c203a427e910113ca4192052d103011303a404483f9043e13f48808d4f0ad614446cf8f8d043e2e544c4881f16a1012602480038476000a034ca6700d2296a044c21f04a6277a024c21f13bd00de8d685bb2031007e36080890b560df40f285ab023a02248ef8fe306fa186c2d5811d006e167412a8089003e1b0400880d1080a298408980491cee0ec419a80a510860c1c882830104f23fa2024ca6110ca186c008800b002a033420188b51cd60122089cfe30c363d0c1c5812c81a300dc12a821f081a044c0688ea0822716ac00f8fe3043e01b41d8811d011244144538ae281a312547ec901a806f16ac08980d10112087c2aa87c9003e1b0473b840d002e29840558037006a0ec409485b70c3621943f891ad22d240642379266827b154486f41298d8234b47be827b10ce107c571411381a2087c07c40d1843e02b43e48e770e2e10142d5801f043e3d741d889ca81130df404480350722022406e85a7054a0eb40c0811302ea16ac77082db003e1b041d891911efa40ec5fe88c308ea0982044c0890b5609547708305003e1b0410f80110b3a04a408e85e50c3638941d880d103da002c00984952036418c5fe87f081a3007c71283b10d8200441f080d08253169c2d581291eba28a2094c089055e167436088770466169c2d582551dc20c1400f821f00223894094901b20b607b414187912516259c1f0813d093e17fc0cc84bb025b0ec43f84129811208cc2d581291efa3caa094ce2501120abc2ce85a70b5609547708305003e1b04008881d002a07b44b383b101a32d4c5d68b35067a4412044c5ab043e02b404484050e2e272c7ae8ee1003e0ec2044c6c10b4e087c3e48ee1003e103407c8a6104b602ac71380cf006e0ec451480110112189c65c888f05ed022677082a10e9e419441c8b1280f718046dd40678b5618c2021caef220d007e2d586c1043e007c033830b008601ec01a85a70022189c318811d054a1e2c4f6817b02ea3f6417d80f9081a0ffc3e387ed02e2210c8028f8508e61022033c0110bfa019a03dc0111e32389478b84c50c4e019e15a839b2035013640e82ae80930c04183401f803e005436085ab00920ad431340499eba007c00c8e6f043e15544fe897705b6012482d800f0f8e055c2d385ab2192095400a82a1009a16ac73786c1043e101412480d111422202026ce6f220a437c2068c1b07fe492c32d8881025a44145a387b91d5d012610f80151cde155436080110b5627f44bb83071a5a05fc91691df0755007e2d580110092019c421804d003e3d743608c21056a1a941858627023a477c1d583a9080a087c737811d0b4e08ac15d8dc71b263ccc09c8e0514c616e45894067809201347ae86c1043e02b415a862713fa019c08e833506b6325a00fc21f0d1e004403d801f014a1b0461082b50d4a088431386310c8a193c8ef8829060e1d2c1d5404d8b561b0402482b51eba087c00886270c6243ec1508e6f060a39040268405074e09240449221034204a432382b7139504a610b812884932ff444d80ad033208cc094c32d056e04a2026c0490d820ad431883051c8239bc31385e50b4e308487d86a50022103416e839f0ad212641af404980a2087c80d804d11021b042d380491eba25dc1248bfd026a0c143e48011011603e42068e9d07460b74157881d02a63ecc285848709e90b764bb862305ba1fc2124c21f0d82169c028804d0092406c3e4888112ee2ff409a82490c360c2c23342498d82087c07c83071a5a0954124435fa496306a19ac25d22090c562ce86a4861714ec37442dd9fc6087c03382b78fd22c1a15ac6950bfe2572124c6010022216428d880f1b720eac00a88e88447338c1dd8ce8843b3f7462e421982be06ba0ecc5e10bb60d7c60941698216040e1a68d12807b0a8401e831081872ce452540c1992232740b48c58807b0a8406085bd0bc2186c0619193043e00f422e40c1854216f42f0861b01860c1c15e8253008e046c35d91931dc207644598233056a00ec08187670c8a11dc28280c08207006413c822481871aec0ec8103057a096c03b80c3101a094432290a90439040e13f810300320c2a102ce250471075e8d8801682ff0474300883482ef13ac405852280cb1b44750402f808e16f401784c70bce13cc0328e15050212b400c817702b6088c1ec855513ca24ac70b8a6282ef00bc2f38047062101960a98f93005e179c02385bd062a1c5c0ad89b104ca096c12389771a12333c13f402f808e1c5c2de81770d7a00bc0bf8c310bde01947c98271164a056c3cb8b2d14ca385c7d7801680cb011c2de81771862019414186bd1d32) (ReplayFast.packedGroup 6 0x2fbc35d90a5039a101c5ee80bd0ae200a41b2823b135611ec2488bed02960f1c3ac84a9168604940938b2103a62f92081cba916ee034c50d8af90236310c08140d393561c5c2298bee803b26ac48782fd0052045450d801d17de034c04887c11f0229d45fb8097812e065a00ec1151436243c02e82fd037e1c5c5fb86ad06ee1ccc371801d01a90456014890f011e063200ec90f082e0ce45ee82fd037e286c38b8bf70d5a0ddc39786ef038e022c02e801100521ebc5f6841b067a0d3c5a18af91e26054c00e8109022a1a242109298883706fc35683770e661ca424186391eca0f947f09260882f243c1e1c08f00510ce602e81bf1cad063617e890f037e034c0c686e10e62335c1b785d706ee2fdc19d834d17ea1a9c5a18af90bc619145c383bb07310636487805d01a9034e02e82fd17de3cb474640c196ee0bf44d540ab8b5602ac47980df12fa01245a9845316ea101c29386c312fa11345b885ff02620ce435240ab92fa2d4c06985ab082a402c014805f1dc2030406a8cf1011602444fa8a4b034a3f3c3de8ca1195602ac01181728183402c01485ab16ee3b8428886df0db61b8c3a4876d0f3616343de854f0e2e292c4fa80c108f612445b9814b031a12d422f83dd0786113422b839716e22de420b91ac831b1a04342859081831c5c4fa86bf0a8e00a425d80ab033208cc06e8cff0b1203045958b7307ba0f9c3874129831a04a206dc56501b602b21ddc3bb131d102604c811a8777087c51583238006096a164c4a320e10b0612f92591109097e12f91010a06084c132425f8d760044191825f059214e441685370bfe0b0420842c980220c8c12f862d0cce0b22191c5590aba082a190c0a5140d065e02381a5243102962d580470d76169c05286268223069c01440a5808e0e5204ac11b10da344202cc0a503d100a65b0802914c6096c11d81cd121206fc02c899b012a283c87c927b1cf1025602c85f9171e00a412d823b039a242403082650e2e2f34356886f080a2efa02cc2fd133500a65b0899b05fa06ec5c780631106221c04a80d9039a09544848bc90a2e1adc92b8341107a0804147873f22e201643958bbf03b600a4342856b032602d439081e90406083459d8321077604441914095971e2f2c4cd844d178617fc5b082fd0376018c2018bc9043e242405c83c924c221440cb8bcd1632076c2ad81dd0129100e28b870a87ff20e40318061118101162d0804481f3105407c842687f306d424085ae87e317ec26b84c9099e18a418b859511450f8e773801687c3223444543d3851229ba1ccc677011a19e2077c2ff0a2a0e641bb868701dd0eb626484d3099e3f3422141dd8f52191426d8575139906065fd8bbc82f70c3c62e4093812634ca055cb0307a5027647583ac813303a40c0809d013248fc188830f07c226c204cc09d013200440c0817b006a02ac20a84bb06220c3c346876509860c0204ec01f03023f6420a4099813a02640c083e303ba43921f1c0991fb2007c20a43e1802205ec61c813300f2166a1e9cc4f156a32d21ddc0b30326388412843b98d9e08e21d6cadb067a2b221c2d0c5055d0d2e1a6834b13910b2635d82c886830bf41c24279868209e21d4c64d10d10e9e0d086e686bf17f4317420185fa08020a7c1a1029d021629d8084820304041af43a381b600ba1d0c21f07e10e362ac838c873f106c132439b908e18321c5d131162d0e160dd89e682a313ac1e9414f82a2053a1c0c2db0be90dee4b28f1a86db1c247d34369802217421afc437183e45aa1a2cfcb22390cd688d8996836f0d740db848d0a9a28043428ec0816f054c13887b280b3016405b8fd6855b0ab450742f7941e046c17b430b8d5e351a156c11b05590bee02e87d085ef202468842eba016041a011c3f70045020604081d104710b762db84c0859317843e742b58af215d42bb8f4921290ab64048d12855718b476d9193081a0ec441b86c310250a4e86d86bb0bc61a5427f8572851b180425242899222331a088c0f1051a044213dc5e70d3109e60a48fbc84930ac444b862d0525088e2db91fa80a7014c23c41298cce04a2071c58d1d1e33c2049d27105bd0236124809302b6088c008889d0aba156404686731f76038c45b863d023609ea0b6c11b20ba3442049c24902b602341118011113a15742ac85a70ce610544298fbb01c605b40498bab112e170c86282a908e10926111808d0ce618b413c824913c202b450e8ce114ba282c1a88b5a849319cc11185a7011a432c203824884f70a24571424984920d1213cc673044618b421242498e2e2f8452b422f82362d1468842238ce219ac40584ca811b19c4335822f011a13a41b6408d811a08bc0718f3f1bbd038e33586730ce214142b980e30ab619c433584510bba0ff421940e38c063eea046c6710cd6092438b8f3f1bbe169c28280171bbe038c75e8223080e0232124d0e5045f0924338866b09d2202c11742618f72208a117c0110ce608bc65e8878849319cc316422f8ce608bc31641d58aca1804448850e827f1b0c2a94045808a481c2ed8cd081f703ec175406b809e01ac8c040f7918226ac4be874d134501ae164813303aa03dc035813f1cca0ab44a78af3089e2bea0eac0f700d6013c732850303e60b3c1648fdb0556140c02781f3026604fc84740f789d603dc0278f4104aa)) (q (ReplayFast.packedGroup 6 0x1d8c683889b126638ca082c4070329008610f80210a4e0084004800301d608747dd40218042002468380c99c6618040548fda8043002407480c905d6002600181c9080e0084004810500921ffc08a8307101e30e44e98329043504560e480211136087c08284ab001217fc203813100921ffc0ba8ee912ea0e12082c02100120fbc08280eb056d041601080090bfe072444d86c30776000c074840701d6087c08a84b1112a04143a582bb235a48841838023034243ec1528f1b1b3e3dc488241058bfe0eec2168171064a0c1c87d82a51b3e44147b88105030504560018021001217fc0e4889b077603a420380eb043e144402484ab0ffe04c40eb8175240a3ba45ea89791316265449e89910d6e02f41e381148013087c203800300421b0c0048401039206b20cac1c9043e2ea40f081cc80130724010889b0d860eec16d80e9080e03ac10f81cd005203040f080090092402c3ff91a7240a067a004c19507620e3c90b8391098e079400683d7001216120cac813032a410c23682cd093d07864c68b9b16a606ec934877d0e662eb43ad884b1b322e920ebc21f13362a545a88b950ade207a0d6c0df115d0086188830f0006008414f84488043000c188830f00420a84224402181d60eec01083108353469c0d681ee80d701ac1694101891e0d1201fc101007d0636770850882ff16ac7cc40e781ce338c1de8c4881cf21cc07387db10e5039e0738e2e82ef2f9c66341519fda417a018c0310fb239ca097c17f1335049663280fb98aa0a6463a40c98afa331a054d2010b56003a04dc11b07c101162518316806f301c08d400f81520044007826301d6026c30f84eb10be148c0bb8f990a0200dc32180451a0e464c1d7805b01f5011630f81770136003c1318011015213ac42f85231f3200dc280804501d618644ba80c9232604bc23480e9024904be85287f1235a108c415887e806f140407586190c3e25d411081510bc6429401b900b05be04ae28487f08153187c275852302ee191405491de819325d480585088153187c0bb84eb0a461404007826301d6026c054897501920e841198327054e3c5c7bd8125033e258428441259a0e385c5c740c9801e098c05480e9008a08e2054c97503ad026e4ba861920e6003c30f84eb1dc2217c3f0852302ee3e64255801704de0b5c28081a1025e04ac054818d0bc609c4151865104c6026c78d803b051a03244ba804508824814092825717aa17620c6c97509d61f84291826f0c3e05dc28f864523bd04961f08615133502a630c897509d61f8416b812b025e09bc77080170c3e05dc839800f0152147c19382631e7e0492054cf1712ea3b8400b861f02ee003c9328e55001a3cfc7ba836a801f18644ba84eb001e02a477087e1002e14c413782d7035209441cf820f041a12943b8900b007502a603b824f1131003e4ba8ee109d614c43f0800f00b21042007c9751dc213ac29185010a6212ac3f0861f03c2147c14185e3001e088472a80a9031a341a054c975015107864ba8ee109d614c43f081e101530ffc05441e189d6148c280861f12ea341c1c082a70bc63c5c110818d875e03ec603841482d71bec14e4125813608e208ac56d1d463ce2087c2cb054d040e7c887a8815300a40228c8f2016320c1f383dd1916321c80580a901cf008c28440a9a016320c2758023190a02a464785ab0fc231dc0738c4900561ce43658e7f0fba10c451d8c8881cf16ac27586f900fa300c90684b70ffa2052054c59f0f09012e05485ab020602a402581a51e82002c6a240a9809613a433e8115098e06941bf82af1cca16ac0548253048e08e401a8125125102a67a0909b06d5012e2748115098e012c0548f41002616ac112836a8097132408a84e90a06012c33e816b050222fc00a810f01ce08e20b5c4e9072a10f412a8102815313a4129867d034a02a4092c4b9039502a673284e9048e08e408a8503009606940548079035e41c40af8643031d02a6274800f003200547a0810f04a602a411c41158a06191427484c7139a3bc429341038a4e03fe12982c0809b013418440d3855e03fc1398079043101ae03582d4812f05ac069809704c9034e0818b4116ea24345f981e10e661b8c4d48201031a2dd4486810316822fcc0f0872b0e4218ec757816b037e0074758826701a604542e582af01320aa208ac1150c2d034e0818b4117e63abc5ba890d03c21cac3908eb104ce063439786ef02d60074148810901a626a471a84f1163e2714092929881a72d040f0872d0f0e11ec069429196ea24340f0872b0e423ac4133872d0f0e18ec00e818b08f6209c76c418d935206345ba890d003a04241a0418d95ee2dd4486810316822fcc757801d03c21cac39087330dc618ec689818d05223ac4100c1931f45063608a865e82d700744868b75143205ac57b89a902160d020b5ca1902062d045ba801d121a47d40b58bf30e661bdc3b9802882d72dd400e81031682243450c91f50e661bdc0a48b6d0d76178c0148fe508f64a8c89041158a9600a2081cba7003a2dd435b890d037e05ac41e80d917b601640ed82011351034e86c8028803b2ddc00e80c1935640b40148ba901a62fdc0608b770f822fbc0e489ab03761ab41bb844d17ca1cac38881cd0d86101c5ee90a51aae05c459040d393562ddc0dd8ba901a6286c0818453205a) (ReplayFast.packedGroup 6 0x42ac187403f81d6005c013802507e20a4c01f40718aba4272024c02101d222a201fd1db004b00fc12980490012000c10f80710d6a01d40128b4f00fe15ec3dc87310f12020422a80ef1a920c2c32a89448103000c462407f8d6a000c5a787e7073a1de43c4807f01461154548856f0b9e2daa03fcb8b06162a4a012c0750092002404087e7001201240388075007e02040018b4f0d6a089c01080eb073a1de43c480a310ae0c0c47b8b8b004a01fc2c740a392760c2c4c2408185fe0bf42c5878d1ebd01d6024800900ea020417e80a3128a3d5448b40a380ea020417e80710012000c5a780490ade266c48f85cf0e8e145c2e3408180ea00240018b4f00e2012401080eb039a15bc04080a30b9e2ca450780251335028e4c384530b8d02060e6807505b601c4024803f044e002400180eb010225b4300815d04e247944fb843d09362702040c003169e1f9c03fc56f0b9e0c4c35a839d0e8e1dd40fc87110eda091476982410326080c36986cd1e6a2d92012cfc50eee1e1c379848d06920bb429e863b0baa3bf476c85490116009413640758012000c5a78071009201d421c87e70806073203ac04900e21ad40048003169e0e743bc87890f7201fc03a8b5c80ff29140e640758d6a000c5a7839d0ef21e243dc8075151615bc2e78c4480eb2914229893a80e3087c00e40498012000c075821f009201c44fc8b8513022d9c5ab854b091e145c03180751f9e1284659407593022d5c0318b8513f22d9c24786a080e300fc129800300e201244dc8009169e0bf45588403177101c6024800900062d3c01f807100ea0bf4492899b06aa040203ac00310420dc42b7851704a62a6a038c0490012000c5a7803f0a96266c17e8b930806094c5504049843e01c201fc21f009200fc038c00317dd012601f80090006200c5a780eb043e159453d804913020b1c5ab806301d2314a024c6b706ea447439886850f1242c4038403f983201fc0048003043e2d3c02481b706ba3f1424680750eee1a0c597870d007e2da473682310d622e02024c003169e087c02489fb0a9a283c37887790f1242c44f8404986a601247af407f8012272403f8a5112720bf43dc848b14d501fe00489c91f8a1dfc39a8cd7149227247e287790f12087c03485290a9642c4205407585da3f143bb86f3091a3ad4116872680e32e4c52c8bb90c0a0332024c489141d00fe10f854080130c8c0e280210146002475c8f1b02aa00a401f83bb0102367a01fc009000601d2016cf7b0c2900260518009005a071467d847b00b601fa016c21f0012069429380a90092028c1298003005a38d423d8071206a21fc01f925905b601fe001821f015603040e6812308064302038c21f001206947cc80a324fa08e202ac003093100b610f8f9901d600840518243038a094c1bd807f029e44041b5400980120a7c152802101d6039c11a84dd0022028c12180df038a094c1138161000604143d1830f1efa0c947938055206a0ba403882b71b3e00b477b4105804203ac00182b70fe103961778028801300240758021000603940758c5c801303ac0044055883204d402a40e781d60084051825300060ee462e821d01cb465409640c59c2e309205ec36b206a367a03ac15b0de900b61c49106804f000c8724021a32600b401080eb00ea0c1c8058f7d2076063c16d8003018a02f461c84a12026333483f82bd232e46540138d82817b000c61280bd17d10316001802100ea402c0168f7d2076063c07490130a6501d6016802120163df41dd82db000601d45eb8675168e11ec130407580420b6c0018075184a2d1c5f487c1104502f60018b470f82087c5a78a1501ce123c1aa8345017901d60168021060a03ac8058003020a01d48b484a11c82333483f4075820a03b40168021060a402c7be903b01d6000c20680c5043e06840839013086e1fbc3498ccd20fe01d41d6928f06660392083d1ad05760fdc7a9849c820b03a408280ed0042402c0168f7d01d23c9c18292212026433a082d0131d71039e001821f0a964a1c05ecbf1176900b601083bb201603ac8c98311202600b203ad07f04a61cea010c0eb201607d400182eb13620026129821c80070c8c0048003004225844558e330012258410f80bc8043000c07382df043e01d425580eb080e0024293900b035200840e4889b052624cc4b681730a960b92073c21f00ea002405ec0c90a4d01d600180210012101c075807507620cac155879680eb000c0108009080e01d4391879680eb00240834003800603ac07480090042003c20380bd07820edc03a8de8817b32341da8c8500eb414c62e400fa016039a001c0210012000c20380eb043e266c03a8b6916be018c28b8c8d0a4e06a40078c8503de2d8a03ac1bb00ea2a8c5e0844d179e02f438987110eb61cac1fa8287072e2f64175818c817b3b4c6ab81db1a122c6a03ac1bb24d21cc43c484031e3a2a72010c009000603a420380eb043e00844cd8a95171a2d445ca80bd0376041411381d721fa495c28885131dca1cbc399872b106e0bac377875b0e222e4479c8ed30ea6049c0ed81fb00ea36b46d981370286058c1c4410581d200240018021152a101c5c68571020a087c5ca8b5114a620ec38b8a0f1a2e1cac3888753040643f41444105843e2e545a8899b037643f441040218042002408281c9043e)))) (q (q (q (ReplayFast.packedGroup 6 0x113c68488fe8043000c35984050c1e1d8c0108fd70b721acc30787631fae000c0ef8091242606fc14385a70b5609547eb9171131603bc49e40218e2e1014010825501cd049e0018903132645c405c8a9b02470954607412184aa2962079ca0919e22e4a02ac0670c1e1d8c080800303620a1c39986e300aa240c4c98a0900ba39e41e480f314b1041e72b8b8c81df1cac38887330eb63b4c7bf81fb078a16146fa40eb809201744c54055880a019c3078763000606c414387330dc6303c61b82550422048402a80eb011e16e2033c1010006019c48280c91205019e083810101de019c5db40ef81de101438b80c9021b1d8c08640ef837e041c08081230ec62edc505840501de04342ce86e109b61cc459b833b06dd048e0838066824322f422788fe822b262c7b08930821b000c4828bbd1dde332c5cf41078c02182c7dd4101820e12cc5d881010fe1041e25990e50c02041c16d8066820f000c35c80ed0f8212cc2fc410597360ffc43740ed81da241a080c0a50b5617fc3d686310b3a0b6c43287b90c86227a079c255153503be5058b9700922e7a076c9990b8e01744378ba1080a306a075c02101ad03a647c88d70aa2241a016c11b0059039e10f84051395037e0548836819b000c20a40c580061042060c0030426028e0018e4a813b26cc158408981123cfc6c340899f5e319404483c120163612044d19301463604809900b1b0a14446c485b11f5e3194689809d01e602246be40a38146404c68940a3a326362408480c11eba360c0c58c51014503063498d7f1eba332405ec3e50051028e2a385cb0caa19f450f409d9b1236147d78c651a2609240fd84df1a763aac6ad4093800616e2037c09900dd02161238262810304ec689405b904611143f840578472096a02ac6b3252a21bc05c8a9680a31f445cb4049811e3e7201fc6bf073100f60da8e06804b15fc7c886bf04f619f2011c0110cce19b44058386804302e405d8a96801f006400680a7041e0992004c263000703b406f803f007a05540d7832300120124183813304a60e9c00780a901d20094010800301d6437c77b80511b3e0fac1f68d8f00461fc2028c0ed01be00fc01e8155035e012400483070266000c6124049807e003c054832304a603a40128021000603ac02d821d02ee15f4612403d80920c8c129803d001e02a4075821c807b012400780a9004203ac05183b10646465400780e9007a009400480210006477c1d583a500a20fdc04980c48093002401f80ed01d200f4001804900aa126467d82951b050156024803d00061f5a024c32300120c44007861b0c4200fc012805508f6012470780852351015616d800f0b960c8c12980090006087c02a87b90102015c57f89b50e7a2ffa02bc7b90a9602744a08953069e015a04ed26903761cb441087870d0a498a040c32304a600f4001821f180a2ac44dc856f10622ee202ac03d000601545c2898708a62d7202ac03f001e172c191825301da03a401e80090006087c02a8b8113062e0c31c810d037a0e743bb87870cc2027424c8cfa80ab152c35480bd00aa2a3c0408b7e80ab06f402a40bd8d5225fc49d80818c7215bc761865c80ab2674355402da0ba344a007c0bd01da037c191825301020e9c0048307232a30e40758021001e0ec402a871b004a0c4481d80e9007a000c10f845d0182097401687d48183201c81a887e817b0094075800901020c4419183070c02003c12980ed01be03a401e8021043e03040d782d910c602f488240c18012009419180e904a60204183800f01d600841888f7d007a087c0d082bf220a0cc405ec0bd0529020600780032195003e19182530012087c2938081001e0b6c16f83810c0210f2007c08106460024129802101d6003c3d18307018235ac1de8c628183002419182530102003c3d18307043e144401e80031c520d84574928915ce2b345758a830cb63052007c0a30006020410f83230a4e002412980e9004203ac612800f060e18746dc8f508147000c3f84081843e0c8c255800900aa03b406f80e9004a008400180eb1e7a22fc43181af02660afc2b0812b01da0c8c004805501d2009410f84ab01be22fc4318f3d035e04cc001879480ab00fc07680e9058a1b5c01e8054807f00240a8803d06b6002408d803d0006344c66680c0807b002401f83110646094c01f80810c361aec1918025007a028c33d8645206a1172051c7e5022500f604080470012046c01f803d05b6000c066847b01ce028c689849b0f6e1762073c1210f722d12066c081008e002435d8025004219ec32280e905de176415640c182421cdc5a2403f80120304699832302b600240018027045e03343dc847b007d033600482f681830204191815b0012000c07580e901da094c0548b4d02361aec30085ff05be216c6888027045e1ee450a8167026d02060408025000635b475640a3804a0084074896a81030c8c012800902b6065c188402782360484688402380460ec2012c027004a0eec0048003043e41548654027804a03a41dd80270ca60024001821f0102075449b834707a502061dd85590aba01fe008820a804b0eec01380250d76087c27480a909a23e6434e4025843e3f3a004c0250012178c013403f804203a44394009807e0eec01280090006087c03f85670a4d01fe01f83bb004a0e543d6802680eb) (ReplayFast.packedGroup 6 0x3a4c75388b5099a3ea4300801100f1011624886bf010a011403e8462810b1c5c82784910d7e2e1c8388b59102e1904749802d209e388c042884d15f6115c4a74045804a00b6026802d008a19a42f085db10ca04c406240458e2e01048278e230d7e21748388817033e213463289dd15a500b638b80411eba04d435f802d10ba07bc022862b0c5a180416f822a808b1c5c042402d8cd21c5c0208f5d026a1afc026835f12be00b406280118bb61784008804506da09a41d8402d8e2e14ac026802d018a11c400883a880f30b840b6406d84ba00b2032c24f001100be2f180259f76009438b9067005d009601780790d7e04d415085e3054a0094334823d00ca112c4334025805e177c1dd80790d7e14ac10b804d004a19ec26682a10bc601b40044079805e14ac0e2904f0542178c2ef85e7009a00240e59047026604b412681e700f2053c792815f03920e320e5c02f0bc60c3a0e4c3cd01c1071601782a1038900be01781c5035a413c2de827f0a5608cc3668d930e950716322832f1c86085a017c04d005e00220d8cb450fbe344a042c471005900be183802f209e1d9c099827d2442359c0d8402f8776011c017827c80230044164400380060212036c01100d903b600180ec80df000c037400f8006003a012c011004901160088044812f000c04b405980060162094c011025102560018094837b000c12f41bb80060c820dbc011103506d600183e281ef000c07b41578006055a0d8c01103b106b600183a2805f000c01741ab8022210a0d4c01109d906960018760833f000c1ff419d80221ec20ccc0030361065e0088c5a832b000c345418f8022336a0c6c00309c5061e00185988307000c14b417b80060e7a0bbc011060105d6008834282e7004411440fd800603f20b7c0110d91059e001831882c7000c1d9415d80063bba0adc003118d05460088e86829f000c4384147802218220a2c00310d9050e0018f4e8277004426c41378022135209ac003203504c600883f281630044058412d8006072a095c0031181049e00188e48247000c4714121800622e208ec00311a9043600188dc820f000c4694105800623b2081c00311a1040600188d881f3000c47840f58006235a079c003121503be00188ca81d7000c48940e9800623ca073c00311750386001841280971f84054804a81bf47245fc40db81be07ba06ac00301b502b60018264814b08e42a18f7a80f71b0400b86311db6095403d409182262294177404d8b56087c04880ad088e1674056823301aa024425c85a7080a007c052821f203639dc35e8255116212447538f5d20b603847c3806512ee01345ac82a11df2437c88280430bb10136322866901a60132032c06503da19a469c40e1862225da06ac0a5043e406c052809109360354056821f0d7a169c119801f081a39dc00886430c6a03e42f3897705160c3a06ac6bd003e087c73b80d501c2190c7ae80f912ee0c34305895d0761038600f80e101ce0bc484540e795f60bfc84540e1815a087c00f8255012211ec04580e115f6422c3dc86b30339038610f808b014a035400f80ad012211ec12a908b0f7203844e888cd144601844ec40e18f7223d41a6836f0e661bdc74b816f0296245206ac0a5043e406c73b80ad04aa008400f81ed02f502b60fb80a5803e1092048c091014a103c07040a5843e406c0488e7712ed02462d3867d043e16ac04880ad0082095405285e70542389406a840501ce00844e983b081cf007c18740d58b4e19f4052821f0122416c72386430d7a1f1415082850b5602b41198255044e010480d801f02063a4c2e480f51a9607b488640a5803e0c42048c5a70cfa087c8788091013249041d18717003e391c32186bd0b6e3e4418782d913fa3eda048c5a70cfa391c32281030f76087c1d1801f0022096c036c311061e3b1c40d405588ae2bea028c1c702aa124c028842b030d01460c4818724760c7423f402196a6000c080802105b601540d880511206264c504805d01e61b84398836f06ee0d34325830515cd014600180550362008416d840500ce014403680910dc21cc41b7828704ba0c140864091800602442718e57140502460758cf080a3019c202800300aa06c401082db00a218041828091014a0dbc39986e301aa03ac2dc40d599e2041a052c5a703ba11c2048c0030362169c2718a0313ae395c370873106de077412c405180ce101402a802105b6000c0288a0b09c606aa028c02105b6101403380510b4e1624048848513222e7417d8bb280a3000c2dc805117190246010831100ce000c02a81b105b602440b5833b1669024636285a71dbe3e2c0cc81711f75019e00188fc80ab040402a8b93020201540018903132601740a3802105b602441888ae7014a2ee493080671fd5024608080550006240c4c9805d028e008416d8305176e0a1c94a80678e6602e43718a9b01aa0244090405580420b6c033805480db000c2dc8b8d19962e62033c71700ce1ab45d64067880a000c08240558042000c38b89070d5a0b6c45e81bb06ee1cac38887330eb6101447d88f9038e01b42d385ab00aa237c7698d9903b605144804055920e23e416d85a704aa235c074866521be2404161824d02390086080800300ce183c359876300aa049c2028021117a23ec0dd828701ce048c46f40e78e561c440018ed303b6)) (q (ReplayFast.packedGroup 6 0x1f6730807c80ff007c2d389e51cc23b841138cf903a2193c2029137202a169c2d586d901aa01fc03a88650bfe49ac04387d5027a0132043cee1053501fe7708c5c80fb493c00fcee10b56007a026cb5d17721ae4076402781321d44013401f9eba007c4bb830f00420ec40268c9700fa1014872407d86220c3c206807d0d8a0a7c138809f038e46bc91f8171059901f66a68d5080ef414c849825080e73b84631406b87ca01ca02fc239015901564208196809729fc1fd91a5035d012605f8580807b012c566803d15b6145c4a48123159a017c01e800f08a62b645678049007a2b6c091800f15be152c36180e3180e275201ec055007a2b3202ac123129206e43628acd00be10142ce85ab15a22b3c2268e5715aa1b6c36e876d0de6012c00784b101b617fc56f85b710ca01544ea808f0322123c8f8864f157d01563628c0722ca17c2025c94900aa2b32024cacf15b62b7c091894900922a0405c87550f0501265678adb15be152c0258049159e2b6c56f854b002a02b403581d10116048c4a48acd00be2b3c7708517034e402c654406b95b607a4025808b0fe9012e091894903723e545664049959e048c56d8ad715a230fc3ab879300922af456f404982462b5c56d8acf15a230fc3ab87750f4e2b643ae86e50e2e01244ea403d95b2114c4a4402d90e600a2013c11f02ed003e008800f01a202b407f8008801f067c01683bb004e3b8400888850cfa224c0dd863f0c8205cc00490711efa02b4025800f007a08cc632920d034e1762023c19f18c900fe0498c64807b07a4062402d804e004401681bb013900b6013801107760c1444288930c7e27fc72a8f7c804f009c00881bb0d7605b2013c01110a601fc33e88850c82009c770863f20e23df40b9900b015a0024025800f241a067c08840279d2600b2011c809141d00462f085e3008e1aec01e806b007e004404389f50fbe0d5c09d80c28023008c23d8011007a1aec01f85e310ca203402382df045e1cdc01340238bc600f4011807c802301dc2f1803d007e008c2f086bb10ca20340358047010e0b9c01480911c4a00448694091812a35946708faf011e026c4904087839a04ec1a54077807a1aec01f8865101a178c02382df045d00fe2f085db026200fc01e86bb2266176c2f08077010e007406c8047012202f406b8b4f012e061c35a8f6b0cc5035e05e80910bb6178403b8087003a036409880ef01d22dbc0d980b90216035c36a86db0292052c3ab8b2b16e63ca424881c2821703bc07483c3017903be04885e3008e03bc08d81451a2503be05e80910bb61784043801d1e62063c39940bd8122176c2f08087003a04c402380ef13ea284c0b381bf0d6e0dd48f087330eb602f479440918bb61784043801d026201ac023809101de27d4509802903c60bcc49040918bb6178403b8087003a0364098803f00d60d340748b6f0216024404b410b81d21624014814116e501ae01e85db0bc2178c02386bb13b6049c569806b06a20cec51b8ac5027604c4043803f15e2007433d847b021616240148af502833134024413b901a1a941b382150275042e57b812700ee021c06c801d01230704331406b8bc6011c4ed806b00522b4c00e8f310e661b8c4a7812719e2017c571406b8bc6253c023811b024e276c01e85db0bc2013404388650052103c0a0403d8bc6011c322864300d6276c0938ac515a6042c57b8091003a1adc01e87330dee0ae419d81491fca00a2085c5e300d62b4c02389db0c8a2b1419d864315ea049c2408d5c80d719142f1804700d607343ef406b808e01ac08587250c8605a4074912313ea063e37d802882d3011c03587210e56042c5a782f106dd042e03587210e5619142f18047012206640b4801d039a3cba035c5e10162190432186450cd218cc2f180470d7601ac0ea811b02d20734689810b03960c7c1338091036212ec0cd815f031d06c684389628123178435d809080d719142f1804700d605a608d81b080d7178c023811b1bfe12cc2f080b10c86191431986950d761ae40e68d1300d6042c16d81cb063e0dcc13387330ef6075c1fc8169134d075e2f080b1008e28544f187b51a9901ae08d8d1302160c7c0e5806b217e258a085c973021627a2035c26705a601ac0f585528123013433386970d2a1014014838f012107565ba8a19023605a44d441cd866e0d344f441cb84f23efc50b403d93b600f456241c9877e0212024c1b3009107161dd8588811b0eec04641bd8b4e3f4a0b7c227134105b60998eac827f164c0b740d58b5a0c52060c54b130502fe1e081a6814708d40f4407f8b4e0eec0de403f8b4e031200ac133002a008c2d383bb007e0d647ed403fa0b2005601183bb0c5a005471480bf15f5008e2d380ad1e7e00fc2ac84ef0776008c03f81330b4e031400a86730cda12ec0cd82d101460b8c6ef83cb01aa21ca051c6670cda13bc1fe83cf073500fe2f680a902660eec27086c305b9005609980a3002a09fc85985c5077617047ed82e30b4e0eec01f8cd0802b030400a80a303e613348c08e8102660aec1dd816d027e17aa0b6c62d1f75028e09983bb02da38cc05182351a061c7a0b6c3bb019241620afc1e70011053e3098a1c81ab169c11b80d48267169c0664085811235ea03ec6bb0cf501e6128800880231c5c7f18041026a1afc03e858909ce) (ReplayFast.packedGroup 6 0x3f340d581bd0471008606581ab119d007e01e801d024e00cc00881bf003e2bec03d8a7d06e2026c22b809e803f00cc0088089003e049c3e587310f1242c4571401f85b600cc06482de80271adc02e834122e20a3c63280b502ca0fac19f40118026008c00886bf0922008400f800f0e81008e35f8013002200846158717036a003c01887d903fa404c9008071004a008c0a788751755009602680410cd206a411c8095001205d471340238026004480986bf0922008438b80310e8a07f45c38395008e176445a804901590086009808d001e158a00fcee91fee18fc33b401180520084008801f002600bc02083bb1b3e464c00fc013004600441dd802109721afc38b82af170e41c400f904f032a0afc40e401f80220eec35f86770c822e1c01082af001e004c24884b90e2e011400f823880471c5c0098491002200841dd8b87008a1afc33b863f0c8241c4157800f0332007416d84b9003e08e4045904f103a034c004803f0166033c28880ab0d6e4a440ef80f2803f0c3c8968e3f057e06ba008c021056200842f3838f0042177c2f38013008200443398717009a06a408980291f76182c303801f0f2e085c70b4021804a00840168d1080431c5c82e81450026008c23d800f0172115c6928020805b003c699402192fa253c49081990041009600783108027002402280130b12214c2ac855d009a160c051871d0251004e0538045009a160c08b80a3001e3cfc2ae8559004a1afc0f88e2707b2004c0ce80b101421e5c01640a7804a1afc38b867d0cf6190405385e7036e02ec05e904f01ba0a9c78281e7027d02f600580bb8cfa01140e8823323260392053c0bb03a219f400786bf0cf618fc2f784f3004a011438b823305de029a05dc67d001e1afc33d863f0bde13cc7c88025008a1c5c11c88db1a660f6c17b4025877619f4022800f0176009411c40bb8d7e0eec33e8f91001e091c18882a109760c6c18740b9a0662bea056c27500cd021e0aa8493038e06248d784c3085e04dc04340a785ea0bda04ecbad0a320272052c0eb003a2dec3a68bde80bf08ec004400b8016017a032c00b00c90286005815e8007002c001409f801604ba00ec00b003901660058058813b002c0c04069801601a204dc00b15c1025e00580f6812b002c0ab409180160692047c00b0f7902260058afc810f002c0bd408380161c6203fc00b066901f60058f0a80f7002c8344079801612aa03ac00b212d015e00589ea80ab002c5a5404b801626ea021c00b144d010600587e5008200cc248920903a201e2020c00b0cde19a43688041036e1f942db867302261bf47758011009606b438b80e107a20154153802f00850156901817d00a9012e33786690da201040db804d07a21f942db867302261bf4775804b047204d40a1802f021e07ca026c00b0189012e339866f0cd21b443f285b70082044c37e8eeb0a5627940088a768083002c02080cc808b002c05640438472309a020c0111f521f94089866f0cd21b4425c804b059e3f32004c00b001100fe01f83bb09ea1afc33b87f30016214c35f83bb0cee190474990710cfa1c5c062850714c20af40a182af008900fe1dd87170082437c2c48b590c823a4c02180288067002c0664021869a05aa00fc0b10a8a3c9200cc00b0182261a00bc12d0ff1003686f865719e5002e00685ab0d820df42d3801f0052005c7708d9f2326189c1c8800b111e00ca006cee121ca006400685ab003e169c53b8fbb187205ba00cc4050052005c00f85a70f86367a006cfbb21ca1b141be830f1dc2095400685ab03a630e46c689fd038a301c041400d86fa0c1c18886c10b5634b40088019001a15e4111401986fa16ac1838ee1002e007c2d38021009200a2006c00d06fa0c443608307002e006461c8d8d0b3a028200cc37d06221b042d583071a5a00448ef803f1dc2006420283a500ad00fe1be830706221b042d58db68033005c00f85a71b3e3092006c37d060e096c18886c10b5634b400f85a7047222cc112800d06fa0c4436085ab060e34b40088ee1002e007c2d38e511b3e0a5401f40178b5601347708c5d1dc2013400b825500323b84026807b080a3f744d8404d80ea01342ff8019080a016a026c075009a095436080190aee007c2d380a50d49013603a807d003216ac1fb86c1080a0b6c770807f010e2964529912709121a7c87d804c810f0ec434f8db480fb01fc00c840507ee01f46ed830680fb00642bb80750d82007c2d38255060e0294406407580320fdc202807480ef018c07340578762008200cc01f1cc2169c11c802900fa0b6c02b807f078a01dc07a81010032040c7bf84af0eba041c39a8305023a043427c812080ef01fc03b808714a901de12d80199dc201f4730857900320f5c26684c70a7e01dc0bc838f076100662bc8ee11cc2003400c80a70b56414c1c883b0810f1034362807d1cc201fc1e28021147a12bc5168087011245241ea801310cd022652380bb003e169c0d181c514be1ab48b88114810f103473085ab0af23b8402b801f0306255c0638ef72412032c0b18197030901f6770807c80af015c1be407d80fa005a02bce61010e015c2bc89570a7e035434690090621015e730801f0b4e015a043c07d056a398403f801f0b4e096c7708311060e1b04300838b101a21544529205027231943fb80890ff5))) (q (q (ReplayFast.packedGroup 5 0xe0c0e78cf2800b000400f82390132022c152829f05b60024002860f060a003c7be8e410f320a6c003808518ca36247838d5a800f00bc00a400580120934000801f047200d404c82a5053e0064187806105660da40028013002204b408c40058f9a02146c480051ab5000602b801f000208cc0018ef7220a437c0048095041a083c1258055056e441c01587390e86001c00788c910ca116c03589ef08d2062c1b14007803e0adc77b90df220e00ac39c871507d600ec26e82a1000e01c40204007802a007c15083831dee4414113801302c20e2418780070566411c135833d01bd0156150805480af0004001800d21be015c008803280af00241068015003e000c67982af04663bdc882822705b6015c0c5847b00be183c1829001097a1e943b58069007e018a034cc550dda31b2031c7b908b21b1c5c4405f80322eb202bc015002603f401e830518e21bb4800891a805f03f40ad828f00ad004e07e807d18e1000600a801f00020a8402f84dd056e08e411382db005e067c6398c6118aa319c0788b11003a004c048405f800213cc1024001833e31946398c7118aa31d462f86110cae12f43cf87a50e0a1bac02f852f044e08241038001000e1e3c00a4061a216002202ad193055d0106020830e807b00f40ad834104ad01460408c64809f00243fa804480430084004404b84e205340d0832c8093092c0044043841a0022020c14702ed008e2a58092801b0034882401b8a2a057200cc03f009e0104770803300220024022801500320bf4631830f0092145c04e8c6506aa0cf402180b700a9006600a84b300fe04ac011804b037e266c00d854b124e00641b8404f8a320126770920118e10106770803f1a660c44631403f80c2018c095403d80d2083402b4019808a0054178801f05b61e5c3b18707003239d43a590c500a2439200ccee1240219641d880091e7e3d743fa40158066005400c80f900ba25e200cc06100ed005600e803d16a600740148011002a03a400d8b7a802b03a40558ee1007e006400e8045001227d4014801112fa2dec04781b9216232dc7ca8f0d0f3600541f483df03261ca40438f3516e500fe4e38b788037152c0714019803a3b84020803f0092071c00880290972402c79f9193096200645d6897913e2152c247801a8033145c65b854b003211345be4049807e1b0c770801d0022402c8c9804d07de18b481d83bb0012033c3f59217195e32c428b8082807f3b8400e80ab007d01060558ee1003a404c01fcc9f007b145c5a940318fea0022016c2af003d009628b8c70804726fc00889b68043071c0a987b31f8e02dc10682770d2e00844038251009e) (ReplayFast.packedGroup 4 0x161dd800100063b84054819f0249000e019800507760004900800f00f205fc003804d01321ebc01080030ca21ffa003c3bb000248040038079000a17cc0078ee1001201bc01a87d9008e0da41b14009800a04241dd80012402003c7708015044e002c0218009008d001601983bb000202a40169201000e003c3128013009a071c0108005000610a2009c3bb000202a40169201001e3b8428882db005600bc0098097014a067c0148050805f067c1b18c6480570eec000900b1dc24804312861d002a144416d81db009e47fc032805303fe022c1bf8e831ea21c0c2da90b500ce1cc468d402998e6195c63a4017850a005a004c03d0011007e025801e804f0a1401b40218042007a012c285004d004e02c800880230a14204400d850a0be2003c305003d001606780088007160c00440019dc2000c000800705360adc142800d23260012003c0030002439414282b7002217b480980048007000c00381bb175a007400080290a96361c1a78014801b056481f83930072161c13484c502a20eaa003c003001e000400381c9002a00fc0128074800f000c0078001050a01b2002c1c901f60f0467540038c9200060228ee1003e000414f82a5000a01bc00190df1dee0e0c0068cf30b660de48099106800b007c00082a5053e001486f9105047e)) (q (ReplayFast.packedGroup 3 0x400180070032003400240078006000400a8fed00e600fc00788331ad1000e000800300321d8c002c01d240201cc00d8d748007003c000801500062eb4003800500e635a419e8355031a00844b8805d020900160018004800f003c0018bad003a0004099800500e6008c6bb4005802a0bf44c6400380660054000803f00e60bf47708c65001e000c01087688007005417e800f04ae010c00f8ed480030eec00092010c3a000c8138005000e002404c8035004a479c00b4009800e00141dd80010006409c018800b015e411c02d4007800a000c008800507760004900800f0006189403c800b0092010c3ff80270e01) (ReplayFast.packedGroup 0 0x8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27478 : (runProg 6 (evenMask 217) (s27478,get4 s27478 0) p27478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  intro h18 h20 h42 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27478 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4138,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z5148 u100 100) u102 102),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 Z2013 104),Z5865,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3051 127),(R Z7695 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4586 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1286,(R Z5420 u96 96),Z1286,Z1286⟩,⟨Z2352,(R Z6818 u94 94),Z2352,Z2352⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z447 65),(R Z4863 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5583,Z1413,Z1413⟩,⟨(R u113 Z2623 113),Z7012,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3510⟩,⟨⟨Z715,(R (R Z5008 u76 76) u96 96),Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5744 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2850 127),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩⟩,⟨⟨⟨Z35,(R Z4276 u100 100),Z35,Z35⟩,⟨Z1072,Z5181,Z1072,Z1072⟩,⟨Z2121,(R (R Z6182 u18 18) u82 82),Z2121,Z2121⟩,Z3110⟩,⟨⟨Z285,(R (R Z4662 u42 42) u106 106),Z285,Z285⟩,⟨Z1318,(R Z5477 u102 102),Z1318,Z1318⟩,⟨(R (R Z2400 u102 102) u106 106),Z6846,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4914 u42 42) u76 76) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1471,(R (R Z5635 u42 42) u106 106),Z1471,Z1471⟩,⟨(R Z2695 u84 84),Z7095,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3589⟩,⟨⟨(R u79 Z747 79),(R (R Z5028 u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z5767 u100 100),Z1809,Z1809⟩,⟨(R u88 Z2898 88),(R (R Z7271 u18 18) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4418,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),(R Z5352 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2240 u108 108),Z6670,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,(R Z5522 u100 100),Z1371,Z1371⟩,⟨(R u49 Z2518 49),Z6899,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u44 Z585 44),(R Z4962 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1506,(R (R Z5689 u42 42) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2744 113),(R (R Z7182 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩,⟨⟨(R u15 Z767 15),Z5074,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z1838 44),(R Z5793 u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2953 113),Z7413,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3986⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4498,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z5382 u102 102),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2319,(R (R Z6751 u18 18) u82 82),Z2319,Z2319⟩,Z3200⟩,⟨⟨(R u88 Z391 88),(R (R Z4806 u42 42) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1397,(R (R Z5542 u100 100) u102 102),Z1397,Z1397⟩,⟨(R u49 Z2544 49),(R Z6971 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3395⟩,⟨⟨Z671,(R (R Z4982 u76 76) u102 102),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2801,(R (R Z7223 u18 18) u82 82),Z2801,Z2801⟩,Z3699⟩,⟨⟨(R u20 Z924 20),(R Z5116 u96 96),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1932,(R (R Z5838 u42 42) u106 106),Z1932,Z1932⟩,⟨Z3002,Z7644,Z3002,Z3002⟩,(R Z4066 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4154 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z5153 u100 100),Z1046,Z1046⟩,⟨(R u104 Z2066 104),(R (R Z5962 u18 18) u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3062 127),(R Z7731 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z244,(R Z4598 u102 102),Z244,Z244⟩,⟨Z1291,(R (R Z5447 u42 42) u106 106),Z1291,Z1291⟩,⟨Z2362,Z6823,Z2362,Z2362⟩,(R u63 Z3247 63)⟩,⟨⟨Z459,(R (R (R Z4869 u42 42) u102 102) u106 106),Z459,Z459⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5599 u96 96) u102 102),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2634 113),Z7034,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3524⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5012 u76 76) u100 100) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1735,(R Z5751 u96 96),Z1735,Z1735⟩,⟨(R Z2880 u40 40),(R (R (R Z7247 u18 18) u82 82) u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4290,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1084,Z5191,Z1084,Z1084⟩,⟨(R Z2131 u106 106),(R (R Z6194 u18 18) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3119⟩,⟨⟨(R Z295 u102 102),Z4678,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5490 u42 42) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6860,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z531 15),(R Z4920 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5654 u96 96) u102 102),Z1492,Z1492⟩,⟨(R (R Z2699 u84 84) u100 100),Z7117,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3613⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5038 u42 42) u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5771 u42 42) u100 100) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u88 Z2903 88),(R (R Z7290 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4434 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1158 88),(R (R Z5364 u96 96) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2249 44),Z6719,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z341 79),(R Z4758 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,Z5529,Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3317⟩,⟨⟨(R u15 Z621 15),(R (R Z4968 u76 76) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5704,Z1510,Z1510⟩,⟨Z2764,(R (R Z7187 u18 18) u82 82),Z2764,Z2764⟩,Z3654⟩,⟨⟨(R u79 Z793 79),(R (R Z5081 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1894,(R (R (R Z5799 u42 42) u102 102) u106 106),Z1894,Z1894⟩,⟨Z2961,Z7431,Z2961,Z2961⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4514 u96 96) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1236,(R Z5388 u102 102),Z1236,Z1236⟩,⟨Z2329,(R (R Z6755 u18 18) u82 82),Z2329,Z2329⟩,Z3209⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4828 u100 100),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1401,(R Z5548 u100 100),Z1401,Z1401⟩,⟨(R u113 Z2568 113),Z6979,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3417⟩,⟨⟨Z690,(R Z4988 u76 76),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5722 u96 96) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2805 u102 102),(R (R (R Z7227 u18 18) u82 82) u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3706⟩,⟨⟨Z962,(R (R Z5131 u42 42) u106 106),Z962,Z962⟩,⟨Z1942,(R (R Z5842 u42 42) u106 106),Z1942,Z1942⟩,⟨(R Z3012 u106 106),Z7657,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4178,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1053,(R Z5164 u102 102),Z1053,Z1053⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6028,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u44 Z3085 44),Z7745,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z263,(R (R Z4622 u42 42) u106 106),Z263,Z263⟩,⟨Z1298,(R Z5462 u96 96),Z1298,Z1298⟩,⟨Z2377,(R Z6829 u94 94),Z2377,Z2377⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z484 u42 42),(R (R Z4887 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5606 u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2647,(R (R Z7041 u18 18) u82 82),Z2647,Z2647⟩,Z3536⟩,⟨⟨(R u15 Z728 15),(R (R Z5016 u76 76) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z5755 u100 100) u102 102),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7254 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4302,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1100 u24 24),Z5328,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2189,(R (R Z6210 u18 18) u82 82),Z2189,Z2189⟩,(R Z3123 u108 108)⟩,⟨⟨(R Z299 u102 102),Z4714,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5505,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6872,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z4942 u76 76) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1496 u94 94),(R Z5661 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2719 49),Z7150,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3617⟩,⟨⟨(R u15 Z759 15),(R Z5043 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1821,(R Z5777 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2920 49),Z7299,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4458,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R Z5372 u96 96),Z1181,Z1181⟩,⟨(R u44 Z2259 44),Z6728,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3175⟩,⟨⟨Z349,Z4784,Z349,Z349⟩,⟨Z1388,(R Z5534 u96 96),Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3325⟩,⟨⟨(R u79 Z646 79),(R Z4973 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1514,(R (R (R Z5708 u96 96) u100 100) u102 102),Z1514,Z1514⟩,⟨Z2773,(R (R Z7193 u18 18) u82 82),Z2773,Z2773⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5098,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1913,(R Z5807 u102 102),Z1913,Z1913⟩,⟨(R Z2986 u42 42),(R Z7633 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R (R Z4022 u42 42) u106 106)⟩⟩,⟨⟨⟨Z194,(R Z4530 u96 96),Z194,Z194⟩,⟨Z1262,(R (R Z5398 u42 42) u106 106),Z1262,Z1262⟩,⟨Z2341,(R (R Z6761 u18 18) u82 82),Z2341,Z2341⟩,Z3217⟩,⟨⟨(R u1 Z414 1),(R (R Z4849 u96 96) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1405 20),(R (R Z5559 u42 42) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2573 113),(R Z6984 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3451⟩,⟨⟨Z696,(R (R Z4992 u76 76) u100 100),Z696,Z696⟩,⟨(R Z1628 u24 24),(R (R (R Z5732 u42 42) u96 96) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2826 63),(R (R Z7232 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩,⟨⟨(R Z966 u84 84),(R (R Z5138 u96 96) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R (R Z5848 u42 42) u106 106),Z1977,Z1977⟩,⟨(R Z3016 u106 106),Z7682,(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4262,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,(R (R Z5174 u42 42) u106 106),Z1064,Z1064⟩,⟨(R Z2104 u42 42),(R (R Z6102 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3099,Z7785,Z3099,Z3099⟩⟩,⟨⟨Z275,Z4646,Z275,Z275⟩,⟨Z1307,(R (R (R Z5466 u42 42) u100 100) u106 106),Z1307,Z1307⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6837 u94 94),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4909 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1455,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1455,Z1455⟩,⟨(R u20 Z2667 20),(R (R Z7050 u18 18) u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3560⟩,⟨⟨(R u79 Z742 79),(R (R Z5020 u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,(R (R Z5760 u100 100) u102 102),Z1770,Z1770⟩,⟨(R u104 Z2891 104),(R (R Z7264 u18 18) u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4370,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5339,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2231,(R (R Z6226 u18 18) u82 82),Z2231,Z2231⟩,(R u63 Z3127 63)⟩,⟨⟨(R u15 Z308 15),(R Z4735 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R (R Z5514 u42 42) u106 106),Z1364,Z1364⟩,⟨(R u104 Z2495 104),(R (R Z6884 u18 18) u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3274 63)⟩,⟨⟨Z579,(R Z4951 u76 76),Z579,Z579⟩,⟨Z1502,(R Z5671 u100 100),Z1502,Z1502⟩,⟨(R u113 Z2733 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3632⟩,⟨⟨(R u15 Z763 15),(R Z5053 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,(R Z5785 u100 100),Z1828,Z1828⟩,⟨(R u113 Z2943 113),Z7324,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩⟩,⟨⟨⟨Z148,(R Z4474 u100 100),Z148,Z148⟩,⟨(R u88 Z1224 88),(R Z5378 u100 100),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u44 (R Z2268 u42 42) 44),Z6738,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,Z3196⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4791,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,(R Z5538 u96 96),Z1393,Z1393⟩,⟨(R u113 Z2540 113),Z6920,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3380⟩,⟨⟨(R u79 Z657 79),(R Z4978 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1518,(R (R Z5714 u96 96) u100 100),Z1518,Z1518⟩,⟨Z2788,(R (R Z7215 u18 18) u82 82),Z2788,Z2788⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5106 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5814 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2991 u42 42),(R Z7640 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4546 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1273,(R (R Z5402 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2347,Z6789,Z2347,Z2347⟩,(R Z3226 u94 94)⟩,⟨⟨(R u65 Z437 65),(R (R Z4859 u100 100) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1409 20),(R (R Z5569 u42 42) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2598 49),Z6993,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3460⟩,⟨⟨Z706,(R (R (R Z5002 u76 76) u96 96) u100 100),Z706,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2841 127),(R (R Z7237 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3761⟩,⟨⟨(R u20 Z979 20),(R Z5144 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2006 104),(R (R Z5852 u42 42) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3037 63),(R Z7688 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4114 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z5149 u100 100),Z1023,Z1023⟩,⟨Z2029,Z5869,Z2029,Z2029⟩,⟨(R u127 Z3056 127),(R Z7708 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4593 u42 42) u102 102) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,(R Z5421 u100 100),Z1287,Z1287⟩,⟨Z2356,Z6819,Z2356,Z2356⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z449 65),(R Z4864 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1414 20),(R Z5587 u96 96),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2624 113),Z7013,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3512⟩,⟨⟨(R Z718 u94 94),(R (R Z5009 u76 76) u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5747 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2852 127),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4278 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,Z5188,Z1074,Z1074⟩,⟨Z2122,(R (R Z6186 u18 18) u82 82),Z2122,Z2122⟩,Z3112⟩,⟨⟨Z287,(R (R Z4668 u42 42) u106 106),Z287,Z287⟩,⟨Z1324,(R Z5478 u102 102),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6850,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨Z512,(R Z4915 u76 76),Z512,Z512⟩,⟨Z1473,(R (R Z5636 u42 42) u106 106),Z1473,Z1473⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7096 u94 94),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3591⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5029 u42 42) u76 76) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,(R (R (R Z5768 u42 42) u100 100) u106 106),Z1810,Z1810⟩,⟨(R u104 Z2899 104),(R (R Z7287 u18 18) u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4422,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),(R (R Z5356 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,Z6713,Z2241,Z2241⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z334 79),(R Z4747 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,(R Z5523 u102 102),Z1375,Z1375⟩,⟨(R u49 Z2524 49),(R (R Z6901 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3296 127)⟩,⟨⟨Z586,(R Z4964 u76 76),Z586,Z586⟩,⟨Z1507,(R (R Z5690 u42 42) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2745 113),(R (R Z7184 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩,⟨⟨(R u15 Z768 15),Z5076,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1841 u40 40),(R (R (R Z5796 u42 42) u102 102) u106 106),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2955 113),Z7415,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3994⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4502,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R Z5383 u42 42) u102 102) u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2326,(R (R Z6752 u18 18) u82 82),Z2326,Z2326⟩,Z3201⟩,⟨⟨(R u104 Z392 104),(R Z4815 u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1398,(R (R (R Z5544 u42 42) u100 100) u106 106),Z1398,Z1398⟩,⟨(R u49 Z2546 49),Z6972,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3397⟩,⟨⟨Z676,(R (R (R Z4984 u42 42) u76 76) u106 106),Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5719 u96 96) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2802 u102 102),(R (R Z7224 u18 18) u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3701⟩,⟨⟨Z935,(R (R Z5120 u42 42) u106 106),Z935,Z935⟩,⟨Z1933,(R (R Z5839 u42 42) u106 106),Z1933,Z1933⟩,⟨Z3004,Z7648,Z3004,Z3004⟩,(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4158,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1048,(R Z5155 u100 100),Z1048,Z1048⟩,⟨(R u104 Z2076 104),(R (R Z5964 u18 18) u82 82),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3063 127),Z7733,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z247,(R Z4610 u102 102),Z247,Z247⟩,⟨Z1292,(R (R Z5454 u96 96) u100 100),Z1292,Z1292⟩,⟨Z2363,Z6825,Z2363,Z2363⟩,(R u127 Z3248 127)⟩,⟨⟨Z471,(R (R Z4876 u42 42) u106 106),Z471,Z471⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R Z5601 u42 42) u96 96) u106 106),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2635 113),Z7035,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3527⟩,⟨⟨(R Z722 u94 94),(R (R Z5013 u76 76) u100 100),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1736 u42 42),(R Z5752 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2881 u24 24),(R (R Z7248 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4294,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1085,Z5192,Z1085,Z1085⟩,⟨(R Z2133 u106 106),(R (R Z6198 u18 18) u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3120 u108 108)⟩,⟨⟨(R Z296 u102 102),Z4686,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1337 u94 94),(R (R Z5491 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6861,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z550 79),(R Z4938 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1493,Z1493⟩,⟨Z2700,(R Z7127 u94 94),Z2700,Z2700⟩,Z3614⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5039 u42 42) u76 76) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5772 u42 42) u100 100) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7291 u18 18) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4438,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5366 u42 42) u96 96) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2250 44),Z6721,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z4761 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,Z5531,Z1382,Z1382⟩,⟨(R u113 Z2529 113),(R (R Z6907 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3318⟩,⟨⟨(R u15 Z622 15),(R (R Z4969 u76 76) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1511,Z5705,Z1511,Z1511⟩,⟨Z2767,(R (R Z7190 u18 18) u82 82),Z2767,Z2767⟩,Z3661⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5084,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1896,(R (R (R Z5800 u42 42) u102 102) u106 106),Z1896,Z1896⟩,⟨Z2965,(R Z7567 u94 94),Z2965,Z2965⟩,(R Z4010 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4518 u96 96) u102 102),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1256,(R Z5389 u102 102),Z1256,Z1256⟩,⟨Z2330,(R (R Z6756 u18 18) u82 82),Z2330,Z2330⟩,Z3211⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4838 u96 96),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u20 Z1402 20),(R Z5550 u100 100),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2569 113),Z6980,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3418⟩,⟨⟨Z691,(R Z4989 u76 76),Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5723 u96 96) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,(R (R Z7228 u18 18) u82 82),Z2806,Z2806⟩,Z3730⟩,⟨⟨Z963,Z5135,Z963,Z963⟩,⟨Z1943,(R (R Z5843 u42 42) u106 106),Z1943,Z1943⟩,⟨Z3013,Z7663,Z3013,Z3013⟩,(R (R Z4088 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4182,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1057,(R (R Z5165 u42 42) u106 106),Z1057,Z1057⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6034 u18 18) u82 82),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u44 Z3087 44),Z7746,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z267,Z4630,Z267,Z267⟩,⟨Z1300,(R Z5463 u96 96),Z1300,Z1300⟩,⟨Z2378,(R Z6830 u94 94),Z2378,Z2378⟩,(R u127 Z3252 127)⟩,⟨⟨Z491,(R (R Z4888 u42 42) u106 106),Z491,Z491⟩,⟨Z1447,(R Z5607 u96 96),Z1447,Z1447⟩,⟨(R u20 Z2660 20),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3542⟩,⟨⟨(R u15 Z732 15),(R (R Z5017 u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5757 u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7255 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4306,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1105 88),(R Z5329 u96 96),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u44 Z2191 44),(R (R Z6218 u18 18) u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3124⟩,⟨⟨Z300,Z4718,Z300,Z300⟩,⟨Z1341,Z5509,Z1341,Z1341⟩,⟨Z2454,Z6878,Z2454,Z2454⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z4943 u76 76) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1497 u94 94),(R Z5662 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2727 113),Z7168,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3618⟩,⟨⟨(R u15 Z760 15),(R Z5045 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1822,(R Z5781 u100 100),Z1822,Z1822⟩,⟨(R u49 Z2921 49),Z7305,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4462,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1211 88),(R (R Z5373 u100 100) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u44 Z2260 44),Z6729,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3177⟩,⟨⟨Z353,Z4786,Z353,Z353⟩,⟨Z1389,(R (R (R Z5535 u42 42) u96 96) u106 106),Z1389,Z1389⟩,⟨(R u113 Z2534 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3326⟩,⟨⟨(R u79 Z647 79),(R Z4975 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1515,(R (R (R (R Z5710 u42 42) u96 96) u100 100) u106 106),Z1515,Z1515⟩,⟨Z2775,(R (R Z7198 u18 18) u82 82),Z2775,Z2775⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5103,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5810 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2988 u42 42),(R Z7635 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4534 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1264,(R (R Z5399 u42 42) u106 106),Z1264,Z1264⟩,⟨Z2343,(R (R Z6762 u18 18) u82 82),Z2343,Z2343⟩,Z3220⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4852 u42 42) u96 96) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1406,(R (R Z5566 u42 42) u106 106),Z1406,Z1406⟩,⟨(R u113 Z2575 113),(R Z6988 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3452⟩,⟨⟨Z697,(R (R (R Z4995 u42 42) u76 76) u106 106),Z697,Z697⟩,⟨Z1629,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1629,Z1629⟩,⟨(R u127 Z2834 127),(R (R Z7234 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩,⟨⟨(R Z967 u84 84),(R (R Z5139 u96 96) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2001 u40 40),(R (R Z5849 u42 42) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3017 u106 106),Z7683,(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,(R (R Z5175 u42 42) u106 106),Z1065,Z1065⟩,⟨(R Z2105 u42 42),(R (R Z6170 u18 18) u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3101,Z7813,Z3101,Z3101⟩⟩,⟨⟨Z276,(R (R Z4652 u42 42) u106 106),Z276,Z276⟩,⟨Z1311,(R Z5469 u100 100),Z1311,Z1311⟩,⟨(R (R Z2396 u102 102) u106 106),Z6840,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4910 u76 76) u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1464,(R Z5622 u102 102),Z1464,Z1464⟩,⟨Z2678,(R (R Z7051 u18 18) u82 82),Z2678,Z2678⟩,Z3561⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5022 u42 42) u76 76) u102 102) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1788,(R (R (R Z5761 u42 42) u100 100) u106 106),Z1788,Z1788⟩,⟨(R u88 Z2892 88),(R (R Z7268 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3831⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4374,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1129,(R Z5341 u96 96),Z1129,Z1129⟩,⟨(R Z2236 u108 108),(R (R Z6230 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z4740 u76 76) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,Z5517,Z1366,Z1366⟩,⟨(R Z2503 u108 108),Z6889,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u44 Z580 44),(R (R Z4955 u76 76) u96 96),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1503,(R (R (R Z5673 u42 42) u102 102) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2738 113),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3635⟩,⟨⟨(R u15 Z764 15),(R Z5054 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z1832 44),(R Z5787 u100 100),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2946 113),Z7330,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩⟩,⟨⟨⟨Z150,(R Z4478 u102 102),Z150,Z150⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z5379 u100 100),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2295,Z6746,Z2295,Z2295⟩,Z3197⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4792 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,(R Z5539 u96 96),Z1394,Z1394⟩,⟨Z2541,(R Z6921 u94 94),Z2541,Z2541⟩,Z3392⟩,⟨⟨(R u79 Z658 79),(R Z4979 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R (R Z5715 u96 96) u100 100),Z1519,Z1519⟩,⟨Z2794,(R (R (R Z7216 u18 18) u82 82) u94 94),Z2794,Z2794⟩,Z3686⟩,⟨⟨Z917,(R (R Z5108 u42 42) u106 106),Z917,Z917⟩,⟨Z1929,(R (R Z5819 u42 42) u106 106),Z1929,Z1929⟩,⟨Z2992,(R Z7641 u94 94),Z2992,Z2992⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4550 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1282,Z5412,Z1282,Z1282⟩,⟨Z2348,Z6790,Z2348,Z2348⟩,(R Z3227 u94 94)⟩,⟨⟨(R u65 Z440 65),(R Z4860 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R (R Z5570 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u49 Z2610 49),Z6997,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3464⟩,⟨⟨Z708,(R (R (R Z5003 u76 76) u96 96) u102 102),Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2846 127),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3762⟩,⟨⟨(R u20 Z980 20),(R Z5145 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z2007 104),Z5857,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3045 127),(R Z7689 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4118 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4146 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,(R (R (R Z5150 u42 42) u100 100) u106 106),Z1025,Z1025⟩,⟨(R u104 Z2064 104),Z5870,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3057 127),(R Z7710 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4594 u42 42) u102 102) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1288,(R (R Z5424 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2357,Z6820,Z2357,Z2357⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z450 65),(R Z4866 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1424,(R (R Z5591 u42 42) u106 106),Z1424,Z1424⟩,⟨(R u113 Z2632 113),Z7014,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨Z719,(R (R Z5010 u76 76) u96 96),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5749 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2855,(R (R (R Z7245 u18 18) u82 82) u94 94),Z2855,Z2855⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4282,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,Z5189,Z1075,Z1075⟩,⟨Z2125,(R (R Z6188 u18 18) u82 82),Z2125,Z2125⟩,Z3115⟩,⟨⟨Z290,(R (R Z4670 u42 42) u106 106),Z290,Z290⟩,⟨Z1330,(R (R Z5481 u42 42) u106 106),Z1330,Z1330⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6854,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z518 15),(R Z4917 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R (R Z5637 u42 42) u106 106),Z1490,Z1490⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7107 u94 94),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3595⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5036 u42 42) u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5769 u42 42) u100 100) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u88 Z2900 88),(R (R Z7288 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4426 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),Z5362,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2247 44),(R (R Z6714 u18 18) u82 82),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z335 79),Z4756,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1376,(R (R Z5525 u42 42) u106 106),Z1376,Z1376⟩,⟨(R u113 Z2525 113),(R (R Z6902 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z619 15),(R Z4965 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1508,(R (R Z5691 u42 42) u106 106),Z1508,Z1508⟩,⟨Z2750,(R (R Z7185 u18 18) u82 82),Z2750,Z2750⟩,Z3644⟩,⟨⟨(R u79 Z786 79),(R Z5077 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R (R (R Z5797 u42 42) u102 102) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2956 113),Z7417,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3998⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4506,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z5386 u102 102),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2327,(R (R (R Z6753 u18 18) u82 82) u94 94),Z2327,Z2327⟩,Z3203⟩,⟨⟨(R u88 Z393 88),(R (R Z4819 u42 42) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u20 Z1399 20),(R Z5546 u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2547 49),Z6974,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3399⟩,⟨⟨Z688,(R Z4985 u76 76),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5720 u96 96) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2803 u102 102),(R (R Z7225 u18 18) u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3703⟩,⟨⟨Z960,(R Z5127 u96 96),Z960,Z960⟩,⟨Z1934,(R (R Z5840 u42 42) u106 106),Z1934,Z1934⟩,⟨Z3006,Z7649,Z3006,Z3006⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4162 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R Z5156 u100 100),Z1051,Z1051⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5994,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z3068,Z7739,Z3068,Z3068⟩⟩,⟨⟨Z261,(R Z4614 u102 102),Z261,Z261⟩,⟨Z1294,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1294,Z1294⟩,⟨Z2364,Z6826,Z2364,Z2364⟩,(R u127 Z3249 127)⟩,⟨⟨Z476,(R (R Z4885 u42 42) u106 106),Z476,Z476⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5604 u96 96),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2636 113),(R (R Z7037 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3528⟩,⟨⟨(R Z723 u94 94),(R (R (R (R Z5014 u42 42) u76 76) u100 100) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1737 u42 42),(R (R Z5753 u100 100) u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7249 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4298,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1086,(R Z5317 u100 100),Z1086,Z1086⟩,⟨(R Z2134 u106 106),(R (R Z6200 u18 18) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R Z3121 u108 108)⟩,⟨⟨(R Z297 u102 102),Z4694,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1338 u82 82),(R (R Z5492 u42 42) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6870,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z551 79),(R Z4939 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1494 u94 94),(R Z5659 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2706 49),Z7129,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3615⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5040 u42 42) u76 76) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R (R (R Z5773 u42 42) u100 100) u106 106),Z1817,Z1817⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7292 u18 18) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4450,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),(R Z5369 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2251 44),Z6723,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z344 79),Z4764,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1383,(R (R Z5532 u96 96) u100 100),Z1383,Z1383⟩,⟨(R u113 Z2530 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3320⟩,⟨⟨(R u15 Z634 15),(R (R Z4970 u76 76) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,Z5706,Z1512,Z1512⟩,⟨Z2768,(R (R (R Z7191 u18 18) u82 82) u94 94),Z2768,Z2768⟩,Z3665⟩,⟨⟨Z811,Z5087,Z811,Z811⟩,⟨Z1911,(R (R (R Z5801 u42 42) u102 102) u106 106),Z1911,Z1911⟩,⟨Z2978,Z7577,Z2978,Z2978⟩,(R Z4014 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4522 u96 96),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1259,(R (R Z5390 u42 42) u106 106),Z1259,Z1259⟩,⟨Z2331,(R (R Z6758 u18 18) u82 82),Z2331,Z2331⟩,Z3214⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4839 u100 100),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u20 Z1403 20),(R (R (R Z5552 u42 42) u102 102) u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2570 113),Z6981,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3420⟩,⟨⟨Z694,(R Z4990 u76 76),Z694,Z694⟩,⟨Z1618,(R (R Z5724 u96 96) u102 102),Z1618,Z1618⟩,⟨(R u63 Z2814 63),(R (R Z7229 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩,⟨⟨(R Z964 u84 84),Z5136,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1944,(R (R Z5844 u42 42) u106 106),Z1944,Z1944⟩,⟨(R Z3014 u106 106),Z7664,(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4186,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1058,(R (R Z5172 u42 42) u106 106),Z1058,Z1058⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6070,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u44 Z3091 44),Z7764,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z270,Z4638,Z270,Z270⟩,⟨Z1301,(R (R Z5464 u100 100) u102 102),Z1301,Z1301⟩,⟨Z2384,(R Z6835 u94 94),Z2384,Z2384⟩,(R u127 Z3253 127)⟩,⟨⟨Z502,Z4894,Z502,Z502⟩,⟨Z1452,(R (R Z5608 u100 100) u102 102),Z1452,Z1452⟩,⟨(R u20 Z2665 20),(R (R Z7044 u18 18) u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3553⟩,⟨⟨(R u15 Z735 15),(R (R Z5018 u76 76) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5758 u100 100) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2886,(R (R Z7262 u18 18) u82 82),Z2886,Z2886⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4310,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1106 88),(R Z5330 u100 100),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2229,(R (R Z6222 u18 18) u82 82),Z2229,Z2229⟩,(R u63 Z3125 63)⟩,⟨⟨(R u15 Z302 15),Z4726,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1343,(R Z5510 u96 96),Z1343,Z1343⟩,⟨(R Z2478 u40 40),Z6879,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4945 u42 42) u76 76) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1499,(R (R (R Z5665 u42 42) u100 100) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2731 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3619⟩,⟨⟨(R u15 Z761 15),(R Z5051 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u44 Z1826 44),(R Z5783 u100 100),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2932 49),(R Z7321 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3878⟩⟩,⟨⟨⟨Z139,Z4466,Z139,Z139⟩,⟨(R u88 Z1212 88),(R Z5374 u100 100),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u44 Z2261 44),(R (R Z6731 u18 18) u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3194⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4788 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1390,(R Z5536 u96 96),Z1390,Z1390⟩,⟨(R u113 Z2536 113),(R (R Z6915 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3327⟩,⟨⟨(R u79 Z648 79),(R Z4976 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R (R Z5711 u96 96) u100 100),Z1516,Z1516⟩,⟨Z2778,(R (R Z7199 u18 18) u82 82),Z2778,Z2778⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5104 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5811 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2989 u42 42),(R Z7637 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4538 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1265,(R (R Z5400 u42 42) u106 106),Z1265,Z1265⟩,⟨Z2344,(R (R Z6763 u18 18) u82 82),Z2344,Z2344⟩,Z3224⟩,⟨⟨(R u1 Z426 1),(R Z4855 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1407,(R (R Z5567 u42 42) u106 106),Z1407,Z1407⟩,⟨(R Z2593 u82 82),(R Z6990 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3455⟩,⟨⟨Z702,(R Z5000 u76 76),Z702,Z702⟩,⟨(R Z1630 u24 24),(R (R (R Z5734 u42 42) u96 96) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2837 127),(R (R Z7235 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3758⟩,⟨⟨Z969,(R (R (R Z5141 u42 42) u96 96) u106 106),Z969,Z969⟩,⟨(R Z2002 u40 40),(R (R Z5850 u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3018,Z7685,Z3018,Z3018⟩,(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4270 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R (R Z5176 u42 42) u106 106),Z1070,Z1070⟩,⟨(R Z2107 u42 42),(R (R Z6172 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3106,Z7815,Z3106,Z3106⟩⟩,⟨⟨Z281,(R (R Z4654 u42 42) u106 106),Z281,Z281⟩,⟨(R Z1314 u18 18),(R Z5473 u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2398 u102 102),Z6844,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4911 u76 76) u100 100),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1465,(R (R Z5633 u42 42) u106 106),Z1465,Z1465⟩,⟨Z2684,(R (R Z7052 u18 18) u82 82),Z2684,Z2684⟩,Z3566⟩,⟨⟨(R u79 Z744 79),(R (R Z5026 u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1789,(R Z5763 u100 100),Z1789,Z1789⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7269 u18 18) u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4378 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,(R Z5342 u100 100),Z1141,Z1141⟩,⟨(R Z2237 u108 108),Z6614,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z4741 u76 76) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,Z5519,Z1369,Z1369⟩,⟨(R u49 Z2511 49),Z6891,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u44 Z581 44),(R (R Z4956 u76 76) u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1504,(R Z5679 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2739 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3637⟩,⟨⟨(R u15 Z765 15),(R Z5055 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z1833 44),(R Z5788 u100 100),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2947 113),Z7333,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3927⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4482,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z5380 u100 100),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2300,(R (R Z6748 u18 18) u82 82),Z2300,Z2300⟩,Z3198⟩,⟨⟨(R u88 Z382 88),Z4797,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1395,(R Z5540 u96 96),Z1395,Z1395⟩,⟨(R u49 Z2542 49),Z6929,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3393⟩,⟨⟨(R u79 Z660 79),(R (R Z4980 u76 76) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,(R (R Z5716 u96 96) u100 100),Z1520,Z1520⟩,⟨Z2797,(R (R Z7218 u18 18) u82 82),Z2797,Z2797⟩,Z3688⟩,⟨⟨(R u20 Z922 20),Z5111,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1930,(R (R Z5820 u42 42) u106 106),Z1930,Z1930⟩,⟨Z2995,(R Z7642 u94 94),Z2995,Z2995⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4554 u100 100) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,Z5414,Z1283,Z1283⟩,⟨Z2350,Z6814,Z2350,Z2350⟩,(R Z3228 u94 94)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4861 u42 42) u100 100) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1411 20),(R (R Z5571 u42 42) u106 106),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2621 113),Z6998,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3465⟩,⟨⟨Z710,(R (R (R (R Z5005 u42 42) u76 76) u96 96) u106 106),Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5742 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3763⟩,⟨⟨(R u20 Z990 20),(R Z5146 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z2009 104),Z5858,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3049 127),(R Z7693 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4150 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1045,(R Z5151 u100 100),Z1045,Z1045⟩,⟨(R u104 Z2065 104),Z5872,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3061 127),(R Z7728 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4595 u42 42) u102 102) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1289,Z5427,Z1289,Z1289⟩,⟨Z2358,Z6821,Z2358,Z2358⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z452 65),(R Z4867 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5598 u96 96) u100 100),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2633 113),Z7032,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3521⟩,⟨⟨(R Z720 u94 94),(R (R Z5011 u76 76) u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5750 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2859,(R (R (R Z7246 u18 18) u82 82) u94 94),Z2859,Z2859⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4286 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5190,Z1076,Z1076⟩,⟨(R Z2130 u106 106),(R (R (R Z6190 u18 18) u82 82) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R Z3118 u108 108)⟩,⟨⟨Z294,Z4674,Z294,Z294⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5489 u42 42) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6859,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3264⟩,⟨⟨(R u15 Z519 15),(R Z4919 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,(R (R Z5653 u96 96) u100 100),Z1491,Z1491⟩,⟨(R (R Z2698 u84 84) u100 100),Z7116,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3596⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5770 u42 42) u100 100) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z7289 u18 18) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4430 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1156 88),(R (R Z5363 u96 96) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2248 44),Z6715,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z340 79),(R Z4757 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1377,Z5528,Z1377,Z1377⟩,⟨(R u113 Z2526 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u15 Z620 15),(R Z4966 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1509,(R (R Z5692 u42 42) u106 106),Z1509,Z1509⟩,⟨Z2753,(R (R Z7186 u18 18) u82 82),Z2753,Z2753⟩,Z3647⟩,⟨⟨(R u79 Z788 79),(R Z5078 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1873,(R (R (R Z5798 u42 42) u102 102) u106 106),Z1873,Z1873⟩,⟨(R u113 Z2958 113),Z7419,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4002⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4510,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1235,(R Z5387 u102 102),Z1235,Z1235⟩,⟨Z2328,(R (R Z6754 u18 18) u82 82),Z2328,Z2328⟩,Z3208⟩,⟨⟨(R u104 Z394 104),Z4822,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1400,(R Z5547 u100 100),Z1400,Z1400⟩,⟨(R u49 Z2549 49),Z6978,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3412⟩,⟨⟨Z689,(R Z4987 u76 76),Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5721 u96 96) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2804 u102 102),(R (R Z7226 u18 18) u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3704⟩,⟨⟨Z961,(R Z5128 u100 100),Z961,Z961⟩,⟨Z1941,(R (R Z5841 u42 42) u106 106),Z1941,Z1941⟩,⟨Z3009,Z7650,Z3009,Z3009⟩,(R (R Z4078 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4174,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1052,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1052,Z1052⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6018,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z3071,Z7744,Z3071,Z3071⟩⟩,⟨⟨Z262,(R Z4618 u102 102),Z262,Z262⟩,⟨Z1295,(R Z5460 u96 96),Z1295,Z1295⟩,⟨Z2368,Z6827,Z2368,Z2368⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z483 u42 42),(R (R Z4886 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5605 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2645,(R (R Z7040 u18 18) u82 82),Z2645,Z2645⟩,Z3531⟩,⟨⟨(R u15 Z726 15),(R (R Z5015 u76 76) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R (R Z5754 u42 42) u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7253 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4300,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,(R (R Z5320 u42 42) u106 106),Z1096,Z1096⟩,⟨Z2135,(R (R Z6202 u18 18) u82 82),Z2135,Z2135⟩,(R Z3122 u108 108)⟩,⟨⟨(R Z298 u102 102),Z4706,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5493 u42 42) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6871,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z4941 u76 76) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),(R Z5660 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2707 49),Z7135,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 Z1820 44),(R Z5775 u100 100),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2912,Z7297,Z2912,Z2912⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4454,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),(R Z5371 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 Z2252 44),Z6727,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z346 79),Z4767,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1387,(R (R Z5533 u96 96) u102 102),Z1387,Z1387⟩,⟨(R u113 Z2531 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3324⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4972 u42 42) u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1513,Z5707,Z1513,Z1513⟩,⟨Z2769,(R (R Z7192 u18 18) u82 82),Z2769,Z2769⟩,Z3666⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5095 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R Z5804 u102 102),Z1912,Z1912⟩,⟨Z2983,(R Z7587 u94 94),Z2983,Z2983⟩,Z4018⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z4526 u42 42) u96 96) u106 106),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1260,(R (R Z5397 u42 42) u106 106),Z1260,Z1260⟩,⟨Z2338,(R (R Z6760 u18 18) u82 82),Z2338,Z2338⟩,Z3215⟩,⟨⟨Z406,Z4848,Z406,Z406⟩,⟨Z1404,(R Z5558 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2572 113),(R Z6982 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3434⟩,⟨⟨Z695,(R (R Z4991 u76 76) u96 96),Z695,Z695⟩,⟨(R Z1627 u24 24),(R (R (R Z5725 u42 42) u96 96) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2815 63),(R (R Z7230 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩,⟨⟨(R Z965 u84 84),Z5137,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1945 u40 40),(R (R Z5847 u42 42) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z3015 u106 106),Z7665,(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R (R (R Z4096 u42 42) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4258,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1059,(R (R Z5173 u42 42) u106 106),Z1059,Z1059⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨Z3093,Z7766,Z3093,Z3093⟩⟩,⟨⟨Z272,Z4642,Z272,Z272⟩,⟨Z1304,(R Z5465 u100 100),Z1304,Z1304⟩,⟨Z2390,(R Z6836 u94 94),Z2390,Z2390⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z506 u76 76),(R Z4906 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1453,(R (R (R Z5610 u42 42) u100 100) u106 106),Z1453,Z1453⟩,⟨(R u20 Z2666 20),(R (R Z7045 u18 18) u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3557⟩,⟨⟨(R u15 Z741 15),(R (R Z5019 u76 76) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,(R (R Z5759 u100 100) u102 102),Z1765,Z1765⟩,⟨(R u88 Z2889 88),(R (R Z7263 u18 18) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4342 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1118 88),(R (R Z5333 u42 42) u106 106),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2230,(R (R Z6224 u18 18) u82 82),Z2230,Z2230⟩,(R u63 Z3126 63)⟩,⟨⟨(R u15 Z305 15),(R Z4733 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1344,(R Z5511 u100 100),Z1344,Z1344⟩,⟨(R u104 Z2494 104),Z6881,(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u44 Z574 44),(R Z4950 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1501,(R Z5670 u100 100),Z1501,Z1501⟩,⟨(R u113 Z2732 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3620⟩,⟨⟨(R u15 Z762 15),(R Z5052 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 Z1827 44),(R Z5784 u100 100),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2940 113),Z7322,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3879⟩⟩,⟨⟨⟨Z141,(R Z4470 u96 96),Z141,Z141⟩,⟨(R u88 Z1218 88),(R (R (R Z5375 u42 42) u100 100) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u44 Z2262 44),(R Z6737 u94 94),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3195⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4789 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1392,(R Z5537 u96 96),Z1392,Z1392⟩,⟨(R u113 Z2538 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3372⟩,⟨⟨(R u79 Z656 79),(R Z4977 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1517,(R (R Z5713 u96 96) u100 100),Z1517,Z1517⟩,⟨Z2781,(R (R Z7200 u18 18) u82 82),Z2781,Z2781⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5105 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5813 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2990 u42 42),(R Z7639 u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4542 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1267,(R (R Z5401 u42 42) u106 106),Z1267,Z1267⟩,⟨Z2345,Z6767,Z2345,Z2345⟩,(R Z3225 u94 94)⟩,⟨⟨(R u65 Z434 65),(R Z4858 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1408 20),(R (R Z5568 u42 42) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2597 49),Z6992,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3456⟩,⟨⟨Z704,(R Z5001 u76 76),Z704,Z704⟩,⟨(R Z1631 u24 24),(R (R (R Z5735 u42 42) u96 96) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2840 127),(R (R Z7236 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩,⟨⟨(R u20 Z978 20),(R Z5143 u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 Z2004 104),(R (R Z5851 u42 42) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3024 63),Z7687,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4274 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1071,(R (R Z5177 u42 42) u106 106),Z1071,Z1071⟩,⟨(R Z2108 u42 42),(R (R Z6174 u18 18) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3108,Z7840,Z3108,Z3108⟩⟩,⟨⟨Z284,(R (R Z4658 u42 42) u106 106),Z284,Z284⟩,⟨Z1317,(R (R (R Z5474 u42 42) u102 102) u106 106),Z1317,Z1317⟩,⟨(R (R Z2399 u102 102) u106 106),Z6845,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z510 u106 106),(R (R Z4912 u76 76) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1470,(R (R Z5634 u42 42) u106 106),Z1470,Z1470⟩,⟨(R Z2694 u100 100),(R Z7057 u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3575⟩,⟨⟨(R u79 Z745 79),(R (R Z5027 u76 76) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z5766 u100 100),Z1808,Z1808⟩,⟨(R u104 Z2897 104),(R (R Z7270 u18 18) u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4386 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1145,Z5346,Z1145,Z1145⟩,⟨(R Z2238 u108 108),Z6622,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z4742 u76 76) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,(R Z5521 u96 96),Z1370,Z1370⟩,⟨(R u49 Z2512 49),Z6893,(R u49 Z2512 49),(R u49 Z2512 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4959 u42 42) u76 76) u106 106),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1505,(R (R Z5687 u42 42) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2743 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩,⟨⟨(R u15 Z766 15),(R Z5056 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1834,(R (R (R Z5789 u42 42) u102 102) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2952 113),(R Z7349 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3978⟩⟩,⟨⟨⟨Z159,Z4494,Z159,Z159⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5381 u100 100),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2318,(R (R Z6749 u18 18) u82 82),Z2318,Z2318⟩,Z3199⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4803 u100 100),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u20 Z1396 20),(R Z5541 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2543 49),(R Z6935 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3394⟩,⟨⟨Z669,(R (R Z4981 u76 76) u100 100),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5717 u96 96) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2800 u102 102),(R (R Z7219 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3697⟩,⟨⟨(R u20 Z923 20),Z5114,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1931,(R (R Z5822 u42 42) u106 106),Z1931,Z1931⟩,⟨Z2998,Z7643,Z2998,Z2998⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4564 u42 42) u100 100) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1285,Z5419,Z1285,Z1285⟩,⟨Z2351,Z6815,Z2351,Z2351⟩,(R Z3229 u94 94)⟩,⟨⟨(R u65 Z446 65),(R Z4862 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1412 20),Z5581,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2622 113),Z6999,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3467⟩,⟨⟨Z712,(R (R Z5007 u76 76) u96 96),Z712,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5743 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3764⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z5147 u96 96),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u104 Z2010 104),Z5863,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3050 127),(R Z7694 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4134⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27478 ok27478)
