import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s30509 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 129754989428796) (lf 90117)) (node (lf 15100813457) (lf 1008926174237950042) (lf 15100813457) (lf 15100813457)) (node (lf 1663117) (lf 1116994973712973882) (lf 1663117) (lf 1663117)) (node (lf 17181843692) (lf 15839256684) (lf 17181843692) (lf 17181843692))) (node (node (lf 92918464454789) (lf 963859940119330832) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119232770189) (lf 8264961079325340647440) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443416787) (lf 9150566945342316298294) (lf 16443416787) (lf 16443416787)) (node (lf 16712130805) (lf 738667307924226060) (lf 16712130805) (lf 16712130805))) (node (node (lf 44531361898505) (lf 981891932425502760) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443023509) (lf 117660629778456) (lf 16443023509) (lf 16443023509)) (node (lf 794719) (lf 9298167937122211463254) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 111060607123476) (lf 2105473) (lf 2105473))) (node (node (lf 1261025489527685128) (lf 1135014320695902262) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 139101174472861) (lf 1008900885806055464) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449960523) (lf 11140849702) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 7231925411090868355114) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3539313) (lf 14497120324) (lf 1335443)) (node (lf 1315106069256880132) (lf 1135039058432458864) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532684431) (lf 1080980470345105492) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 7305577260705321746440) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 107214597963800) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349415) (lf 9298086833846011674640) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248573974) (lf 981897981350068302) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 9002893890470824935436) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 12886310979) (lf 1204243) (lf 1204243)) (node (lf 2039991) (lf 1008926169741606936) (lf 2039991) (lf 2039991)) (node (lf 1153045214564909216) (lf 105012487651336) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248821441) (lf 801730896981262372) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698373275) (lf 113262583898190) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 7600896320263237877800) (lf 565315) (lf 565315)) (node (lf 1639378441600868458) (lf 134153237332016) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3391803) (lf 12616958000) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 115462277578826) (lf 13221568645)) (node (lf 127005875364007) (lf 6198808649475800924176) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716473473078771728) (lf 7822239238048180518958) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980582645) (lf 9127198728) (lf 16980582645) (lf 16980582645))) (node (node (lf 86321394720907) (lf 94568469258268) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 1080949679992307736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159866687700) (lf 1117015865776078944) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980599029) (lf 9002758786880050085908) (lf 16980599029) (lf 16980599029))) (node (node (lf 15944596496403) (lf 138550009159804) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124558541550665754) (lf 927836091707932700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 738671709124853780) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 8707745998485074772004) (lf 3522833) (lf 3522833))) (node (node (lf 6936696433977169445004) (lf 138551552901244) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 8043735271623384268840) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 891820484734795844) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 1769520) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 878287698908119056) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 783720902826508304) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 9298113871936450363438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 1062924286098538504) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723147) (lf 1008895937198424092) (lf 5301723147) (lf 5301723147)) (node (lf 16308920467) (lf 116559775957016) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956382669815962) (lf 9150666037728258162766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 972875385979420692) (lf 1007711) (lf 1007711))) (node (node (lf 1677910023) (lf 837769597188259894) (lf 1677910023) (lf 1677910023)) (node (lf 173726931304476) (lf 8265096193911231774748) (lf 173726931304476) (lf 173726931304476)) (node (lf 16443547813) (lf 9932890132) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 11140464678) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 981901277938794580) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 1080959579624177710) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 1098987168514752575) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424599) (lf 14496972850) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 8707755023276515573828) (lf 1106053)) (node (lf 303139) (lf 1117012562409111587) (lf 303139) (lf 303139)) (node (lf 15906414733) (lf 117660630483030) (lf 15906414733) (lf 15906414733)) (node (lf 7986896979) (lf 16376389748) (lf 7986896979) (lf 7986896979))) (node (node (lf 92368171745412) (lf 1008895936393117712) (lf 92368171745412) (lf 92368171745412)) (node (lf 130303739125901) (lf 8264979093723850162192) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443449557) (lf 954868686601748538) (lf 16443449557) (lf 16443449557)) (node (lf 16712114393) (lf 765688905688498188) (lf 16712114393) (lf 16712114393))) (node (node (lf 44533509398537) (lf 1080956280485314600) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633258023) (lf 136352327729176) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843423) (lf 9298276025712291807322) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 972892978165727252) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378251) (lf 927848738104918074) (lf 1946378251) (lf 1946378251)) (node (lf 1564735) (lf 6715398561528040243240) (lf 1564735) (lf 1564735)) (node (lf 15906726091) (lf 945860936517435434) (lf 15906726091) (lf 15906726091)) (node (lf 3211569) (lf 103365502009386) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3309941) (lf 9003074065242245660740) (lf 872488965)) (node (lf 15369281669) (lf 756683904919994384) (lf 15369281669) (lf 15369281669)) (node (lf 1071978770998018190) (lf 1008923975818674262) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329415253) (lf 81372987424776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13624270987) (lf 113262784528408) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810447) (lf 8043744265628499492880) (lf 61026049810447) (lf 61026049810447)) (node (lf 135804250415303) (lf 1008922877649223764) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 115458116829196) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 116559776604244) (lf 5570453523) (lf 5570453523)) (node (lf 1581225) (lf 1117024657037197336) (lf 1581225) (lf 1581225)) (node (lf 106994141370981130044981282) (lf 12818907144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 945846087204601892) (lf 3285391) (lf 3285391))) (node (node (lf 10477894764999764770828) (lf 117660630409302) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630403) (lf 9150422822457658785832) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 11946156082) (lf 16980484331) (lf 16980484331)) (node (lf 3277117) (lf 118760409694256) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 1098993765584617552) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 8043483056850111528976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020456222141603906) (lf 7822257252446690033710) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549861) (lf 7453367386077380771848) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940485) (lf 878297595318222876) (lf 9731940485) (lf 9731940485)) (node (lf 62125695639569) (lf 837761893560287256) (lf 62125695639569) (lf 62125695639569)) (node (lf 136354476007636) (lf 1135043458425127032) (lf 136354476007636) (lf 136354476007636)) (node (lf 141304224719085) (lf 801722100888240148) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 46731190509573) (lf 105564794544174) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916399583387) (lf 1008900885000749084) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 860290892853379092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 118758262308900) (lf 3326229) (lf 3326229))) (node (node (lf 221207) (lf 963883583041880142) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 8265123222106065813544) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449927759) (lf 118760410701892) (lf 7449927759) (lf 7449927759)) (node (lf 3440975) (lf 16375513136) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 783715955024183312) (lf 11208417415) (lf 11208417415)) (node (lf 102816082665643) (lf 927836090902626320) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 9150666020136072118318) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 9002956938666584981512) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 1134996726765027356) (lf 9731956875) (lf 9731956875)) (node (lf 1548467) (lf 131952938975256) (lf 1548467) (lf 1548467)) (node (lf 16980336853) (lf 8265123246295321624660) (lf 16980336853) (lf 16980336853)) (node (lf 2105595) (lf 9002857866071852417044) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 927841589735833654) (lf 5838921751) (lf 5838921751)) (node (lf 106115557187741) (lf 9298140883638609985564) (lf 106115557187741) (lf 106115557187741)) (node (lf 7986798663) (lf 860280998322323492) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 7748515307749944885286) (lf 3490079) (lf 3490079))) (node (node (lf 1826959) (lf 1080980469741125716) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 105565331488822) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186161) (lf 1564752) (lf 70926084186161) (lf 70926084186161)) (node (lf 3359067) (lf 107764756545596) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 111063828348996) (lf 1597573)) (node (lf 1351843) (lf 1135026965952036954) (lf 1351843) (lf 1351843)) (node (lf 44535523139655) (lf 136352328155256) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 7231754255613330292744) (lf 16577896691) (lf 16577896691))) (node (node (lf 1006739467) (lf 1116999919636250640) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 1008911879311720464) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443416773) (lf 1116998273187381306) (lf 16443416773) (lf 16443416773)) (node (lf 8389615731) (lf 118756651433996) (lf 8389615731) (lf 8389615731))) (node (node (lf 79724190736521) (lf 1116985074618228776) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388647) (lf 1008919572671741976) (lf 12282388647) (lf 12282388647)) (node (lf 1843297) (lf 105014769737770) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 129752305074196) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361555) (lf 981886984287633466) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 9150368779262130241576) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 105015306240048) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 9002956957358282653738) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 1062958370958999622) (lf 2483134469)) (node (lf 56628540153895) (lf 837748699420622864) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465169) (lf 1117012565899018330) (lf 5436465169) (lf 5436465169)) (node (lf 68727329300565) (lf 90169080578056) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7453250302387237781643) (lf 117660831105048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 9150593946049359642640) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 981902379396579414) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084845) (lf 738671705970737172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161191059) (lf 119858311487578) (lf 14161191059) (lf 14161191059)) (node (lf 136352328237224) (lf 864783497901178908) (lf 136352328237224) (lf 136352328237224)) (node (lf 1876163) (lf 860277698176778252) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 1098968476816900132) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 123158188548192) (lf 86322065875085) (lf 86322065875085)) (node (lf 5704818693) (lf 1008911880922333224) (lf 5704818693) (lf 5704818693)) (node (lf 16980517101) (lf 882808887433527356) (lf 16980517101) (lf 16980517101)) (node (lf 3227973) (lf 118760812396592) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 107214061027363) (lf 15838576720) (lf 1105927)) (node (lf 22542605918217) (lf 6420223621556246741008) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953392339) (lf 1116998272382074926) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 107761266884616) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 105564056289308) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 1080956277062172696) (lf 1466419) (lf 1466419)) (node (lf 67626072629275) (lf 8043744299713359953998) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980549869) (lf 945837291111579668) (lf 16980549869) (lf 16980549869))) (node (node (lf 10537312403) (lf 954870335063883822) (lf 10537312403) (lf 10537312403)) (node (lf 138001260044443) (lf 864786796436111388) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693605) (lf 891794096455729172) (lf 7315693605) (lf 7315693605)) (node (lf 3473689) (lf 8707809048879858073636) (lf 3473689) (lf 3473689))) (node (node (lf 778263) (lf 1008919579315667022) (lf 778263) (lf 778263)) (node (lf 5436399685) (lf 9150666016837537234984) (lf 5436399685) (lf 5436399685)) (node (lf 16175194343) (lf 13154115652) (lf 16175194343) (lf 16175194343)) (node (lf 3162451) (lf 107764085456946) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271623) (lf 837759150552727568) (lf 13745036271623) (lf 13745036271623)) (node (lf 129205167038635) (lf 1116987275252531216) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135043605) (lf 963875885588070454) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 134149546344456) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 94569274826792) (lf 11745222795) (lf 11745222795)) (node (lf 12685041813) (lf 954858784151683096) (lf 12685041813) (lf 12685041813)) (node (lf 16980386005) (lf 9150666041026793046100) (lf 16980386005) (lf 16980386005)) (node (lf 2056439) (lf 972885281584218132) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 963877534855512118) (lf 14429642887) (lf 14429642887)) (node (lf 16980091067) (lf 783720904437121064) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 882795693293994020) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 118758396526630) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 981902379597906006) (lf 2214830097) (lf 2214830097)) (node (lf 15772278987) (lf 1008906383632629814) (lf 15772278987) (lf 15772278987)) (node (lf 13577380161132323242032) (lf 14093639762) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3490139) (lf 111063291478076) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 1098986069003206724) (lf 1597575)) (node (lf 1351717) (lf 1117015865977405536) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929432590) (lf 1080977171810222158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 6051198663690790535176) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885804043) (lf 107213658325016) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674252) (lf 7822347307946563190800) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 9150566947541339553850) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 846753701128798220) (lf 8255135803) (lf 8255135803))) (node (node (lf 79724123619464) (lf 100067102187574) (lf 79724123619464) (lf 79724123619464)) (node (lf 100617327796375) (lf 1080980466318344216) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450596896) (lf 1826879) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018081) (lf 8707610890496253411364) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 12550627475) (lf 12550627475)) (node (lf 12953559201) (lf 8264961092519480180776) (lf 12953559201) (lf 12953559201)) (node (lf 68727060930667) (lf 115461539381296) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424567) (lf 11945787440) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 129755660517446) (lf 4630814725)) (node (lf 100617059377319) (lf 1008885487810838544) (lf 100617059377319) (lf 100617059377319)) (node (lf 7584096337) (lf 1117024660526923888) (lf 7584096337) (lf 7584096337)) (node (lf 16712114419) (lf 846751500763267080) (lf 16712114419) (lf 16712114419))) (node (node (lf 1206973497100812292) (lf 131954482479128) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 855780147877691534) (lf 756690501989793816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709622509781) (lf 1008926176184107098) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852675792889672658419772) (lf 8707601874500905631764) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161240211) (lf 131952939393136) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232307) (lf 783720903631814684) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892547) (lf 12818939916) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 103365099356196) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 131954483134576) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 8043708250025619996712) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 12819333180) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424585) (lf 655408) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2617434119) (lf 117658683621443) (lf 134154512400466) (lf 2617434119)) (node (lf 92919941079177) (lf 8264898028930557345808) (lf 92919941079177) (lf 92919941079177)) (node (lf 133605361377491) (lf 8855364992568851546158) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 9002902895471056437256) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973575) (lf 954870333855924252) (lf 1140973575) (lf 1140973575)) (node (lf 12550856883) (lf 100067101294616) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825607806998102042) (lf 9298140911126400680014) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056887) (lf 7231925398996240449556) (lf 1056887) (lf 1056887))) (node (node (lf 14295408773) (lf 1080971124630487086) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150619963546) (lf 1008911880117026844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443613413) (lf 945837291984273428) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 134151425392676) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 1135020366734786638) (lf 1319055) (lf 1319055)) (node (lf 1477224662940811272) (lf 105564794617902) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16040943791) (lf 1098986074036666436) (lf 16040943791) (lf 16040943791)) (node (lf 3342675) (lf 11946033202) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1677860873) (lf 927831143100301328) (lf 1677860873) (lf 1677860873)) (node (lf 8633913991695816810658) (lf 8264925050528321617936) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119311307530437) (lf 1135012671428460598) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161204) (lf 7231790286609372577804) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 13892968591) (lf 105564391890984) (lf 13892968591) (lf 13892968591)) (node (lf 1351829) (lf 1080963973643681816) (lf 1351829) (lf 1351829)) (node (lf 1745053) (lf 9150566962934502342742) (lf 1745053) (lf 1745053)) (node (lf 2023615) (lf 108861583835156) (lf 2023615) (lf 2023615))) (node (node (lf 10330320810210796666888) (lf 1080963977066709046) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953559197) (lf 927836092513239080) (lf 12953559197) (lf 12953559197)) (node (lf 1925227) (lf 14966620196) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 14496874534) (lf 3162407) (lf 3162407))) (node (node (lf 6509830161) (lf 1080981571400237142) (lf 6509830161) (lf 6509830161)) (node (lf 1663173) (lf 105565599924282) (lf 1663173) (lf 1663173)) (node (lf 140753663541484) (lf 1099000918718709842) (lf 140753663541484) (lf 140753663541484)) (node (lf 3408225) (lf 1098981670956695612) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 134153036005436) (lf 155653)) (node (lf 15101075617) (lf 1008926176385433690) (lf 15101075617) (lf 15101075617)) (node (lf 15906463885) (lf 1135009372222488634) (lf 15906463885) (lf 15906463885)) (node (lf 1990771) (lf 15838576735) (lf 1990771) (lf 1990771))) (node (node (lf 756683911430455428) (lf 963877532305375248) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739125925) (lf 8855256889685120040976) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916693) (lf 8855446061760190873654) (lf 14295916693) (lf 14295916693)) (node (lf 16712130777) (lf 738667310071709708) (lf 16712130777) (lf 16712130777))) (node (node (lf 26939175837705) (lf 1008898686447255592) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098981675118133396) (lf 119859653066776) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 778331) (lf 8855446081551400173658) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 945837291111841812) (lf 8658067577) (lf 8658067577))) (node (node (lf 1261025489527668744) (lf 105565599850554) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12684992669) (lf 1080958479844114472) (lf 12684992669) (lf 12684992669)) (node (lf 7181262891) (lf 105014769352746) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 7748434245155675324458) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3178869) (lf 1098997069488488516) (lf 1597587)) (node (lf 11611218085) (lf 1135039060579942512) (lf 11611218085) (lf 11611218085)) (node (lf 1071978770998051014) (lf 1117009267364134996) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 666607517010395144) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 107214866432024) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060971) (lf 8043735258429244735504) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311441748167) (lf 1008919579114340430) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 108861046964236) (lf 16846315739) (lf 16846315739))) (node (node (lf 1543675923) (lf 13087801516) (lf 1543675923) (lf 1543675923)) (node (lf 12953510057) (lf 1117012562409111576) (lf 12953510057) (lf 12953510057)) (node (lf 876645) (lf 891787499385962504) (lf 876645) (lf 876645)) (node (lf 9482761497348356702400) (lf 846766893926055972) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8043618171440365453450) (lf 113262785462350) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 7896044225443127574568) (lf 614467) (lf 614467)) (node (lf 1639378441399517284) (lf 882810542271004722) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440955) (lf 909834881834975280) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 134153975529546) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 774704907478597648) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 8264961095818015064110) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 1098953083654111240) (lf 16712114405) (lf 16712114405))) (node (node (lf 95117487743115) (lf 94568940011548) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189333009) (lf 94569274605592) (lf 26941189333009) (lf 26941189333009)) (node (lf 1117015867454570708) (lf 1135030264285593696) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16980599021) (lf 765693303735009300) (lf 16980599021) (lf 16980599021))) (node (node (lf 15944596496389) (lf 138551552737404) (lf 15944596496389) (lf 15944596496389)) (node (lf 94905178124558541550600218) (lf 954857689472204828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 860280997248581652) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 9002893903664964468772) (lf 3227925) (lf 3227925))) (node (node (lf 270359) (lf 954876381639639118) (lf 270359) (lf 270359)) (node (lf 118211393151111) (lf 8265096200508301541416) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 909834889686761540) (lf 7584211047) (lf 7584211047)) (node (lf 3293515) (lf 129756868476976) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 756694357259911184) (lf 13355786375) (lf 13355786375)) (node (lf 32438747488267) (lf 819749699845537808) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929188018558074372242) (lf 9150566940944269787182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 1098953083654373384) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 1008913529384468508) (lf 5301723143) (lf 5301723143)) (node (lf 133603213631667) (lf 117659287601176) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843419) (lf 9298239990318203011150) (lf 1843419) (lf 1843419)) (node (lf 974959) (lf 9002812830075578630164) (lf 974959) (lf 974959))) (node (node (lf 3691192343) (lf 878304194132918326) (lf 3691192343) (lf 3691192343)) (node (lf 173731159187514) (lf 8855392004271011168284) (lf 173731159187514) (lf 173731159187514)) (node (lf 15369543845) (lf 14966489108) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 846767994779959334) (lf 3408159) (lf 3408159))) (node (node (lf 1564827) (lf 981901280086278228) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 1116988376643207214) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974385) (lf 13557555274) (lf 1974385) (lf 1974385)) (node (lf 3473751) (lf 129754318340146) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 9002902928456405270596) (lf 1138821)) (node (lf 319523) (lf 1117012562409111619) (lf 319523) (lf 319523)) (node (lf 1941645) (lf 119859653738586) (lf 1941645) (lf 1941645)) (node (lf 8255332435) (lf 1099008064269221996) (lf 8255332435) (lf 8255332435))) (node (node (lf 92368641532038) (lf 1008913528579162128) (lf 92368641532038) (lf 92368641532038)) (node (lf 103915460010125) (lf 8855274904083629555728) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564368533) (lf 981890284366020666) (lf 14564368533) (lf 14564368533)) (node (lf 17249018073) (lf 882782497342357516) (lf 17249018073) (lf 17249018073))) (node (node (lf 82209907356971112272592904) (lf 1080956277062393896) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11437512784544503578662) (lf 138551351017496) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827035) (lf 9150666047623862812768) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 115458653700116) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959660571) (lf 954865386523361338) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 6862972514117985091624) (lf 516155) (lf 516155)) (node (lf 15906726059) (lf 12819185706) (lf 15906726059) (lf 15906726059)) (node (lf 3244337) (lf 107763548586026) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 7748542346939895201862) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 94567663861776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8781650092016033906830) (lf 1080981569856733270) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 9002677715489687502856) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11476885643) (lf 116559171977240) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 8265123208911926280208) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 1080980471687282772) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 14496661516) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 116561320181844) (lf 10134659219) (lf 10134659219)) (node (lf 2040001) (lf 774711505353768988) (lf 2040001) (lf 2040001)) (node (lf 1892581) (lf 9127583752) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 118758262046756) (lf 3293443) (lf 3293443))) (node (node (lf 10478020867438799962132) (lf 117660831973462) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1663171) (lf 927847087629516840) (lf 1663171) (lf 1663171)) (node (lf 139104127639725) (lf 14966734898) (lf 139104127639725) (lf 139104127639725)) (node (lf 3350935) (lf 13153894448) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 1769552) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 8264843985735028801552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 954868685796442158) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549845) (lf 882780299124572168) (lf 16980549845) (lf 16980549845))) (node (node (lf 95118293082253) (lf 819744752848519196) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369121227842846736) (lf 105564390883352) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1794139) (lf 8043735292514105196622) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 882786895388868628) (lf 17249050861) (lf 17249050861))) (node (node (lf 10182728842672787832836) (lf 105564793757742) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 1080958479038808092) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 882810540257738772) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 11006509092) (lf 3375385) (lf 3375385))) (node (node (lf 221199) (lf 981897979403911246) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 9298140890235679752232) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927727) (lf 118760409915460) (lf 7449927727) (lf 7449927727)) (node (lf 3457359) (lf 103366038880306) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 878297594512916496) (lf 13355901063) (lf 13355901063)) (node (lf 96218878664843) (lf 954857688666898448) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135158341) (lf 9298239972726016966702) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 14496628744) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 1135014318951071772) (lf 9731956871) (lf 9731956871)) (node (lf 1466533) (lf 136350985551896) (lf 1466533) (lf 1466533)) (node (lf 2072795) (lf 9150566961834990714964) (lf 2072795) (lf 2072795)) (node (lf 2105591) (lf 7305793440084505690132) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 927848737836482614) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472891) (lf 8855446047466539712540) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 105014366699556) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 107763280150566) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627507527822) (lf 1080980471888609364) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 927841590339813430) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722499121) (lf 778320) (lf 62129722499121) (lf 62129722499121)) (node (lf 3391835) (lf 9002893916859104002108) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 9002920942854914785348) (lf 1138823)) (node (lf 1368227) (lf 1080987066810892384) (lf 1368227) (lf 1368227)) (node (lf 61028331806795) (lf 138551351410812) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846332147) (lf 7748263089678137262088) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812045835) (lf 1134996725959720976) (lf 1812045835) (lf 1812045835)) (node (lf 846771849111306380) (lf 1080969473349779472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295802005) (lf 8265069188806141919290) (lf 14295802005) (lf 14295802005)) (node (lf 8389615723) (lf 9395634188) (lf 8389615723) (lf 8389615723))) (node (node (lf 88520417976457) (lf 1116999921246863400) (lf 88520417976457) (lf 88520417976457)) (node (lf 16577388723) (lf 1080977167783411736) (lf 16577388723) (lf 16577388723)) (node (lf 1585337444088922192) (lf 105015306608690) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 17249050849) (lf 134150351650836) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361547) (lf 981891933633462330) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 9297942731852075089960) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 105015977410608) (lf 16846250155) (lf 16846250155)) (node (lf 3309875) (lf 129753781469226) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 1098987168514834502) (lf 4630618117)) (node (lf 30239724199943) (lf 105562780139536) (lf 30239724199943) (lf 30239724199943)) (node (lf 62128917192783) (lf 1080987067414872160) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250681444) (lf 9002749773083725561864) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1155085) (lf 119859854393368) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 9298167898639304491024) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571222) (lf 1008923977160851542) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558125) (lf 738671708118220820) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013723795) (lf 119859855065178) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 8264898035527627112476) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 105012756086796) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 7231925407792333471780) (lf 3244301) (lf 3244301))) (node (node (lf 10537361557) (lf 123158390112352) (lf 10537361557) (lf 10537361557)) (node (lf 11953940565910645915652) (lf 1080969474960392232) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091565) (lf 909832140706365500) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260741) (lf 13556596784) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 107214597963811) (lf 16375513168) (lf 1006706695)) (node (lf 26940786663433) (lf 6715371526736136437776) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605092925651) (lf 1135012670891589678) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147507) (lf 8707745983091911983112) (lf 8121147507) (lf 8121147507))) (node (node (lf 11611119757) (lf 107215269888028) (lf 11611119757) (lf 11611119757)) (node (lf 63225878470707) (lf 1116985074618007576) (lf 63225878470707) (lf 63225878470707)) (node (lf 12765570287405265141786) (lf 8265105228598277226574) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 139104664527037) (lf 118757188304916) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14295408787) (lf 1008901984982138926) (lf 14295408787) (lf 14295408787)) (node (lf 7010609527555859234970) (lf 864791194482688028) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564549) (lf 909832138022010900) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 14496858148) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614215221262) (lf 1080977171206242382) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4765294601) (lf 9298239969427482083368) (lf 4765294601) (lf 4765294601)) (node (lf 16175194319) (lf 14966882372) (lf 16175194319) (lf 16175194319)) (node (lf 3227987) (lf 8707746006181656166450) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13745036271621) (lf 878304191582781456) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816082649227) (lf 1135001673762045968) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531287650685304852) (lf 1008911881861857334) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 107213927809064) (lf 13892706443) (lf 13892706443)) (node (lf 1548453) (lf 1080959575597105176) (lf 1548453) (lf 1548453)) (node (lf 2072801) (lf 9298239993616737894484) (lf 2072801) (lf 2072801)) (node (lf 2056431) (lf 107762072190996) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 981891933365026870) (lf 14429905047) (lf 14429905047)) (node (lf 103916399599773) (lf 819749701456150568) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577781927) (lf 945860936114782244) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 11140726822) (lf 3260709) (lf 3260709))) (node (node (lf 6509830173) (lf 1008923975214694486) (lf 6509830173) (lf 6509830173)) (node (lf 13893197963) (lf 1080963977670688822) (lf 13893197963) (lf 13893197963)) (node (lf 111225898279995991998988336) (lf 14966997074) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539291) (lf 118759872921660) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 972892981386952772) (lf 1204363)) (node (lf 1315073083908046852) (lf 1135030262339436640) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131405532717255) (lf 1117005968829251662) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 666607514862911496) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033287691) (lf 11544059928) (lf 5033287691) (lf 5033287691)) (node (lf 8707709974640019669132) (lf 8265069165716397735952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426780905495) (lf 8855446063959214129210) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599027) (lf 103363488743436) (lf 16980599027) (lf 16980599027))) (node (node (lf 87970662170764) (lf 107214598930486) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653868811560468630) (lf 1117009263874179096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450596896) (lf 1564767) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018049) (lf 765702099828031524) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111123) (lf 1080971125435793466) (lf 14698111123) (lf 14698111123)) (node (lf 17248559293) (lf 8855256902879259574312) (lf 17248559293) (lf 17248559293)) (node (lf 68727060930661) (lf 1564720) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506487) (lf 882808885621522480) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 134153707094086) (lf 9463472261)) (node (lf 96218610196615) (lf 1080943082922508304) (lf 96218610196615) (lf 96218610196615)) (node (lf 6510223377) (lf 1135039059036438640) (lf 6510223377) (lf 6510223377)) (node (lf 16980549875) (lf 882780298319101960) (lf 16980549875) (lf 16980549875))) (node (node (lf 1206980094371930122) (lf 136352529055768) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1071961176664260774) (lf 94568469200920) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136903762043093) (lf 1080983770222166106) (lf 136903762043093) (lf 136903762043093)) (node (lf 14020102025499227619388) (lf 9002749779680795328532) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14161436819) (lf 131954482970736) (lf 14161436819) (lf 14161436819)) (node (lf 67624059232299) (lf 819749700650844188) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892515) (lf 9396019212) (lf 1892515) (lf 1892515)) (node (lf 3244303) (lf 7748515306650433257508) (lf 3244303) (lf 3244303))) (node (node (lf 10805813397) (lf 136352328081528) (lf 10805813397) (lf 10805813397)) (node (lf 5839118407) (lf 8265069178910537269288) (lf 5839118407) (lf 5839118407)) (node (lf 15906676909) (lf 12617244732) (lf 15906676909) (lf 15906676909)) (node (lf 3457353) (lf 118761349333040) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4765048839) (lf 119857706909763) (lf 15839461484) (lf 4765048839)) (node (lf 11342766217) (lf 8855193839290336739344) (lf 11342766217) (lf 11342766217)) (node (lf 120410953375891) (lf 8265096203806836424750) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896951) (lf 111059801817096) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154255887) (lf 963859940924637212) (lf 3154255887) (lf 3154255887)) (node (lf 16308953267) (lf 102266124582936) (lf 16308953267) (lf 16308953267)) (node (lf 14698569931) (lf 8855446074954330406990) (lf 14698569931) (lf 14698569931)) (node (lf 1056863) (lf 7305712375291212873748) (lf 1056863) (lf 1056863))) (node (node (lf 954848892909928580) (lf 1116999921649516590) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 1080969474155085852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 118760074805268) (lf 15906676933) (lf 15906676933)) (node (lf 3440925) (lf 9003074047650059616292) (lf 3440925) (lf 3440925))) (node (node (lf 1564833) (lf 1135020368882270286) (lf 1564833) (lf 1564833)) (node (lf 180324605132808) (lf 927837192293302318) (lf 180324605132808) (lf 180324605132808)) (node (lf 16040911055) (lf 1099000917779185732) (lf 16040911055) (lf 16040911055)) (node (lf 3424597) (lf 1098976173398556722) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2751602697) (lf 927848735286345744) (lf 2751602697) (lf 2751602697)) (node (lf 8633859947400709554314) (lf 9150368766067990708240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134704738771155) (lf 8855364996966898057270) (lf 134704738771155) (lf 134704738771155)) (node (lf 206716776947830) (lf 666609716033650700) (lf 206716776947830) (lf 206716776947830))) (node (node (lf 1187857) (lf 107215269986344) (lf 1187857) (lf 1187857)) (node (lf 2007205) (lf 105565598990360) (lf 2007205) (lf 2007205)) (node (lf 2072733) (lf 9298140915524447191126) (lf 2072733) (lf 2072733)) (node (lf 1958111) (lf 9002902902068126203924) (lf 1958111) (lf 1958111))) (node (node (lf 10330320810210796666888) (lf 1080971125167358006) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980123837) (lf 954857690277511208) (lf 16980123837) (lf 16980123837)) (node (lf 7449976939) (lf 1062954526426628132) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 129753513033766) (lf 3162411) (lf 3162411))) (node (node (lf 10805813393) (lf 1117010368419266646) (lf 10805813393) (lf 10805813393)) (node (lf 15906463941) (lf 954865387127341114) (lf 15906463941) (lf 15906463941)) (node (lf 16175186156) (lf 1769663) (lf 16175186156) (lf 16175186156)) (node (lf 3440993) (lf 115461338054716) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155659) (lf 3162467) (lf 7748524331441874059332) (lf 155659)) (node (lf 1008911880453062800) (lf 1080983768276009050) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1941701) (lf 113262583971918) (lf 1941701) (lf 1941701)) (node (lf 7852679251) (lf 16376127604) (lf 7852679251) (lf 7852679251))) (node (node (lf 79174032212100) (lf 981874338628845584) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460059277) (lf 864793392700669968) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704470319301) (lf 9150666024534118629430) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303956283609) (lf 972867688861040652) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 44531361882121) (lf 1008913530189774888) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 123158187999256) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 9150593986731289870426) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 9932767252) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 107215270133818) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1116987276863143976) (lf 16980091053) (lf 16980091053)) (node (lf 16040960235) (lf 860290894329774122) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 9002812842170206535722) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 129755526299716) (lf 7158066364012550996100)) (node (lf 15369314469) (lf 1135043458626453624) (lf 15369314469) (lf 15369314469)) (node (lf 999912930287337614) (lf 1135023665873649748) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 7748299118475156291592) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 12886237208) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 8265096187314162008080) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415315) (lf 1080977173152399438) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315707) (lf 111060070252556) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 113261241720910) (lf 3422724115) (lf 3422724115)) (node (lf 16711688375) (lf 1135026961187029016) (lf 16711688375) (lf 16711688375)) (node (lf 876647) (lf 945830694914506760) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 882795691481890852) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 116561118781524) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 8264979106917989695528) (lf 680003) (lf 680003)) (node (lf 1639378441600868452) (lf 945860937054306354) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506491) (lf 107757508788272) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 118761349333072) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 864776900026007568) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033618231379) (lf 8855256906177794457646) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114389) (lf 97865662087176) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731940491) (lf 94568469520412) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688745) (lf 783718697226534936) (lf 62125695688745) (lf 62125695688745)) (node (lf 136354006221012) (lf 1117024661869101168) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067180221) (lf 93468420816916) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 46731190542357) (lf 878301994572759086) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124557991190806554) (lf 963864888726962204) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990819) (lf 105013292957716) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 108862657576996) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 954876383787122766) (lf 270351) (lf 270351)) (node (lf 127007486173319) (lf 8855392010868080934952) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211023) (lf 909834883244310596) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 134154915053616) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 94568939913232) (lf 11208351879) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 837764098355052560) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206032956583854226) (lf 8855446057362144362542) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 972892977360420872) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 1080971123422527516) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 119858310889496) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980386011) (lf 8043744303011894837332) (lf 16980386011) (lf 16980386011)) (node (lf 974943) (lf 846758099175309332) (lf 974943) (lf 974943))) (node (node (lf 5838675991) (lf 105565331415094) (lf 5838675991) (lf 5838675991)) (node (lf 12953559227) (lf 8265105201110486532124) (lf 12953559227) (lf 12953559227)) (node (lf 1099008066820014244) (lf 1098983322371915796) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440927) (lf 103365233573926) (lf 3440927) (lf 3440927))) (node (node (lf 1237135) (lf 1008922875703066708) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 1135002775152721966) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946257) (lf 13556768842) (lf 62129856946257) (lf 62129856946257)) (node (lf 3490135) (lf 134152364916786) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 909834882237677636) (lf 1204357)) (node (lf 352291) (lf 1117012567442522202) (lf 352291) (lf 352291)) (node (lf 129755929673868) (lf 123158188621920) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255332403) (lf 5460866824533992112136) (lf 8255332403) (lf 8255332403))) (node (node (lf 92368641532036) (lf 1080953530431176720) (lf 92368641532036) (lf 92368641532036)) (node (lf 130304812884133) (lf 927847086018904080) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704738771141) (lf 1008911882130292794) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153058410315284696) (lf 909804095509233676) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 82209907429036952849072140) (lf 1080971124227833896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11437512784544503578646) (lf 954876376337989656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827031) (lf 9298240000213807661152) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 14496727060) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107144219) (lf 954870335869190202) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 864786797241417768) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 11409285162) (lf 16040943819) (lf 16040943819)) (node (lf 3326257) (lf 9002893906963499352106) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 9002920943954426413126) (lf 2483101701)) (node (lf 1368103) (lf 783705503086870544) (lf 1368103) (lf 1368103)) (node (lf 6510223439) (lf 1117010366875762774) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 738665111048454152) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624369291) (lf 116561319460888) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 9150566924451595370512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116164807) (lf 1117009268706312276) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 129751768203276) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 117659288232022) (lf 10403094675) (lf 10403094675)) (node (lf 2039977) (lf 6420223628153316507676) (lf 2039977) (lf 2039977)) (node (lf 1925349) (lf 860268902083624972) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 11006246948) (lf 3318163) (lf 3318163))) (node (node (lf 10478020867438799962124) (lf 119859653664858) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1728707) (lf 954868685393788968) (lf 1728707) (lf 1728707)) (node (lf 15906726061) (lf 1098983324385181746) (lf 15906726061) (lf 15906726061)) (node (lf 3547567) (lf 1098986069003108400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 129756868477008) (lf 13221798021)) (node (lf 1384489) (lf 8855139796094808195088) (lf 1384489) (lf 1384489)) (node (lf 102158438020455122562727954) (lf 1008911881324986414) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443547861) (lf 7748515291257270468616) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537279629) (lf 878301993364799516) (lf 10537279629) (lf 10537279629)) (node (lf 1369155862660497448) (lf 954855485616750616) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 67626072694859) (lf 8265096221399022469198) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224653501) (lf 909808493555744788) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182981044251920580612) (lf 107215270035502) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 102816351084699) (lf 1116987276057837596) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 882786897200971796) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 1098968476817162276) (lf 3408153) (lf 3408153))) (node (node (lf 778267) (lf 981897981551394894) (lf 778267) (lf 778267)) (node (lf 1035945575395639430) (lf 8855446054063609479208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449731119) (lf 13153894463) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 7453367409167124955186) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 819744752043212816) (lf 13356032135) (lf 13356032135)) (node (lf 129204361732267) (lf 1008900884195442704) (lf 129204361732267) (lf 129204361732267)) (node (lf 46734814781461) (lf 927847088569040950) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 1098997065461956616) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 94569274605603) (lf 11745239183) (lf 11745239183)) (node (lf 1466517) (lf 138550008840216) (lf 1466517) (lf 1466517)) (node (lf 1794205) (lf 8855446078252865290324) (lf 1794205) (lf 1794205)) (node (lf 2105583) (lf 7453367392674450538516) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 954863187500105782) (lf 14429642899) (lf 14429642899)) (node (lf 12685107373) (lf 9150666010240467468316) (lf 12685107373) (lf 12685107373)) (node (lf 16040911047) (lf 860290893927120932) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 9002893904764476096550) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 1117009268907638868) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 954863188104085558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926083956785) (lf 134153237332048) (lf 70926083956785) (lf 70926083956785)) (node (lf 3440987) (lf 108864268189756) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 13153992772) (lf 1204359)) (node (lf 1400995) (lf 1080987068958376032) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 954876382243618894) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 76974940848136) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 1135014318145765392) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674276) (lf 1116998270368808976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704470204565) (lf 8265096210403906191418) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615707) (lf 1062926485121531916) (lf 8389615707) (lf 8389615707))) (node (node (lf 720655664502898824) (lf 95669055676462) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12282290327) (lf 981901273039798296) (lf 12282290327) (lf 12282290327)) (node (lf 1585320401457250336) (lf 107764958093380) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 17249050817) (lf 6567788577942053109796) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 864791195287994408) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 107764957872176) (lf 15772246187) (lf 15772246187)) (node (lf 3326259) (lf 882803388063301680) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 9002956972751445442630) (lf 2483200005)) (node (lf 56628540203047) (lf 954842291477086224) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 1117015864433901664) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 91268592222216) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944059559947) (lf 123156241842200) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971407) (lf 9150666003643397701648) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061472918) (lf 1080981571198910550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 972867689397911572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 123156846370912) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 8855193845887406506012) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 860290892316508172) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 97867541135396) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186381) (lf 131954281570416) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369674949) (lf 1116998271979421736) (lf 15369674949) (lf 15369674949)) (node (lf 16175177901) (lf 945860937725395004) (lf 16175177901) (lf 16175177901)) (node (lf 3293509) (lf 115454224498736) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 13087801379) (lf 14497235026) (lf 2617319431)) (node (lf 26940786647049) (lf 6862945479326081286160) (lf 26940786647049) (lf 26940786647049)) (node (lf 118211795902611) (lf 7822347324439237607470) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147495) (lf 9002893888271801679880) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 927848736091652124) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11289920813158002606098) (lf 1134999473395925016) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12765696389844703002650) (lf 8265123242996786741326) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445872513900345131196) (lf 9932505108) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537312389) (lf 1008913530592428078) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 927847086824210460) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564517) (lf 909808494965243924) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 1062968270321975332) (lf 3522841) (lf 3522841))) (node (node (lf 1319067) (lf 1080977173353726030) (lf 1319067) (lf 1319067)) (node (lf 5436399625) (lf 9298275998224501112872) (lf 5436399625) (lf 5436399625)) (node (lf 16175194287) (lf 1062957277017636932) (lf 16175194287) (lf 16175194287)) (node (lf 3277139) (lf 9002893911361545863218) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1677795333) (lf 105564056190992) (lf 1677795333) (lf 1677795333)) (node (lf 129205167055019) (lf 6715398548333900709904) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531287650685190164) (lf 1080969475899916342) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1693423836756623476) (lf 666609713886167052) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 11745222791) (lf 783718705078321192) (lf 11745222791) (lf 11745222791)) (node (lf 1548437) (lf 105565330522136) (lf 1548437) (lf 1548437)) (node (lf 1843357) (lf 8265123247394833252438) (lf 1843357) (lf 1843357)) (node (lf 2056383) (lf 891794095449096212) (lf 2056383) (lf 2056383))) (node (node (lf 13745439023113) (lf 1008906383028650038) (lf 13745439023113) (lf 13745439023113)) (node (lf 139100906021037) (lf 837764099965665320) (lf 139100906021037) (lf 139100906021037)) (node (lf 15503777959) (lf 12819136548) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1098969576328790054) (lf 3309861) (lf 3309861))) (node (node (lf 2214797329) (lf 1008923977362178134) (lf 2214797329) (lf 2214797329)) (node (lf 15772377291) (lf 1116992774689718326) (lf 15772377291) (lf 15772377291)) (node (lf 13577380161132323012656) (lf 1062964968028889170) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3318163) (lf 12617121852) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 115461874925636) (lf 1335435)) (node (lf 1315106069458231330) (lf 1135030264486920288) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 113813078204559) (lf 1135020367338766414) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 6567707497755597504520) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 13087637528) (lf 5033517067) (lf 5033517067)) (node (lf 1062952877763625100) (lf 8855364976076177129488) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12617996332616565440534) (lf 9150666026733141884986) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599019) (lf 882782498147827724) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970662170760) (lf 102266125443130) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581239) (lf 1135023662652096536) (lf 1581239) (lf 1581239)) (node (lf 17248821465) (lf 666607518017028104) (lf 17248821465) (lf 17248821465)) (node (lf 17248952545) (lf 93469494558756) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151776) (lf 9150404808059149271080) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13429788193594314408036) (lf 778288) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 103359462211632) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 13556645962) (lf 10000343173)) (node (lf 127005338443943) (lf 1116971880478343184) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965201) (lf 1135043457082949752) (lf 7583965201) (lf 7583965201)) (node (lf 16443662549) (lf 74772159791112) (lf 16443662549) (lf 16443662549))) (node (node (lf 1206980094170578948) (lf 138551552344088) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176664260750) (lf 105563585478680) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136904298930391) (lf 1135026965750710362) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020102025499227553852) (lf 7231871355800711905300) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 7748434236364146507923) (lf 136350985904248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 837764099160358940) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 1098983321835044876) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 972885282657959972) (lf 3440913) (lf 3440913))) (node (node (lf 10537312397) (lf 136352529645688) (lf 10537312397) (lf 10537312397)) (node (lf 6912860231) (lf 8855364989270316662824) (lf 6912860231) (lf 6912860231)) (node (lf 16980484269) (lf 1062954528037240892) (lf 16980484269) (lf 16980484269)) (node (lf 3539273) (lf 14093533232) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9597689991) (lf 138551552344099) (lf 16376332404) (lf 9597689991)) (node (lf 11342749833) (lf 9150341744470226436112) (lf 11342749833) (lf 11342749833)) (node (lf 133605092909203) (lf 8855392014166615818286) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986798647) (lf 118756383260680) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301739535) (lf 963877533110681628) (lf 5301739535) (lf 5301739535)) (node (lf 12550824083) (lf 12886310936) (lf 12550824083) (lf 12550824083)) (node (lf 16846119123) (lf 9150593980134220103758) (lf 16846119123) (lf 16846119123)) (node (lf 1007735) (lf 7453286327881157722132) (lf 1007735) (lf 1007735))) (node (node (lf 1237015) (lf 1135002774548742190) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1116998271174115356) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 118757188689940) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 846767993437683750) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 963886879429279828) (lf 1826977) (lf 1826977)) (node (lf 180325276237832) (lf 954858790057574446) (lf 180325276237832) (lf 180325276237832)) (node (lf 16040911023) (lf 13289119814) (lf 16040911023) (lf 16040911023)) (node (lf 3359063) (lf 115460666966066) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2751668233) (lf 954852740864573456) (lf 2751668233) (lf 2751668233)) (node (lf 8633913990596238000266) (lf 9297942718657935556624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311307530389) (lf 8855392018564662329398) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716776947828) (lf 972858892767887372) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 26939175854093) (lf 927848736896958504) (lf 26939175854093) (lf 26939175854093)) (node (lf 2007189) (lf 113262583201816) (lf 2007189) (lf 2007189)) (node (lf 1135030266031145116) (lf 8855446079352376918102) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 1958079) (lf 909808493958610964) (lf 1958079) (lf 1958079))) (node (node (lf 1261025489527685140) (lf 1116999922186387510) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115557073053) (lf 963864889532268584) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315742795) (lf 1098983323445657636) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 846770192460939306) (lf 3309867) (lf 3309867))) (node (node (lf 12953329821) (lf 1135024764781297750) (lf 12953329821) (lf 12953329821)) (node (lf 13624713357) (lf 1008908582655885370) (lf 13624713357) (lf 13624713357)) (node (lf 140753663541484) (lf 1769567) (lf 140753663541484) (lf 140753663541484)) (node (lf 3473761) (lf 9002956967253887303740) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 108864805060676) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1080983770423492698) (lf 1335331) (lf 1335331)) (node (lf 1613965) (lf 116561118855252) (lf 1613965) (lf 1613965)) (node (lf 7852679219) (lf 16375513183) (lf 7852679219) (lf 7852679219))) (node (node (lf 756683911430455428) (lf 981891930814890000) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304812884139) (lf 7600896307069098344464) (lf 130304812884139) (lf 130304812884139)) (node (lf 14564368581) (lf 927847088837476410) (lf 14564368581) (lf 14564368581)) (node (lf 17249018101) (lf 91268860657676) (lf 17249018101) (lf 17249018101))) (node (node (lf 44533509398541) (lf 1080956277062172707) (lf 44533509398541) (lf 44533509398541)) (node (lf 30239992635415) (lf 131954281152536) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 9150666044325327929434) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 1098959680724140052) (lf 8658067553) (lf 8658067553))) (node (node (lf 1946378259) (lf 927843788759089210) (lf 1946378259) (lf 1946378259)) (node (lf 9298023808194401632412) (lf 1135001675372658728) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16846266603) (lf 882810541734133802) (lf 16846266603) (lf 16846266603)) (node (lf 3178801) (lf 846770193803214890) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3277173) (lf 134153572876356) (lf 1089541)) (node (lf 15369347237) (lf 702640708586242064) (lf 15369347237) (lf 15369347237)) (node (lf 1071978770998050958) (lf 981902378054402134) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867123) (lf 972858892499451912) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476787339) (lf 13087801368) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 8855391997673941401616) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311441748119) (lf 1135020368680943694) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250203) (lf 9395896332) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 113262785298510) (lf 5570207763) (lf 5570207763)) (node (lf 16711606441) (lf 1080987063388209176) (lf 16711606441) (lf 16711606441)) (node (lf 942187) (lf 118756383383560) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 90165322580004) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 116561320345684) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 8855274917277769089064) (lf 1614019) (lf 1614019)) (node (lf 16175177963) (lf 12819251250) (lf 16175177963) (lf 16175177963)) (node (lf 3522875) (lf 945863679390810160) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 14093533264) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 7822122127965194256400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026200147) (lf 864793394713935918) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664461525) (lf 103363220307976) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95117487743109) (lf 107213927710748) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695688721) (lf 819747494782369816) (lf 62125695688721) (lf 62125695688721)) (node (lf 136354476007638) (lf 1135039060378615920) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980598973) (lf 9002776801278559600660) (lf 16980598973) (lf 16980598973))) (node (node (lf 46730922074117) (lf 837765199141748782) (lf 46730922074117) (lf 46730922074117)) (node (lf 103916399648939) (lf 981879287236476956) (lf 103916399648939) (lf 103916399648939)) (node (lf 1597603) (lf 860285395295158292) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 945846087204864036) (lf 3293461) (lf 3293461))) (node (node (lf 778273) (lf 963883580894396494) (lf 778273) (lf 778273)) (node (lf 1035945575865442498) (lf 9150539916047970631720) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584210991) (lf 945863686705791044) (lf 7584210991) (lf 7584210991)) (node (lf 3359055) (lf 15838576688) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 107213927612432) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 105564660170768) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 9150593962542034059310) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 115457848393736) (lf 16577880279) (lf 16577880279))) (node (node (lf 81605370723237347941498886) (lf 1116999920441557020) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8929061901273685835922) (lf 123156845821976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794261) (lf 8265105231896812109908) (lf 1794261) (lf 1794261)) (node (lf 115457138689183988937637950) (lf 103364025614356) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175943) (lf 107215270101046) (lf 3691175943) (lf 3691175943)) (node (lf 106115557187757) (lf 9150566931048665137180) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892455) (lf 1099000914557960212) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 7305793449980110340134) (lf 3473695) (lf 3473695))) (node (node (lf 1564815) (lf 1008922877850550356) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 837769597792239670) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926084186193) (lf 115461539381328) (lf 70926084186193) (lf 70926084186193)) (node (lf 3539287) (lf 882808886426894396) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 7748542345840383574084) (lf 1335429)) (node (lf 417827) (lf 1135026963804553306) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 131954281644144) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 6051162634893771505672) (lf 7718199347) (lf 7718199347))) (node (node (lf 1138699) (lf 1080971122617221136) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 954868683783176208) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 1080969476168351802) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056315) (lf 76971183046668) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849072136) (lf 1116985074618007587) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11437512784544503480342) (lf 981897974504865816) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827023) (lf 105013293342740) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 1098997066267262996) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107389979) (lf 963872585778118714) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 8264925063722461151272) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 1098983323848310826) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 11409162282) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 13288210502) (lf 1409392645)) (node (lf 30239724216359) (lf 819734300642705424) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965263) (lf 1008926174841929818) (lf 7583965263) (lf 7583965263)) (node (lf 66528306045013) (lf 972867688592605192) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13624500363) (lf 117658683621400) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 8855446040869469945872) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 1135023667215827028) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 134149814779916) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 117660831809622) (lf 12013707411) (lf 12013707411)) (node (lf 16711688361) (lf 6715371533333206204444) (lf 16711688361) (lf 16711688361)) (node (lf 1990885) (lf 666609717040283660) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1062939679261065252) (lf 3326211) (lf 3326211))) (node (node (lf 10478020867438799912972) (lf 119859855229018) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1613893) (lf 963875884648546344) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 882810542942093372) (lf 16175177957) (lf 16175177957)) (node (lf 3178821) (lf 13288128560) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 134154915053648) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 774711504548462608) (lf 26940786663461) (lf 26940786663461)) (node (lf 102158438020456222074355730) (lf 1080969475363045422) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513108) (lf 972885280778911752) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11611021453) (lf 837759151358033948) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 1008898681950502936) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 50033349713947) (lf 8855392031758801862734) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249050813) (lf 81369229557780) (lf 17249050813) (lf 17249050813))) (node (node (lf 10182981046450943836164) (lf 927848737299611694) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 1135001674567352348) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 891817739512496148) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 115459727441956) (lf 3424537) (lf 3424537))) (node (node (lf 188431) (lf 1008919577168183374) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 9150593959243499175976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 13154902084) (lf 16175194347) (lf 16175194347)) (node (lf 3342673) (lf 882803388868755506) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 1080958478233501712) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158293) (lf 954868686333313078) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 129751499767816) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 94569275613224) (lf 13892722831) (lf 13892722831)) (node (lf 2007219) (lf 105564793585688) (lf 2007219) (lf 2007219)) (node (lf 1843413) (lf 9298167936022699835476) (lf 1843413) (lf 1843413)) (node (lf 2105535) (lf 882786896194338836) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 954870335600754742) (lf 12282159239) (lf 12282159239)) (node (lf 12685107357) (lf 9298239962830412316700) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 882810541331480612) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 108862791794726) (lf 3195173) (lf 3195173))) (node (node (lf 2214830105) (lf 1135023667417153620) (lf 2214830105) (lf 2214830105)) (node (lf 14698537163) (lf 963870387358842934) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323242064) (lf 118761349439570) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3473755) (lf 909830484191166524) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1062957271447371844) (lf 1335431)) (node (lf 1466531) (lf 1117015863829921888) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 1008919577772163150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 9002641686692668473352) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 107212852920344) (lf 5033271307) (lf 5033271307)) (node (lf 1062944631225090188) (lf 1135012668878323728) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 8265105217603160948794) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389615675) (lf 7231925394598193938444) (lf 8389615675) (lf 8389615675))) (node (node (lf 720655664502898824) (lf 107214062059566) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16577388711) (lf 1008922871206674456) (lf 16577388711) (lf 16577388711)) (node (lf 1585337444088922144) (lf 115461539487826) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018097) (lf 91270471270436) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698127515) (lf 1008913531397734458) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 7822239234749645635624) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 111063492804656) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 118759201587248) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 14497136710) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 981863889643962384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434513) (lf 1135030262943416416) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 93467615510536) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944059559941) (lf 123158389325848) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384938639) (lf 9298239956233342550032) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 1135024766727454806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619436) (lf 90169885884436) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12013756563) (lf 123158389948512) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487963) (lf 9150341751067296202780) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990887) (lf 882810539720867852) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 846766895268331556) (lf 3293453) (lf 3293453))) (node (node (lf 10537361549) (lf 131954281152579) (lf 10537361549) (lf 10537361549)) (node (lf 1026937276495052932) (lf 1135012670488936488) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980484325) (lf 12616982588) (lf 16980484325) (lf 16980484325)) (node (lf 3342661) (lf 14496170032) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 12886237251) (lf 1098997070428012626) (lf 2617368583)) (node (lf 11342766245) (lf 864783497095872528) (lf 11342766245) (lf 11342766245)) (node (lf 133604958691475) (lf 8265069182209072152622) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147479) (lf 108860778528776) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 954852741669879836) (lf 1171471) (lf 1171471)) (node (lf 11289920815357025861650) (lf 95669054717976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765696389844702937114) (lf 9150566958536455831630) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1056891) (lf 1098959680723877908) (lf 1056891) (lf 1056891))) (node (node (lf 14295474325) (lf 1080959579020197934) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150620029082) (lf 954868684588482588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778560549) (lf 945860935041040404) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 129753378816036) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 1117005970372755534) (lf 1319063) (lf 1319063)) (node (lf 5436383241) (lf 819750801236213806) (lf 5436383241) (lf 5436383241)) (node (lf 16040943823) (lf 1062957271447494724) (lf 16040943823) (lf 16040943823)) (node (lf 3293523) (lf 111062620389426) (lf 3293523) (lf 3293523)))) (node (node (node (lf 22541666230281) (lf 107215269789712) (lf 22541666230281) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 864786795630805008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564368595) (lf 1116998272918945846) (lf 14564368595) (lf 14564368595)) (node (lf 1693423836756623476) (lf 6567707499954620760076) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13892706439) (lf 878301994170105896) (lf 13892706439) (lf 13892706439)) (node (lf 2007229) (lf 954863182198259736) (lf 2007229) (lf 2007229)) (node (lf 2072789) (lf 8855419057754612645974) (lf 2072789) (lf 2072789)) (node (lf 2023663) (lf 7748524305053594992660) (lf 2023663) (lf 2023663))) (node (node (lf 18143619751945) (lf 1008913531129298998) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559213) (lf 105564660367400) (lf 12953559213) (lf 12953559213)) (node (lf 1108016365720617126) (lf 11006631972) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326245) (lf 9002956955159259398182) (lf 3326245) (lf 3326245))) (node (node (lf 6509830169) (lf 1080981569252753494) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 1135007173199233078) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 1098993770618060882) (lf 140753663541484) (lf 140753663541484)) (node (lf 3375457) (lf 1062952873400860732) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 9002956971651933814852) (lf 1597579)) (node (lf 10773348921001831055364) (lf 1117024662070427760) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717199) (lf 1008922876307046484) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 7231790284410349322248) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 95668450738200) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 9150512881256066826256) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 954876383585796174) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 107761535320076) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662154376) (lf 12886311075) (lf 87970662154376) (lf 87970662154376)) (node (lf 1499305) (lf 1008923970718318616) (lf 1499305) (lf 1499305)) (node (lf 15101272225) (lf 860277697908342792) (lf 15101272225) (lf 15101272225)) (node (lf 17248952513) (lf 8707628904894762926116) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 1135014320964337722) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 864793394311282728) (lf 1597507) (lf 1597507)) (node (lf 1639371844329750628) (lf 129755190755376) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359035) (lf 118759872757808) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 1098989367538090058) (lf 11074084997)) (node (lf 100617059360903) (lf 1134986279256260624) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 864791195690647598) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028069) (lf 118756382998536) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1206980094371930116) (lf 878294296783290396) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1071961176664227982) (lf 954848888546885656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136904298930389) (lf 1080987068757049440) (lf 136904298930389) (lf 136904298930389)) (node (lf 139105067245805) (lf 7748380189865518874644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1220629) (lf 136352529481848) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 105564660269084) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 860277698713649172) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 107763145932836) (lf 3457297) (lf 3457297))) (node (node (lf 12684861589) (lf 138551351337084) (lf 12684861589) (lf 12684861589)) (node (lf 5302181895) (lf 9150512894450206359592) (lf 5302181895) (lf 5302181895)) (node (lf 9298240007368016167084) (lf 1098983325056270396) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162443) (lf 1098993765584617520) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 89619861536784) (lf 134156257230956) (lf 10134560903)) (node (lf 92919873962120) (lf 9297915697060171284496) (lf 92919873962120) (lf 92919873962120)) (node (lf 8929206034056162730178) (lf 9150539919346505515054) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 9127460872) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154239499) (lf 981874339434151964) (lf 3154239499) (lf 3154239499)) (node (lf 16308986035) (lf 113261241024536) (lf 16308986035) (lf 16308986035)) (node (lf 16846119115) (lf 9298167932724164952142) (lf 16846119115) (lf 16846119115)) (node (lf 1007727) (lf 7748434233061047418900) (lf 1007727) (lf 1007727))) (node (node (lf 1677910035) (lf 1135014320159031342) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860061) (lf 8265069172313467502620) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 12819005460) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 91264834207782) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 963886881576763476) (lf 1269911) (lf 1269911)) (node (lf 180325276221448) (lf 1008901985586118702) (lf 180325276221448) (lf 180325276221448)) (node (lf 16040714415) (lf 13288333382) (lf 16040714415) (lf 16040714415)) (node (lf 3408215) (lf 9002956961756329164850) (lf 3408215) (lf 3408215)))) (node (node (node (lf 92918464454791) (lf 954870333050617872) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 864791193677381648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916741) (lf 8265123229802647207990) (lf 14295916741) (lf 14295916741)) (node (lf 136905775554777) (lf 81373255860236) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 44531361898509) (lf 963877533915988008) (lf 44531361898509) (lf 44531361898509)) (node (lf 12684927125) (lf 116561118134296) (lf 12684927125) (lf 12684927125)) (node (lf 1826911) (lf 9150593984532266614870) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 7748542319452104507412) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1261021641035644936) (lf 1135007172595253302) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 139101174472877) (lf 981879288041783336) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315742763) (lf 12819152934) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 882798990016774186) (lf 3326251) (lf 3326251))) (node (node (lf 12953329809) (lf 1135024766928781398) (lf 12953329809) (lf 12953329809)) (node (lf 1941707) (lf 1080966176693944378) (lf 1941707) (lf 1941707)) (node (lf 17181843694) (lf 1827032) (lf 17181843694) (lf 17181843694)) (node (lf 3490145) (lf 14497054780) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p30509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20142944769901214a23b3c8070a51074e3b481d28ecb1d9c0e947618ed6074a39dc76503a51cbe3b081d281cf1cec07340078e5e001a395c72b000d1c9e39380068e4b1c94003434587160d121a0c38b06810d0e1c5834289b3140c26c44d58a06135224fc505093d1276282849c8943141425044198a0e10621f3c3a307cd0fae1d183ea87cb0e8c1f2444d874a1132892c5010a2d144e28085128a2b140428a425984b2449288ac39322290ede1d383b6a213084c8845113842a444a881c3932205432e2ba90ca8a3307e428c50ed8b0643b2888c1ff21b5433631090cca1370e8484d42218aa20882843c397210d420e1c9908285770e5c15d42c1872e0b02215c50f085509de10a827684f7085413d4279842a09e21fbc3ab07ed109628784248847143c21144298a1e10a218dc3950635117e1d6845e86b70e4c1ad435587260d521a9c39306a509261098248848b084c122424b8426092a13ec21504f9119e1d6846688c30eb423042438426090a1e6c3a9079912de28684b6896b143425a44b38a1a12ca834c39320d10b9e10b82e684ff085413f43cf87520f3a1e5c3a907950f1e1d483c687930ea41e44465875a1192258c50d096141ae2e9906a89c3142c270510f8aba444287dc21521f5151e2a3910e870307f41c051378baa17fa89ac11d00ca091a899c17d22631fec3a7c8310e9d0af612182490ade0af2897c2b901ea03b404147638ec6074a3a3c7f50e8e0532896c79b0fcb20043f2479990621e62895c06503d544a675e8634a03706540e04ebd8f6a20a26edcebd1bb53da60fe839c9e1343a441442b78dfe0adc0f54ef181ea03c40124ebf9d7e11bc2358ef09d7f3c24238901a88c70eb42314ebd9d7a3afc2388f689d7b11bc2358ebca24f0e5c0769086a24b084401f91090a5608aa891c18b03554486238846f2039447e07481eaa23b1c2c2829117088a1fa43f58847107a1fdc3ef85170386127a88dc70b1fd644660f9880303561d7e3d6875ea22f063c34c844509a9445635083548a37140428d43b780820eda873c5d10b9e15227fec7fb105f20c44174feb8a0207cc28b4fbf9c8e38540d38e289eef158c87344638c42118a7b6c3ad074e125a6fcc7110b661b526edcec11eee11b47b64d679ace37e42368dda9dd33ba47fe846d1fd53b5e7d68ed708da3efa231c13b08c5134e0c6844509a5444e1d585950a914446022828f0455443e29c801904910d5e1c983568eff1eac3bf510da20e4422885c015010544260308248a20f15cc2b786fe85ab083c16a5105858e3142881c6a106ad44061d68462a1ff00f404450fda016404c2089018855f036c157435987260d6287dc595015e09f287cc1fb0196046a15fc397057d43de15d90f58bba17642a450f3a0420f4c81b50f18e0a1aea83bc3a30b0641dc87650ef806643aa876c20d013a099a875c54f07651ed63fa87b4a1d31fd43a347498f561d22873c04d0455439629a85370d5941b62ba906c884f14240778426a1c710fc38685c721c31ff440e881b0be9437e3908203073943762e3838f058e036c1564817907620f440b50db81da046a1c0c38121b31c541ce45198a021c3421f8518a1af07fc1ce47d58a9a1f5286ad0790ed9434e34d870f0dfd3d7e1008f5e8a431c84290478f813a099208fc8350f1d046608f81d9023143461628a768a4314241018520a05303bc08b4f419e8215542a890289e833d042a68f42a19f15342a79018a19b04ec233430d871a0c32865c31120d94326022822a8f03211c3c050c783b6079c08b50c58a0214640d487598ff21a7641e87588d371a7434d8548a18707fc7afc0ed023938f67938f5f04a238f2115c2110455091e1098246a0db084c83650c1831a135a85fc5c7058a17d2840c50f01f2420285ec0ed02311ffe40087fea177010c0958024a173142c1c986ab0dfd42de0ff8114a14f14a485385a2a16b11c4092814ea16702ac29d85390a6a09fc0cc8024a16317542fe50af8d421bfa856c80d0ee142ae3ee88470e9542a601481050171429e4058835100908861048031044142962be859ea147082411050a18d6a148a406c82b1019427e35a8636a13b004c00580848f7f1efc41a876ca137154c01b8471076542662378127029d425e2aa8220a12b07cc0e985170ec2211c3fb5093829e1dcc3a2c8130e8942460b28657211f0604846c67b21171d4c4008832a113174c2fe50878baa0afa300c38d02c61964187867b0b4b1e5c423882c811b028c06a408b811a002404545a18a121482291c5a50a4616822fdc5fb0dda1802842c57d0b45420e3548354825704b409581eaa103177c213507f872e0af283ec50f0bbe10aa839c50f084d1dee839877a902b1b9c2fa8845108e205283dc8350f7d41e641a877a8fab1ad42d147298e521f523c8c7290f2141de1f4872d0ef941d62d187bf20e720d440547c38ac6157481242b9872e0ae2396c72d0f8541c6247906e8ef320d43bc506f874e0eda39fc7fd02df207439f416b82de05ac012439d87220e72836c06d049141ae28583ef084d41a61b481fd0739419e3cf88471071419603f80810049087e104821ea0c71bbc374819506ad41864dc8877058e2532739d0010bd63e8270cc257053938368308e0d005200b47394e0da0c238640188e0ca0c300ac01780351c1d) (ReplayFast.packedGroup 6 0x49643cec79d1005490618e83292222028c10a80ed03fe49041ce86e90dda0afc2a390c30076018488480250a6a496c13e819905ba0d5a92dc0cf222149061949111014603b41b28377235209f429a9240a177028c10a90baa47710e491d515da2ba4492427c697109d49660b18659061d495e0b984b6a4ab1a548c0525383ee0602928c6570ced493e0b1816517dd49360b19246832306440e04139827204d40f5524b80820222924c00b00260222923c70b235f07dc8d75245a0fe0ae42ee8329063a4422921c37b21b1490688490c2953f2a7c218843d19c12a7e55a842f153d48fe37485fea3c301e48f051f184f6175c8f8523d885e337291dc42d19c148e62ef80f90851483e0b4920ea46f028c91ac58b04f548ce21d842d153d043639f810c8ecb1d9408651a7a34e043a0bcc73b0e9e05e2909c5df242548c615c81e5063548be03c8180a45b164c13e522b830248a63a9879aa40f481c0d55227807a0212912c41724471f2c3fe522181a6070290fc1f7227548760b984b4a4370b245c2513ba24a44ec35d52198f3a1b9a90bc23b235146063839180a42b3bc415f521381f20afa908c1cf021d483e32f830ca41b420487d9142a36746cc3e4484b90961d6a905c1690cbe2082904d1910359481e3ae87a4a327062c34b9193035948163a7873aa407464435d520180ee44728ffc26b20fd47f62ba806d079946661b39198a3f709a48a1c0f9228547e639c87b6a3ef00f48868024a3eb44ec89251f383c204728f8c59520e5476e0f9814523b63faa8f7c69d0359125624a906ea3db05140d451eb8fd61fe28dfc5b3216146668cc8269073a07540ec91bea3d307641ce51e78fba47963fb851a8f231c7c86b41938322064c832415f82c2057c16a87910e4d46ee0c591baa3c706440c98024a3770d7c8dd51e182c6060286cc1ff21b11d960b78764a3bf01ec3a051dd8a36476e8988182a3b3168c8ebc7391021475633386fe8c37186c37f51d383fa474638f839ca39f1bb415f51cd87d21cb43b351cb806602f28e4c06301091aa63548358a38f1ee41ee51c583e247048e1c35f0b954706383851aa33309a437486ed06b207848cc50e3858e438a8dfd1990de60d628dec18b23771a5c1a151b98b1609e28dbc71f0bfd46d63dd87fca3671f84250514980f2043a2f9d1490be546c60fc8079235f146c8d6d131030144f6386913d0a3146ae037822d04bd46a615c82bf0bb209f28d3c73f0a35031e04080c7023146960728418a3471aac27051a1828a05f28cfc0c7018600928cec169094121262da85fa8b971a5c0c5838b0e0e07cc28087f70ff21e7c34e882706860d040d581ad0d7a1aec42480950afe181c092859f101641e408f852904ca0b5432e85cb0ed5170e08f852905aa19742e1876aa33703b48ccc26920fd465e34e8762a32b0fdc20651938d7a46463af8842a31f08048c6c0ef0239462e0c784d6a31309fc14b518784c20a5a8c2c061048d460e2e980ef2112046c2019072a30344f428d517f82ca06028a7d14f02f545f62e28416a2f7078408b51798d2a135a8bbc551044245d685685a2a2bf07cc8af5173819a07ec8b1517187de42028b7c0cd023545b640f85f4a2d705140d55169819e046a8b3c17b0eaa1fca8b2c1f30a35458e077811aa2c303b483f515f8a3245763ac81aca2b716c4844515981da45128abc01304f945560b7810ea0d703bc83551538b8a0eec20c5151830606ac8a7c69d0e9945360c686952297111426a51498a361ffc40f514781da09a48a2c5d520fd450e2ef907e8e83043c3a085f4a2831a5426a513fa24a44f635e913b904e1fe289cc519223b1cfc087477f8efe1da288bc76b0fed443602e805f03d520860e988068e831d0441050f78ba610a2875c0130105434634a8800a18b037408750c19e4a154c79850b58e0e449284bc46b1d9542562da90b0a0ef175415d484f868621363d3880290971d3c0c048498d76153435e42b7872e0ada423c50121290af610982bc908b195c88e483d872e43da41dc213221920de0f990c489a7140c26945178e16145a41ac503222d20c604e9076855f0e3c157482b8592434240ec3a121d51e3e2c1878e9003140c86047f5806a425a3f8c55521451eb601b90b48437082410d42ad871e0ab2133c20d04cd0996106826487db0e8c1f6430f871a0c3a11bc20b046d0fa61d183e886170e3418542ab871e0aaa10ec20904390b5e10782d687670e841d9444b874a112a224c3a50891113e1d2844e89af140c26b44178a0e105a3b0c7ad0ec11e9e3d687a68f3b1eb43ce47558f5a1d523a0c7ad0e81074e40081d28ebb20043ae47cd90021f323d5c8010fe11d4e4008752800f1eac003478d8f561e323bbc7ab0eed1ce63d587388f2b1eac3ca472b8fea1caa39bc7f50e6d1f5e3fa87d69037207440d47cb903a1f2a3ddc81d0f751e0e40e87828fb720c43ed47e190621f823dcc8310f71209e41e883a8fd720f43f547a1907a1e823b5c8470ed51cbe423872e8fd3211c3f447dd908e1f723e3c8470f8d1e7e423879e8f2f211c3cb48139026209a3d4c8130f51039e41580e68f8320ac3e0478b90561e2a399c82b0e651e2641b87888a5320d42944725906a1c923e8c8350fa11b9e42786e6901321243734807909a1b9a402c84b0dcd1dae42286e68a53)) (q (ReplayFast.packedGroup 6 0x1dc43c5877310261db408f857f06ba345413b820b07120e5c1c8860705ae18dc19e833f0d6606b46ca82a512961d5c12785c3059934b6092827705220bdc6ec860725ea34b26a9c5550acd34f618184891b91149613b92f5024a00d46a78dd9043604943b6811f05aa183c2408dc6813302642928d3d1a95353e2aa8607043e351e16a8d43823e1db269ecd751a6e34f42b382771ad2361c10587f50eda41e43c784011b8534f613b8d371ad24bba696c0350aaa35b410f456785ee3762292c0991aea01542928d2d0ace155c01c827725e24bfc10f456788e20bdc69e4525a57a14946a3847105ee36b2292d2bd1a86149423882f71c09149613b82f71aca14941278d448a4b356c2358d570aae00e413b821f1ade1db429285670ad641ec6a784a3078e0f34207801508c2132c26d8d53013a0fb26b7c55700720e8413b820b0c0e087c3b685290b0610046a94d439ad2350c23882f71b1d35b61c983910eea1dcc8748813029e4ac431b4d69850a4a7a3adc82f0eb534d60948d349a93155c01c90a29a6b183c22640999aea02646d78d350072155c6b687750f6a35bc6de881d1ade36f401c85571a9235b43b8880d08da11c46da8dbf0c2a35ec6c292d10af214b46b44d7b8072155c6b6876d20f209dc10584011b664c1c3c74d73a58a201a6b7c0390aae35b43b692c31b0a41e413b820b1b260a843c784031b6535b613b821f049e364a04ccd391aea01546e783031b4e4af404c8d5e86c3001416b40998072155c85187730f5235b419a8099028a0d826b6c0390aae428c3b8880d1b164b442bc852d0a7a35a49618e009ad3168c357864f0d1237ea3b4c2d70f2a1da2152c27707120a94153882081330e4c1c88afa80af082c04c8057000d34fe098815a9a6314f432742f1a5661e4a02ac05505d60bc41778d7c85e301541758d6f1bba34c417892df1a7e4aa46b99305081635ec84f930885e30bc42058d7a85e314f49688d690afe4aa46b9846b0c0a4be469f82f11ada1ad431b8825101a1f5297cd2a91ae611ac30292f9105218dc35a930985d235b2983c2a11b254c1697c8828a6070a0494f53018ef208da97dc7b32135377602a8ddd0aa60bac6b74ddd80aa0bbc1758d7c80ab01542ab85551bb9015602a82ed25f54bfe1278d32a5f709dc97f930125f6093c6cd52fb80724bea980c2ef1c094bce01c92f2a5ff4aa46ab82ef1aca11ac6a2803904ee093c97952fd83ce076c08d52fb843e1dd497cc7b52135015617692a904ee34546e38d4b006a377402a821f25eb093c6ca40558c0a11bc09383a504ee082c1c4876d0eea1dcc3e890e91026112c2269099029a18d431b865702ca1a540c681ef0e0619ec848883300aa1eac0e987250136135a84fc46f0c0a427a968c393072e4b42979c21f25e34acc3ba52ef9b0e0a846ca52c387260e5c2c592d09bbb0bbc6ec4d7f843a34a6856859e84ef4bc46bf8d29251209346cd82771c021544979821d0ee2203497a859e84ef09dc97880390062373c2048d3884ef35fc6949289049a4b0c6ee92f1043609dc69c84091b9e0f446f4427784ee362c04a92f100624bbc6cd42779afe0e541cb8d2900c2092c29a92891b360934978839304ee09fc144808f1a7200c410d92ef8eea1cdc05c81071bd134a69778d28a5ef4a8410f52ef9afe4b0c9778ddca5e715fc2be8d8b259a378a978d2f125e635d297ac5eb1bd14bce12b8d7ea5e335fc94492c31bba34a4977c3d51bd14bb61798298a5d70b1c57752e98c2a4402973c393072e4afe14e82930b1609fa13bc393072a0e5c13c92bf04ed4b96141929aa5c7373c2ab8d74a5c31e6439d52df87260e5409782e6a5bb059492892dba11605f296cc2c718954b5e2ac86d10c9d4b563d98607102618d2969c4db08bd4b46051827ea59f025405c52cd87260e5c965c595015e09fa964c58307d14b1e3f284a0a58b141c07281d2a5870e541cb92c18aea01b412552bf8a6a004c12552bd8072155c1d987b70eee428a95dc76d0eea1dc483d8737101a0fa405c84370b3d4ab604b92aca573128c95bc06307994ad604b90a8a5671ed41d952b1834a1abc1c352af8f361d4c0be52ad8eea1cdc05e52ab8c2a193a954c393072a4a9e09d862105cd461e0599186a54b20342d152a384364a8694c80b8a53f0e4c1cb9296a53b01342b1906ea5370e4c1cb91b8a5331ccc3b8449580961252896d12d24d54a5e0518276a52b183c094844aa527157c24683b6892b157c24a5291a14618d44098772a51f012c837528d8abe0eda945c6070c694a261ca8397250f0184121528587161a5c3b5522183b2078491052838a6e0f2c22e461f842a084c15d445d88ba12da30dc61f0c354a0634b86bca3ff009477891fea4ff07c40d6527da0fe0afc136823d0a9149ee10092798e3a1682912c1f901ba489428d513b8e0e44ea93bc1f700f210ec8ee527581d203ac012527383161a5c1a052718cda0c6a937c37d073949b60fc843b0a3549ae32f8169061d49a615f91a90dda41a2922c35f17fd49060769241248a430a92fc1650cae127a3d1c7990f451e8634b838b0e0a2ccc5cc8bbb237a19643d0850724bd499e7d783d31f55499616886250605498e2198adea4c33f1c73782551ead497e2e28808a3270d7c8c9525d8ff61ff4417881b0cf61b8c2f7525b8a36) (ReplayFast.packedGroup 6 0xbe47738dbb1b6e0bac0a68fca867b2e1c1648a72829b0494303857f041a17a42f58471006e0e84358909b0f5e1edc08f85c30a521d2487082d70fee1d5c32e87ad029a0cf428d880702c606b40e980fd14d94d166078c130bd63fd49a1c6b520a51f0e3e185611ead4cf6392867a8f871f0c1128f56a65b196498fc5ef0cf620bc40c4e4381da0ae23e1d0010f863d5a68ac7fd103617ba3e1c6f30dda1b5482f87c31c860bac1ab81d5073a303a3e1c2f91e224c843e1852d0de61bb416282c91a2a0bac7f1932d073a4c7c991532d88e2301c5ec8a6701da0ae499e8ead034e13e459f4d15a6421bb4994932d1f2634549918bf9066a3f8a993c0ed03f60472992d325264d4d060fd81c0a6431bcc3768b8726824c845ba534186be2ddc7b48b2aa67f018c1e5533da1364b1430381250f5e0ccc08f82d6a6770c7460753398c0e049416b532d8a5a4cb299bc2ef06ad4cd62ef9304a6670ca460753298a5a14ac994533185d60d5a997c1fb02294cb61759326a65704948704e439c863da460753298566091c009827aa64f1bcc1aa8357056602ac13d5325862220ea991c39d1ed2390c16481ff148629941af8a72a6432ddc175839d263f07541ab45678de61bb42b3531d87fa395a721cb4b248a30ea68ac52f0a560c4468a801505cd0e961d28e42889b11bc2264d7f8aa235fa166c60f059947fe30f91fea4fb43d493e51dd83ee477291fc6f3247d12760b4849c9ab700c46ad4d7d8e0635f2696c54d1a59355e0148d56a44b10d4912521f8e0e487a8f0c1f523c146c621d91b090774a2441d531ba616219296fc1f925bd4c66018821e9adf0e4c6b753178a9e42128a9c42f22a5145e2808516a62b1c2c30048b18cde22c2242c55f09091176333845ca4e70d7c939531383e64702877c3a121dd1e3e106878ea46f0a2491b50f781de43da988c329070d4c3e7c782a11ee54c360ea81e102354c2e16188ee84cb02542bf8264a43b19bc90e526f83fa49ba186c65906194c262fd840902314a0e020808499b701f49294a9d802a05b49414a9b953a2a6c218843d19b52a6e54e8a9b085e2aba2c6c58d07ed2a7621d8439085a2a72983c4f909da1192982c56d0795495e0fd80eb03d5395e92b8e571ca14bd612e808aa4af4bd492b52ff9e960f547a25257a4ae405297ac3d725e94be681d83d120a54bd61e9902ea4af0f548034e579cbe0f4472b4d2184ee09441278d208a1f143c07781ea9163495c0b9847b096922be45788b10a9133fe280850519fd4bc61bf90d8a5df175c2a452df858e036c21f810d0a314b4606e84370b8a1062962c0a304f94aee387868ca567080408d516981de07fc8b452b18b8a368a954c18d22f54a9641a91e7a3d614528dec1f3035545ee0f981aca25b1c2c92850e18c0e0b5286ac70b03ee479c92f50cd8592043a857c25d01111fd610487f521aa1e3a84cc46925391276896849ca12700fc0445075979a10b45de4daf808236ba784c0a304f5390e094860f0ed138263af86e69bff04a416b4df3834a1abc27e4dd38b1609f26e3c74b0301370e01e8daf84b636526d5c06321fd35e62ad906e8a13162c2df40e381c6370c6ff85090a1a19142634d638cea1c964178804889b18146d9909881c7038c6e98dff089a1c92393c7290e4d11362438dfe81c73824226846901c5113622680370072358c17c8d7888c34a94412444d9c12154c1d987b31026113430284610c6934d60fb870b1a334494285cffd0cf51186284850d0ce636ba226c44d1c12154c1d987b310261ebc08f87b71b8e346428684ff0a1637cc1d690cd1b5634d46b184611bfd34d630387490aa60e843d681250c6e18d40f7818d0c1a0b5c16a84d506be058c3f687f30f321e9c3b0925900ae46f2226ce090aa60ecc2268d351be5118623e84609a6b38243d988130f6e1d242a98d350d5e390c23b8dfe9c87143428583ad219a36ac284846109fa358c0d287ac9a6b3824286850b075a43346d586070c6d1f460b281f70e0e44cc892444d9c12154c1d987af0fa2181422681271ac634d41768daa81c711c423580e31ac53776286850f1b0d376623c83b69bab0c0436a4dc9815e16541fb4dc79bfe370c234848b090e11dc2448d631ba637cc70481270d6700dc359909a9b8737fc392c5090a1a1302071c4611be5038607080e30e4936f6417867a9b673c2431b4daf898e37fa359c6b30f6d36b6870851a9b4f19f47fe85129b471c3421f90e10a313656030808888c31434285813108c1361e03183c89b0b1aac0d0835895f70d7c57d460d8c1a1a5c16b4d7d8a0218b428b8ffd0ced35ee1b89102890b12141db4d6f8e2242ba6b6c1d522f5016e02d82368c17182c30783409ad308843ebc0970afa4aea3a2c14f0e8a1cd23c9c7d70f2535960838e429ab7069c84990a29aaf041405f4d53852e0a741b6827e9a97025c05c4d43899234f438b86fe832f065c2704d3d899219942604d37812e15f41f44d2da13e069c41490e921313456188824892971a8436a46b38e9205322b3c6490da9149633792568713025c2be907507d10b3609482d71a86428a152c24f043d02666ba82a5013211a495e42a5813211a46ba805504ee368c69b8d4b0a4a0c1c1848d3d1aa634b46ea8567006a01546d181251a6e35a46c390a30eea43a40a7814d03de))) (q (q (ReplayFast.packedGroup 6 0x40c239fc1f90a361cfc085405b8ad6016a118cc0f00e20cb418f8c1115ba1c240dacbe90cb219ec419875323c2299a060c43d085e29a2038c071018208c40da47978e961b6431fc797061d08c60ff938a836b05345bb80c100e2303c12a93370bbe301407692b3181a10cc386852f15ba1bf437d86f703ee46bc28d815d02ca1fec60487b9036a0f7459f83b903f612dc09c9306836b476c95e83de835f00c49678189a532087a060c071029a086406086ed03fe06241ce40c1981e053410c80c103130bdc203856481830304376818909e608c20c4c071029a06d406093370bbe3014217824f019a2cfc7fa835f17f214b47049244818305340da825500e206246079337181a06bc0608b3f0e1a13dc60391db15b906be99b85df180a10cc38686f30dda1b54312863f1b4e30420c4c14d036a01c40c48c0e818314ac060418984aa093c059854b0b824cdc6068c130bbe1c346028433019a2cfc98981f30fee1fe43fe87c70d3a206c2f7859910960d740d7917b255200d40e581892146105c3df83ea9097170499b85df180a10cc38693130ffa206c2f780ed0a5a1bcc425835f0d6a2fe46c2811d1c133dcc37986fb0dda4c926c2c1d502260d5c1778e6290974c4c3fc869d016645ec954818b18162fe46c293291ec506d603880b316ee033459586ed03fe0e741ae8b830b82490c195831d06ca2e1c5618b8516e62dd438281ef02c619641c6818b0d2e06d45c0924500de212c0d641b58a0238248bd40c181da07ec06081b506de4e7c8d44071829a4e94537935b0bbe306406e850700e2093c11285c1273a2d2c0f8832b063a2ba461c8bf326e64c5486f8c32a74b01c49ad85df044a0b245348507049e170419ec32b063a4d2c90d8a630e120e3432c931524b229b43cc90df100a0d941bd8a650d2e0cf20c1c67d10661d4c0bfc183038605fa9d1c1c903554e7611286ed00e70de47b440718a9601c4039939ca74313dc5bd539d844a0cac18e836506f62e0c9ad85df0b821cae7a68a4f16f20cf45ba8ac3170a2dcc0f8850701ba1c141c5818783161a5c9b840738a9601c41bc822480e34d6c2ef82250dda437c7b48b8316560cac18e8209149e2de4478939d17022b0c10e8b8516e603743868775071a058c926884700e601c40c381890e554e7e37986fb0dda1bdc9ae82b6835f4c4c3ac81aea73b293c21b8b78a73711c495e4f4d9e9a2caa9add35b170629bc1618be0844b089460753998a564cd4296852b0bc24e5e1e580f505714cd69be806d26694e5627084fca72714b42959157a1b6455a9c8c4c9098e11dc25b538f833241929c6c40d09ce02bc1fb538b8a5a14ac8889157a2ae046a9c4c32d09914e1e02f84b6a70b132445884c6a7071c2c2854e2f9c5e3d241eb8f3ca70301b418f824aa6ff06841ad537d80da091a9bdcca5085a32fa9aec06926b94de632c908d23c14d1e0789346a6ef19646be537580d612ac1e64f1d9e3a3c129a8c4f709913c762f58f109c6707ec0668e328f87130423284b6829b4d4499987c326a205340458c0f0a5a14ac9208be1230a3c5c1508f1d249209ea9b9c36506f60de418e8bff18762d2c5f9838b03161a5c38193718cb2058c410536f8656303a9b4c6890ac90e66030805f063505369a887c3029a0e649b44e2d9d06040c716439986520e629b6c70b26d707dc28d439987324c845c18a6f00f638c29b4d351181d4d9e08c83fd08494d961648a6aa6b74d6c16282c914c14d8e56b82c515854d860b191aea64314b42959320a6bf4a144165357a6ae390a9aec31504914d6e52782c716e14d6603c807d149d4d5e1a491a8a38f293c03e8a2a8f93471c3e45355980a0eec60451b5a36a146a9a9d24114554d463e180baa48b0804296852b1ebe49129a7cc1117d24cb6384932ca69b08042d040bb81763d5a9a5ca2b05922b0a9a4c1f30a154d1e05182b8a68b44cc28d521ba43629c299bcb77058a2f62719ce332647079408a5321a186491608e915781de17823e1c2f3029918d65ec82c714cd05360a687c28a17142c28d414d8de61bb40a685611e7218d4607839d1ed207545a59157266e49128abc64918753d9639b8d4a8c6b18d40a64f4d8592290a719c52d0a561bf46b681150a1e03b42f047a18d121ac624484c88c6b158405d43a188d213f20a6c6f30dda1b540a683a10c6a30ec35a8f588c6b1bcc37686d5029a0e8435885eb0bd21e8419790df073a0c8c0f68635187a30dc5fb8dbd9b6e146a3d0c6f30dda1b540a683a10f421ad46094dbb8cb219ea6dbc7fb017f19646de40bb8bd63d2a000c0bf000202ea3d0c5eb1e991ac637686b118762e0c35a8c0f073a07fc5748a6f00ee022c71946b18dda17ac11886358d6a3d322e1c2ed03810e860a68f3884630cf486b8c12845310d460c422594ce0b245bb414d8de61bb436a8225268a1bcc376839d03aa0534990933126450536376839d03fe07640ea852d0de61bec801814d17062ba453780770586391c5f0822905d60c7441d808306ae455c15c414d85f23b9c2b18fe90dda0e740ff81d503da3da486f854b0b8217ac2f4833d0d62426c3d787b3102605342cc8f8926523d94105811f0ac63fa417c8ee708e20e846dd8db70a5a152c37982eb063a3f2c1ab8607024a170c13c85290c6a438416b87f70bbe08c428d87a0829b) (ReplayFast.packedGroup 6 0x2fa236cc65f02d21bcc37b87e10f321b626dec1f71b7944ce0fb814522663faa9accb77067b490419e534b80764aca934c525075a114c87a472b88a6132219ec5d50bbe17049f9832b21be4d2c9ac808b1a56486c9a5872b067a29bc60c81f524d10cf669582c9067a0bcc1278e308e572e0c1bd836506f20c7439553f38baa4d2c9ac808b0bbe2a6c72f520f842a084c721467d8cfa3d4a36cc49f241e110c16886228cfb093c7bc46798cfa1b6433c534ba6962ba290dd21b18714fc631686baa7df10b460252c7877605a496353bfa77e2e029a4c70b26914eee9dd8b2aa7db10b453453eb94d60b0c5bd481f903e2e1a0bfc17f0a294fa6053827aa7cf13840ef84b6a7cb058c66d50aba156494a8c8c1f702c64f323f1c1690fc52e968c881aa830f0e3c5dd8bcf0a0e1c0c8e9831d06ca2ccc5cc8187174947d68fa9280a6bf19649af8dbaa7c71a5c40247e38776197c3f14451898e1144264411584f6029c08a53e182c64f729efc24f1c694f7638391aea7b711e425b52f9a5f2409a9a7c22f0d2e4d3a9ecc31d16e511462288524a7af3d2c1278f72a26b461489a418781ca07bc0c34f1784a6095478b53d583ee35f431686dd243d01c69e78070a7a74b6c33b53d18e16146a9e7c5af0bf54f368998514a797040c8ed53c994ce2ddc1618bd8a78f05cc18d53c5863a298a9e1c42d0e16477275bc2551d6d4f0605f818b0e75474e1bc91d2a77f29b41618bdea77b28ac1618ad694e32e1453882c317c54eee52182c31671207e53982c317c901c640f807115d1207e038881f27760ca49a553bba4824ee61949362a76f05a424f5399885e4cb29c9c43926594d1e9a391a8a71701dc9265373a356493288cd1190a354c8621f843314d145ee0fb81f514b12fbe3858bd082ff1d648bd4071903e0ca440f807121be2fbc0bf85c126b6177c1958a6f187230640fa850724d303749b94071903e0ca45f7817f00e215749ad808b0bbe2a6c9d38b8282ff207c03886ed0b824e4c5f7935b0bbe4c8493482030b42165c9ac80c102fe0cac90d526997de4e4c9ad85df0116207c038855b0aba14ac54d8e57274e0ee49cc933507960ad400992691e9a07bc5c08b79149e1c3428d922325a14c8618e881e97df01c440f939303fe14b429592410bc203bc990938b0076100c04487e780c610922f7c3d11e7d05fe38485ef0fce206432c86570e9e1ee4417817f07be19f42388bed09722fba9d9c4390f0d4ebe0b1870924a64eb63a988331b754e4e194881ea69f0e3432f921924d546ce0b1930ea2df07ec8b747e3a36610620e2c3bb27264d3c3f181c50f96106240fc81f181d4d3e0b293931b0b42ac0c0481f903e08947c980ed0bbe36140384da788664eb26c2cc050b2e17042178add275a4ed4606481fa76618d42ef93af1b0a01bc03885590dda1bdc40f83270d1a12f456e8c0517d21284604481f8a5636149d986350bbe4cfc9d780710b6e177c2cb85c10182299c6088c130e1217bc40c881f105e1f346d3934f1cc2487425c8c06a7674ebc038852d0a564ecc2f0931f81da4ed23f3c709263d12860b183bb0cbe12843f187e70f961d548a981c503014ed620592b2a7670804077840b02354ebe0388597275d4ec621c8bdf0bbe10bc60b53af8b82303456e8439275b07dc3c3539382ca4e4a922c2d91af548160e488369b0b481411292451b0938ce79f82551ca136167199205176636142ef8ca500e232fc216855d274d4eae0ef831aa753058c1864e33a40a08949228e32a74f3d2c12a8e5e9c6748141128d850bbe01c42cb85c11c6630146068b3f085e07cc3c353a58e164cda9c9c3bb26cf195c250533783ee496a994c70d0a354c1e0b1817ca40b01c42ad8d850aba097c11d85df260a395a879d0f31cd536167c98d85217718d46074f93a66e303a6c2c52d0a561784038855d2651345601c83b2994710bc65147bd869a07aa3c4c42f18d91e1e3868d150a351dbe0c582cba40a05f2038c071260d08de09b81ea846303bc9d2414d8cb2058c84740719b0a01c412d823100fe01bc126814d0f7a0cbc1938add17d2058c9878c0d04023e4c07d85310a9614ac14f85df01da390c165933f180a1e1c3c487790ede087c01a8031046e1bf437d90bb1e394c3e3868439235d1ef66c287bd065201c23dec07104b608c403780fb049a05342a58add18224d9c6068f93053e177c1658c050f1210bc3b7821f007200d41ef87bd02fd3e4e11882010a5a2f649c98f09261e17ac7bd82a11f254d9e21c924d26cd4e9605080a50a1e4dd4212539f886649326c2cd85260d4e762648451098d36161188071029a04649228d85085e10e460b80ef023a4e060ff8c0c8f7b1d543de5367863e2fa26c2c52d0a56361414f85e104324ca612f852b270203bc9b38e569b0b14b42958d850bc203bc08e81ff17b136162a58d84a64b1c2c98ec181211619da6bfc57d1afd4c1e9998070a60310e4536405b80b63dca94cc2f721bd3a8e38486009d0f0f5c73742379d0e08dc7515031a6021db280bc01501090ef61968c10846f0efc1de82369cc318b433e4da7980a369c604423180e20ca41184e0988761c2c39f4da787764b426c2c5df053e093410c825f1cbe0acc11d802d1f1e4c1410f876d20f21e3c98e903c8f7f1efc730484b8c5a304a3dfd01707a6)) (q (ReplayFast.packedGroup 6 0x1cea49bc4d1017e08d460780710e1607dc37986f7123e248c87382db0c7a44949fa86230ff6302422187e124bd22769ea8c0689a302fc0fb8c13180e18b47fe8516830f067413d40bf89a2490c05f8aeb15ce1c2c2808071113a08d4574889b21ce06d456b86ed09a207fc1ce85c115da0c7456c8659030e0ca457282e927ea2b0c56d934f15c5061e5758ae70e1614045708d7d276207cc4169251157502fe26880bf030e490c61e4187817e0c745fa8163186a1404038893f046a30e449e90e7036a2f8c37684d103fe0e742e08707030e308c1948ae505d24fd45c28c01269e30b20c3c7072266474c5a640bf89a208d40da8071017e30cc18e924317e2174c60b8507126e24d48738bdf0dda07fc1ce85c1186e1c0c530832915ca0ba49fa818717fa4d3c6144a6383ca0472530c70317e219642e08c1f276220b4942836517f918ae75d824f1d8102fe37684d103fe0e741ae8235036a01c42e0831d14c2474c9218ae505d218ac05f481f82c603949e0462b8e1607dc0da8071103e174c59d8bd717d62f9c531838f01ca062c9fa924f108d02fe385862b017e4ee45a740bf8cb20e34385850127aa02fc9f18bfa94c7246c48c90e694c31c2c0fb8bf3103f02fc39dc7fb22491cae0f2811a8db31cac25a44d189a2304456e84d114ce1344606870b03ee08d460785d3180a10d49e887fb105e1cec9f9430d8f32247c4918be921ce058c36c830d18120b449fa473b836a0c7c9e444d1836a13441948a7089a306d42688329277d172e22984b289a31bb4039925b036a134419493bb03ee1c2c28081b500e24d6c2e9831d15ca172c5308a6314ca29a4985838f02c6062c072873a8b9701c40da935b15ca08d437986ed226247942e590e7103e18f41bd93eb8b621b52572c6ed06ca2b949dec1d507394c2e05f8a628b971c2c0fb91250ff64c2c5ba835f0b954c2e16180bf17ad172e4768b7511e2172a8f2c917058623ca898d30b12292b962e786f306ae0d6410b82df04f6007c87344d18e16140411a81b500e22ba45158ad71136227455d91310ba607e406d90e706462b7c21a84d108a647941c785c10dee1f1c8d28ae507721cbc0ae84b6a4b71bb4039832924b54ee65fb8c252667058c899525b836a29c49dd93bf0e1607cc898925b1fd605148ed91330ff207240b1869d0352040c9e2525ba7d62f72898d3bd158508d611a8add036a08d49dc4921865a3e4a348c53f0bc108d60da86910bc63e4c19682348d2744c48924691865608d231ac1f71af918ae5f88bed27aa2fda11ad3fd0c6a30445f48235181a13d431a8c1127fa2fa411a8c0d167e18ac2798c128c5708d4606865902c613bc0f78709180e18b40a293d2846b08d4609862b09f62cfa315c70902c644cc603823509ee304a11ac1f70a0219640b1838d0e1206d42e0843927a24d1492d87fb0fee082c3cc882f250a1dac1868bd90cee1a443498125046a18ac49087689a3307dc32c87091a3118d60da93fb27fe13d49ff84f327fe1bb431a81ff073a06d419482f505ee502ca04941509de4ccaa0ac62d028a3c4a9ffc1b527fe4fee19493faa7ff4ff40da870906524ffc0fb91250ff602fc5eb82c516e5504e2c285be86df06541b7941185b20d5aa07c5c128193ff67fe8678a81b165c9d953a383de44943fd87f90e9e1a749d1817ca8172cac1628b38a8132e1c1628be4a80f4a1434b835f280b20e435d54038a0a453434a88098fd62022a00d27306be062c90353ff97020b145ef53fd836a0c7c2f1831d1f254fee5f182c517094cce5ee82c516f5454e0729152a5df176c9774635836a178c9ad83290c69071616f8356836b17540da933303894ec6381862d0ced4d560a28515226205ea463c6fd0df604ac0ad41b5838a0cb49d884ef00e207149d881b5118e080490780ed0dda4acc2d08f5f018a22749aa84c4918f01c40e293b1036a080490780ed0dda4ed495984f50b423d7c06280c9098a4d5401188c71256056c0a28f1ca6ab177c37b90f5153a41920dad35515ba4d546088709038a0c7c0da52518dda1704834838115b64a1457646d9905e1b643129250a7634d549d88c0ca7f30bec36a4ae58de617040e58185031a105c57283e108b213820b8c4bb02e14ec69d8832d03894fd637986f708a618f4311492f875a0ea4497852512354ec69aa8add26aa304414f93b1038a07dc9e887fb105e0c7c9fa533185e64cc2258c04302b505c622984b3096205c41e553f7875a0ea4258460d8c1a18da9fac70d27e736ec5f453c3842e0eb43108548a6b302cc206535586520712268c5010de6170456f8ad914562b8c1c681690cb207e406e851b244a1fec3fb83e10fc21dac397849f09a2061422184e115c94d2e44d889d0a9149a649e893f0a910cf649a89370a9107162ea833d038a303a11fc03b011107162ea80710bba0cf4112920f0bbe49a44918c0521ea10bc0e2934b078e4d5481741c58bbe0cf49ac8c05085e01c42ea8225241e248c87a8add00fa49a407685c10dee30440e28c09066205cc16d823ea6971bb437b84bd0c721a3211fc31b047e3d7c9a58088a4d30cf456e85df053e4ec49ac807d181a07dc99487fb0f7220bc1ee83df07724d549348c110e1a46bc0b193f2a4d3177c19e8c050baa089490780710cf24e7c9e18be908e249a460353f38642) (ReplayFast.packedGroup 6 0x31cc05f9067109e033c92d878902f20ca42f0838509de44d20bcc69100de1bcc5b68c69190a33840f7838f02c6141c0728c2302f205142778cf0984706140c58c9d06da0d5c98583588f1331cc05f9067109e308c1118081019e496c66186910652165c12685c10bc20e1417a82f705d24ed42779275024247cc2178789194e2d545728c9e8bc31614067925b0bc21a441008cc12165308e1948b5d109e161463980bf20ce0ca4067925b0bc21a44100806f18464c8c8594c2383de0d741b684ef195a138c0a28c2322a142ce111808100fe1bcc149911f21664c2c1ab532398e6213c660c1e5276931ce1948cc120ce31cc037831f25bb468463a8cbf02c607dc349925299830ca46628c73817e088c639838301960a4c0fd86f30b861cac88f45c3832a170c1ab4c73a0ce0ca46608709017e088c4278597010201bc12685c1063e4c8c96e81ed029a31ca985c21704de0b7483252dd817e033c39592dd05ea0bb4986930aa5bb17042cb9323017e033c395811b03c203a40778c8d198649d409092dd26160bdc65191f39e964cb48f98f04a6473d9c9d9530b8de60a4c1ab911ea5bb0ba416e8f4d05253306194906700de33047b3870d063e44943fd874f24a6058c63b42378dfa1bec0998236909f0ca405f9231109e4b6e11192c787060a7288fc6fd0df63d34928911ea4d706749c7525b8402458a427c84f246202fc1118297053a0db47a680e9256549460558f4c909f49444279231017e088c14b829d06da3d34074838520ce01bc2e0811b03da2c1c92d831f18e9496e8d0865902c6060465f8c8f198e1d2c2809284909f02fc9188223053a0db41c2835d052e0984833806f109d494605f822324620a5c14e836d2596103488d8487099146d68da83dc909f33047b38b09198a1c349878439199232440e4884f0a35493e0fb9324a3e700d48298d4f1fb1330e29d85410bc132361d491f296b32d64646835f198548c606780bea44715b41e752179cbe17ac73751f387561a448f2c0ef084946863858cbea26b331c5ad8c7515ca32aa899c6f3050a0d5c7a64adb85c22b6a60ec069183944c68258e6b07aa40da88dd04b0bd6416a833cc29017d3d9e0f981f715793d362c7827e878f15b41e34ec183ae4c8a75dccc716b60d7c6474df980da4c126bec3850c7637e2531c1d714c5336e58281ef16b130b610a8211052d30a60678118984b0a641ab827e984706340c58c9888af1bcc37b85430c46115c01246918a721a4260ec6fd0de61bec3768c1c81431bf437d809f8142027c0f5406780ce0f2a60ed1070495306e21689a2982b07548f94c098036056a601c453098d300610a8217135a4dfc4c14bfd828a1c1c9d1472b83ae1caa5fdd06725012fde18f8c3e97eb06344234bed80de06025f5c7f903921a740d44be7802603d48d44aeda5b619ea572c70303de0514571c62d09a12b7e0f791a08db31b6425b408d811200ec08d4045808a023256dc1d703aa1bcc37b862305fa04f256cc5450a860b8416f9217004929a631d89218de61bb420586d48f2f051488d45d9842a084c10b92308b9f3d345a5449d8dee05cc0da8525075243d41098217063506d62ec85dd0dee0eb49e190f504260c6a0b8d3c3096d02fe0b8832d017d05c649085d10ba6173c05f81b500e21bdc56c8797093a29a4606832502e129a625f927a82e3305c5ef833d17022fc40b8822f185249ac32f92c70f3512763cb8ad9124217442e980bf036a01c45348c07181a49ec10084bd0d1244d460483c70ede0edc97c8adb16ee2f646028be9077608bc24e846b1ecd1e5e05f879706562b723cbc9210ba606d456d8a6927de2ddc03e8bd917d2058c11791af0f2e336a56dc321017d2b6605f81b506564f22538c08500821032490c1b5017e29a44904a65885a0eec532851a94d30cac05f4a65a4464692530c43b27d91f8e00b83ca8edf4c2472b430d81ca10b43f142358b4a36ea05fc0bf09de0c3456e80bf09ea02fc86f830d15c208d457485d315be141c57581b500e2170455d831d06f62b9456c8aed15b61964381862d280d0c3605f84ef061a1dbc608481f8eae1fa4400476f861a08d461c91d3046a0c3461c8c23036a2f8c2e98c1b01ca141c1c78071169a07bc0a2831d15ca2fd43b78c00861b02fc27a80bf09de0c3427980be861b0c3459f81b5061a02fc40f8a65040229a45308145180d29866098c070e0607bc5304a69836a29940f785d100e21bdc48f831f182644d43818c070c5a248c87382db0636051496e8173181129960f793c9063e304c3818c07028a298631684d117d1207e11a8c0e861b0c3427780be8c574c1425b430d817e13cc05f830d0ba2174c86f835d036a01c42e08329063a2b9417b82f505e609143158b41169e2d0c59d8b3d0a0e1c0c31686590d2e4a14a02462b83de18ac5f28c1d184a2fdc601838f0a0e03940a2876f82c61dba315c1ef0e06207c316814509a218ac9ec481f83de2f7460a8bed17f60e3c283881e89a3058c32c93d2861b02fc2798235017e437c6108b4b028a30ec31682f705ea3c4a05fc0bf15ba02fc60880bf181a0c3427d830d017e08d4038891f09a124de864822b007e0462268c70b181e248c873863b09ee2cfc37986ed180e05149d1835d27d50c3605f8c0d126e134405f823500e2303c38581f7061a)))) (q (q (q (ReplayFast.packedGroup 6 0x28607680a1256605c2a0bc03d118d05c691885dd0bbe4cfc37986ed0272492405085850df61bdc2de85b709ee13242608321107605c27f6c3d11fd905c607691a9261a1cac0b88d7aa82b15b420d933ea773018412341b58bba177c99f86f30df61bb441d935d06424ee426484c727ea06d2a07d393098d4f5682c846d1e254d5e86d82469e1711ac2388f0a9daf3bcc89090269da34f547688ed68457157411540a189e6033c91892430272443c01d808900c24fec02f80a11f26018c2048f66814348c408980a10dfa044437d81eb007604e4897934726ae0d3418181b1281b122c463540b98e20cc2a04c8110a4531c619086f30dda1bdc638831b05d21b52a03c2eb06353d86100902898e3501c19842458ade09123c7c16518e11dfe2c1877f0f1d3c5e78b8f60a80f0bbc18d53f98de61bb417993f8a80b2dcc5c08ac3249a2e129ffc163279b07cc0a293cca7fb02fc93353fb8c96190426452c9813a4b22918d23102314fce10a821105293c5e78b93df1c614fae2a98f58a7cf0c4418150c18a9e3d5a734c5510aae4092123c56f048d393623e8d3e9c5743042aa85571f5938967268e1f1c4a11ac7154e4d9c9a11c42368e689c9b39542378e4ca7c73f142388ed2a7b7010c2418d3e9ec3390479682511ec14f5676b846f08e23e9a9e9c6050c6d4f0622281451e0548c691893bf880e4eb29ddccbf058a31329dcc3310a4a131a9dacfab257a3cb29d6cfb91c820f5c7d55267a4ce39029d1c6492745159e37986ed0daa159c9d1c63b21cd4e4e19882e9278d4e3e32092baa6ff3bcc899c3d71c51425e7238fe907ae3fd209cc1392266425c951c0bf1f813ede7db8e3f07ae3ea211bc217046d44ce0678c9c8c4318848994095812a4a8a9bdc0351c3d4dce2a8821ea3b315fc04a91d901714d462a78f409f5f19242b24f679f723eac1e88fae82ff07cc0bf4cdb86e20d62651c4c927b6131a534cf6719b524860c691bc82f34dec21c8ca2827305e42ef85dd14d24cfc2de84f30dee0cb405f81390e561b669c88fc0827313cc0bc8a69065a16f405f813901da248432586d8924313247e046d9803e24841b8825b235104e653485bd065a02fc0bc85df0bba4cfc90785b709e61bdc87a863b02721cac36c8ad9898e3f0209cc08101da483c37e86f30df61bdc062811320ca2b6409c862294d305e4076920f0b6e16f408c8409018a29a46fcc3a91cad29a62ef90f514d20dc48d48df91cad425e19684f326a105e6279832d02f24d447e0430b8cb20c2a6a7c1251a9d3b4684b8ed08be71c342f9534f83de47b299bcd3f0c45061e88a818722054c9624584c8a647033c206530b8992115426352eb8d2e062c5d2cba50d794b7606792b2a5b30b9c181523d84d20db414a484da62621348dd523ba47648f46855251819e0a72919d12b152d48ae37e86fb0b1e09fc92880a703d547ce316913a993b088c63bc38505390dbe1b780bf0b6a17ec1b74b098b6a30b21b7cb0909f62c2427a80bf161232740bc86ed24de308c6428c7323e648cc1b7910503ea31dc18f8a7e98ef1c2c2e091250cb21c2c28087f7250a323a1b7c0bf16120e0c11181790dda49bc6398c8523e607d4379819506de0d5c53f82d102c631dc9d48109245548ce0fa85c1281a4b6a8f9c6ed02f22c2405f926f18e632748f984f5184547ce376926f15264b6c0fb940ea2a31c0c892512b948a0d7c5424bfb97f646ea096c03d025a056a61fc63b060529fe61f8a7e993b02fc4248c9c9983058c3008dbb045a20cc660825ea16717ac82f4c9d817e034c584cb0902f2327419484f3184539f696c8caa9afb07bc5224c9d82f235f473e832918e60c7c64e4e7d865205e45848d7d184631cc18f84ef1cf935f61948c84961302fc4248329161133862dc8548961302fc0bc8b0918e6338418f8511044630fc63b8109087e4b72670c31f19c131de3859373266d08de11b8024983b1bf437d8c1d2256092a5f5c1f70a2a2fac9e64b0986522c24859831f017e0ca40bc8c85137a26ec6be85d3246601e466493e118ed42ce0bc8329152935f63798d7d0b6642cc87351358e16195c28551338276119263ad01920660f4c7314c3f987e31d288fc2c716a1441666382c718a533063a98bec993b330464e50b3870a159a833c03b010930fe1638c3e9d6b07e4385843b0a1539f653f8a97151e2b945224dff89de131268cc709152533866398a931a3229fa660c2c7198e330463a473f8e1601e421d91b1039e1cfa661c2a10fe933068f0870327593276627870926f230fa611ca91184632fa642ca95220a3312639cb0725d628ca611c2c71899125e2738467092d2db614a839d014607548994b298446097a57cc6071bfd2b0624581c0909f0e0c0a881c08d231bcc37b93e682ff062c0bf417982f202fc2da86908f133ad40188e7c8d2317ec0bc45e187560e9c2064179863e1a440bc884f0b2e13d437680bf24de17042f08b068d230c7c0bc8789017e1a44067884f02f20ca45848af50652496c2cb85c1265a10bc57e469182f2213c2cb85c10d220c8c5828f6727662c1a348c1790d222db45608b2915f22c9c58986590e1607cc216850a96db05e442785970b820ca42f0469182f21a443c4c329160d1a460bc884f0b2e02fc2e091690bc32c14584939315e905e663984f5063e) (ReplayFast.packedGroup 6 0x2f2e70385030c5a2c946918bcb065232f266cc5070a063362675c2d12801332e211907309460f040f086a309c12c5634884228d471a8c35385488e5312f4271872895db174c8394aa38dca071c0e886db15d91ca625c85030e5233ac58a8ccb00de01e48c78aa29a4b377c1e88dd09a4701f466544a788d21322224c0ef0851107e6e8928f1ac10fd603c8cca8153141c28185050a0202a420083ff07ea334467a851d083e33dc21e925b1551107e28185050a0e422466843f58a0e141428084e307de334a056cdd708d637d2054d44b07a2377c2818e07289e02b425c84bd211a02a41eb84f5094604b458a8ccb19d504b6238846b1ab204b469240ad87ae107c2818501289e2c841fa908d015202b41fb81e103be0eac04f8e07089210a425483c1094e12ec69144a78a02140c50081e309fe33a4253847108d606cc6ac508da89e0eac04f8e070a0e140c27f850103ae07640ed851f1402335420f8449085212a41e0908d19d211c42358d590376129a846c501289e147c28183d709762c84691cd0519971b940e381d10db6423a253c4fd21a61322224c6f7083612da20fc4a307a2377a054d44f07ea381c283850309fe14042248477094e107c1fb8cd51996002c05484f508e234fc68781ea883f1124251841f03ce1bf4214441fa89e112423b84a709460eac703850309fe14040f5850f0152107c07b908d140233a423884ff07a20f5c6a88d23026247da846c477094613fc28e943d08ca003404283d107ae348a224c449289e381ca26908ca5f712ac20e81eaa11b122c09f86e50a06071c0e886db0a0233a425e8b1519d60f5c846817a8e53141c281850119aa12e466544499c0e37c46b0846b08921ca497d544f9c0e513ca25545387ae34aaa28c0ef21f1513e26d85070a02138c1f784e7199a51362358df0a8970fe46e84c09801630221fac3f51c0e141c281850107e2335425c84bd09e6332c66cccd70c5a3362857d07301de02122c1c03d23910fb60ef84b2813b141c281809d0b060fb26bbc0630ac700fc857409f813e158c2ad8e028ac7158c6bb83f91bca0f943e28777080e088469d5375802a056a04fc09f1c0d0f9e283850307cd112628185050c0a112204fc5330a62152c295850309fe14146e883d707a234ac68d8dfd1bbe4cfc9ba8063256e128c6f8846b0c0a112439487b3289a03bc1d9909b004e00cc6b08d3b013e512aa26c085004e0eca04fc09f0226419aa25c025022604aa1f2c5070a0615f41f243e7812e0f9a307c48720dd0b5630782d48eff0a0c91a42a58aae0a92106c20d0efd511e0369446a8931c7c89b54478aea0f2aa22c67d1f8148b61a5922c81e3175484380f105754a462aa9290a40f062c90391baa88707d403b9090a8830aec83f80f5049150fe1249086a87b187430c86fe8ccf199c37f861d096d03c6078827c8c27184c30886fea877181c09490e10f26112aa1cc6950d6d50de0a881551de1117e1ab813d0d561a9422f54358cc619842a44ce18b563382a19c35d21bd50c632b867aa85f1c742ff536782ca4d9a917c1f5245d50b60fc843f0a3501ae257806b079912d633284b4a857154c3d686071b655096a128bb29cfb39f454754298ae21bfaa13c72124dd50965c682c714ad0f1e8fe82bf0bbe0f1aa11c61f004a3bc403082bea7c7084c1604087801e005c04345f58e1217d2698c5591a6216fa3f1d3e31f5114ee29d87e2a84314dc033541f8a5614d42df540f810e01740318428a8173ef47d5846d1da9213e0ec81e101964d04427815524e94fe62c385be9b5b1c2421c8dac8e331c642d053db8e2e17fa9ddc25524614e1e38681f31b59321e1bb90de82730ea409c4b5596aa321c1af8ca6973f2cc45db835f173d4df615993b8a6af1c343838cc6a6a34eec5d8509f8a9a427a696c02f1a5943062ab90c0a66b06f49ed52a38b2e4d4266dc6a119b535f60fa8d7c8b97199c2e551a18e1246828d2c5cd23492a763338a9ca463154498c51df8aea4df222ec16d08b91da61078768991b10f48ef415f82c6057a638c063270d1f0e2b793348c9312dc26341398ada1522050c1390bf6028224ec00d002a02220dac03f045504e62d880a181424fe409c838524a104e6951813924624f540da85df093a192431d8c8d25dd12769188139093a01043e180630111127605081b50de61bb436a81390bbe13cc91893b9093a0ba49fc936909ee04e42ef86f30dda1b541bd8f93246213047b386f30dee0ea403184a30112188c00792ee893b0dec37b940f272613c426241b5a54606d4918864b0c82028409c84c52486190431d8649066205cc24e93b918e106d69188f0b036a1f0e09c923100821bcc37680a10daa0dec37b8089002a018402f940b2576121c1db84f309d614bc3e141b5836a028437986ed0daa0dec09c8f9324623c2c7b341b5827248c437986ed01421b541b880ed283e4fe492491a9017e3ebc7e0813924620184174837b036a08049ab541f807636549a3541d880e0a72a0dc9f9140e11144f5539f97022de45b98b8515864e7c5c140a18b7a0282a0cd3d71f714f5600780170111028605092a2a497018c925530fa57a4082785c0632609028605084f327f53b5e9878bb2814313cc09c9231080a02842de84f7099213041958f931ece36ac2518ed1180d05c676b8f0b27a9)) (q (ReplayFast.packedGroup 6 0x98e28185010a0a027c2758cf4846f06840cdc6ab06ad051e04f814719fe1414280832b1965051e271809f0a06141467c819b269a2aa404f85030a0a10f467b85d30bee16d4613409f88d2013428184ff013e07640f380ef028e08dc13185a1097a2ab421e8d070ba6184c96b85f684c7013428184ff0a02280c5008aab1a0a199421e8d030ba6184c37f85f70ab2161c2a483c11a4a0fec21142378a0614040a3809f01de08dc5558469009a10f468185d304c60f6e2ac85f684c7079c27f804d0a0614040778aab087a340c2e986130ce6456c32742378ce611a4026823704c6157c1fc84f3255604b21e1c3d707aa3702131cd25046f027c0ec85a10ce603dc07781e708d2013427f8421083a12a430986ff25ae1b04327855f081a419c119d4531ba1051e2718469028e13246fe4147846e0fbc211809f09d6079c27f804d0c261b840e681c70db6140433290b90dfe1a9c1e083a909c618942768147046508de04f81e508d2013437b85db0bae108425b83ad0c2a08dc692409f9bfa027c253819f833637f20a3ca1b116a23840a3899483371a24026409f89c6027a0a3c35f0273480c8b5409f833e37f4234804d028e027c83984250bae0ea42518139033608de2af906f001e15220cdc4691ba237c41eb846d1a56358401e851f09ea231a09cc5d30bae013428185011402340c09c843d0abe15842ac8aab081a03347d784fc813f051c0cf8dfd08d2013404f819b094634920cdc04d08d2051c0cf809f0335067e2ed83c10851066e0cf8dd11bfa10a40cd846909fe0f5c68d8df11a5611b46b0803d0a3e4bec09581b302b5066e2348dfd028e13241d5804d0a06140425e8a01033610a41e083f10467190c2a4419b94020eac32192ee828f37f4026809d0c72140c02686150c2e180c27f8505033628245058b23046e184c1cb8395072609dc9668d171a2634441ed8c63190232641198129089e051c13187268337013427f819b07860f6e17e8d0e833711a4264819b009a140c27f8b0307220f0e309823787f2067e20d8d248337051402686250dca140c0e381d10db619dc4198753030248bc03784f5149210047b0409da102013430a86170c06140c2828de51b5237c4094844f0fa61f041f2809d07ce380c6c692371a75027e1d5855f20de003c04f40ad9b960f5c69340a983c21074270404d809a37f204fc3f10a91013628385030a0a140405480ad009a33d466a809f0946108c8f285d3155610f4681409f846e027c70384691be211ac237841e825b108c21286f703ca12da03ac1e109c1013602680ad0152027c282850100ea04b41d6819b09d6340450d87508337141428084230946066a096c075009a02b4054809f0a02067c58a83a9025a41cc66581e114361a7c270412d81521bcc2708197009a02b403a819f162a0f0c11b809f1c0e14041ed843d09d62acc50d812c87b701342e980ad00ea14042758d0c833f1414280819b89d6340203ac23708d202b426080a907b606ac04f80ad046e01342348501162a0ea40cd8ccb001e265483788b500ea13b4470419b813e02b411b804d1c0e02a41ed81ab162a0ea425486f3032e0fd423484e10786140421e8459025a003c4ca88e120de01d445a412d8336067c0ea83a908d20094064902900de0edc0968dd087eb174c37981c70a02284c64d8b6b25de0fd459344598de6071c280888914962a249778a3907eb188c0a28cea87b7027c05480ad046e01342348501075a13042518459084647942e992ef111210f4509404d8a0e1404056850519a6013425183db1a4901d60a2807487b7141c28080ad046e2c44234809f20de012c2768b5f028a3582026c5070a0202b4703823709d6337c588863108d202a404f81c70db613b45af81450356324c1af92eb00ea101c837804b009a34bc0138d551ad235020d5c1a1234501d60e681c703a21b6c1af92eb035601d48a74237815a141428083db07ea08dc05685010e9a12ec348474d89d633ba348c3f5015a169627384c887eb02b405485070a0614142808cf519aa33a484084bb1642341469183f5179241cc1b78d9c846f02b4054809f0a0e140c280874d046e335467484bb164234146918bc907ea109425185a487eb1404281850719aa03bc1fa8aaa8b4b14042818a010a0e335450186db084a41cc25486f325de0c7c3118c7f05a236ec2d293a8846f02b42838501046e139c6664237813e02a4056874d0a0208dc21183a91996139c4f2423789ce174c37986f7013e02a4056874d0dc21b6c28089e513ce33b4977843d08b22a94348819709c2188c07783c316c207540cf81a105a208dc64a927301920d7c3cf902910720edc35e859708191d4622c92ee8e9b02b4282850107b7339c2828501015a0bfe28184e719e902b627180ac80eb0f5c03a807d1b8a35346d883e505fe1f146b8817b8eee4dca056c17b015a140c282832b196105ee0568e0709c6140c2828cf909de13cc672862d19f502b65e58e07015212f439484f30a06138c27a8cd9084e108c1dc84a3015a18b45928b69028a2a8a056ce070a0607340e381d11a122c8c5b38aad028a10f403c8d0702f61d343a8869d0f7645ac1ed86b518620ebc2da80ac9797381c25c84bd0e5213cc28184f50a3e138c66c85d31796341c5918b67087a05145568d6101de5034a0b8043022d) (ReplayFast.packedGroup 6 0x2b2c76b816306422e5258fcb2306562c7a591c7170bfe2c862e98f0a963f018c8ef8719011200fc9a8904b087251145d9471984021c6258eca59058e2e3a2c3c5850b0e1bfa587cb0f1f252c6e0b19252962f2b141638a28962b2a8c1ce4b1183ae07948e7839c961f089405f88aa961b2b2c1648a32960716ec2d685488f7b43d42a4858b20fd0c6618c87bc95ff1ba43114af789b613f2578c5850b164582114ca6f045230ca576c65f02ca36148ce4ae19cd2430479f4acda02a17ac8124a95976a33141648a94957f0b245d64ab39ce63fd2556cb91058e29724a5c71512952aae7ab824f1ef52aa608381a700012a9662582c5195501c603894129403162c5004a899e7e093c7b547bb8a7a1eea415c82b1512313a551c1d9057d2a261618a9285af181c16b4a4b819e4322524c29d01460a52505c2811e1128262318afe86c31bac37b85fe84cf0cd41b082669403374c13c80a7057d27962c582890b7d26560b290ab26cd231e2e99222915703b415f484f81de2bb224fc3e10cbe467424f83b9099a10ac2e0876a902f162c14492c48fbf10e41eed3290ff61ee421c83dc8d6f07e49e845f18d6e205c2f847d3a38e01ec03c8ac28f8319bc9e3462189b618823ddc26d10791dee24086150ea3136c232474d84720afa394c16325c24ea2393c5a30ef643b20d6c18b06be06b2372cbb705922a5a370c2a104c91a9e98180988d23124c604450d8a1a475233ac0d325b51936076916e8c7f186c17346318e3a16d42fe460181da4acc38e85f7881617f22ebc0ed25b908c6111923c828f07f40a340a58402029421386ed0dfa176c118934c8b430e340b187608ac309dc68f82531ad5135e33482db0635123628d91eb09ad118e2468ae106ee118c86f8b1688c70ca4566867308c628d4288808b099210ec03d8e5c8abf10d498941c58d4a0712231c32915c2118c2538b1888c72b349208af115c20b142318c87162d118e9208af10b8e2b842318abf270e10cc8b48b0c8a1707fc8c142ad8b8202fc15644ff8d8a1bfa253c3770f21118e231848d86562c6a231cae106fa437c0fe837d08c628d406588ab115a213c08d4463962e07f41be91d116320e0458e84630e0636dca164463863a2bda22cc2c70b8e368a227c70305a9106e2a8841a85ab08bc300412982520b5220fc031059904c69fb84b303d604c493a441d8a9e154c82f441b806235a21fad04f08d641121f3c21527c50f96379835687874bb414b42ff820602e2131d231006208ce7b2877483a31bf40f3907283871c2c1178dbb0a1620b40e1863e838f071c771846b1dbd071e238846d1fbd067e818821e83371c7c2fc416da3be03e4a2340a983e644ea04ec7eb0fbd013687385fe808f141c054809d0a060134023850519a212f466b8b0f1a462ee41948ca08273213c87c40a989c6011a04fc43d199d013602384e3008e027428385030a423282023c04d1bfa122404e8139008e14042838233267e14dc054850319aa01340cf84eb0c9d011e054816d20de0edc0238119013a04e4054816d20de00241e58537260a013428385011536027c2fb85b5182d05b6248804c827337f4280809d0a0e013431286e5038e074436d8b1102723374264848d07864c7209cc501013a141c09c8b5f01521414669804d097633346928145252641bc0258d5107aa34720a3c37d23a104e604e85070a0614042768cd4815b482435d40a9809a157c295809d1a4a4cfc119409d813a37f204fc7170e22193a04ec0ad0152027437686e9009a1a141f784890846027c25184c2815302a428185011972027428185010e3e340c21e8aab22d230ba054c09d0a06141438e80a919ee10f455480ef25ba309a054c09d0e421c4c09c86730152013431286e50a06071c0e886db1bfa12e4327855f16064c740378232827302b404e804d0a0614043438d04815b37f428e809c81530274054851d1bf902a6054804d0c2a15142a1852f013a1bbc37686eb0a0614142808cf5027212cc0ef81d703ca05b4590907307e602b431e850309fe14046748def1a4e0edc8fb8dcb08da3572056c5030a0201bc03c80ad15560ff47604139813a0134342804d0c7a1322054c04d0c2a027437686e907de027e21180a920e5027609c809d009a04e40a3809f0a0614041f7863d19d104e60cd8147013e0134280813904c637f424489e505fe4bbc1f78cca85ff14040a3809f009a37f424481390ab2422467683ef009a15642b0855f0a0232a460f832926462f0c55282c92769098e1d683ab07522c5209cc147013e01342818501027233a20e6c64d0a91066e0a385050a02027c17f8ce6828f13bc0a3809f0a0614142718ce4828f027c3948dfc827312246fe409f813e13cc09c409f8272138c0268469028e19cc0cd864f013e140c27f8505039a184c2e98cf7087a32c45549169184d07362818505072232c20cdc09f009a157c2958233256e349209cc09f0a0a14041318d01028e013431286e50dc21b6c09c85970d6e20fc41786748273027c282850104c634042818cf508d2013431286e1039a071c09c855f211233f41f784ed081a2d9405983e506ba0d7c64b81a10356118c0cd43e5a41243c209cc1470ce611a40268263013e14142808d010a0633d431286e1039a071c36d864f0c2a0fbc27681ab16ca325c1af8139163d))) (q (q (ReplayFast.packedGroup 6 0x17ca5f0d1c326252f2e38a836b277a440a5dcc7f30ebe2f6a332c66527ed2d961d483ad0cb2195c314c9670a4a26aa118c2310ad218a25b0c4ed09f226bc4d3862d28711e1e06989228c5317ec11845698b6a248a118c87716c223ec1188786815b0d7c0c5869707161c142e2843701ba141c0d69193015a1d5c2cd856884632d944dc89231626268c2e2843701ba141c14f839f074e0eac5dc840d09c613d427984ef016626bc46989c1134e063434a87050462166c111923d130a0e2c0d6835f0eae02b42b4c79f0f8e1dac31491bb22fa4b442b4820c846326e43828923232608c25dcc40b1372248c2de89c10e0a165c5b284e309ea13bc4d788d3134e063434a8bcb174a05144534787937221dc4918b6111f62c4c4d185c5086e26cc0fc8bb911a6309c4e093130ff21a743c383a707562f842064c2793721c340fc89231626268c21b83a7075616f420684eb09ee02cc28d89af134e1fe40c68c1f8d3a47b44534be1816606b4118c23113092f6e8b588a69797248c1ae835f130a088c134829297732c4c4d189b91246034c0fc85c5086e0e9c1d5840d0f0f165c3c34b6b8cca12f49fb4b619626268c4dc85c510ee03741648b6113821c145b28c8c96d30d7c9404b6190ee01ec4dc8b13134610dc06e8b6116cf13cc4d94b6583ea229a5b0c2c903f244e2589c5df16252c764c28695035626ba589c3a9075603e42154aab8ba6108a4efc3a9075a058c0b286468f3b03e483e477ba0c63da2323c96f0a4a277a2e5c1f722a21e749d44589a0da484a026c04d0b1217ea0b6c16d20fd170e031823e839b47f49098d86809b07340264373a4264c1415f41cd80c6424a026c3730b120734026944720da022c031823f18ee4c34922920c839b16241b991fd20da05cc5dc81cd0966511c0458063047e496c0448041093a01348a187c30aea05b408d81fb20e645c43bd84fd0aca172c889458986e613fea2387c302da0d42253d30f1ea50f7636586c30dfd0d461ff9072863315643de41cd80c602240208373288e022c11f925b039a0c6426484690f8605b483983ff159a4af405d4319864241b20e6c37320da0c841b991fd288e022c031823f24b60224020803d249241b45dc804d22861f0c2ba816d04260e5c6ee83a909920f748cd827522220c640ea81cd05c60d3c2a486ff0e46191c3658564839b09d41cb8d7b0e461bfc91686a5039a0c0a18cc173072e07ac18c834906a20c0c37f93fb0e450f761b9808b00c608fc02687c302da0f748888cc487bb511c92d9111234241cc90690f907c232fc6478b5b22e232ec34c8feb23d620021b9c04d00c6484c98282bf01da022a16ac4e308c90136026808a83370dcc80d408d963a2f32026c19b09fe45a40cd84ff009a018c044803f249208fc04691df00de0ee425383dd27ae144491d870b085a10e45898c5905aa0c7463d43dd8a222d841ee8377257d0f760ff8367073a1c04374831d0b8616249b08ad107ba2ae22c4cb9b07ba2cba27fc589033616d4026808d03362da45da8acb00de0ee427f499585b20c6a2c4c04d011a066c5b4806f077217ec5658bb509ff13fc21c8bb289ff1c2c5b5419b833616245bb419b817e018c11f839103fe066c27f857116c9066e0268589017e01bc1dc819b17062b0c21c8bca8b13023405f804d00c6022401f823f23be01bc1dc858915562d9c1c881ff033626549b185eb17971c345b5c1f7236926561dc8c3915d2265438581f7288a30ac8da84ab085a4c342878c1896cf17ec5874589a3be018c044803f011a01342888b670b12477c0318089007e013405f8b6b07824fbca0c4589811a477c05f8b6b06622c3c9ea83a9256e4cfc0b9884f09ae16249e78548977315c433792b696d7018c044803f047e0e4427f8571256e12a4a2244ff83fe37745b584ff0a562d925b5c1ff0a6a2d968b1933e89ff13fc8db85be89ff1c5427f90d8809b018c044803f008200f49ea823f23be0ea45b28b6b1772361c1e5852b0a6e2f2c0268b0f183e2f6c5f0842f27ad307e86f82c5288a12e42518c2105ee05c25e5c0bf17be0b1460691b718652ee6077925b2702046a5b5cb6500c608fc5b5925b17012dae5b28b8100c60f2c29b852b27aa01bc1dc83a9009a2e0c5b88bcb16f12d960318089007e492411f808d23be2dac5b48bb916c9013638e804c9773496c5d84b6b96d6321c5dc916900de0ee45dd8bcb094e2f325e5c42f0f912ee60468c8725e22dac16284a7164e342c686870305aa0c7464147c98f9246925b5c063011200fc11f808d16d6321c8b48c6718ae0ddc18e8791053a310c63285970b8a4e625b5c063011200fc924823f011a477c5b48b8f24b62d965b28d8696d3018c044803f249208fc04691df16ca361c92d8b67898e51125b2c3310cde1f049c982d9257d070e32c81c287bb07cc1ee4b61887241d25afc0ef25b92c960f99180964715c433292b6963f164c1a5827e811b2c8c0318b2501de2c7c0ff808c963f3e4c59280ef00c62c7c6ee8089047e00fc08d81db0d161a0c5af84bb079a15b483986ff07de13dc1ff90e5052e0d2c14e4b5f963e1a245928063047e496c044804121fe13042518b61164a018c11f925b26a20c845af4b6182e22a925afc06f15962e548d98bb2964b018c58f91df1b0e022401f84bd00de0cac9a881792832) (ReplayFast.packedGroup 6 0x1c1c1188369135e19944d58075129a0e3c5fa854782ca229a267c075129a0ea41d580db01ca21dc1c0d1e513450da6273823183ba26cc0f9870707560eb44d38231035626140c5835f224a1fe434e8bda846337cc0eec075129a0ea41d581dd13722dac4d584ef134e138c4d78231229a21dc3f787cb23ca454c4d14231831a140c0f88075129a036c2e38705071e0ea41d583ad229a1114a0187ef0fd62ee43b187830f960d7c24d90dd25a220c481541dd80ea25341c783a707520eac1d680f11346229c28380e503de138c2b484ef135e10344d3818d016605140d487570fd21cbc8a681630c5103c61d483ab155501d60ee807501e249044e08381130a1a5c4698369046226e458989a3099e175c06789b30866213459282610b2e0f0a267c0752482248a1c0c07524820e04491446383de229a1c0c07501e207749208369138208c44dc88d31626268c1d683ab035626bc134836d0bae033c4d9829903e610cc2cb925486d301d407881dd2482270446980ed06ba0d7c4c28923233609a415c86f306aa0b642a38223056f033c149423183ba01d407892411382234c118835f130a451c491423181e201d40ee924111a607a44d981f322b209844e083a707560eb41189313109a1fe44c2869d035626bc92a92a90b2e4d62118c075248207a44d98b13183507a62ea860083bb03c403a81dd09d643641b5801f0a7e4bc413e91610df603b48d481ff072e008c1d385390752068c0f5935d04b64ff20eec4f3136607a458989a300ea0ea41d6842d081613dc39581dd209507a627981e909ee269a0f4c5e1016626cc07888d309d626bc0c681f31626268c2168515183e1fe20eec4c101fb34f425b40f18c9a01d6118807501e203f207fc3690ef503c6a24830501fe03c458981dd03d2235447588e50e0a0ca415b88be83d303c41bc832b02c607d41c683051626006429c83a907560eb486f8f6918620ca437586e90dda09240cb8b11057e12dc06b89050a0230bc28d87f70ffa1f1c397816f03d224349c58a1e83d307a447e88ff1202244c8be84cf21a907a60fa8077219907760788b13112e0de445488b90b8a437c45b832911320b246d140ff83ba0e0407f889683bb0dec38a80190a720e7419481d9287d03fe0788b1306f61c541ce832901fd03f603a823101e207740f4831d01f907a618e81e8856f07d416480dd0b8a323207fc1f503fa080c46a88bf11c6239406e8077185e1c3407f851a83d307d458988cd12d626040fe832b06f225f4381832911ee01dc0f491d112f507a606e84370b8a0b243a041dd91420c7411841d7862e092207ec381119901d611880f100ea075c07e81dd063a26020eecb1303ba0c744b541dd83ba321c1bb81e9063a25da0f4c35f0d2e07c421a8b25262621342cb87f904c21a7414c80b3035907768cc831d12c503fe164911c81fb07740eb919901e207c458980190a720eac1d68305071a058c1bb8c8703d203f44c489970a0e037421a93130fee1cbc0c2818d1326138437486f306520e741248aa281fb058c1c681f11626062c1af82b713a21c1c423915d01fa03fc7ce42b786be062c0b1838d060a07c400c85390a0e03742d0872f03a6210c3ab87a5035a46ec059826105260a64111859704924a0483b87050e0e28520f4c1f113b6267c50e850701ba062c21a85a110064db41958a2483bb03c458981dd01ba22a20eec1d701e2077418e88a083bb2c4c0f4919903ba062c45141e98a0e22a20eecb1303ba200c45488bd190e157c45b41dd871a0c148cc81f10a860064298853f0a720ea41d687a70ec205740b48329049222f445188af237612dc13086f70575075e19480f111e6075c16494491275075e589892701ba250c0f89449127617143828c8c80eb08c40eb80f109e6069403a8b13065214e429f85310a860cf449d81f111e60b2461785430a6214fc29c892712764d2c47980dd2402146203ac3290e2a007c29f83ab075a07741ce836b0d8e09f40f48075228907762ea839703b2077415b90870dfe0c5c2a341d784621c548df82310e2a0dfc1ce81d7233213cc07881f11626150c298853f0a720ea41d68c7f016613ac27b8c810a0230bc43080dd17d622cc45c846311464a9434c870d0b8a14641c5888e97d72fac4f189eb131a277c0c6870d0716211a5f5c14517d532060f889d1132e22dc4f3850701ba0e2c0c58c7b232e47b263fc3a7075616f42064c7b87520eb40b1816518c725dc62bc52513e9223e45787f7096e19443b5486187520eb44c489d1139a22a44e292a5028a27248c8852512d503c643380f1190e222a078c0f1111e219c38f909481e303c4195889081e31c34078886103e62c4c43d84330a361ffc2e2850707520eb462b88730716219c63188070cb2195c633c86f0a4a220a631c3ab075a1a3c34b8699112a221c38a837f277a138262bd19910cd03c6589887b0a0e0eac1d6831d10de0e3419588910e161964078888f0b8a10cc62187f70ed61a3c0cb88870d2a13ec44a4c438e16144a078c71f20d23da429f832906ee151c0784c31986228643868a1e98631c243858a14920b241450c88b7288627d2332c4bb0cc930be21a843f13a930ae374839c856f007c29f86f30d4209f483f41e98046006400f853f0a7203c413e81a3049245140ec81e903ca0c5c15b4c278b8a)) (q (ReplayFast.packedGroup 6 0x441d588bb02b605143a087570fc23bbc2088eec8fc311ac1e88f068eaf0e9c1d48efb08d63baa3a0c3a907560eb477f8f0308223bda225c93f01fa1d043ab84e3141a06342798a250d2a112c1d383ab26461f840f788ba8e831d5c2718a0d031a13cc512869508960e9c1d5889103e21d0420680fd0fc3165c06c89ed28662e940a288ba8e8313d400f80110e8203523e8c1f726891f1e216843913a9036627b80d88f0f1c2c7f5478387520eb432b87ee8d7b1af421c8a228ef70eac1d6876b250a1a543c147618a8614c429f853907520eb432b8659115e1494450474d81da1d3235ec42d01e2276a349c5cd14c9189e21c90be8c130b2464641618bc21e9c3bd8d6281b30364277816109f2238a2f0c3a9075a195c32c8c62893f0e9c6fc444b8e0a1c0c50f42318a0a140c4f8416181b205842778a1c82c3036427788b714320584445807512aa0efc4e880e50b9a08c21dfc3a9075647920b0c16104621dec50a80f113a217343c342318462139c50142318e0607bc63d87a707520eb42818695031a074c9b8880712ee195c62b416181ba036c3b040d98c4e1f1c1df80d901fa139c506870703e644943fd882f063a21520a4c35f2245036607e80d906ba1c1c0f991250ff2209c34a86bd0b2e06342f0915c81b301d4349814302821a5438381f3224a1fdc3f4818d09aa43443fd87e10a0211a41cf82310fa20c740a4816101ae073c04d80db01ba03644288945129e001c2e5849f0fb24a520b0c1f30e0e449440185010b42050c0a087fb105e11a41cf814910a6211c0b2816102ea182422587d91c12025c00347d180ea1c1c0f991250ff61d3c3ff88030a021f44433886b10de168418e894490cf1c1c0f991250ff61d3c401850107520eb41c78867108e16840ae816510ee435c37584b7063a25c2447c3a9075a25ac29289c890ef0ea41d68c6690cf039443b47d180ea219c3e88791127521de06b83a9075621bc212887a90df073c06b80cf17da42da118c0750a8614c429f853912b649a41c7823101ca036c4eb9169112108c60f99125100614041d483ad108e16840b2823112f91a4e38381f3224a1fe434e892106ba03f493b869290c30c7407e46938e0e44943fd874f0d260c74983886e8fa3245c1c785c7100e195c32c892e8d271c1c89287fb0e9e0ea41d690d70dd60c740be87d102ba058c25b89708c4f1f1c1df88bb0e0e07cc89280fd0ff620bc18e8dbb11410efe1df84f9112d0efe1df84f911cd0efe0fb87c70e0e1a4c3e383a9075a189c29284f90a2223740b2925300de131c1df462783ee1c1c89287fb105e1c1c6dd84f91199182630486270ced21566dd89728f8f22f40fb8a250e1644943fd882f0f8e0ea41d68843027e3db442a85251b76260242ac511098d210e0fb870b224a1fec3a7817d03bb0ea41d6816502c60772418c70b07520eb433b912d0fdf19640ee47eb8b9a35ca3e5c9f10a4a25ca3e3c4890a8d1efe054913b03ee225a3d3c38f0f0f01d44aa4783940606ac4cb477b8b8a171c3b0c9d1162625523abc4f511cd1d0664380fc8df727e43c888828ccb171c4ea460180ea25422f0c0b30bc1151e2a3904b07521802314d04b0c030f4481b4569875a4154235905c8abf506c21e88828a8f0e9c81044cf8aae4bca231c71b21ad10661bb839c882f00b42a88d29043d0f8e383915c877f0e9c1d490f287770e9c1d683819d7e408c787846d20ad0da637886d4846314944fd41dd930214944ff4149871a0e3c4a2410ba0ce103207ec14913660ea408583ab23ca268c2168075129a03942e6850101fa27041c783ad03ba13ec46981f30a2a1fdc3e3872f08320eec2b489aa83bb03f44e084eb135e063427d88d2821703f44e0810b16cd052607e84f31381042e43b810b137201d44a685c720c2368a085c0fd13820e9c1d585b1081a21dc07e89c106d2269c2d885e3016603c44d180fd138213cc4d981dd09d626bc28184fb11a606340f8823100ea253406d838f10aa0e7c1d383a90a2a1fdc3fc87fd0f8e1cbc34e816f0832105c0d4810b077e0f8c091814900de001ca0487be86d303f427b89c083bb10fc21a89b901e2268a07ec1dd11a61e1c07e85970bc103f6118836913661c1c28081dd11a6157c03a894d071e0ea41d6838116c226f407e87fb0fee1d3c3b58463135614944b388a727ca0cb447d44638cbe0c844b340fd86d226cc38380fd0a250e0607e836913661c1c42087ff0a2503f607e89b906d226cc0788c1a81fb0eac0ee88d306d226cc23180cd09f20ea48f289a3070201d44a685c70e0e0eb439588a703ee299482580fd13550e061d483ab08660e02231c075129a171c2f1887720c207e421f85f286d3077427a88d283bb157c03a894d071e0e9c1d581dd137a2d94381823106d226cc231835f0a8e1dac41c8923099e07c443b93230b2e1af2267c46303ba26f4381855f046201d44a6838f16ca0da44d985470dce062c26745478a06138c4d7446388c6157c1d683ab130a06ac4d7818d03ba26f43818b6500ea25341c782310a061b9c267c4cf0ec218042a389aa8c030ea41d685698a4a259c0b188a68abf0eac1d6869716390da611881dd137a1c0c5b28075129a0e3c1d583ad0a0207cc89287f70ffe201c9428b1c846301d44a683a9075617042e684231345077626781dd1366) (q (ReplayFast.packedGroup 6 0x364217843113d621fc262927a82c30e3c3f540fd8a8614c406c864f073e03f40e3816107a211b406c802300220ea40ad8efa82c30e7c1d481c70a8614c406c864f02c1071e07e839f01b2008c00883a9075a11ac23883d102b63bda07ec39f089613d407e862d08e2071a0b0c3ad02c103f61cf83a90a8614c406c864f075a03f40b0c3d1206903f627684f5073e05842a1853101b2193c225846d01fa14fc22284c281fb13d41d383a9075610446f08efb037a06fc206859701fa280c2198a070b6a24ca07ec413008e133422280fd0f062874385911703b903f602383a9075a1c0ca1c88390ed619642f08435086621dc07e87910df614944bd439f877613b41dd816108960e9c1d483ad0abe18b427a8a1d073e401420889db077e03c444a843f14450e7e316846f073d157e2a1853101b2193c1d383ad203e0eec1d583a921fa14fc222844b09ea130e26180f113b6223c4e881971151130e06c84c30f8e2742261c3a907560eb41df812d1106130c4fa453f81b20ea41d583ad139a13d41df80f1025a280c44384c3887e506a1ddc1610a8614c406c864f08960e9c1d483ad0776407c802862d0822276c1df80f1112a10f451143bb8a8614c406c864f003e0e9c1d483ab075a0eec87e84c309fa06ac4c48997077e03c4439843f1335130e1d385430a62036432783bb07560ea487e844b09c6111c29f8445139a0efc07884c3110d14fe1d383ab075243f44e483bf01e2157a261c43d2835111e1d483ab075a1264096888f13b6235457288a8877705842a1853101b2193c00f844b004600441d483ab075a18b4237899f0356284422289ff025a276c0ad875682c3150c29880d90c9e112c01183a700220eac1d68161201e404c316846f1dda056c1cfc4f5038f287442188bc832f196431a416187520eac1d6816108d60f4481541618a8614c406c864f07520eac1e8902c82bb0eac81f40a9814217f200fc0a909ea007a054c0fd01b2008c008815b015201d446480d911b2150c298886b0c9e00641d38539075a0574466824b1bb608bc19488be82bb02a42a1853101b221ac32788d907760ea41d685250989007e0ae80a90896065c06c88d900ea007c199853f04fe18b42a1853110d6193c01183a700220eb40b08f911f1a11b40ad8ec682c302a4225819711c6036446c862d0d2e150c298886b0c9e0ccc01183a700220ea41d6854702b6130c3df8525066a0b9c0e38fd482bb112c0cb87030d2e0e2c06c815d0c8e279c280858100ea2714433895082bb13b41cf84470896065c381869707160ea41d6862d02c2140403a80fd03fa172432886590f9612dc4a2818f02ba1d840fb921f224a0d7448d87fb0fee47443a7872f12f6036c43788448b93172428086bc8b9301d41d483ab075a172409688530cca253a2e4c0fd03fa1a5c2e4835d23a1172631687030d76172441f4161832e112c31686970a8614c406c886b0c9e0ea42f08a030a06063c317917902c2285407889d10d7a105420990328d7b1c0c34b838b0b9220120b0c62d0e060582317c5e10fda172641793b0813b215404e88348b032c4c1df80f112a221fc4f585190b8e445a223c3a9075a14941cfc0d90986151a0cbc86b015223ac0cb823189ea28720cbc86b015223ac0cb844b0f0603644f7838b0a021c2c35e8a11031e07743fb87e90ed6462c26a839f13b62c4c118439f888e16040ee87fb105e21741cf83a7075217142e484151446250c41885b50c5e11ac85390088d7b21ac05484ed11d508c6118895e83bb1c2c35e8512832f0eac1d6868f0d32065c50840a98a8614c406c886b0c9e0ccc2258023003e14fc0c580a913de077450e870b03e644943fb86db00ea09fc43082e70dce1e5c45e46e7874e0eb419d83391f023e142358f828db71c2c280878307161dac118807512bd08c62e685c713b603c451141dd88960e2c43580a901b227bc0c586e704621b6c3848a2300ea03c44af89db01ca22f40ee81ef028a0b2a373c69909c62842118c44b071621ac05480d913de1e0c1d483ab075a1b9c4ed8b1301e2138c4af8a23025a08c450885c7101227fa373c44b10d602a406c89ef0f061d5451184e314221b9c4af85d50c62250a373c50703160e2c1d483ad0b9a039437388070f5620d44ff8525130222f40f785a08eab141c225838b10d602a406c89ef0f0617143738755117a077456f40a98152036445680a90c8e112c381869703160e2c06c81ef13be01d44a8833d138a222c1df80db10fd222e1d483ab075a211c4f384e3025a108c11885c110410cf628387ea81530d7c22587030d2e06942a1853101b221ac3278333004614fc1d38011075a18b435d80a9107e20bc0ad8d671dd2222c1c38391067a138c39086ad0cee3b4432880bf0dfd222e1bb80fc867b150c298853f0a720cf2404c809106921ee38493788c8f112c06c83a9075a191a435c4f310a1219e2e6876b0fee10b42894855888a4eda323c6570cb2191a422c6990a060e2c22580d907520eac1d6887f108a220c43b865910aa1dac3fb8c43086604b443d48558b8a171c43d8b1310d5214e2e285cd12b11f2e1d483ad0cae19643e5485181b213242a3444b8896151a3abc4110ead112e22587ef81b213223f0cf0708d63bba225c0d90a8614c4279864f089613d447380f113ae03644f68023074e) (ReplayFast.packedGroup 6 0x63c0e993710f360a9c187407580ea0a6e0b4891e821b043428d4169842208549f9840b052501d610b821500ea0adc194829b02d2250438283a506aa1a3c19f43a5853601d415b89410e0a05a4194891d0d2e0cfe04e88ef045e171c1c78213065624f444d865924b2360490c416980ea0adc19f816912310cfe03a82b71232027414d85c700ea0adc1c7821704261f044a0891d125a1c1434b8505064a24f432b8805105e50c214dc0750f220adc49c4169842e084c10a835506a61bc49d540758652021c186816900ea437c19f809d042208544318909058e07e42e3843f25be17cc2cb80b3053505a61d2816900f623ba0b4c16910c50e9686f833f12821c1c04e931b013a219406d81f90876469a19fc889120622d403b893500ea286c1958a171206222400b800f14261c1404188b503ea084c04e8217212238d44f9822f0f8225d2128c0170422084c0078f231eba020c1288e3880eb084410a8074861b08441098f16860f034c616409d813a0e94183920f10c60ca443a4307813a0e9410982150c3e0ae437681d9060e23e41ce837711dd0c1e10980fb04220c3412f40ad867e0c1c1848820813b0e94109821520ee0e94056920f013a0eac1d3888d086a274a1d5c2110426506204ec3a5241e093404e8211042608540078a1311120b241d3912f1c790e9e04e83a5015a0eac1d38888875702741d280ad087e10dc4e743a7886621e20b4c07b00fa217a056c0f90bbe0f9a04ec4f5074a483c30f82132426085483b82b901ae1bdc2ec84ef042e0784379835b03ca17042a28021002e084400e800f09e6138c23283a7075a104c1d580b301aa102c14a835d013a27744fe898f10b2236c05689f6813b0e9430f8213042a41dc15c86f70bb213bc10b81e10de60d6c2e0809d13220efc467409d8a0e0e9430f8213042a41dc15c80d70dee176427785c1071602744748a2112fe283c0f8818b086e0eec32f81690d321d942f48820813b0e2c28383a50c3e1bdc2ec821504260ae406b85c120ee1a5c04e89e113d2235c4b6818f0e0a07c4905409d874a187c37b85d90426085483b809d10b6237c50280ad83e202b204ec835013a063c3f988cb0ebe49fa209c86d10e2221443e809d11010eb64b489c3138e261c04e89ca87570eac1d688cb119e237c04e88d6875b0eb44c883bf92c2262c4cc899d071a197c3829402875b14cc2a083ad0b2e16fc1dd8979140a02744f443bb8776321c4df43bb83160e2c0f885070d2e1c145b4884110721f340e9876b09364b421d6cc2d12622464494809d8cbe02721d5c3ab185a24b21d5c5330a8216fc64389a8874f1bdc31543a5929224541d2895d06fe084410a85bd05290e9648a8377074a251c34b8915074e084410a82b7052a437c434859712a644f42da895687534ea43d19272874f0ca447a889f06ba0e944a38217002e08540078915056e21a404180771c6e0cd472242b78422085415b43a5842e08541b2839f86a607546158354861b003c00b808484631c2c6dd4139802204e20bec65902c61d3c3cc882f02fa4ea433b813f24c9082e1ab83530b263c220f4c4bb0969077633f86850dfd071e37b86ed0d1906ae331857682c320aca12415d82e619bc9c8921c825b32ac55f8a8e81fb2c34583401f819e1caa00cc1fb1581004600f832d00320044044849e81e3173418640d9850a48b203ac5b50529008e1119250803f2144279801f00ea23ac078816101fa150c29880d90c9e008c1d38011117a056c0a287e10e8101d60968231003f007c0b0844b0c5a071a00fc07502c2112c3168703025a03c428380fd0a8614c406c864f003e0ea41d583ad132e1e9c2f081ab140650e481988390ef6105481f407582c2112c316854703ba006429c80750496150c29880d90c9e03f40ae857d02c2007c1d383a9075a40648199049219e3dd4236820b0ad63c1c17683a51fb507761d483ad0a4a0364262412d81b2151c28884c881e30584225812d03ba18b44ed80f11439077609681610a8614c406c864f074e1fbc2b4902281e32c4c4af83bf01e2225422c8a22825b0ea41d583ad03d204b40ee41e982c203f42a1853101b2193c00f844b07560eb44ed89890c5a06ac82489cd088a272427a844683bb058407e801f08960364011801107560eb40e3862d133e27fc45e81ab09ea28440ad93c111d5071e0b080fd0a8614c406c864f00460e9c00883ad2032412423687e109ea056a0b0c0fd003e112c06c83ab075a191c4c689ef03561c0c4f185030d2a05840e389c516260efc078895110fe27ac16385c71029071e07e83ab207a03f422580d913de1c0c1d683ab003e26340d589e30d2a071c0ee85cd0c01077606c8161075a0eac00f898d0356278c34a850308961c0c32388070f9a469430041c781b205841d683ab003e26340d589e30a06191c2258415267905861c7860081fb007c22580d907560eb402380fd0c8e26344f781ab0e06278c34a816113ce07744e281c709f907765898581071e25420e3c3ab074e10d4219887f13d6033420685b51255058606c80fd13de0ea41d583ad038e1494096896f138a22b40b1816109ea23620b0c0d9075a0eac00f898d0356278c34a844b0e06191c023818d03de0584217843112a227ac0f4887e838f036407e83a90756071c4e280f123ca27ac21e887e838f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92014c02905fd13567b38f0b27590d06201884e82bf07dc03e87de82871c2c0fc807b23690506224940e825304a421c842f14b211245dd4129979a296c21684491779015e34c81f30a2e1fdc3f488010746063426a87f90d3a1e7c3fd879907161c2c95491bd06860d043058097028605040af9295108e1f6402b879524b204a2369d1130b161032333c55b0021190e7e482551ce101a6034806503d505b63e1816d23bd06c60d881ea8c7f18f418c46398e1636ec8458b1a8c6302ac0f5461b85663d32309c6f70ae205a41e546098aa20872071c0e30df5077607181dc8b0f038c2c343dd81c60f72098c0e302611806071863e8be7038c33345e181c650f22d7c0e30c25169e07192568abf038c6b7454781c6350a280c0e30c35134607186008937038c886441781c6441a1d3c0e310750e9607185e08257038c095433b81c61bfa0f5c0e303d502e638193f0800b05142684003800a000c05c432781c6084c35f86c90b52441c2a4430fa3f2426a186c22100624a82184d1ad0a2d0c1e0e28548855f121c94e42678ab2099a153c0cd01a642ea14dc255082d099e2c586d3050e16fa128c21d0ee61dc4409880d040f18dc29387d482ff00249ba41678aa644a468a41398e0e46c2091cafb157902de2d385af0a9102d62d485b70cfd02b600590ea810f190c31c854881070e0c09c4059a3be487200bc6070a9a1ad42bf8637104641e408f8266800f020c0038547000e01d41bb8385137d001e18680070536027424d83a7058e005c03a820706ee0db41d2885711a2260c2e98631136210ec8e240078936005c03a835d06760c3c00385d30b6a18c41838c2d016623444d8836d087605fc4c14007861e26d403a833b061e0db44c180750676005c186830f06da0e0c20780870e0a027406d807506ba0e3c10b8211040e084c42b88d104a226b40f88503015a1d743d581d3035a05248689141024602d405b82a70f8a1e543bb8007043601640b381291e290a9e9648d3717f502b634b8705013a171c1c787850f4a201c157927306120a9a043c705013a171c03a838309c6021c19387850f4a437415789b1087e02b2193c4e30ffe14644d8430f8f220cea056c501013a036c1c7807507060ddc1b688d1061e260c128832724e602b44b2430d91de01d41bb88f8810f07e40f888e0802f126c00b830d0862268200bc783010e157c2f98017013a0b1c95845f380ea27644d0837f1249157e043807511260dec43a40878936005c0438782856f171c2f94087813a0b1c2e3870d22da07e43ff91c0802f005c15b88d100ea0e0c48f8017856e157c03a837d002e003c04280870422084c12f455f80ea0ddc46142b7856e126e2af8864856f126c3cb82b7010e0694988807489370adc2798934856f01d41c2807506ee07c404e80db0f061e5c0d285c7130626fc4d082510e0a0adc30488f8856f1c1434b81f1114a141c04e80db0b8e0c7c4b2849b056d1e5e3cb807506ca247a3cbc36d00e91e461bb80748a8f247c2a38074874f01d41d38383123d0c9e04e838f042e084c3e08327135226ec32b91170d6d1e0e3c189b500ea0ddc49c4783861a212448f430d80ea0ddc1948087810e0c34477477b8e1a45923b4c1a10d560db4a08476586ca1e4213dc0af0b2a09ea3b0c0f700491d7e06693408eaf477c84094468eab06340f9848c8467040c016823327751d0634f86d48e531a543b587f721691bee2b69428802300443de431980220c62373c01116051b6e0088ce08d7b004490a46bb80221eea351c0110d451a6e00894228d0b00448f1467f802250d2332c011286d198e00893a28acf00442b3465f802249aa0c9c0110325191e00892ee8c6b00448ff462f802249d2315c01124f9187600890f48c0300448fb45fd8022467a2f4c0111079178600890d28bb3004434d416b802205aa2e6c01120c9009600880248a9300442a440b1a61a02c226ec61d09ba119a2e4c2b3052e02fa2a0c2110426150478b4581806a15a630392908ac304943038d468abf01d41bb88748a8f0dec4a04545a5fe38c22a1c1250c0e1da22a0c24d27a9111e0f9844687c707cc1f1453f8e1636f2041c24d010514e632c8eb485530aa447c435181de0d42285c71f0a150a9601c82a48a6734842b0453180621fc2282c55727d5036605180d88987011c6f5449f80220a7c04e8ef089370e349b8445786be4baa225c1f32231111e38391f4882b151422b441383de4d520afc20f02bd0256018809487cf17146d343bf8e0639821ddc25527bd0eb60f79150875715bc60e43a786f201d21d2c09d10ea0b1c4da416981de41ca03ac16909f601d2041c0170422084c0078082867f4db40be87fa8107020c78b42a9813a0b144da416982d213cc03a42519306062c468416982d201d42de93f302d305a403a8213067e24d41548f5d074a246448f90d90646094447743a5813a08bc19dc29b11dd0aa628088c303e6085c10a8075222a24740c5809d071e084419a833b123e0cac44d893d0e160c7448c865902fa1ca41548804867f01d419f886521b2247a19fc09d01f64c6c14dc329123d05a603a809d003a003c14d90d902d2035419f832926350cfe4618075004208540078f7d1d12069c76184f702b50c3e34786950d2e300215bc32d13750a9e18f8964831f19640b1838f0a06) (ReplayFast.packedGroup 6 0x58c5f4413197d230449268c0c824f17ec205834706c21cac9e78127017e2c847e088b9096e37647b341278bf6101489382d504ba48fc1a385fb023603a491a808122c616c48db942f0bfe1c04986872b25fa0d8403780fb026221ac03a83590c5e06442a384c7261611a40a988bb027a0ee417783ff08aa0d6c6088b5918861fec3dc83d9257a3a0c7a381271d6511565348879181906463148d870966116c22a84fc826317ec040811b22c616c4986872b25fa0d8443f86290a76361c31784f9026206441ae889c868f449c19682d581522dc416a87170bf60d1c2ff85c3081202fc26a42d581520cc416a850b16f10d1e91f80a925fa4c348b1849b16f20b5438b85ff0112214405f833d80823d9a16ac0a915862dcc0b1838f170a0cc432c87652486474c5ba8b8716561a5c38181ef03160cf20b5c615027902a6054816b068e02fc45e416b849a4f5424e9249068e2c842ea93b911c623842e8927b10ae00ec0b582d490af174493d824d093a238447183470baa4ee4590872b05ab135c16a45d1868e175412693b90ba2215a464c8d918251e6e79192bd1f3515067d492bd1e550d6e7ce8f871fde3d8c79b8ff919863b921a3c3470bf604642048e57049a0d1c1ad81190bf6100c3ab435b868e09343cd8f16868f09341b0834706b600ec11f8d9500c615da1adc24d11c650bc1b083470e560d6c6ca857500824e44314435ba61a1cac12688e111c650bc2fd923f06c246dc2a0834706b606d4a0c92710aee2654a2282ed098e234c3af88c927de2d621add24906ba229401d872b261a217c120923506b613e444e4347849a17ec91f942f11c249241a38857230a36548ac8af1007609f4986941090af093447185410bf606d44709445098e1f0416d80b6868f093492488e3285e15041b0923f0bf623841ca88a5008200ec395885f230a4564578827d068e0bdc05b862310ae0d4499f862891c70c84470444f986a2b9c5f88c37089e2f7a470c24d11c2238c46fc1ff0b86237a0e1c1c315d64f8461e48dd97ca1c1c46e48df8e3e237a471c24d0661238638b85ff0ba6237a054c5b10151237e2fd85ff017e101426a48dd97be2f5c56b807d26c1236e24e84d08b87458c87b85c32319236659f88d786be2fe234fc69f067523560a8815500491a063408adc85ab0b5445c48d3a4960cc40318563098e1f04177900310723fa46d58f3927363b9a468c4c70cde328a467c03d093a056a20bc277082d15862b090a280b301643e0489d981a304456e889d18251a060a28b3e810f1a0404348cd8ab2193a189d34103c61b441ee830306260cc2078cca718f232dc0788c5291971c1c89f487790ee2c12464c3c121ed230e45a85fe917f314c5a88c4d17fa2bba276c12b02b50e1e27683868b5f16bc32748bda6124eb2314c62920410b560ae852509de0b5245dc45d0cd602da45ccdff098d19ae3358576916f00d46a748b58ba613521adc38705b20d6a459c15d098d22be0b58330914b365445248ad8a5614dc32748a98a5a183a453d05120720f5473748a5a49205ac42f48a38096124c83748a185d61f0244fc4cf1e59226e7908f290f263cc2444c113111102a638880a89133058c9579258912f01e4520489580f22972449c4e32329224623c929c911f10342718dc88d6711c4359488d8e1219ea445c70b0e063432444c11102561732443c5530aae4a8c7ad488585d20bd409e488382a600923c9caf90f264a52440c67f0d19021e2c3808690ff1c7443ec4f9099121e6892842d0ff62bf4636874f163521de57a8b0115de03c457e4875865242ea2f7cf4b0bde3d12439c351267d21c638885f890df46dc9e4486d87e641ca435c38705d20d6a276c4ed0d5921a69b18ad090cf4b0472b46cf817e1c8c19d46c78d8e1b3a432c31d00e1218e336833a80e3507c03894408fc3004c3f0486180f2296a42fc2e90635217629b910090b7012c8384573853e02741cb833b057e19b42b982488fc300243f048598a1a19ac2a448579806151a42ac1f71465136e26d8dc88d9f1b3c19d485395ee1032428c0e30795205e1b88817023119b633686690a91211e50082ba8fdb162c2a446cd8b521fb21a4c3490156374a362c6c50d9a0cea422c6830d160cea421ca0b0a5a4322420c0750bb21faa41ec0a1282520ee2c385bf01421fb241ccfe91fda3fd241acdb3029d197e03a865f06b120c6204840302d21f32324d30b0c91205687d8809a0e61f32402cd6d26811fce5268a8b155e111c55b47f18d421faa332c1e103b219940e047ef8aba14220ebc57303ad1fb61d285be8fd719043f3c70f0da91f8600a869a8fb33d2c79f83d71c611f36a238e568f97018ca2383728f7b16bc280830286330e5c2ac83190f7a16fa3e3c2551c8d0e9633f83a48f7f1c5458a47bd8d9216ba3ddc25b23091e9e02091c88f4707fc08d43418682511a097c12f00491e6e9e789368f2301743f346a38d4616423c2c7910f09119e00a8466803f017c00f80848f2f3e7c7488fc51f8634b47dd4795852e0d2414e479194c210c460b4785a7da29b23c1c7d724610626083803103121d123aec5eb1afd1d160188d4a8e4f0bfc1798c24824f049c0d386ff805e1d1400045918b220fda37dc57f0e4d0c3604b830c8c170bfc612836d05e6462217fc2e905d60a720cec19d0332)) (q (ReplayFast.packedGroup 6 0x188a09dc21502764a9c1378024867b44ac550408782da0e9c0b6832101164c3497e849d24924f540da8843010e1c3c050833d115648d466d8601070e156c92581ab0d990e1e32092fd09aa1a0c1c386ac89ab4e3c5918f66810f05b404592fd27aa210ca0f808709aa156c35e93f9108a3f02043c687010d13560b683211086507c884808b2492163491a88ab242613522c6c843283e022c97e93d502da3f04341868b107614bc2c3832106564c3424e81b50b1a1bcc2e881fb10d60d6417386ad9ece36ac181458d811621cc7b3444f8a5e16fa1d3c0bf10860c8419582251f2622ac884941f067b1c3c36183a682cf3cb47d58fc91f32181c0b3416d82da0cf404581ff07224c3424d8562867b05b418e833d009a1ab40b6808b24824a1c1bb90d70dd61bb42bb807503fe4c3408d80e90b1a4afa0e1c44f11ba070c1628bf28d5b0cf4421816d0116490c0269241063a4a1c0ff80fb072201bc986849b0112010418b84ef09ea093c334cb7b170e2b0c5c28b7315ca2caa18bc0bf062e0d2e1278128867b05b404581ff24820cf41bb8c8721ae1ba41a58075261a046c07492bf06ae0b743178041099211a49da434b82da0cf41bb808b21ae1ba492081ff00ea4c3408d80e9257e0d5c17782ed05ba18bc0208850867b05b404592431086507c0ff8391261a1cac24d850f267e0cf4044431b86960c6a2c6c1c50dcd115e1638b8888a729343f9835f1515114622882c5059229f2228cab7058631aa1cccb3517a62f340938ba686970d2c16282c914f50d2e63482c315690c6e5568bd08633187415f4317a832501216dc6a1257d0b6675d93b30b8a2d520b6c16d01160b64959805d0ac50b660b682eb066219a40efc563098e19bc1cc416d811619a4198816d03be0c5c2dd831905b64acc07482d885b716ec149858b009a0cc49c282da863316f42dd82930b16013419883190bae1eec29b84ef0c9e0b6a18cc2930b7a210c2c6431783be05b4198808b0cd2210c17483170f820aa42dd85ad0cda0c6c0f292dd098d0c5e0ef838506da05b40268331011619a442183170bae1f0c3dd43178b5a084c39184c70992114429284530d5a105c373431596620b145a84313960e2d6c6638c8f03de051422b41df82da0cc41ca808b10862c3c7c980bf123e018418b8af101da09048b0831925660c5405f86c50a121b3c297834a82db0cc40b681df0626492404585bb05b301d4986872b09ae0b6495f861d11550b6616c83570de22652189c1df02da0cc4045866910f20c4c17687c110dd0c4e7d080a106263b5474981a7167d21e624e81df02da01d4198808b0cd221fc43c803d05da18bc3e092b3098d21fe24e92490662492c02088af0c5e4acc46848799086507c3348879091234c243ccf6725723b547e491212769077e43c85bd02da21e4149866906620c44030808b1086492487f93e70ab216342eb81df0912193a2c6c06121fe4f9c39184c7099216348ef88b090f30cc4188806102da0e5443c90ff27ce30fc1934879866201840b6808b1086507c8c28af10b7e156418ad0ff27cd05b6174816d062a19a2437c4f3098d0c5619887c1117105b61988395011619a418b8daf070e0c54143816d1ecd1f0e271851d21ca105a18ac843283e46143e180ed25660cc418a831727211f0e3e18872857b4a24030928701da0af2334c40510dd077e3348537230a4afc0ef831a90ef0034885486f90ae3f022c6c55900ea0e549be858d0b5d21668ed8aca85b701d43369249093a0b6c01e82ed0732009216dc0750cda4f9c18182d905b64afc2a485dd0aed215e026862885e338ac17848519e563ea43f192bc909f2c3ca228f2b1f8a3e5c45b8ed285e33cac7e28f971da63ea43f1803505e24caa1c3c0a10d890d2e1a583869087015c045483d85ee0a723f7c789005e3a123c7c37706611dbe02b80bf10dd199e30b8666800b07bc00243278b6e0c9a3b2c70315c5004630b8010828710ec0a146bd80ae20f230fc61f0d791aee29686ba8d4b11c4a15462b8c2e18aa2f4c6170bd10d1e3528346808b0a0402246d38e12222a32fc1f3216918fe140884283ab0a0c3f740b783aa02da1a4c287069107560ea80068c2f483c00346158a5e119220bc22d082d063e34c818e8be31c142f845d58e12497222fc19908bd174602b9156841b0e8c10645c386be481a2b3c0750acd077e0ef81c48b1b4f9c15882410c7d151e17283568a1714f4369445b9f5a3e5479285811d950fde20684e707ed05ae30b816a88ab08fc24e81a30935015e4248056888f4c8c271858c8163009431780b087b3046414b924904fd0eae0fd930d02324d0492488da86b700c497b4137826e07aa1aac0750c5d093e2f79419049e2a241e88f6e869f0b741a9434785be0d521a0d2cb08190b561a7830283db02ac13f41d580ae033c5844197850e0a0c18140f18a2203c443b870727ba4d843c7413190b20cea02bc13100ae1c7c0ff88df04b60c8c89b8c15075646da098c05705aa17ec12d811906821dba093c35f088d015e2fd80570153102c08c4057a24e049c0f681d503fe08040fd805701520c7c5bb40578bf616c491f82d5065a30340378add02624fbc42790f720d609ec1dc886b0cbe2fa46098c11167e2fe46058aed032e0d7c02b42d581522dda093c127063e02a418e8b768323) (ReplayFast.packedGroup 6 0x21c02c8075011612740eb818f053a00fc31792b303be090414e929d09f2158c02f808b00ea00fc6ca82fb044e0a64421833110fe501c37586f10cda1b54138911b1d763ffa0efc08700b2063c14e808b00ea127401f824103bd05b60b692ca83bf021c02c818f053a158c02f808b00ea127401f862f1b2a0be417d822705fe075c421833103be228426b8319092e44041c083a6831f075c0458059108609bc15e8041007e063a15ec49d011601d44218d950c5e1e8c587426fa1be3e4c07692b2831f075c05f804d011603ec421805900de09bc18e924121b24a1c1a5818e84df075c026884300b2021c1988b0f0622070a0ebc08700b2075c14e808b00ea127401f862f05fe4acc2b1805f00c6022c137833121ae1bac36c41d7893a022c02c807503ae492c02080890c5e017c95982bd0f460cc215ec8d11f8109be0ef8fc083af022c24e924900b201d4043930d25fa09bc86f81ff09a23f047b384c70d62128c0eb426f80b2021c04592fd261a4924137820124b6126c449853507963d9a137c08b00ea4bf41d5884300de29a46078f6707721f7c606426d80ba48e43f08319051a1bdc13741c3817e3e4c1129239081a070c8b042418c5e1e8a0ebcfc91daa3e847e38e931a5a3ef20e1d0fb02db08dc6e4405981164f5402c816d057a022c9ea849d02da0104317826d03ae210c3d18f9282db075c179808702da0db41a0829682db09b4026808b03ae0bcc421806f1f260c741bc837b06ca4a1c0b6418f838650120b6cf9301f61e8c12780d7062e2e144348b7516562dc45b98b871706138c277870903de063c5728bc080b309b4026849d24924f54045884303ae0ba4179808705b201046ca862f04820ddc3c7838306da0e1414b805925963d3413092b308564d44534867d26ae05b45988bab085a21345db424184820b6642b826c857b0ddc43f426d81164f5424e82bd008218bc13687a301164f5443f42bd84da0bd417b82f3276a11a47688315098909b604580fb03ae0bcc043826d06da0a5c9658fc31e563a441868fb084db07a4120c04101164f5424e862f1b2a0bd417482f705e6210c3d18331060a213a0f4c2f505ee0bcc42841d785ea0ba417b82f3010e210c045924924820cc415e8009008207a402682f305ee1594920833101da185c39592b32472075c1c2829704da1c8c336885f0b9209042b986a308190af624e92490c2e1a6c37b88a483d30c1404580ed0c2e4acc15e84c7099212643378469114a009c45984a303d24af47988f2128763ca215ec30505e10a3626d840c83af03b49598397161e02fc0eb9161081a43ec6e486c70e4642e20f4ce2b1f5a3c947ca85611d95065e0f0907e82db2e8c5d086931715021e187804d02da021c34485590c8a0edc3144087880a021c0cb924901164f546e1816d061e013429882f905ea0a4c2c582ed03d209fc2dd930d07ca0c1a0f4c8ab0dee1bcc0e385dd08fa188c3734197810e065c17582e90526162c92481e902da0cac190830f009a4f54045884300de0af413f92870b7616f416f834d0ebe0c1c0e38647049e0a345989351074e4d5c42c42bd85d60ba41498321009a1274045826905ce4a9c29b8661221222ac0e385d709821cac25b4197810e065c0b6830f1086022c19082bd1c864f5424e806f0b2e021c02681e90b7a0b6401f862f256605b41958321061e022c0438843261a0c4a16cc30307060cac1908629049e135492d828d897a2ebc5d98acb175612845ca41e9810e0a3417582e90526162c92492e702da0cac190830f009a12749ea808b108601bc986872b010607a441c86290d1612fc16c82db049e2e7c2dd8269038a0c1c9a8864702f203c216cd37d250e466c300428d82da0cac187804d093a4f5404580870b2e210c2b7803f051a0a0c6ca862f225e4acc2de84f926a229a40458843261a20e41a98ebb05b24ecc2e081408adf05b41958321061e013404580870b2e210c181828707060db41c282bd1c8611a433985ef25f213bc12792bd26a20e6421c8f050b023f3a298c083119d117e0318f66862b128c7b3430f82da0c54187856300c610147b3430f8a620c3c2ad83b6861f05b422f868b010e022c9ea9249093a14c418792e701f619cc04188cf1c5600067d58fa1000215bc768445f810e49240b6808b093a117c18792e727aa071c45592bf0b1a07ec0cd819509a116360b6808701161274298830f1c5603ec33988cf0fc63e840008faa861f03ec17a82871f560c3c3f18ed10d164bf42b7cf6709bb4ae407184a309b914c62028530860f22ac0d58307257d14c62b78469011603ec0b686731c561e6c0008fad1e4a3a2c29887750e6e1d141ff8fa280034af47408f3100660ecc3db87b30e72204c000928b034e3c841768eb085b70a4c2c592e70b721c3c050888111560b6c422456f88d205b404580fb010e19cc17482f5050e0c3c202845a861f4af47408f311e363ac4019830f259d117e0b683210116127404380611b86442494382bd0ac614dc2b7919b050e0b9c18183158d123f02056c0ad10ee1a6c0b043138b2e01bc108828d05d60a0c0418353057a16f47219351074e4d5c22f935126ae0e9c1898ebb058a0c548ed8aee89ab0e9c9a8935706ba0db4189845f90b22cc2189c3a726a24d5c45f82c506250e9e5528bac870f117c012426f8de6))) (q (q (ReplayFast.packedGroup 6 0x115c12c917b067e023222bc457173515fe52e870b14520cfc52945778e1619da2b9c2c90586319224eca79155e171c24e445d88ba1b9a2b7c39700ea16ac2dc825f052608ec11e826b074a0acc2ec86db0ade04c426243a5842a08f415983a48adf05643de456982b21ef43734561836605fa26fc2dd257d091e26f91de81ef109421180f7048d14c675d8b9f0dca0b24895450ba286511c2f494210571137e18f92c0847308e412f44dd83c207640e044dba74e3ee226bc6431eb1135621d84d18872296a25ac5c7100d12c6079876088fb11f4176862288ab115452044a1878219aa0ddc44f096506ce0dd81b303d51276540932d1561125e80a904708d6414a22fcded08d6379a22dcb63087a291a1a9c5050aaa409a160c075068e0d4c30e82c088ab297c1af8a54889f1bc437b86f90261111e74e81031c9510b64658a968857176436a43e5a47209ea053c0a70c610f6629190ad0c110f461e88e20878701e456543b387a239621a0c57f06810eae71384711cd90e560fb833e870f2e041c0c43b149d0dd63788576869b07c451c434b83f207cc51343418aa234a485140d181a2013a091c1231615004e00a8012862f1c748584315a386197a189c43917050c3e573926315d10c1e8258e6b07ae4082034c8a30819004e00981a300d10b060f082c0825704ac258415982b2220a15bc439056d0c1607693e885e3191c21142db979e10fc52e42bd96ba32441af8cc8849f103426f8590847f14f422741e996ae32bc1af8c88826f04dc79f41b78aaa417a0a0c433184d04de81390111f161fd477940018116015c0db81370722050400041b79b3604de0008407026d050611f80cf03d104de000808b019e04dc19582bc826f04dc2038000826f0b6409b800121be49240458113047e126c0db82f0826f022c09b80010116015c11f806305b600ec05f8629098e050416c81131b2a01bc18286eb0cde0e74179824f273d0c16000823f00c618a402f939085e3138c1b2845485b7000422f823e85b3022c00080cf0002101c15ec08b000208fc031805703d23d9a154cf1d1d9d04de0678000826704cc09b42718ab2161c35f85be84df0dfc14e426d8baa4db212ccb1715a109062de8297053a0dd496542278e2a1a7a0f6cbc508722f0a0f4c0bf0fc23e4a0cdc1fb0335077e1e88ef8838f02fc1ee41c39b0e4adc2ed816883571c6c9374167884a108c91c81d903ca48aa094ce2b03bd02b601c826e81130e5443140878b1248e202cc5350a5a142a01fc37705390006043884300b20cac000804d055202b4341868b007e01046d7808b24921274044862f00be4bf498692b30b4e04a405f80a10786163c157848707f20a746a9879d06ba05e4a0c81e9175904a697e88ab1f260f0c0d5829d044e183a01fc00100b20cac043884302524924045803f08d2210c0438059000202b40e1868306560aa4026872b0106059c05081c724b6111a0e3c4c110a612da0b3c08b25fa021c4218059000202b40e183c3009a07b201fc0871086016400080ad03860f0c045803f02ce1bcc9be858f249202241e182ff0d120cac154804d261a071c113826d0e4d071e1e182ff0d120cac154804d26d209b46a94167908601641958001015a022c04382a9009a071c11392491b2a4bf40b3840c83db1124422840d09be37220e3c059015a022c04383c30d161a0c14e92491b2a4bf40d5403f9086016400080ad010e070c17f803f004e1a24026867325f217bc2b48271257a3f4a0e1c68906560c8405f8f93044a0e5c8b088ab108a09649248593245a0b5413e40ad80b20cac0008087015a0bec17b82ef053a02fc1208843009a070a056c00100b20cac0438843015a04a601e82f505f20a7405f81ec815b000402c832b010e210c0568469025201040e39249093a4a741db8d950c3e14b46a98f9283570cec4558b1e81e34084786847120b902b6421805906560004154808701e200fc17982eb0252071c0c780ad0fd6127494e862f09f24acc42180ad009a4c340a0817906ae3fcc88d8eba8253215c00040f190860164195800105520134190808700de06ac02081c7015a03ec120829d052e31dc1b69249093a02246ca862f0d36017c96584b5256610ac9a89445025203c2138c55121461dc440692910ad2149c7ec85eb0b3d0906421804103db3e4c3f080888357000402c8673010e210c0459249093a03ec12082ff03da3cf40d5826f806200d473c4241865619cc05f8f930d362b8401381ed1e7a428c3ba873703563bcc74f800305d2356c7f441eda57a3d4a0d5cf3f1fa215a481340019f8206ac1578000832b06540f641e997622cc45658bfd176d06ae421808700b20cac0d5829d05ee0bd47e0867305fe07a4020808b185a12743178daf06da4acc796824108d20edc29683d9242605e47dc42419daa3f242c08f9883d32b847b3849d00c6022401381df08d23b4495c84a310b9077e22d92bd07663cc496a8f208357210c02c83210656022c000804127aa1274317806f2566077a0b3c8450356112435140018002117c2b1400182ce022c24e80590ce6021c7e0868b0d1200046d58f6680032b8407d92fd0001077e6078be915ba46cc606416785ea0ba417b82f300b207a404592fd093a19cc3458f6702ce137476841d780ea02bc1c390fa831f1bc4374868c80b3) (ReplayFast.packedGroup 6 0x19ac45c42e785ce140428e87228763080419f92b301d2137c317433f816604442fe809902650b9e3f08269010a00341734083851e162412d8027007a0bd403a82dd067e020c24584c502b619ac22e433f807a021419f84f909ea132219fc48b02fd0b760138628838b0f1c6118c7303ee49548c08697191505b615d82bf05121372033cc85078e39f431687030859009e1478067004e3c2c210816d038a1a2496e86b0838b0a3c03380630ac6000412680270ada4ae42de816d04b615a47859451019e505421092dd0de64c3427084fd09761344245846922d229a407d83b900de0b7410b82e90dce07143cd8b590fbe3aea16ec303050e227c7458f25012a3dfa061c0c3111105b6013828f00ce15b495c800104b60934031856320ce021401e816d0d12134417b86b1091213d416a940b067e1e6c22d81a71d02133c74542d587da3b3c7da846d1f4905b6147806300ce419c84e8007004e3c2c2ef856d25721bcc37b85630dce188c094c2e90b01009e147806700c616f4013816d0d1204a43d084b9115a2d7c1e5416d851e019c000825b004e22ac040824d00c6158c1dc85bd00de0cb419481290932128c25580cf05aa496c95984b9261a14ec074862f0242221414992bf06660b740b684811c56107c1d884cf11350ec6715841f076211ac7de441f9e4a3e547d3841f1d1512062408541090614342678f58890715bc2418f3b0f263cca2b7c4cf1e9e1e4c79a4541993e1f246254481892e12041d8850d9e86404c750835303110ec628283b11fca3d6416690588903120479f848386a608743b6811f05ae3a5c0c48fcc890314142358f4f1d52062482042d5819e0a3c000832d025212a419480630ac6132439192fd0676122c1a884e7267e43941b682d5052504a62638b5f1b0d009e1478001065a04a401385bb051e018c0339067213a158c2de82f725ce37fc25c851d0b5d10b66428c7314fe35f41b9c65902c64c72094c0670d62009e033828f00c60214006803d1172128c013800104b609342b185bd00de0c7c194856f025212e41b98ed107da12e4547843d19550dce6428e7d18e629fc1e3865902c618b438184f51afa4c72094c24d09921c8c23483ff09f204a454d83ed18463214639924d14fd04a65348007049a165c1e090730dce079c3de85010a1a0d74347837302521b4c1f6842d160a32fc21e8cc1150110b621d842c87db3e942678f2686e7308c46583c680cf019c2b6828f1e16177c3dd8001065a13447e043098de61bdc1769336837709ac15c40f19fce133c79b4067851e019c00080810b7a018c0788559003e16b419682f700ea06ec31e85490ae212041ff81c28377193c45692ab0c2212cc1e640f1851e000412d80671156018c2b185bd0b7616b40dd80f1094d06ee0008081003e033c194832d00c6158c17682f500ea0a4c041830909de056439180af0386120c0dd4309a61a302495f823706ae1ba49a684fc839b0094258886c80cf0a3c000832d051e000412d825d00c616f4037831f065242748338085001a00f418486250ab20bdc03392bf039a11a427c8586839b193c45692ab0c2207141f683cc80cf018c0e68373242607940338571115a120624084b2861315bc2c684690a8231cc6428a7f02c613e42778d7d0612308a2c6c85101e239f22b7c373242650842b74589865a00022c3c5410aff31cc6428a7f1afa19640b1931d1a321c0c882456f873209a414392d88ad315b495b45318512142e01d800120ce096c00a82b889a30134785921306dd0a3e614828e88ab0e6c391426d857a3aec091826d16b10cfe75892bd1d950a3e14782871cae0e649d6833f051e0a1c72b839907910cfe1bb8160867b10f4217833c851f0a3c86f833f275a395c1e4816088a7414c228d02707ae39c21e4c24716510f1e8828a96867f395c19f8399a286142a19fc28f21be4eb472b9097060e0cfc2de826909ea14c219fc0f5097212f486f8223063e2ca4116944722860a24134839909ea3aec0f48123067e0af475183bb828a2d4a1ccc7130add03d61e380f501f20f2219fcebb057a07a409187091d4631e4895862d00f2060a147d3ad067e11542b48307067e1a24144828f0356395c9d68007065a0c843328087078e2a6c25184bb092e04b219fc28f10fa0c1a147c5bd060e425c72b93ad077615a40038597048e11545948161063a132426384a309520cfc14782fb05d60e7c1cc83ff08a2114c54d83c10dce188c9fa86e923d241ca229c31b1d4e114c0818e5e867f091c594845506360a4c78b80b3067e0964046873f09a11156196832b02c10e6618d8259011a11541cc8079275e115a2b4d1431cae142e28594470a564e5a1ddc57f07760cac19685688aff0eec141857f06524eb472b82471e2e0cfc26a808c8aff0eec14184470ad305849d6444784be091c72b43bb84d216f41dd832b065a15fa1ddc2690b7a0a2414183070ad20ca418e84c908d24eb472b90970fb2021c83683bb257a2a6c22384548ad30c1c13485bd000e1c8c2b4857fa75a14c484b456984d209ac1cb828304be4e2411d823d0c3615a219fc24704be058418d808d063a1c2c12c833f22f615fa0d7c105035d144e24092aa893b04240838e1088a71b4c229849d0baa144a0b3d2cb02cd127e736846b1cc90ae624f82b88b030b7c95f433f8636)) (q (ReplayFast.packedGroup 6 0x6fe0df84c087331a04603428386fe1efa115c283019208ac0058dd307323ddc0da923f2662078484384ff1cad0e6614180c90456002c17581b51eee15741cc8283019208ac0058dd305d615742848d7b036a443c6b643999ba614245e582252759032612e82f9072e0bec17580c9072e0b5620281c786960b540e3832d06520c7c18384c909f22b7453484ad00f2299a0e3c2d5275a0d2c16a84dd065242ec1838e5701ea0e6425484b90946301c26f944704be0be417d81c703a9137e1ff908089bb1374a1742d585aa01bc1a58329065a0c7c606838309590b561a584df09e6096c97a8329065a0934a0f8501242642ec7b38fc100c64adc95c9227097234c47688a6b184210f416a4501a83e4cfc12d8329065a3d9c85d80bf057614242ac84ef25f230444258c0689bf0d2c91f83610e3a0cec26ec0bf116912b66088c0d0a2e1fec3a78be916362b72240d1e108cf48a49d4441588ce40da1d8cabb16922cec5a680792499084e03c8adc84171f4c72040eb865a03aa0dfc0ed1156105418c41598dd62bfa0aac70b095905066078c0d028230120a9c439181903ae08c820b01d60be42048403019a097c0a9817f063e219c12f8f5f047a42049c483cb2261054e17c8409018a010c12f81530426395a075c119065203ac10582f9063e05542039389060d055612f822d018a033c0218153042612047e0848f24cd03ae10580c50402047407584f3019a033c09f831f05ea01d40ac8b3f15ba301c0f783b082a305440aa81be89a32cfc56e8c0703de1a041d844bb81de484c25244ad8e1a30e2255c42f1809063e3719382816b01d495d818f016a1f9a253c4391695129605191f08943101c183420b8416097c1168c2906520cb418f84a08903015c4538c0f0bd6129a159c2b31d4d10de2ad8020861b10dc7e742b39e960c3482840d9a0760f5473840c99852082c1818329065a0c7c076861704be046460a8a63047a08ec20380c508020324012888501b2028440440d9823203647af9327182a015c435872305660cec2f086710902129489840d98de603648b044a795ba304460693a517d112861aa849997d230447518adc84170464205811905e60ca411182eb182a128424c840709f230541058b3f09ee120c84b4499a53a1262250c22304ae03b445593470de64cc224cc2230652046406693ad00ae301c56e8b3f028a3c74607430f80ae0c3a241c8d71825119e2b58f78879f119c1e74481895a15c430c867086ab015c60741bf837e0d540d9447d8dda1bcc36a43cd8aa245d491840e381c60f32215c0750aca10aa232ce331f550c36186903c88bb3a1c812445b910e3d02109c21300da009220ec41d204e15348124347a1060d1a227c3d31de910de72283d71fa110b60c385088843008414b42718de21ba41384347868e15220dbc21f26e606da20fc41f03ea2a421a6c1ef0699107e1c18b0486eb1b541ba842a86d71c5c1b543ed817e42ec1cb833a87632fa456e8c110eca304a1c1c1f910a9071e0e38ed086d7231c2ff4353a6ca30821a5c5b50041094635a82508633185c18c433f8e1a189a056c06501590cf62ed84a0844f0e44113419b8196066a184c36b12950b9e30b86ba8497163c1254217863e0002097c217025d0b7610a87ec858f140c39442518a9a0942114c229264229b421b8c16856b466418d4291857e211c0f09102851f02fc42390ba830f162c0c391b884db07dc1a5424b856a4fa20efc46b27a507161638a8482db1bac227413d9c22384c2358e1682773aec21e923281ef42048ef80f6826f2a9c2178a988187030c01780351d05030e75980311cf502b61588242810708ec31a405b8c6a092a013c40500430a3c000832900b6033c01082f700ea0bbc17e828f0b12016c2ac80270b7a4c343958629010603a495986b081071734289813c80b7008414780270b12016c31484f50d61016e01082f7063e0bf414785890c4a096c12e824d004e16f40378f670afe14c4909829f107217bc14980ad04d2086c75d876d067a1de402d902e80cf069c7534021851e009c2c480210106019c17a8287051e09741268027053e030c1ff85ef25f208743ba87b5026e04a684d81df1e09019e1478589004e019c27c84f5099218a2078c00d202d030e1a985051e7d019e01086fd051e162412e802700ce0a24061850b0105030e03a807f0226030c19f830280cf00842c28329051e162412e80270b7a165c2dd806701060c0c1498075049a17742ef861d04d209ac9e182e10b9a04a423484ef153609b40784129907205c40f440678b12097401e806701070dbc7b3406780ea1bcc37b861d061211a423e84a680430ca4147858904b609740418021070648840b684f909ea43e4264858c8043020c194828f0b12096c12e802702520a4431480670e564bf422480fb049a0ffc010846909de17bc1a9821d099e1dd439b8179201a1d1474e40218992131428e84e30cd617cc373802108ca05c44d240678b7a009c147825b0b120c7c194812906ba0a1c1b6806f0576165c1ff84231ece019c27784e715360712094c40b05ba020c147825d060601d42d685bb06520c7c2c4825b004e16f41498129010222ac03f872b076204ec2638723089e12da094c28f04ba0a4c16e8083060601d4194831f0b12096c01385bd213a4b9c17381290dce) (q (ReplayFast.packedGroup 6 0x108c1e292830695078629585db02d2108c1e2928320e6419c0ec83c10a6a103427985bf117249e2079c5db02d2420407981e110ea110a0f0d0810bb605a4079844303a20b542fd40f38bb641cc0ec842302d24204079804d03c221242ba804d1e2e0584195816108320c6c0b087010e420e6c04684d502c20c74090839504b103ce42485db20e603cc21183c50aea05a484085351652088c83380851aa6010401041e18bb641cc07981d903c2108c1e08169084e21240b0839d0516437c19584c709410e760b0837702c214d41ce86e908be1014305445f80421032221c76f26b5109e909857524710fae126800087633f4481393391de50e8602b81c7059b1bbc37e85fe854b0bd484b412188ae294a02acb5b223e291200bc01705f235d200bd33507d60bf42038dcf00aa0bd400b83b107260e440de845f09e6102c6dc8ebb0bd6380202acda108d6366200bc2f505f24cd413b8017080e373c0598d75054a1dd43da855700720f7c0de805505fa1bd437781e30242109c7f28dbf059a0cd46c792c3259a382c36a84e107422072213c46b099d048613b8017080e373c6ba82a50eda047c6fd8db50166101c02a8da505fa37dc0de86f50dde078c021848b02b6048416b83351b124b0c96686d52729005e17e8da1002e101c6e7846b266a366200bc0b3080e01541f58d752606109c6c88d931b06005c2058d9e884f0bf46d043eb880e373c10c84cf07bf093400085328773381435a8e0087631bf437785f686d32acc607435181da04721a4c71d226d03d607a92388497108c1258424868b154c31b432380624a8491842dd81660a720b2c16503de043c0a29166817b08843ba87370eda41ec018857d012e0fac8bb80bd099637ca160c5b51eed0ab67d885510f0508a612d800084070a7c16741eb84561dfa0eac25d0001045612e80ea81c704c40714071844e4d6c08a8071063a089208ac00103aa089c112935b017e07ac4238f17022907ae11f941f05ba156c0ea8227044a4d6c05f82b103d6045440a41eba6b60ac41cb8225274e4d7411490df04060d240f54229844a4d6c114831d010d045605f91b7022a089c432935a844f00040544115844e07fc00090c30b1648dc08a4227847e507c16e855903aa2e0c5c38597149e4d6c113921316f217141b290df170207e49d9422786ca2e0c52790df170210fc38290df1702293c56187d324ee4d8409f93e716e5083634b835f1649072604b931723ae472a0c2c2230001057e23e887082bb3ff49b641438dd60da2095c031255a4c62087c18d229503260648257045606d47bb91430f990326909810f108e2f9c05f85dd080a03241e581b524cd043e179855d05d608ac16040df837a04aa023cabb02ba037c5a6804727b5037e06f82ad00ae290c5a4810f169e050c5a2870703ee146c0c287fa8273058c09c4143967e037c5a4835100ae290c21380df1692043c5a7870703ee146c3fb87e900ee4e2c9ee8b3b039219cc0878b4f01be2d240a183b90a4a4874221939d22822d1a087c0df169207dc02386af094e2cac1a8807d02ba015c5218b3f0a022d341d8870b02860c8c9c1936d235e47741dc8b450ca21b7432a86530ff61fdc3fe81cf03921494113855f0f7220bc3cf87e902de043c2218b47167a0f7c33c82c309b21a942a9820d068905762538b2b01be2d241a881f716964ca43fd874f27ca2cec59f815d064a2d320aec0df169207dc2538b2b06a24ca43fd874f27ca2cec0af83b90ce60c8c0ae8b448647037c5a481f7064644d2222c607024a20d2213c32916550c8e06f82ad86a22d220c2c74f02ca48ba06fc0df094e2caa06fc0df168a13bc5a18501169a061452181f50cae01dc8bf874b0ea61f74419925f276211145a784e5168d06162808b4d09de2d0c06f8b4500ae2d2c384943110661f9492f844509c62d1a06fc0df169a12f42908b3e81bf037c0c28b3f16960ab41948b2b058a490459c42ad9696290c2e7887b06462cea0c2c71d008e17fa06fcfb9167e13445a0804701be2d2c21e8a4301de109c20087a281bf148425c8b4300ae290c03c81f509e62d3c06f865909fd037e3168703263a058c27f4047817e011c06f8b4b00ae174c5218b41157601e40fa90c50e7a1d3c8f08b3b063a2cfa06fcb3f008e02fc2808b4d0b8217d440c882f0e1236ec27f40478a022d3405f86fd0dda170446288c1008e0d442688b491682174c2ef8b4b167210f4384838f148608049a684ef09e622e42718b43169e2d1c31686951ac617c432a86590ca616642cd8b3b0ece05cc396850f030a140c419882d0f561e048bc92c907d2037c15645038a022d341a88b4909de2d0c27983bf169d1346218842f09a114061958b3e894f0ca459f4351894e10ec1a844ff863a2cea268cb4b06a3015c521419180de0ca418f835109f213bc27b819082a7054c607419194d2015c56e8c0d26ae44943fd874f0322494a1a8c31f06520d4427a84f309a10d4603f84c908164bf41ff840500ae3f0431480bf0c260d441ee941f0795137e0008118823b000408e44dd89ba1c345f744dd979a1c245e744ad895a12ee17a832b21be4c92256c4ad09261372256c4ad09760bd426e8d79253a494226ec001060d12ee25d813f00ae2b0c5c18b81087246449ec44bb85ea437a256c043007a0462254c0cf0975) (ReplayFast.packedGroup 6 0x15342618067008a005417982eb05f60be401580a308d24a747f48dcd1fa2405435a820f024a181c0558e9f080240441d1857d04e63e2c14081a70c66208c4148825023e14a4874880d07624cac32e814b0b3a0ccc19c833702ea05dc2f285e7252e208414f810101c2014c04d80e6834f028c234929d00ce0be417d82eb002a011426182f31fd240540558e9f0a9a3f4435a8401202209cc7c58281204200cc33981a7080240442be859d1016047c1d88333252e132418b84f509e62dba0d3c03303372b347d540ab9fa2181c35a8dcd0a9a355c39887350e72047c409881107624cac31987d50a460ce432c87090cf615ec39240a3802a00ac2a68067008a0bcc17580ab088a1ad47f482af014502ae015854d1fa23f2c35a844d1fba22447f04067808a075400a82eb00ce426c3db87490f5a39141eb8fd880cf0bec1d781d508a501160ea82fb0336114c17c82fb05d60bcc00a803303aa066c022806701661074238909b0f661ec4409880d034e3f2c0558fe2834f426c3d988130f5e047c23881250c0e4cac99c928b0d660d1438181ef1b761d6c0d640679f7e0f5c0338ff48337005420382af0146069c75540a385e63ffa022c1d505f6114c0ea82eb061a06c40da804503aa3a7c7b5840104ae1d5c72b40458066409400a803305f610740d281d505e60bac17c86b51d3e100480883a30afa09cc7c58281014601140758a4b037e14ac296852f210209f419982370762150c08f856b2042208c803909f033640720dac1d505e6425a0d8c1d5002a0bcc0d3909682e305c40d882c514f214fc53a41b1950614fc55741718ae60b0c16481b0819307f40e040ab8d6a15341034033806602ac12e81b481571014019855d05e60bac10880c90652095c0558115074205c414793ac819300cc2ae8937019207ac01980c90ede4eb2019c22300660d2a0f5d35b275906160d38d928157088c2ae82f305d607ac11580ab085a46e491f835682530f5c782403380663dda00ac2f9002a04a47884171a22a507c1a3412983aa101417c8097a6fe3c12019c2c1004d00a601483d7089d00a61e88e22802b0bec17c8f13012e085435a80150a46203c3da81291aee099a00ac0150b2e0be4154401585f60be47898097042a1ad414380330a9a17ac1eb843d23b2386c17d82f91e26085435a8015012e0a1c14483af005209ac2cb8d7702e23b140c283e505190a262a686371d7a43ba143c26b05f239fa04bc02907f20be47794015805209ac17d82f91e26085435a854d05d6149c3038e770b46203c3da801521de0fe476c401585f60be478982eb0c0e11a400a929d1db1005623482fb05f23c4c17586070c0a3b7c30180291dc24b4c3a884a3002a3b6c2b183d31c3900a617c8f0100520be404b8267a2663c1204bc2fb05f23c4c10a86b5262e203c3da8d77025100a617c82fb1e26085435a826b0052153473c8eed1dde0e248428411101e3bac39b92b51aee387a014c2fb05f23c4c10a86b50052181c04b857d1e26153494e846908c218da04bc2fb05f23c4c10a80290c0e1ad42a68ecd050e209440685230bd63bf2014c26b05f60be478982150d6a15341758e771dba15f404b85a3101e1cdc764802904cd0a1e84c863684d7101c1354273866a1bea135c2f91e0a3bcc1eb81d51c51099e0ea8e1c842b0bcc17c8ee6837f18fc26f41b988664db20d8c53f188906664178230832b376429592b88323088c5cf416d802e22220a0c199069d045e1c1841e81b307cc1a6401180ae004206ac04301aa06e400b81b081431c1c163408980ae0a74008829280e307bc0f88a32803303648294011804e00440c88000802301c408b858b004e0c1400880a1042a142435e80eb016a1b0c365808900320cc208bc02700e2205c2844071804e00442ad85b700e23eda00cd0c303fe48dc08b401180224c7c0ca40118282006408c819501da00442de80bf10620afa0a0c019002206540388289217901c6075807080330004008819501da085400c85dd017e0a2413590db004210dc2e68dd915b6199a00cc19501da08a415f40118816065413385bd0032165c8888a69002209cc90681408023065413380a10b6e137c10a81190b9a16f46e9807f01021cac98680ed072e162c0b680110f9619241d2836b05ca2a740df40118d420e5c2ef84270d8a151c0084267804e0654284855b01da102c1ff811921021f2c7b341c383c208a4909419b89460f3a0cac027246e04640c884de830f0004614416d82da19fc26340198c9a48dc00c8187023100662c58195246e0064143819b27d24cba0cdc4f9030f061c2c5800b007a48d40cd827e830f35e491b81fb0b16046c01093e8814315640c389e50a120284000807f00420fec9469293090a1cac27782670386184c2594267a3ca078482541878ab2162c10a81870c7615220c3c5bd0ab214dc36486bf082e0dac13382ef0859028616a82670ab2142494d863b05de02841938291030d0dae076831885ab0a2408c41918b120642145c5b70bb204c2109c3f70991078602b817982f2074619480008217084c53340f38bb6108c1e281692506042c079852b0a6a176c0e884230ae200841ee85be81e703cc2ed842307820f141b5410b8bb6108c1e2816920ce29c2079c0f30bb6108c1e08ad90bb6108c1e281692506042c0f085db02d2))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc5bd862d0002013c86f80b7231e2de421782f720a502de02780b7023a2e0a05bc04f016e0d9402780b702ae03fc0b990df1866011c1cf832b187203245f9865902b634d429c934920da29bc0a5830e82af05cc0ab8c3b009e0cac61c80c917e60b440ad822d041d055e05b817301922fcc02790df18660cac61c8bcb21b20b4457484810331032618e804e816f013c05b804723a6013c05b8047019229bc0ab832b18720c740398ae917e61c8403b865902c6493c619415789f630ec1958c390c4a18b46108157063a01cc1bc8ae917e61c840a7807702c630cc16881e281930334000804f1ada3b0406441cd89de308205bc173016d06760cc93c482e7013c08ec71f017e17fa06bc31d17ad02de57480b714de07c45ff818b009e4d6c03b920d183203745ff838b02e6092c6e340b78002046402b80b7186602cc02790df06ba015c57481ef17fe062c1c581ff023a035c12b817382c605ae18e8bf2816f015c5ff818b009e137c059924318760d7c1f1404f809e015c05b8c0e82b30dc43f840b7809e015c7c98001016e3d7c60640b796ee10e40008015274d01b60a28210809f08942fd93c9009e109c1408785044a02fca17404f850208949e4891f017e0d242ff878504fa48e4043920d2426420407a806d07f6100c0b980b7060e0b8c2518159002a0bf402781cd033a05aa140c08b002a4e9c5bb427784ee0f5c1d9427f88e23eaa12bd1ef04ad076e02e805f03b509f602693c924721e1206ad09d046e489c02e80d484f300b49bd4277a032402c1ea8e54817b3fdc79b8e99017a3fba139cc7120cd09c61f882f0813b0a7c04e861c81c3130c070426b89860b2a133c4c30b41095e261876283a7130c0e9424b89861cba123c4c30ed504ae095843b087a30ca11bc05f244d08d631183188237046408d80ef03c1066651581f703321fec28b422ba4822b7210acac317024ffc5b942118e1a48149e6405388f6014a0e4c47b094613120a8c6d10912072446640c986f20544064420f86161c0c11a412d874e04b414f8184837301e40fa87fb0ffa1d3c0b78181039e06420d3c223011104ce2cb8132830b0614107832b1896301c1968001019e42f20c2ca0903724904194805718ba1c240ff8001248631840d3818518b6437c8c7831d06ca31546208c490a0e17149af41a7a482165c5ee8377019e069a0c2c05718ba0f9c0c28c54837319cc5048057189632ac076870904220c7c6378dbb1d4620cc11687ff2426327c0dc8ca925ba301a108ca09175a01f410884c905b239aa108c20106a1083e656924118bd082e045820a826f027c09b420798222b74607887b17d107f602381f114cd07ae3f0808483cf091c12f41e388ce494a00bc0170515077600b84ec81bf005c06f40e3802e038a0e3c017038d054600b815083b7005c2b041b3802e06ca009c0170025075600b82708263005c09841c9802e07720e0c0170a1d06fe00b849a8377005c19d41b58d0a1d7a0d8c2d10c4a04fc0a741ad800212b440241a7802a0a720d2c1f326261d640d640a7802e029c13f419183ea45220c7c4d514b210f45e6416d82da00020c4c1ef260d0616077811c82ef36b421c818e8227002c08941338ff21a743fb879f02ee06b2089c01b0375020e041861e8223005c03a816d0222044c2e68133029d05de8c391ba82eb3adc714415b849a000400a8f16829f0054181414ba47209ec125412ba60229ba04fc431013d040604593ac81c30e3c25a40ab8aa23f1a038c0711afa2af200bc0ab002e121c6fd40ab9b36079c0ed839707220b34055811d02c102ae6fd80ab01c2079c96e938881c3005c13b822d002a097c1db852d008235e41c883971b360b341c990bb213a09fc20382968157366c00b86fd0dde0e5c1c8840725fa02aa051c4870989026632c8576802f1bd41c986fd0dde1be41cb839101c204046c58017013246e42fc92fd07d9026607081011b16005c69c839707264b2c6f1809907be35d497181891bd1026604c80a301c2362c37a86ef25ca375437e86ef014603840808d8b25ca17e400b8397072636e41c8812b032209344158001218d04ae6e780a301c2362c9728e0101320e5c1c992cb1bc6005c69c8db9034a072418083b88133028c04c40178166005c353410181c2028c6e7839303b6078c1cb8d931b064b2c6cb814b23724a7c13c8d9f1a6615e42a7812b03820404023412b87260e4417c83df1ad604ac46b83cc8297026400b82f901cf0d2c14e4099802a0d2c16e809881c300540738261014609dc0ed81e3072e0e4404c80b303820a4c02380e10201039e13080a3002e005414980e71b3504060c28d4481cf09dc1cb839101c30a845ec40ab8bfe42ea051c2f51b9e00546ba8d5f05ee4e6c702406781e2056a029c4a325d101162d8815e806712c4212402b84c20a6200ac1d505f60114033803300563954731929d08d200542038e16802b0bec0ea801505d63f940928d650dfd00ae17d803320a6005401582eb05f600cc7f2812500ce0114179902720064a74234814f0e861ccc7e48aa9080e3aba019c067008a0754019801505e60bac0299051204a3f8c8008e6f253a04940158469029e1d0c3998fc71552101c756405380ce075417982eb0a9a014c7288e451cbe391c94e86070d6a11a431b8825101a39042f590a080a7) (ReplayFast.packedGroup 6 0xd9418e84630cd1026e2748b7b063a0852042c04716fe021404d8a4f15864e845c0805717061c340c68feb0ff21a749a780b309bd026e5c08047013603745c1843f0a321ff40b78b7b01f6013c56187d30322073c20940dd96ee2e0421d8047010a026c5bd80dd0b622dfc0c68b8103e603840728ac30a2a1fdc3fc87e90d3a043c8de8b7d06ba0cac015870b0286159c09841438cde050c5b98625000904c62d8871103761b040af40e581ba07cc36b8699099a146c5ba87fb06121f6c312847281c303742d88711031a07cc47780e10166039428d875508961fec3fb868f0dbe0d743ed87e90daa134c3128b7d244a11d45bc83af0ba60f6c20683f1026103960f986d723ce2002070c18d03e620dc0d486d7103d03760a28ac2813713dc042cb7f008e2e1c5c08707031a07cc06e8a4f1586015c5c1808508724dac401826716e6064c5bb408580ae2e0c34a8b810e0e06340f988ed11e2013c21c936b091a1ffc04d8b77032605445b98b71010a038407285990b36196c32e91cc81bb1a545c08707032a036c06e8b7116f242041f0843b0ea906565c080fb0e0e07cc027843b0a361ff43e9915483272e0402b8b83158605445b885c703260c94015419383ee013c6d64187830e013a0c5cfc904fe3b5209ac52d20dd0096012823b0c3d01ae09a806a830b00e413c415183fe0d4209cc07506e9005e2d4801681971b4411f81d502a101ae257885d00d500ae0ca8b8501962cdc0c98bd5030a2ea45da813917a200ac05e8a5c80571a5c0c5835f22be44f421f80b30b2e21341bb802a82732ed40658b37030a2ea40c98bd51222243c2f1871f0b6a04e45f04185976a064c0cc8b91017a297422c8bd10b6a2b4c38f8bd50e0e04e444a9361030906668cc8bb48327064c0ce8b85033206b42888bd105b63ee20d6c2b5152906660cc8b84833b2e145da80cb166e13dc5e38ba903262f440cc8a5d0a321fe434e85bd03162b4c9a780b3002a09ba0ccd2f11769064e5da8711170a16cc09c80cb15a6015c52e8b3703e6064c28a413980ae297421a9089177d032e5c284fb17aa2ed40658a5d063a2b4c09c8b9c81970df406581ac80e7034c0394195979e2ed46438b8483271fec3a791e1030b0c745ce417b800205ec7208377009d05ee05e83770fa501264308ad0807b10ec65f400f95363ee2004c0090092012c02182f501cd002e173921307ed00260278049007a097c116804f065a0c7c0bd817518222fa40ba800f0016002409f88d515ba07f444c417b809e00f407541758652013a0b9c5b5009d00d63c480350fdd059e2c48e0c82bb0d545334157887606e4936414b809e0ef4606804f063e005456e8be9181e4c548d593ae826749040a5822b017e055c455822d00ae04cc6084157a48202fc027874d17d1052e196804e82673a8c607411d8dda2db205ec015017903fe000807f0ac502f605e80cf06ee022206ac1330cbd032621c815c817b074408c840703a203ac02793ac810b015c5c08ac316e22e0c0fb82b680d3477c12284288067021405e8ff300d200cc27781e0817b00cc277808500d210147f980b18bf62a6a042c487006501a6203801500660ed41fc8041080a00cc30780690f223b9c248847f053a42bc05f879680cf013c7dc40338066019c0208d79253a015c773807500022acc03f925118422ba40a281b5008d00ce02087a701e235e494e807507f2101c55985fb00660a7453780c91fe9019e0208d79253a02140338057119e49441948368810b021406980cd01a9021600080850e56010404284f507f201d40c981fb1af24a740e081e10179021611b8041010a01740d940ab849a000426d408f807a021424581da8047008c045c1c70115008e10b806f00020ca40108c0d00ae2fa456e91b3181d00763c89282803709dc63a40118f4e018c020801b003a008c0558011004600043d380ab1d1a005474080e92566023c1268e950afa45bc74781e10d22103c73a83e9006a05ec3e24023803a006c3d380630082008c1fd8011802202c2011c7a70002023c07d824d002a008c1918f2c815703a495983f303c23a3a011c7a701f6000412680231d2a02ac1ad4023802a008c7ad92931ea9008e07f84870046005403180ff032a3d4423780011e5e096c78c87a7076e061429582a107963c7c254925b2711008e00087a700c600540208eb9004611a41db852b079645cc07781dd04024e247aa40238002005479787a71d7202ec02b8f55091e308417a802281ff00547aa40d7a472059a064c0c10862306205bc18b03a61e941a14073802a4b1a009c0130491013e027832b009e0c7405b80c901ae293c0398b810a321fec41785e3243608c45b940d7816e178c064921b00e6013c1648a6d05920672064c073016e013c9209363019208b407f82c517be2f8c98a80d681ff013c92080c9045a02dc9b18073170a2e0498a93d8819302dc027924126c601cc0ad8b85170207dc21c93830cb24f62039c07301fe02dc06482c926a6013a07fd363016d01ce27780ff016e0324164804f21be178c039921b06a618b41bd8a7280e702dc06482c5030a01cc000804f21be0bd400a817481ff03fc0648001002a135a07fd299009d01ce0278721028a01cc02340c9809e437c5c284f3170e00042778b7b0c5a032417b87d31ce103265c284f3170e)) (q (ReplayFast.packedGroup 6 0x3dc07680eb806603aa01dc0f7007600cc07691c9001503de07b8021200103de00a80f704be03ea07bc59701ca03dc84b859701ca391c00a8f391f422acc06e829b1c3215f41fe8ff081f7165c07280f781ee005479c87c71f4100de1d790971dce426c3db87770aa600dc00a8f3907d6087a076c0a71f4103ae2c1800a81731a5c05c40e5804217ea065c55501c9029e053813301da02ac06581192566070a065c115014f03ac26f80cb034e029c075832d09bd029e07584df06de032c08c80810e56008407f8297004202ac02b836d25964c8c0b48179040213bc09a80a6819702f402b80dd01d6046407d8123004203fc1148ea70176032c3b6907920a23dcc15986e104f63e3a091c05701ba10e42178c0d24b63012075c123019e03ac0274123817a015c15380cf008e02f456e891f00ae037409180c502da008407f8f1d0176051426784071599048e1268186822b033c09941138756393a055c0cf004241440899015002a02ac07d83f91d4e3d2c131903c822730a400082230002020406783af00ae0434010825b08424c8c01380af282a043c6a9410d875e002a080d2131aa503de559804880970bd480a804b0156125407b848f1af23fd4080934320a1040680a80ab05ea03dc247929d1e96405405582f501ee04041fc885b0a9618243b8880d0b4615f481e41018096123c6bc905081ef124c7ff8495253a00848278f49209a1ad41ec911b1f7103562a890a28157005405540cb84424142054c3c314ad027e0108115052d026e30a906e80cf07cc0334087988e07146474077830a428a013c059052d008e58c80270092021c5538077013e33c4054802319e61c0c04d8b6303e20532054cc7d063a32aa011c09f163232ac1bd831d18fa008c6558cf10a7e437c676409f865632aa04dccab09f633cc04f87030135027e58c8087154e0cac18e8cf126f231f204dc32b19e102560fc810c8047008c1978049010e2a9c04f832500d2056a011c087154e02542798022812b33cc6788703010e2a9c58c81f506520c740248c7d00ee0532043c0bd1955019e06a8126804f0ca46554023887633b2010c02100ce10141d04021804e0084011808702960252011c0a90136102401080228137046401084050045008604d84f3080a102c010941f24b60464060d33f0015026e20281c700cd021e194806780ce009c02782270415019e20280670b6a1c7402788c280cf021c03381731f71019e0138067010f026c0608227010e1e12060c087044e03dc0ad83868137021c1fd804f044e0402043c227069616d41fd8a9b031e03dc0ad4069810e0196121806500d102560958fb88037128c00d408b82c609aa024c0dd1766025459a80490116296c56881f501822f14195802b063a2e6c9bb9427179902560248ad101822f1404a8bb280932ecc195802b17a613ec59a80c1178a026c5e68ad101161c2c02491da81832b442778bcd09ee2f4c060865f0ff620bc3a78bb3019600ac383890b120e0c545d3831d06ca2e6c32c85cb031206c433b40cb86562eca060c4f91669026e2778bc509e62b445e98095865600ac572831d1735022e05e8bb2804b025421e8340802f030406e400b9ece395c2c486291cae08a400b92390136002c099802105ce044c2eb80cf0425002e04d80172472395c314800104ba08a401286f7017e0084005808b111e1082045c025017e18a472b8229002e026c37b8021001613cc04d8025017e00843148e5707d6000412e85ef002e08a437b800b01e200ec15c8269050a437c41c80d30116023c09d8ebb02460af491981e91e0a0c7c43d83ba811711a427884cf159a3aea005d09d0992131c005847704e500963148e57213a03c400b92390c2e00041148025057600ec02c808b111e084a045c08b1cad026e00b8e570c5208a41b08349210e07949c840179cae000400b8057038e17ea00bce5700020dbc12e8229002e026c065831f065229fc6428c7302aa18942b2813900de05440a641398e021c0c1e383850271055672b83eb0002097457085ef043a1dcc3d4832918e60c7c53f8163071a01bc97c82f7107205441b981810e061c2468c874b06c6313c24080db066e092a0a8c0010cea35f2065c8750001026e000802110e9005e72b809b0046054400b409b9cae18a4000825d0bde0dbc22480cb01362b3405e8add07d601bc2678469099213cc27a8c13182205541cc87030305032e000825d2646033c210888f0b4a372200bc4ef0c5200041b7942f0042032c97c80bd123e08a460384c50cd6005c0aacc130c5a30420a8c51d0c51050e0a1843b087a2c9a0a1ca3b087228e2098c7a71945043e45581ea81cb154482f40dd81ba2ba2070d211248d037606e8a6f01c230cc9b781550136055a070c4f5181e03940708c3b008e0c741958bf318722b940e640e581c230ec0238c330e0e0cac61c83ad0ff620bc18e8dbb17e503869b780e109e630ca070cc39008e055407081450f0e1fec3a78c0f031205aa070cc2101c24cec5f940e18c9607bc04d81570e761d3c3cc8189275204fc168814f06f6057206ec0bd181d026e0ba8c0e810b02145c083811702015c189408596ee021404d84e716f5026e5c0809b1586011c18e8b7302c61f4c209409b810a011c5c081f300ae2b0c5c1877b0ff21a7404d8b8709ce2dec0a2814916ea) (ReplayFast.packedGroup 6 0x394099412381ca048a07fc0e501fd051e0728c4e818f0394063409f81ca027a0a1c0e516b504b60728cc48243039465d411981ca26da085c0e5160d03be0728cb481d7039466340e187f23eca032c0e500c9034e00a8294819b03940a1400f81ca003a05ac02105f201a405a85450fb2123c1fe885b01a614ac0bf83cb21020f2401c40b5816a0bf402583af00d20be49d38043037a393424b84ce816b0bf4203845d08a202d435a82a4816b0be4034840708ba17ac29188110eee0f646a48e3280d30be40348f2c811f03946524085885e10c41674047808e002a034c021011e4efc03483f9275901a67e38e931f66106c7dc4045822a01f403f4027804e0402009c32d09e6004c1908641008a02d40268021001e13dc42084c100d20cf2009c32109f61904387852b09e600843a0815906560054097842b002650740ad8084816b190405a40b986be02e205bc55303bd00fe010803e812b008417f408d80423862003c52d000d0226103810a81030e2c05b40078a7a001a03ac43d087201d2032c065010210c46714065887a10bc0704049906e072c04a403981ca00e40b3804d02ba058486f8049058a0b0c0ad80cd024608b418e931501110126024816d02ce057486f808d009a058418e81210872026201cc0e50072059c0ae90df00ca15cc075406582ce057486f804d02c200e407782c915e604b40b8843518b201940ad40ef807201340b080bd023203bc096c31d02b9046631c8253262900e60968b8f0232013c0b3804d00562e3401c8049087e05b404c831d08ad02669b687fb105e1e643858163275202640d887d080731c2c08c81f90072051c5628b93165a0eb43fd831d002a05f45c4412d82ce437c0964167809e0ddc096c0e502b90356072804881631a5c1c7879f048e0a8c8dd404d81ca0134195815c80670054019404d86560134072802101fa0124000921700f20452026c04d02b60c84836800a809b0c84058804d000244c2058c32b009a013c03980150042039407e80010d1202c425f812d003215144538555030e101c0b383f901aa1dc44068189242e3c7403e81450301062602490a500fa396a0c3c021030d02c60278073002a008400080b1030f0bd4a0e40b1a47203f40c380b1274d061e0248f1d16620514243812c80e70084039404d86560394836815b0092013401080a9242d00f601e80c6830b0ac43154053a166414a008c01100a500de0088036828700440a140a9802202a2043c011010d023e008808e803b004400e4131802204c200bc011002d02c600880b0801f004400741818022225a003c00704e104de0088136825700440954071802201c20b8c01102e10486008812080ab004402a417980224a0a0bac0110f4d038e00380e282e7004410540d980220362078c01101e105be00883c682db004412c408d802202320b5c011031d05a6008826c82c3004418d415f802242ea07ec01101f90576008816082af004453f4155802239f20a9c01118e505460088c22829b004483341418022321209dc01122f504e6008909c826b004454d413380222a7a097c0110409049e0088a348247004451d411b8022293a08cc01114a1045e0088a52822b004452b4111802228aa085c01114cd03fe0088a8a81f7004452a40f7802228c2079c0070a9103be0088a7481db004453b40eb802229e2074c011150d03860088aa081af004454640cf802228fa066c011155d031e0088a92818b004452c40c1802228a205ec011145902be0088a388157004451740a7802228f2052c01114bd027e0088a4c81170044513408980222a0a040c011156d01fe0088a3280eb0044548406b802228da003c0070023004408c80a700224efa02bc4391665014e51d81451499011e031803b8022489a01cc0210072015c003866310e100e6010837b02bd00de08b8c1114ce2b740858c0d26da1ff40b780e0804b0e340454011804a00dc0108001013e096c07f80a700224c8c02c80af0076496ca28921307de00e412084fd08ee3f0201dc037004a02ac44981e08073009401b80ff01121cac9868001004230b404f8011264602bc44285cc802300dc0008025013e03fc04480ab014e0db401c80e900224acc06b81e08073009401b8021185a000412d80ff0112031c395930d01561734442847f20de14b40808d530bae078201bc0cf004900ce010883c804b00cc01287a10075009601c8037006602f4000825b0042015c077921324b6029425280cd05ee01d42e680dd004a2aca01dc0a71f8100e6019803909de4a3201cc037006600ec38c8038807700cc3448037007313bc45680c0806f13cc01980a727f63f02019c033080e1cac98680370382015c0538fb901ba02f425540378066029c01b84871f8100de10080a700024e247e04033806e029c7dc800100fe020405e802100ae00cc98680dd0072076407480ef023604bc12784f309ea0bd41ab8047090639ca01cc057014e3ee405e92b302a500ce00080c5006500de053801503164ed2019c2f5022100960a088c8801b00ec00a800d053a03dc0198fe9002a3ce40768fff001603ac77392bd08da0ffc7fd92b9094603cc6c3400d80423fd407b80331fd200ec74d80fb006e400c77380151e7200e4800840d1ffe002c244806307d6133c2368ffb004a014c251862100d63e2400681d681f7))) (q (q (ReplayFast.packedGroup 6 0x13cc10c802107d6001412d8027000e05e402881390cea05d41948589042e00cc065821d0eda1dc43c5801f007e0a7c2778415006a013400e403f84320a741b6820902a6055c0a0805502d6354c043857907520b4c0728415023214a200fc3eb000a00840198219012a005c12d802702f20174020801f027203c40ba8589007e020c37b86f300a6131425b84e3013501360998065010a013409b4053876a11e411a404d8c5a014c0474031802e00841f580270082007c09c80f102ea16247e3840700423ee4002821907f2138c0248e91006205c2024c03f01061bdc45c8487013612da01fc8a91aa5005e0138407043200841f5800504b6009c0038135001e05e41948675025e06fc028813901e205d42c48c77018600cc3ca80cb0346005c2d2829f082a00760cf8f70800f04e40ba801d000e0ff4080402782720fac002825b004208640058063007e053414b8027111d00fe12d85890042018c0a6840d053a0a5c63b8033282a16540b385650202093c071402b8042103414b8595020201644499388802f05440b5805500ce021a009c15b000b00f403d8017000200f4002801301aa04ec0b0816f009e00e48cc802b00f2060405280c5024a03ea015c021242e035200bc03d000a004c024813b02c2005c05280c5023600fc0d580d502ee00aa01fc37d01aa1c149b5804d0056032400686b50ba9005e0248001002600fc026807909f2005a024c03d009200fca13811a8093509c027403f8002004c03c8e40800b13ec01e801309e604ec010837b09d613dc195831d02da00ac02b803f018a2f245e18b99031a051444c800517020094116862501b611f41418068807f0cac0b6831d01aa00fc21f815f2666045a01fc32b00560c7400a80d501322e5c08b806d009202cc01f8b7280af2ccc02b8099165d004e01e80d5005e01f4567843f00ea2b0c03f801315aa027c55c9313024a2b248cc90e300d1027e561803d035601fe015803d01aa01f4567802f087e1adc3fd882f0e1a36ec18e8ac680fb01f486f800101fa038203ec17b007901ee0bd90de80d301ec577807d18a203b40a3806910f62fda024c145009101f6196806880f70ca4034407583f207dc01740698072028202cc0592719011e196831f0111002603480470976057405f804f002a002418f8073045a043c12f4073809e0cb40224047802a008417a829d080e011c010801505ea02d414e40239c5e0fd4267401980f601f40174017899239aa008c0e109e6008c203802100e6005c03280110bda17ac217843d003204cc2438137253a18b414b829d04d20d7407486970d7220fc41783be80330cac06b401189e601cc0328017004600842038019065612fc27a8137253a01c404782970862098413480ff013e00442e140198032028c011401989e601cc0328133002e008c0108407097204dc94e862d053a097ca2382f7003101ce01183f92101011624c80dc8047008c06e8017087a0112011c0230016511c594402389e603e491c80f523f612e42518045087a041c0848023004201cc94c867502b20bdc0064073827a389428f80de808b103c126829f0a220114010921707ae066a022c2cf08821e343e7403d80e6011403a803c808b00040228e5e80e701cc022c07f00f60112050c00101c101ce00080730042485c720408b80020134070407380e6138c090407380e613bc0114073818e01fc03d84f301d6042c039812d0e0618b40c18145011501ce08584f301d61a54063807f00f601cc0778165011713d40a14073809a0004063807f00f601ca03fc11501aa10f405480011cbd01ce25e8e3e80d707c40f7802f80fe044405c802f190e02ba017c02f00d6049c06080cf024601cc0b4808b01ee466418e80bd01560e3c2e3832b0142029a045c0c1019e00bc035869500e6022c0b4835f23e60622060c0730116048c2798013015e029c3c387fb105e061c18e80aa8173044405c836709ee033c06090df015d030608880b9005e01ac34a807302461c342889199017a171c1c7808b019a45943fb87fd048e206c19f80c1065e029c32c831f015502e6039808b09de02bc06c811101ee01cc04584f7019e048c28880cd024900be088802f09c60332017c0b9005e13ac067807f00e6022c98987f70f02048c0b4812501ee0d9c35581a106b209843b480ab0652048c05e85c7018200e411782aa824b4c4c3fc88270d3a1fdc3cf869706be49cc0a490f105a204fc3128377029d00be01784eb019d00be01780b989c602ba017c511019a01fc039808b26261fe4413869d0fee1e7c0b4829f233203dc0d2820d109a052493982650efa02e401781250e8d02e6039808b0172062619580a680e701cc08840a18cb20282036c70d279601b20c3c6591119004e1bf801282e7013c0b9417d8016018c0a640e1a75a3f0415793ad080e3ee474980211f8e3cb420d80e082e33cac1568e9082df05847dc405780ae0352072d11b1f81005e072801680230394008408781ca021a011c0e50045052e072814a81bb039406e403d81ca00f2044c0e5011104de072813682570394095405581ca01520b6c0e509b905ae072816e82cf039422a416181ca05aa0afc0e503d90576072815e81fb039407e415781ca055a0aac0e502a9054e072815282a303940a8415981ca3aea0a0c0e5028104d607281348267) (ReplayFast.packedGroup 5 0x1dc43c580171f8d0026126800700160bf4009801b0022010c0de8009099e11a469f849e8037002c0098003000e0024727401380160bf400881bd0086006c1268003000e086426783d708d234fc00480228023000c10c800b05ea039c18f832d004d002e0098007049a000c008832d099e11a404b800b060e11b426284a31ccd004600190150006004c0038011049a1004724875d1c75004e00d832d00260f5c782824d099e0f5c086846d20960724823401b80060ca480a80330212009200bc003004209340038219001640540cd81e70212080a008c01105ee000c196824d005e00740148017000e4e6c26784691c4a006c2624029800e389c26784691c4a13142518028803b0bdc0178013803a004a017c00700060ca4018802f1c7500c60018031065200847d581030336031a018c00306523a2c017c007202a1274012c5eb018d00769cd83d720a5004e00181291de5004610c800704be08b418f832d0652004a001c003080e001c70a8e410652008490b8e5f020e031a001c4070432001c12f822d063e0cb4194802100063f1c82d8073090e414496d8c9d003a004426440038432001c12f822d063e0cb4194800300270234022400380420034003821901c20fe4009810304660acc0018fd680270934753875d1d49000e12682f700420bd400382191c1a06dc3ba873701960d743eb8105035e42a46ab8003005e024c048806b00260fe482140138ee6204c3b6811f0c0e0b5c8708163004a02040a2860c801b003420380310652003420380130063001c04a804f01c1004e00684070432001c01082e9053a097c188822d00e60382006c03500620864010824d00260034953923d0075003610c800700621194174800d0042498417784d70d6a0bb422d80770ee6204c05b824d006e095473340318062001201dc04f006d00c601a82e9000e086412f802105de08f42b2803105be03cc04e8275032e1aa2018c0350432001c12f822d05de0bb4010832904720ba4953803b00e63b44018403b8432001c17682ef006a08e4010856504be08ec11e82e91492034c30d818505c2034402d4035806a00e401b40138622004a01bc00724ce432c0094035800e08642234033800e038200bc0070226133a003c017000e0fac002812b0b120ca40a58036800f005c0034031899e08647e38fad04a21e6a00bc017007613d4277817e800f0fac00b803b000a008433a817f08d2133c03180610432012c09a80070015005e1f580170b12085c00280278652022200fc07100d2054c0ab814100aa05ac04381630cb21c0c0588dc6803b054c0ab814100aa05ac5728154802f009c2038031002e)) (q (ReplayFast.packedGroup 3 0x327496d836d02720c7c078817902ea005c02f80130dee04c4203800509c6012200cc17d0272096c0154005865a022a001c0030212041c0024017853e007a001c0031c59004e3f080688023000c796400f80061f62006c0031ea5002e00180ba800f000c71840059c1e000e0108003000a013c019400580160014001815b001a00e401e90df063a41b491c8007043204d426d400d800a0864006800b02b6034c14e80030022437c18e906d015a003c91c811d08510046001803c8017000c1bb803c800b000c002400980320012001c0090042001c7378003001200841eb90508007008400180070012394c016824d0436) (q (ReplayFast.packedGroup 1 0xe0238001802a000c0008009000d000600080038446001419480210022003c00584070006031a002c00d065201bc0088005003200840208407053a) (ReplayFast.packedGroup 0 0x60ca40004003800600f2000c00102e5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30509 : (runProg 6 (evenMask 217) (s30509,get4 s30509 0) p30509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h52 h76 h88 h90 h92 h100 h102 h104 h110 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30509 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R (R Z7730 u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),Z4694,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5361 u22 22),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z6702 u52 52) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z179,Z4026,Z179,Z179⟩,⟨Z1108,Z4834,Z1108,Z1108⟩,⟨(R u110 Z2168 110),Z5645,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u92 Z3101 92),(R Z6903 u88 88),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z360,Z4236,Z360,Z360⟩,⟨(R u90 Z1334 90),(R (R Z5006 u32 32) u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5859,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R (R Z7149 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4468,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1542,(R Z5204 u22 22),Z1542,Z1542⟩,⟨(R u49 Z2712 49),(R (R Z6283 u52 52) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,Z7413,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R (R (R Z7760 u44 44) u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4726,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2022,(R Z5400 u22 22),Z2022,Z2022⟩,⟨(R u113 Z2958 113),Z6739,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4072 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1130,Z4882,Z1130,Z1130⟩,⟨(R Z2214 u44 44),(R Z5727 u32 32),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),Z7000,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R (R Z4271 u22 22) u32 32),Z406,Z406⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5047 u76 76),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2505 u104 104),(R Z5974 u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3300 127),(R Z7202 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4522 u32 32),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5250,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6398 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3591,(R (R (R Z7519 u52 52) u88 88) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R (R Z7805 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z961,Z4751,Z961,Z961⟩,⟨(R Z2054 u38 38),Z5436,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u90 Z3004 90),(R (R (R Z6803 u52 52) u88 88) u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z275,(R Z4125 u22 22),Z275,Z275⟩,⟨Z1181,(R Z4918 u76 76),Z1181,Z1181⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5748 u32 32),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u110 Z3209 110),Z7067,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z460,(R Z4310 u22 22),Z460,Z460⟩,⟨Z1470,(R Z5080 u22 22),Z1470,Z1470⟩,⟨(R u113 Z2536 113),Z6103,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,Z7255,Z3399,Z3399⟩⟩,⟨⟨Z718,(R Z4552 u32 32),Z718,Z718⟩,⟨Z1808,Z5293,Z1808,Z1808⟩,⟨Z2806,Z6535,Z2806,Z2806⟩,⟨Z3665,(R (R (R (R Z7558 u44 44) u52 52) u88 88) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R Z4784 u22 22),Z1023,Z1023⟩,⟨Z2131,Z5493,Z2131,Z2131⟩,⟨(R u127 Z3045 127),(R Z6867 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4174,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1271 90),(R (R Z4945 u22 22) u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2347,Z5835,Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z7102 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4422,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),Z5174,(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2576 113),(R (R Z6159 u52 52) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3460,(R (R (R Z7317 u52 52) u88 88) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),Z4654,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z5324 u22 22),Z1871,Z1871⟩,⟨Z2855,Z6597,Z2855,Z2855⟩,⟨Z3719,(R (R (R Z7624 u44 44) u52 52) u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,Z7739,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4701,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1969 102),(R (R Z5367 u22 22) u32 32),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2926 49),(R (R Z6708 u52 52) u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4034,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1112,Z4845,Z1112,Z1112⟩,⟨(R u110 Z2174 110),(R Z5656 u32 32),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u92 Z3113 92),(R Z6932 u88 88),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z372,Z4242,Z372,Z372⟩,⟨Z1356,(R (R Z5010 u32 32) u76 76),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5868,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7158 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4484,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1553,Z5209,Z1553,Z1553⟩,⟨(R u113 Z2732 113),Z6326,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3546,(R (R Z7441 u52 52) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,Z7768,(R u1 Z36 1)⟩,⟨(R u90 Z910 90),(R Z4734 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2028 u104 104),(R Z5404 u22 22),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2971,(R (R Z6745 u52 52) u116 116),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z233 65),(R Z4092 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1145,Z4889,Z1145,Z1145⟩,⟨Z2223,(R Z5734 u32 32),Z2223,Z2223⟩,⟨(R u127 Z3165 127),(R (R Z7024 u52 52) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4286 u22 22),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5054 u76 76),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2524 49),(R (R Z6018 u52 52) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7209 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z693 u46 46),(R Z4530 u32 32),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5256,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2787 102),(R (R Z6439 u52 52) u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3602,(R (R Z7526 u44 44) u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R Z7822 u104 104),(R u65 Z69 65)⟩,⟨Z967,Z4763,Z967,Z967⟩,⟨Z2104,Z5447,Z2104,Z2104⟩,⟨(R u90 Z3009 90),Z6840,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u102 Z286 102),Z4132,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1201,(R Z4925 u76 76),Z1201,Z1201⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5752 u32 32),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3214,(R Z7082 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z477,(R Z4326 u32 32),Z477,Z477⟩,⟨Z1481,(R Z5084 u22 22),Z1481,Z1481⟩,⟨(R u113 Z2540 113),Z6126,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R (R Z7273 u44 44) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),Z5303,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2823 63),(R Z6550 u44 44),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3683,(R (R (R Z7565 u52 52) u88 88) u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1051,(R Z4791 u22 22),Z1051,Z1051⟩,⟨Z2136,Z5506,Z2136,Z2136⟩,⟨(R u127 Z3057 127),Z6873,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4186,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z4949 u22 22) u76 76),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u110 Z2380 110),Z5843,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3248 127),Z7127,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4438,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1529,Z5186,Z1529,Z1529⟩,⟨(R u49 Z2608 49),Z6174,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,Z7356,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z755 79),Z4662,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R (R Z5341 u22 22) u32 32),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2874,(R (R (R Z6642 u52 52) u104 104) u116 116),Z2874,Z2874⟩,⟨Z3733,(R (R Z7694 u52 52) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R (R Z7745 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4708,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1978,(R (R Z5371 u22 22) u32 32),Z1978,Z1978⟩,⟨(R u113 Z2940 113),Z6721,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4044,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1122,(R Z4855 u32 32),Z1122,Z1122⟩,⟨(R u110 Z2179 110),(R Z5661 u32 32),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u63 Z3125 63),(R (R Z6954 u44 44) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z380,Z4247,Z380,Z380⟩,⟨(R u92 Z1369 92),(R Z5032 u76 76),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2454,Z5895,Z2454,Z2454⟩,⟨(R u127 Z3292 127),(R (R Z7170 u52 52) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4494,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5220,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6350 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,Z7478,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7780 u104 104),(R u1 Z41 1)⟩,⟨Z926,(R Z4739 u76 76),Z926,Z926⟩,⟨(R u36 Z2037 36),(R Z5410 u22 22),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2982,(R (R Z6761 u52 52) u116 116),Z2982,Z2982⟩⟩,⟨⟨Z244,(R Z4100 u76 76),Z244,Z244⟩,⟨Z1167,Z4899,Z1167,Z1167⟩,⟨Z2236,(R Z5738 u32 32),Z2236,Z2236⟩,⟨Z3182,(R Z7039 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z441 65),(R Z4294 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z5062 u32 32),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u113 Z2528 113),Z6034,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,(R Z7214 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z702,(R Z4538 u32 32),Z702,Z702⟩,⟨(R u36 Z1727 36),(R Z5264 u32 32),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u102 Z2793 102),Z6495,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3635,(R (R Z7541 u44 44) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3914,(R (R (R Z7830 u52 52) u104 104) u116 116),Z88⟩,⟨Z973,Z4769,Z973,Z973⟩,⟨Z2110,(R Z5462 u32 32),Z2110,Z2110⟩,⟨Z3018,(R (R Z6845 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z292 102),(R Z4146 u32 32),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1235,(R Z4934 u76 76),Z1235,Z1235⟩,⟨Z2315,Z5823,Z2315,Z2315⟩,⟨(R u110 Z3220 110),(R Z7089 u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u90 Z491 90),Z4344,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1493,(R Z5091 u32 32),Z1493,Z1493⟩,⟨(R u49 Z2548 49),Z6135,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3436,Z7281,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z737 15),Z4636,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1819 36),Z5310,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2837 127),(R (R Z6559 u52 52) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3697,(R (R Z7594 u52 52) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z146,Z4002,Z146,Z146⟩,⟨Z1058,(R Z4797 u22 22),Z1058,Z1058⟩,⟨Z2156,(R Z5602 u32 32),Z2156,Z2156⟩,⟨Z3068,(R (R Z6882 u52 52) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),(R Z4191 u22 22),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1320 90),(R Z4959 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u110 Z2386 110),Z5850,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3253 127),(R Z7132 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4448,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1533 90),(R Z5193 u22 22),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2634 113),Z6195,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,(R (R Z7378 u44 44) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z760 15),Z4676,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1900 102),(R Z5348 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2881 u52 52),(R (R Z6663 u52 52) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩,⟨Z3739,(R (R Z7709 u52 52) u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R Z7753 u104 104),(R u65 Z27 65)⟩,⟨Z864,Z4716,Z864,Z864⟩,⟨Z2002,(R Z5394 u22 22),Z2002,Z2002⟩,⟨(R u113 Z2952 113),Z6731,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4056 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1126 u88 88),Z4876,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2189,Z5700,Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z6985 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4262 u22 22),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1381,(R Z5039 u76 76),Z1381,Z1381⟩,⟨(R Z2478 u46 46),(R (R Z5942 u52 52) u116 116),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3296 127),Z7186,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4502,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u92 Z1644 92),Z5243,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2755,(R Z6378 u88 88),Z2755,Z2755⟩,⟨Z3575,(R (R (R Z7498 u52 52) u88 88) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R (R Z7794 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z948,(R Z4747 u76 76),Z948,Z948⟩,⟨(R u36 Z2047 36),(R Z5415 u22 22),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u90 Z2995 90),(R Z6795 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4112 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R Z4904 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2269,(R Z5743 u32 32),Z2269,Z2269⟩,⟨Z3199,Z7051,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z450 65),(R Z4302 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1454,(R Z5073 u22 22),Z1454,Z1454⟩,⟨(R u113 Z2532 113),(R (R Z6090 u52 52) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R (R Z7245 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z708,(R Z4544 u32 32),Z708,Z708⟩,⟨Z1765,Z5287,Z1765,Z1765⟩,⟨Z2797,(R (R Z6522 u52 52) u116 116),Z2797,Z2797⟩,⟨Z3654,(R (R (R (R Z7549 u52 52) u88 88) u104 104) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3951,(R (R Z7841 u52 52) u116 116),(R u1 Z102 1)⟩,⟨Z999,Z4780,Z999,Z999⟩,⟨Z2121,Z5485,Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z6855,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4164,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1262 90),(R (R Z4939 u22 22) u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2321,Z5831,Z2321,Z2321⟩,⟨(R u63 Z3233 63),Z7097,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4360,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1497,(R Z5144 u32 32),Z1497,Z1497⟩,⟨(R u113 Z2572 113),Z6147,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R (R Z7291 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),Z4646,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R Z5316 u22 22) u32 32),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u127 Z2847 127),Z6566,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3706,(R (R (R Z7615 u52 52) u104 104) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4018,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1071,Z4809,Z1071,Z1071⟩,⟨Z2164,(R Z5607 u32 32),Z2164,Z2164⟩,⟨(R (R (R Z3095 u28 28) u44 44) u52 52),Z6891,(R (R (R Z3095 u28 28) u44 44) u52 52),(R (R (R Z3095 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4210 u32 32),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z4988 u76 76),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5855,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u127 Z3259 127),(R (R Z7142 u52 52) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4458,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u90 Z1538 90),(R Z5200 u22 22),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2700,(R (R Z6224 u52 52) u116 116),Z2700,Z2700⟩,⟨Z3498,(R (R (R Z7389 u44 44) u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z767 15),Z4684,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5352 u22 22) u32 32),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6672,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3759,(R Z7717 u104 104),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R (R Z7731 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),Z4696,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1960 102),(R Z5362 u22 22),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2912,(R (R Z6703 u52 52) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R Z188 u76 76),Z4028,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1109,Z4835,Z1109,Z1109⟩,⟨(R u110 Z2169 110),Z5647,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u92 Z3107 92),(R Z6910 u104 104),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z365,Z4238,Z365,Z365⟩,⟨(R u90 Z1339 90),(R (R Z5007 u32 32) u76 76),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5863,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7152 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4470 u32 32),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u90 Z1543 90),(R Z5205 u22 22),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2719 49),(R Z6294 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,Z7417,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R Z7762 u44 44),(R u65 Z32 65)⟩,⟨(R u90 Z901 90),Z4728,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z2024 u104 104),(R Z5401 u22 22),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2961,(R Z6741 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z226 65),(R Z4076 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,Z4884,Z1133,Z1133⟩,⟨Z2217,(R Z5728 u32 32),Z2217,Z2217⟩,⟨(R u127 Z3162 127),(R (R Z7006 u52 52) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4272 u22 22) u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1425 92),(R Z5049 u76 76),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2510 49),Z5995,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3316,(R Z7204 u88 88),Z3316,Z3316⟩⟩,⟨⟨Z669,(R Z4524 u32 32),Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5252,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6410,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3593,(R Z7523 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R (R Z7816 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z964,(R Z4752 u22 22),Z964,Z964⟩,⟨Z2083,Z5439,Z2083,Z2083⟩,⟨(R u90 Z3006 90),(R Z6805 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z276,(R Z4126 u22 22),Z276,Z276⟩,⟨Z1188,(R (R Z4921 u22 22) u76 76),Z1188,Z1188⟩,⟨(R Z2291 u76 76),(R Z5749 u32 32),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u110 Z3211 110),(R Z7068 u88 88),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z470,(R Z4312 u22 22),Z470,Z470⟩,⟨Z1471,(R Z5081 u22 22),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6110,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3415,Z7256,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z727 15),Z4622,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1809,Z5294,Z1809,Z1809⟩,⟨(R u63 Z2811 63),Z6538,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3668,(R (R Z7559 u44 44) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,(R Z4786 u22 22),Z1037,Z1037⟩,⟨Z2133,Z5501,Z2133,Z2133⟩,⟨(R u127 Z3049 127),(R Z6868 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4176,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1274,(R (R Z4946 u22 22) u76 76),Z1274,Z1274⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5836,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u63 Z3241 63),Z7106,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4424,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z5175,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2577 113),(R (R Z6160 u52 52) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3462,(R Z7346 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z749 79),Z4656,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,(R Z5325 u22 22),Z1886,Z1886⟩,⟨Z2859,(R (R Z6618 u52 52) u116 116),Z2859,Z2859⟩,⟨Z3721,(R (R Z7630 u52 52) u116 116),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,Z7740,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4703,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R Z5368 u22 22) u32 32),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u49 Z2929 49),Z6710,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4036,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1119,Z4846,Z1119,Z1119⟩,⟨(R u110 Z2175 110),(R Z5658 u32 32),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u92 Z3116 92),(R Z6949 u88 88),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z375,Z4243,Z375,Z375⟩,⟨(R Z1363 u28 28),(R (R Z5011 u32 32) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5869,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7160 u52 52) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4486,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5210,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2733 113),(R (R Z6338 u52 52) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3547,(R (R Z7450 u52 52) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,Z7770,(R u1 Z37 1)⟩,⟨Z913,(R (R Z4735 u22 22) u76 76),Z913,Z913⟩,⟨Z2029,(R Z5405 u22 22),Z2029,Z2029⟩,⟨Z2976,Z6747,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z237 65),(R Z4094 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1151,Z4894,Z1151,Z1151⟩,⟨Z2224,(R Z5735 u32 32),Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R (R (R Z7028 u44 44) u52 52) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4288 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5057 u22 22),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2525 113),(R (R Z6019 u52 52) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R Z7210 u44 44) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z694 u46 46),(R Z4532 u32 32),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5260 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2788,(R (R Z6440 u52 52) u116 116),Z2788,Z2788⟩,⟨Z3613,(R (R (R Z7528 u52 52) u88 88) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R (R (R (R Z7824 u44 44) u52 52) u104 104) u116 116),(R u65 Z70 65)⟩,⟨Z969,Z4764,Z969,Z969⟩,⟨Z2107,(R Z5457 u32 32),Z2107,Z2107⟩,⟨(R u90 Z3010 90),(R Z6841 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z287,Z4138,Z287,Z287⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z4926 u32 32) u76 76),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2295,Z5818,Z2295,Z2295⟩,⟨(R u110 Z3217 110),(R Z7085 u88 88),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4327 u32 32),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1482,(R Z5085 u22 22),Z1482,Z1482⟩,⟨Z2541,Z6130,Z2541,Z2541⟩,⟨Z3432,(R (R (R Z7275 u52 52) u104 104) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z732 15),Z4630,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),Z5306,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2824 63),(R Z6551 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3684,(R (R Z7585 u52 52) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1052,(R Z4792 u22 22),Z1052,Z1052⟩,⟨Z2144,Z5507,Z2144,Z2144⟩,⟨(R u127 Z3061 127),(R (R (R Z6875 u44 44) u52 52) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4188,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R (R Z4950 u22 22) u76 76),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5845,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3249 127),Z7128,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4440,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1530,Z5187,Z1530,Z1530⟩,⟨(R u49 Z2610 49),(R Z6178 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R (R Z7359 u52 52) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z757 79),Z4664,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),(R Z5344 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2875,(R (R (R Z6643 u52 52) u104 104) u116 116),Z2875,Z2875⟩,⟨Z3735,Z7696,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7747,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4710,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1980,(R (R Z5372 u22 22) u32 32),Z1980,Z1980⟩,⟨(R u113 Z2943 113),Z6725,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4046,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1123 u88 88),(R Z4856 u32 32),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u110 Z2180 110),Z5683,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u63 Z3126 63),(R (R (R Z6956 u52 52) u88 88) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z390,Z4248,Z390,Z390⟩,⟨(R u92 Z1371 92),(R Z5033 u76 76),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R (R Z2475 u44 44) u46 46),Z5903,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u127 Z3293 127),(R (R Z7171 u52 52) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4496,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5221,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R Z6358 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3560,(R (R Z7486 u52 52) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R Z7781 u104 104),(R u1 Z42 1)⟩,⟨Z934,(R (R Z4740 u32 32) u76 76),Z934,Z934⟩,⟨Z2038,(R Z5412 u22 22),Z2038,Z2038⟩,⟨(R Z2987 u26 26),Z6763,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z247,(R Z4104 u76 76),Z247,Z247⟩,⟨Z1168,Z4900,Z1168,Z1168⟩,⟨Z2238,(R Z5739 u32 32),Z2238,Z2238⟩,⟨Z3188,(R Z7046 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z446 65),(R Z4296 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,Z5069,Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R Z6046 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,Z7217,Z3375,Z3375⟩⟩,⟨⟨(R u110 Z704 110),(R Z4540 u32 32),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1737 u38 38),(R Z5265 u32 32),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2794,Z6502,Z2794,Z2794⟩,⟨Z3637,(R (R (R Z7543 u52 52) u88 88) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3922,(R (R (R Z7831 u52 52) u104 104) u116 116),(R u1 Z89 1)⟩,⟨Z976,Z4771,Z976,Z976⟩,⟨Z2112,(R Z5463 u32 32),Z2112,Z2112⟩,⟨(R u63 Z3019 63),Z6846,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4148 u32 32),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1248,(R Z4935 u76 76),Z1248,Z1248⟩,⟨(R Z2317 u46 46),Z5824,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3221,(R (R Z7090 u44 44) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u90 Z495 90),Z4354,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1494,(R Z5116 u32 32),Z1494,Z1494⟩,⟨(R u49 Z2549 49),Z6138,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,(R (R (R Z7284 u44 44) u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z741 15),Z4638,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1822 36),Z5311,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2840 127),(R (R Z6560 u52 52) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3701,Z7595,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z152,Z4004,Z152,Z152⟩,⟨Z1063,(R Z4798 u22 22),Z1063,Z1063⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5604 u32 32),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3071,Z6884,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),(R Z4192 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z4963 u76 76),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z5851,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u127 Z3254 127),(R (R Z7134 u52 52) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4452,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1534,(R Z5195 u22 22),Z1534,Z1534⟩,⟨(R u113 Z2635 113),Z6210,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R (R (R Z7380 u52 52) u104 104) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z762 15),Z4678,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1901 102),(R Z5349 u22 22),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2883,(R (R Z6664 u52 52) u116 116),Z2883,Z2883⟩,⟨Z3741,(R (R Z7713 u44 44) u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R Z7754 u44 44),(R u65 Z28 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4718,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2015,(R Z5395 u22 22),Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R Z6734 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4058 u22 22) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1127,Z4879,Z1127,Z1127⟩,⟨Z2209,Z5702,Z2209,Z2209⟩,⟨(R u127 Z3151 127),(R (R Z6989 u52 52) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4264 u22 22),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1393,(R Z5040 u76 76),Z1393,Z1393⟩,⟨(R Z2479 u44 44),(R (R Z5943 u52 52) u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3297 127),(R Z7188 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4504,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u92 Z1645 92),Z5244,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2764,(R (R (R Z6390 u52 52) u88 88) u116 116),Z2764,Z2764⟩,⟨Z3578,(R Z7512 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R (R Z7795 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z949,(R Z4748 u76 76),Z949,Z949⟩,⟨(R u36 Z2048 36),(R Z5416 u22 22),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u90 Z2998 90),(R Z6796 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4116 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z4905 u22 22) u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2271,(R Z5744 u32 32),Z2271,Z2271⟩,⟨(R Z3200 u46 46),Z7052,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4304 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1456,(R Z5075 u22 22),Z1456,Z1456⟩,⟨(R u113 Z2533 113),(R (R Z6091 u52 52) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3385,Z7251,Z3385,Z3385⟩⟩,⟨⟨(R u110 Z710 110),(R Z4546 u32 32),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u36 Z1770 36),Z5288,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u102 Z2798 102),(R (R Z6523 u52 52) u116 116),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3656,(R (R Z7552 u44 44) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R (R (R Z7846 u44 44) u52 52) u116 116),(R u1 Z104 1)⟩,⟨(R u92 Z1004 92),Z4781,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2122,Z5490,Z2122,Z2122⟩,⟨(R u63 Z3031 63),(R (R Z6860 u52 52) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4166,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),(R (R Z4940 u22 22) u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u110 Z2326 110),Z5832,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3235 63),Z7098,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4364,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1499,(R Z5145 u32 32),Z1499,Z1499⟩,⟨(R u113 Z2573 113),(R Z6150 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3454,Z7292,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z745 79),Z4648,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5319 u22 22),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u127 Z2849 127),Z6568,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3710,(R Z7617 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4020,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1072,Z4811,Z1072,Z1072⟩,⟨Z2165,Z5629,Z2165,Z2165⟩,⟨(R (R (R Z3096 u28 28) u44 44) u52 52),(R Z6894 u104 104),(R (R (R Z3096 u28 28) u44 44) u52 52),(R (R (R Z3096 u28 28) u44 44) u52 52)⟩⟩,⟨⟨Z353,(R Z4212 u32 32),Z353,Z353⟩,⟨(R u92 (R u90 Z1329 90) 92),(R (R Z4991 u32 32) u76 76),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5856,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u127 Z3260 127),Z7144,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4460,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1539 90),(R Z5201 u22 22),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2701 49),Z6226,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,(R (R Z7395 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z786 79),Z4688,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1956 102),(R Z5356 u22 22),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z6678 u44 44) u52 52) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3760,(R (R Z7720 u52 52) u116 116),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3765,Z7735,(R u1 Z12 1)⟩,⟨(R Z810 u76 76),Z4698,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z5365 u22 22) u32 32),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u49 Z2920 49),(R (R Z6706 u52 52) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4030,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1110,(R Z4838 u32 32),Z1110,Z1110⟩,⟨Z2170,Z5650,Z2170,Z2170⟩,⟨Z3109,(R Z6912 u44 44),Z3109,Z3109⟩⟩,⟨⟨Z366,Z4240,Z366,Z366⟩,⟨Z1341,(R (R Z5008 u32 32) u76 76),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5864,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R (R (R Z7155 u52 52) u104 104) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,(R Z4472 u32 32),Z618,Z618⟩,⟨(R u90 Z1544 90),(R Z5206 u22 22),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2727 113),Z6306,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,Z7422,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,(R (R Z7766 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u90 Z905 90),Z4732,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z2025 u104 104),(R Z5402 u22 22),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,Z6742,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4078 u32 32) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1135,Z4885,Z1135,Z1135⟩,⟨Z2218,(R Z5729 u32 32),Z2218,Z2218⟩,⟨(R u127 Z3163 127),(R (R Z7013 u52 52) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4282 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1427 92),(R Z5050 u76 76),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u49 Z2514 49),Z6007,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7205 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4526 u32 32),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5254,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6426,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3595,(R (R Z7524 u88 88) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R (R Z7818 u44 44) u104 104),(R u65 Z67 65)⟩,⟨Z965,(R Z4757 u32 32),Z965,Z965⟩,⟨Z2084,Z5440,Z2084,Z2084⟩,⟨(R u90 Z3007 90),(R (R Z6815 u52 52) u116 116),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4127 u22 22),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1189,(R Z4922 u76 76),Z1189,Z1189⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5750 u32 32),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3212,(R (R Z7079 u52 52) u116 116),Z3212,Z3212⟩⟩,⟨⟨Z472,Z4320,Z472,Z472⟩,⟨Z1473,(R Z5082 u22 22),Z1473,Z1473⟩,⟨(R u113 Z2538 113),(R Z6114 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R (R Z7262 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),Z4624,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1810,Z5295,Z1810,Z1810⟩,⟨(R u63 Z2814 63),Z6539,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R (R Z7560 u44 44) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3986 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),(R Z4787 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2134,Z5503,Z2134,Z2134⟩,⟨(R u127 Z3050 127),(R Z6869 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4180,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1280,(R (R Z4947 u22 22) u76 76),Z1280,Z1280⟩,⟨(R u110 Z2377 110),Z5838,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3242 63),(R Z7121 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4426 u32 32),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1527 90),Z5179,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2593 u116 116),Z6166,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3463,(R (R Z7350 u52 52) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z751 79),Z4658,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),(R Z5326 u22 22),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2862,(R (R Z6619 u52 52) u116 116),Z2862,Z2862⟩,⟨Z3722,(R (R Z7631 u52 52) u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7741 u104 104),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4704,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5369 u22 22) u32 32),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2930 49),Z6713,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4038,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1120,(R Z4851 u32 32),Z1120,Z1120⟩,⟨Z2176,(R Z5659 u32 32),Z2176,Z2176⟩,⟨(R Z3118 u116 116),(R Z6951 u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z377,Z4244,Z377,Z377⟩,⟨(R Z1364 u28 28),(R Z5029 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5870,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),(R (R (R Z7164 u44 44) u52 52) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4488,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5211 u32 32),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z6339 u52 52) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3551,Z7452,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z7775,(R u1 Z38 1)⟩,⟨Z917,(R Z4736 u76 76),Z917,Z917⟩,⟨(R u36 Z2035 36),(R Z5406 u22 22),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2977,(R Z6757 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z238 65),(R Z4096 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1153,Z4896,Z1153,Z1153⟩,⟨Z2229,(R Z5736 u32 32),Z2229,Z2229⟩,⟨Z3175,(R (R Z7034 u52 52) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),(R Z4290 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5058,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2526 113),Z6030,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R (R (R Z7212 u52 52) u88 88) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z695 u46 46),(R Z4534 u32 32),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5261 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2789 102),Z6446,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3620,(R Z7530 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R (R Z7825 u44 44) u104 104),(R u65 Z71 65)⟩,⟨Z970,Z4765,Z970,Z970⟩,⟨Z2108,(R Z5460 u32 32),Z2108,Z2108⟩,⟨(R u90 Z3011 90),Z6842,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u102 Z288 102),Z4140,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z4930 u76 76),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2312,Z5819,Z2312,Z2312⟩,⟨Z3218,(R Z7087 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R Z483 u26 26),(R Z4328 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1490,(R Z5086 u22 22),Z1490,Z1490⟩,⟨(R u49 Z2546 49),Z6131,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3433,(R Z7277 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z734 15),Z4632,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1815 u100 100),Z5307,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2826 63),(R (R Z6557 u52 52) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,Z7589,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1053,(R Z4795 u22 22),Z1053,Z1053⟩,⟨Z2145,(R Z5600 u32 32),Z2145,Z2145⟩,⟨(R u127 Z3062 127),(R Z6877 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4189 u22 22),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z4951 u22 22) u76 76),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5847,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3250 127),Z7129,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4442,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1531 90),Z5190,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2632 113),Z6190,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z7361,Z3488,Z3488⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨Z1897,(R Z5345 u22 22),Z1897,Z1897⟩,⟨Z2879,(R Z6650 u104 104),Z2879,Z2879⟩,⟨Z3737,(R (R Z7702 u52 52) u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R (R (R Z7751 u52 52) u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4712,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,(R Z5390 u22 22),Z1989,Z1989⟩,⟨(R u113 Z2946 113),(R (R Z6728 u52 52) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4048,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1124 u88 88),(R Z4857 u32 32),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2182,Z5689,Z2182,Z2182⟩,⟨(R u63 Z3127 63),(R Z6957 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4254 u22 22),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 Z1375 92),(R Z5037 u76 76),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2476 u44 44) u46 46),Z5915,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u127 Z3294 127),Z7175,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4498,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5236 u32 32),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),(R Z6362 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3561,(R Z7491 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7786,(R u1 Z43 1)⟩,⟨Z935,(R Z4744 u76 76),Z935,Z935⟩,⟨Z2039,(R Z5413 u22 22),Z2039,Z2039⟩,⟨(R Z2989 u26 26),(R (R Z6776 u52 52) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z249,(R Z4106 u76 76),Z249,Z249⟩,⟨Z1171,Z4901,Z1171,Z1171⟩,⟨Z2240,(R Z5740 u32 32),Z2240,Z2240⟩,⟨Z3195,(R Z7048 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),(R Z4298 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,Z5070,Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z6058,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,(R (R Z7224 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z705,(R Z4542 u32 32),Z705,Z705⟩,⟨(R u102 Z1755 102),(R Z5266 u32 32),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u102 Z2795 102),Z6510,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3639,(R (R Z7546 u88 88) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3930 u32 32),(R (R (R Z7834 u44 44) u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z982,Z4772,Z982,Z982⟩,⟨Z2113,Z5481,Z2113,Z2113⟩,⟨(R u63 Z3023 63),Z6847,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z294,Z4160,Z294,Z294⟩,⟨(R Z1259 u26 26),(R Z4936 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2318 u46 46),Z5828,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3225,(R (R (R Z7092 u52 52) u88 88) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u90 Z502 90),Z4356,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1495,(R Z5140 u32 32),Z1495,Z1495⟩,⟨(R u49 Z2550 49),Z6139,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3439,(R Z7285 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z742 79),Z4640,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1825 36),Z5312,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2841 127),Z6562,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3703,Z7596,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4006 u32 32),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1064,Z4800,Z1064,Z1064⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5605 u32 32),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6887 u88 88),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z343 79),Z4194,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z4980 u32 32) u76 76),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z5853,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3256 127),(R Z7138 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z567,Z4454,Z567,Z567⟩,⟨Z1535,(R Z5196 u22 22),Z1535,Z1535⟩,⟨(R u113 Z2636 113),(R (R Z6222 u52 52) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R Z7382 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z763 15),Z4680,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1905 102),(R Z5350 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2884 u52 52),Z6667,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3756,(R (R (R Z7715 u52 52) u104 104) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7756 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4720,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2016,(R Z5396 u22 22),Z2016,Z2016⟩,⟨(R u113 Z2955 113),Z6735,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4060 u22 22) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1128 u88 88),Z4880,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2211 u44 44),Z5705,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3152 127),(R Z6994 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4266 u22 22),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5041 u76 76),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u110 Z2492 110),Z5959,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u127 Z3298 127),(R (R Z7199 u52 52) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4510,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1656 u88 88),Z5245,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2774 u38 38),(R (R (R Z6391 u52 52) u88 88) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3579,(R (R Z7515 u88 88) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R (R (R Z7800 u52 52) u104 104) u116 116),(R u65 Z63 65)⟩,⟨Z950,(R Z4749 u76 76),Z950,Z950⟩,⟨(R u36 Z2049 36),(R Z5417 u22 22),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u90 Z3001 90),(R (R Z6799 u88 88) u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4120 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z4910 u32 32) u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2274,(R Z5746 u32 32),Z2274,Z2274⟩,⟨(R Z3201 u46 46),Z7058,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z455,(R Z4306 u22 22),Z455,Z455⟩,⟨Z1464,(R Z5076 u22 22),Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z6098,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,(R Z7252 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u110 Z715 110),(R Z4548 u32 32),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u36 Z1771 36),Z5289,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u102 Z2799 102),Z6526,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3660,(R (R (R Z7554 u52 52) u88 88) u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3970,(R (R (R Z7847 u44 44) u52 52) u116 116),(R u65 Z115 65)⟩,⟨(R u92 Z1010 92),Z4782,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2125,Z5491,Z2125,Z2125⟩,⟨(R u63 Z3036 63),(R (R Z6864 u44 44) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4168,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),(R (R (R Z4941 u22 22) u32 32) u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u110 Z2327 110),Z5833,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3237 63),Z7099,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z512,Z4366,Z512,Z512⟩,⟨Z1500,(R Z5146 u32 32),Z1500,Z1500⟩,⟨(R u113 Z2574 113),(R Z6151 u44 44),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3456,(R Z7309 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),Z4650,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5320 u22 22),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u127 Z2850 127),(R (R Z6590 u52 52) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3716,(R (R Z7620 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4022,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1074,Z4812,Z1074,Z1074⟩,⟨Z2166,Z5635,Z2166,Z2166⟩,⟨(R (R (R Z3097 u28 28) u44 44) u52 52),(R Z6896 u44 44),(R (R (R Z3097 u28 28) u44 44) u52 52),(R (R (R Z3097 u28 28) u44 44) u52 52)⟩⟩,⟨⟨Z356,Z4224,Z356,Z356⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5004 u32 32) u76 76),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u110 Z2397 110),Z5857,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u127 Z3261 127),(R Z7145 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4464,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1540,(R Z5202 u22 22),Z1540,Z1540⟩,⟨(R u49 Z2706 49),Z6230,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,(R Z7400 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z787 79),Z4690,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1957 102),(R Z5359 u22 22),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z6679 u44 44) u52 52) u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3761,Z7722,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R (R Z7738 u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z811,Z4700,Z811,Z811⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z5366 u22 22) u32 32),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u49 Z2921 49),(R (R Z6707 u52 52) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z190 u100 100),Z4032,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1111,Z4841,Z1111,Z1111⟩,⟨(R u110 Z2173 110),(R Z5655 u32 32),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u92 Z3110 92),(R (R Z6929 u52 52) u116 116),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z369,Z4241,Z369,Z369⟩,⟨Z1355,(R (R Z5009 u32 32) u76 76),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5866,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7157 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4482,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1550,(R Z5207 u22 22),Z1550,Z1550⟩,⟨(R u113 Z2731 113),Z6310,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3545,(R Z7437 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3847,(R (R Z7767 u52 52) u116 116),Z35⟩,⟨(R u90 Z908 90),(R Z4733 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2027 u104 104),(R Z5403 u22 22),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2966,(R Z6743 u44 44),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4080 u32 32) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1136,Z4886,Z1136,Z1136⟩,⟨Z2219,(R Z5731 u32 32),Z2219,Z2219⟩,⟨(R u127 Z3164 127),(R (R (R Z7019 u52 52) u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4284 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 Z1429 92),(R Z5051 u76 76),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2518 49),(R Z6011 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3323,(R (R Z7208 u88 88) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z688,(R Z4528 u32 32),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5255,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2782 102),(R (R Z6438 u52 52) u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3596,(R Z7525 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R (R (R Z7820 u52 52) u104 104) u116 116),(R u65 Z68 65)⟩,⟨Z966,Z4761,Z966,Z966⟩,⟨Z2089,(R Z5443 u32 32),Z2089,Z2089⟩,⟨Z3008,(R (R Z6836 u52 52) u116 116),Z3008,Z3008⟩⟩,⟨⟨Z285,(R Z4128 u22 22),Z285,Z285⟩,⟨Z1192,(R Z4924 u76 76),Z1192,Z1192⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5751 u32 32),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u110 Z3213 110),Z7081,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z474,Z4322,Z474,Z474⟩,⟨Z1478,(R Z5083 u22 22),Z1478,Z1478⟩,⟨(R u113 Z2539 113),Z6118,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,(R Z7272 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z730 15),Z4626,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),Z5296,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2815 63),Z6546,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3680,(R (R (R Z7564 u52 52) u88 88) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3988 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R (R Z4788 u22 22) u32 32),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2135,Z5504,Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R (R Z6871 u52 52) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z323,Z4184,Z323,Z323⟩,⟨Z1287,(R (R Z4948 u22 22) u76 76),Z1287,Z1287⟩,⟨(R u110 (R u102 Z2379 102) 110),Z5839,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u63 Z3247 63),(R (R Z7125 u52 52) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4428 u32 32),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1528,Z5185,Z1528,Z1528⟩,⟨Z2594,Z6168,Z2594,Z2594⟩,⟨Z3464,Z7353,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z754 79),Z4660,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),(R Z5340 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2873,(R Z6630 u104 104),Z2873,Z2873⟩,⟨Z3724,(R Z7690 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,Z7742,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4706,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R (R Z5370 u22 22) u32 32),Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6714,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z194,Z4040,Z194,Z194⟩,⟨Z1121,(R Z4852 u32 32),Z1121,Z1121⟩,⟨Z2177,(R Z5660 u32 32),Z2177,Z2177⟩,⟨Z3124,(R (R Z6952 u88 88) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z378,Z4245,Z378,Z378⟩,⟨(R Z1366 u28 28),(R Z5031 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5883,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7166 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4490,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5218,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),Z6346,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R (R (R Z7471 u52 52) u104 104) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R (R (R Z7779 u52 52) u104 104) u116 116),(R u1 Z40 1)⟩,⟨Z922,(R Z4738 u76 76),Z922,Z922⟩,⟨(R u36 Z2036 36),(R Z5408 u22 22),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2979,(R Z6759 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z239 65),(R Z4098 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1154,Z4898,Z1154,Z1154⟩,⟨Z2230,(R Z5737 u32 32),Z2230,Z2230⟩,⟨Z3177,(R (R Z7035 u52 52) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),(R Z4292 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1438 92),Z5060,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2527 113),Z6031,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R Z7213 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z697 u46 46),(R Z4536 u32 32),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1712,(R Z5262 u32 32),Z1712,Z1712⟩,⟨(R u102 Z2791 102),Z6494,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3632,(R (R (R Z7536 u52 52) u88 88) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,Z3886,(R (R Z7826 u44 44) u104 104),Z87⟩,⟨Z971,(R Z4768 u22 22),Z971,Z971⟩,⟨Z2109,(R Z5461 u32 32),Z2109,Z2109⟩,⟨Z3012,(R Z6843 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R u102 Z289 102),Z4142,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1205 u22 22),(R Z4933 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2313,Z5820,Z2313,Z2313⟩,⟨(R u110 Z3219 110),(R (R Z7088 u88 88) u104 104),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R Z484 u26 26),Z4340,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1491,(R Z5087 u22 22),Z1491,Z1491⟩,⟨(R u49 Z2547 49),Z6134,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R (R Z7280 u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z735 15),Z4634,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,Z5308,Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R (R Z6558 u52 52) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3696,(R Z7590 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,⟨Z1057,(R Z4796 u22 22),Z1057,Z1057⟩,⟨Z2146,(R Z5601 u32 32),Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R (R Z6881 u52 52) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4190 u22 22),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z4955 u32 32) u76 76),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u110 (R u102 Z2385 102) 110),Z5849,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u127 Z3252 127),(R Z7130 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4444,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1532 90),Z5191,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2633 113),Z6194,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R (R Z7367 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z759 15),Z4672,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1899 102),(R Z5346 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2880 u52 52),(R Z6655 u44 44),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3738,(R Z7705 u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7752 u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4714,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,(R Z5393 u22 22),Z2001,Z2001⟩,⟨(R u113 Z2947 113),Z6730,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4052 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1125 u88 88),(R Z4858 u32 32),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2186,Z5694,Z2186,Z2186⟩,⟨(R u63 Z3128 63),Z6961,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4256 u22 22),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u92 Z1376 92),(R Z5038 u76 76),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2477 u44 44) u46 46),Z5931,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3295 127),(R (R Z7185 u52 52) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4500,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5240,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,(R Z6370 u88 88),Z2753,Z2753⟩,⟨Z3572,(R (R Z7496 u44 44) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R (R (R Z7788 u44 44) u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z940,(R Z4746 u76 76),Z940,Z940⟩,⟨Z2040,(R Z5414 u22 22),Z2040,Z2040⟩,⟨(R Z2990 u26 26),(R (R Z6790 u52 52) u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z258,(R Z4108 u76 76),Z258,Z258⟩,⟨Z1174,Z4902,Z1174,Z1174⟩,⟨Z2241,(R Z5742 u32 32),Z2241,Z2241⟩,⟨(R Z3198 u46 46),(R (R Z7050 u52 52) u116 116),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4300 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1453,Z5071,Z1453,Z1453⟩,⟨(R u113 Z2531 113),Z6062,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z7241 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u110 Z706 110),(R Z4543 u32 32),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1762 u100 100),(R Z5267 u32 32),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u102 Z2796 102),(R (R Z6521 u52 52) u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3641,(R (R (R Z7547 u44 44) u88 88) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3931 u32 32),(R Z7836 u44 44),(R u1 Z100 1)⟩,⟨(R u92 Z998 92),(R Z4773 u32 32),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2119,Z5484,Z2119,Z2119⟩,⟨(R u63 Z3024 63),(R (R Z6853 u52 52) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,Z4162,Z300,Z300⟩,⟨(R Z1260 u26 26),(R (R Z4937 u22 22) u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2319 u46 46),Z5830,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3232 63),(R Z7094 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4358,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1496,(R Z5141 u32 32),Z1496,Z1496⟩,⟨(R u49 Z2551 49),Z6146,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R (R Z7290 u52 52) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),Z4644,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1831 36),(R Z5314 u22 22),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2846 127),Z6563,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3704,(R (R Z7609 u52 52) u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z158,(R Z4008 u32 32),Z158,Z158⟩,⟨Z1070,(R Z4802 u32 32),Z1070,Z1070⟩,⟨(R u110 Z2163 110),(R Z5606 u32 32),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6888,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4204,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4984 u76 76),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u110 (R u102 Z2391 102) 110),Z5854,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u127 Z3257 127),Z7139,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z576,Z4456,Z576,Z576⟩,⟨(R u90 Z1537 90),(R (R Z5197 u22 22) u32 32),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R Z2645 u116 116),(R (R Z6223 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3496,Z7387,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z765 15),Z4682,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R Z5351 u22 22),Z1923,Z1923⟩,⟨(R (R Z2906 u104 104) u116 116),Z6670,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3758,(R Z7716 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,Z7758,(R u65 Z30 65)⟩,⟨(R Z887 u22 22),Z4724,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2019,(R Z5399 u22 22),Z2019,Z2019⟩,⟨(R u113 Z2956 113),Z6738,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4062 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z4881,Z1129,Z1129⟩,⟨(R Z2212 u44 44),(R Z5725 u32 32),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z6998 u52 52) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4270 u22 22) u32 32),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5043 u76 76),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u110 Z2493 110),Z5962,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u127 Z3299 127),Z7200,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4512,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R Z5247 u32 32),Z1659,Z1659⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6394 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3589,(R (R Z7517 u44 44) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R Z7802 u104 104),(R u65 Z64 65)⟩,⟨Z960,(R Z4750 u76 76),Z960,Z960⟩,⟨Z2050,(R Z5432 u32 32),Z2050,Z2050⟩,⟨Z3002,(R (R Z6801 u44 44) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4124,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z4914 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2280,(R Z5747 u32 32),Z2280,Z2280⟩,⟨Z3208,Z7062,Z3208,Z3208⟩⟩,⟨⟨Z459,(R Z4308 u22 22),Z459,Z459⟩,⟨Z1465,(R (R Z5077 u22 22) u32 32),Z1465,Z1465⟩,⟨(R u113 Z2535 113),Z6102,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R (R Z7254 u52 52) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u110 Z716 110),(R Z4550 u32 32),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u36 Z1772 36),Z5290,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2801,Z6530,Z2801,Z2801⟩,⟨Z3661,(R Z7556 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3974 u76 76),(R (R Z7852 u52 52) u116 116),(R u65 Z116 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4783,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2130,Z5492,Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R (R (R Z6866 u52 52) u104 104) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4170,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1268 90),(R (R Z4944 u22 22) u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u110 Z2329 110),Z5834,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3238 63),Z7101,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4368,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1510,Z5168,Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R (R Z6158 u52 52) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R (R Z7313 u88 88) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),Z4652,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5323 u22 22),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u127 Z2852 127),(R (R Z6591 u52 52) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3718,Z7622,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z173,Z4024,Z173,Z173⟩,⟨Z1075,(R Z4827 u32 32),Z1075,Z1075⟩,⟨(R u110 Z2167 110),Z5643,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3100,(R (R Z6898 u52 52) u116 116),Z3100,Z3100⟩⟩,⟨⟨Z357,Z4232,Z357,Z357⟩,⟨(R u90 Z1331 90),(R (R Z5005 u32 32) u76 76),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2401,Z5858,Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z7146,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4466,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1541,(R Z5203 u22 22),Z1541,Z1541⟩,⟨(R u49 Z2707 49),(R (R Z6282 u52 52) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,(R Z7401 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z792 79),Z4692,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5360 u22 22),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z6680 u44 44) u52 52) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3762,(R (R (R Z7724 u44 44) u52 52) u116 116),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30509 ok30509)
